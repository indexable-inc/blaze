//! The lowering from a type-checked body to its flow (docs/plan/design/flow.md, "The lowering";
//! decision D61): the body the type checker walked (`BodyView`) and its record (`Checked`) in, a
//! [`blaze_flow::flow::Flow`] out, or a typed [`Refusal`] naming the form it does not take yet and its
//! item-relative range. A body is lowered whole or not at all.
//!
//! The rules, from the written sources (flow.md "Sources, quoted"): place and value expression
//! contexts (the Reference, "Expressions"); moves by the type's `Copy` fact ("Moved and copied
//! types"); temporaries dropped at the end of their statement, extended by `let` ("Destructors",
//! "Temporary lifetime extension"), the tail's temporaries before the block's locals from edition
//! 2024; locals dropped in reverse order of declaration; two-phase borrows for an autoref'd
//! receiver (RFC 2025); a fake shallow borrow of the scrutinee across a guard; origins from types
//! and the elision rules for a call (the Reference, "Lifetime elision").
//!
//! No recursion: one task stack and one value stack, every loop bounded by the body's size.

#![forbid(unsafe_code)]

use blaze_flow::ScratchVec;
use blaze_own::{BTreeMap, Vec};
use core::alloc::Allocator;

use blaze_flow::flow::{Block, BorrowKind, Flow, FlowBuilder, Loan, Local, Operand, Origin, Place, Proj, Span, StmtKind};
use self::identity::{Identity, Role};
use blaze_typeck::{
    AdjustKind, BinOp, BodyView, Checked, Def, Edition, Expr, ExprId, ItemKey, List, Mutbl, Name, PNode, PTy, PTys, Pat,
    PatId, Range, Stmt as TStmt, StmtId, UnOp, UsingPassMode,
};

pub use blaze_typeck::borrow_air::{
    AdtCopyArgs, AdtFacts, BodyOut, CallBounds, CallValue, CalleeFacts, ClosureCopy, ClosureDrop, CopyOutlives,
    CopyWalk, CopyWalkError, DropFact, DropWalk, DropWalkError, External, FieldLead, FieldRegion,
    InputProjectionWhy, InstCopy, Mark, Misfit, Need, NoRegions, OutlivesType, OwnerTraitImpl, ParamOrigin,
    Region, RegionFacts, RegionsUnread, Requirement, RpititOpaque, SelfShape, Shape, ShapeBuf, ShapeRefusal,
    SigLife, SigRegions, Skel, Tie, TieMiss, Ties, TyStack, UnreadWhy, Variance, Facts, identity, index_rows,
    pty_is_copy, pty_needs_drop, pty_needs_drop_noting, read_shape, requirement,
};
use blaze_typeck::borrow_air::{CopyAns, pty_is_copy_ans};
/// Calls of known generic heads, by their signature instantiated with the call's type
/// arguments and their declared bounds (pieces BR4 and BR3: census 3's false findings in
/// derived `eq`/`cmp`/`partial_cmp`, and the `CallWritesLifetimes` refusals), and the
/// `format_args!` flow (`write!`).
mod generic_call;
/// Closure captures as places (RFC 2229 disjoint fields and `&*self`).
mod capture_places;
/// An inline `const { .. }` block's body as its own flow ([`lower_const_block`]); the owner
/// takes its value as a constant only when the caller checks every such body
/// ([`Facts::const_block_bodies_checked`]), else refuses it (`Form::ConstBlockBodyUnchecked`).
mod const_block;
pub use const_block::lower_const_block;
/// Step 1 of an `.await` whose future is not its operand: `into_future` by its recorded head.
mod await_call;
/// A caller's own type parameters under a callee's `T: 'a` (static-param-gap-1).
mod param_outlives;
mod super_let;

pub mod coroutine;
/// The linearity check (`#[blaze::linear]`, `#[blaze::must_handle]`; docs/plan/design/linear.md).
pub mod linear;
pub mod state_recipe;

pub use coroutine::{AsyncWitness, InteriorPart, LoweredAsync, interior, interior_parts, lower_async, lower_async_witness};

pub mod closure;

pub use closure::{
    ClosureFlow, SigSlot, escapes_closure, lower_async_fn, lower_closure, lower_closure_as_fn_once,
    lower_closure_external, lower_closure_with_kind,
};

// Guards that move, or-pattern bindings, slice patterns (lane B8).
mod pattern_forms;
use pattern_forms::{BindItem, BindPass};

// Calls through a value of a closure made in this body (lane B8).
mod callee_value;

mod variance;
/// THE GRAIN of a place's origins, a type parameter through the call rule (D156, D190 step
/// 3): the flow's positions under the old paths, the type's region slots under the one rule.
mod grain;

/// The call rule as a type parameter at one seam (D156, rule 78): `OneRule` (production) and
/// `Erased` (region-erased async witnesses).
pub(crate) mod one_call;
pub use one_call::{CountAt, MalformedWhy, OneRuleWhy, Unselected};

/// Which check of a signature's laying refused it ([`Form::SigPositionsUnaligned`]). `input`:
/// the parameter's index, `None` for the return type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SigSite {
    /// The column's input count, or its well-formedness, is not the body's parameters'.
    Arity,
    /// The column has no child for this input or output (`SigLife::input`/`output`).
    NoChild { input: Option<u32> },
    /// The column's root has fewer children than the child asked (`Lower::sig_declared`).
    ColumnShort,
    /// A future returned (an `async fn`'s, or an `impl Future` whose body is an async block)
    /// whose declared output is not an opaque type in the column.
    FutureNotOpaque,
    /// The body's type of the parameter carries an adjustment wrap.
    Wrapped { input: Option<u32> },
    /// `Lower::lay_positions` could not lay the declared type over the slots (two opaque or
    /// projection subtrees, a slot count that differs from the type's).
    Unlaid { input: Option<u32> },
    /// Laid, but to another count of positions than the body's type has.
    Count { input: Option<u32> },
    /// A closure's signature slots (closure.rs `sig_slots`) against its positions.
    ClosureSlots,
    /// An `async fn` root block's written output (coroutine.rs `async_fn_root`).
    AsyncOutput,
}

/// Which check refused a call's type-outlives bound ([`Form::CallOutlivesUnread`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OutlivesUnreadWhy {
    /// The parameter is below the bounds' `unread_below` (a bound of the container's header
    /// not resolved), and its argument has positions (`positions`), holds a type the lowering
    /// does not count (`unplaced`: an alias, opaque, closure, future, trait object), or holds
    /// a type parameter of the body (`body_param`). generic_call.rs `call_by_generic_signature`.
    BoundsUnread { positions: u32, unplaced: bool, body_param: bool },
    /// A declared `T: 'r` whose argument's outlives components are not all read: `Param` an
    /// unplaced type in the argument (a closure without its capture witness, an async fn's
    /// future, an opaque, an alias); `UnreadProjection` a bound over a projection;
    /// `FutureOutput` a future's output that has positions or is not a future.
    Components { subject: OutlivesSubject },
    /// The call owes a bound over a caller's type parameter (param_outlives.rs
    /// `owes_type_outlives`), and the generic signature was not taken, for `lacks`.
    Owed { lacks: CallLacks },
}

/// The kind of a callee's type-outlives bound's subject ([`OutlivesType`], without its index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OutlivesSubject {
    Param,
    UnreadProjection,
    FutureOutput,
}

/// Which step of closure.rs `lay_sig_typed` refused a clause part ([`Form::ClosureSigUnaligned`]).
/// `declared`/`closure`: the two nodes that did not walk in step, by kind
/// (`closure::node_kind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosureSigWhy {
    /// The clause's declared part was not read (no `Args` tuple of the closure's arity, no
    /// projection term).
    NoDeclared,
    /// A node or its slot count of the declared part is not in the heads' table.
    ColumnUnread,
    /// A binder's region stands under a type parameter, projection or opaque type, or among a
    /// trait object's predicates: no position of the closure's is it.
    BinderHidden,
    /// The declared part's slots ran out before its positions.
    SlotsShort,
    /// Two ADTs of different keys, list lengths or lifetime counts.
    AdtDiffers,
    /// A scalar of the declared part where the closure's type has positions.
    ScalarHolds,
    /// Two nodes that do not walk in step.
    Shape { declared: &'static str, closure: &'static str },
    /// Walked, but the slots or positions laid are not the part's counts.
    CountsDiffer,
}

/// Which condition refused a closure expression ([`Form::Closure`]), so a run's notes say it
/// themselves (each a different fix).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosureRefused {
    /// The facts this lowering was given say no closure body is checked
    /// ([`Facts::closure_bodies_checked`] `false`): a lowering of the owner alone (front2
    /// borrows.rs `ReadBy`), whose caller checks no nested body. The fix is the caller's: it
    /// lowers with facts that say its nested bodies are checked (borrows_nested.rs
    /// `NestedFacts`) once it checks them.
    BodiesUnchecked,
    /// A closure's or async block's capture by reference (`by`: `Not` shared, `Mut` unique or
    /// mutable; closure_value, the one condition both share) of a place the
    /// lowering holds as a reference it made itself (`TyD`'s `wrap`: an enclosing closure's
    /// by-reference capture of `*x` reached from a nested closure, capture_places.rs
    /// `capture_source`): the borrow would be a reference to that reference, a type the
    /// lowering does not hold.
    CaptureOfLaidReference { by: Mutbl },
}

/// A form the lowering does not take yet, or a fact it lacks: named, never guessed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// A closure expression the lowering did not lay, `why` first (the class a run's notes are
    /// counted by).
    Closure { why: ClosureRefused },
    /// An inline `const { .. }` block in a flow whose facts say no const block body is checked
    /// ([`Facts::const_block_bodies_checked`] `false`): its value is a constant here, its body
    /// not lowered (const_block.rs), so it is not taken. The fix is the caller's: check each
    /// body ([`lower_const_block`]) and say so.
    ConstBlockBodyUnchecked,
    /// STRICTER, named as [`Lowered::coarse`] (const_block.rs): an inline const block's result
    /// positions are laid `'static` in its own flow, while Rust lays them as regions its owner
    /// chooses (proven by requirements). The same wherever only `'static` data can reach them;
    /// stricter only where a lifetime or type parameter of the enclosing item met in the flow
    /// may flow into them, and named then, so a region finding refuses the body by this name.
    ConstBlockResultStatic,
    AsyncBlock,
    Await,
    Coroutine,
    /// `asm!`: its operands' places and borrows are not lowered yet.
    InlineAsm,
    /// An `async ||` closure: its call future may borrow the closure's environment.
    AsyncClosure,
    /// An `.await` whose held future, `<T as IntoFuture>::IntoFuture`, has no row in the
    /// record (`Checked::awaited_of`: not wholly known), or whose operand is a reference the
    /// record does not name.
    AwaitOperand,
    /// An `.await` whose value carries a lifetime and that nothing relates precisely
    /// (coroutine.rs `await_done`). Its value is the future's `Output`. For an `async fn`'s
    /// call, that value is made from the written return type (await_call.rs `awaited_shadow`).
    /// For an async block of this body, it comes from the block's captures (coroutine.rs
    /// `run_async`). Anything else is refused here: the future's positions hold every borrow it
    /// captured (an opaque type is ONE position, `npos`), so relating the value to them gave
    /// the value the arguments' borrows (tempo tip20_channel_reserve.rs:229). `why` names the
    /// case (rule 19), first so the census groups by it; `callee` is the awaited call's head
    /// when there is one.
    AwaitValueUnrelated { why: AwaitUnrelated, callee: Option<ItemKey> },
    /// The table given to `interior` does not hold the record's types at their indices.
    InteriorTable,
    Union,
    StaticMut,
    DestructuringAssign,
    /// An or-pattern that binds, in a form not lowered (pattern_forms.rs, "Or-patterns"): in a
    /// guarded arm whose guard sees a moving binding (the guard would run once per
    /// alternative), or a binding whose type is not its name's first binding's.
    OrPatternBinding,
    /// A slice pattern's binding not lowered (pattern_forms.rs, "Slice patterns"). Each
    /// element is a constant projection now; kept for a form the walk does not place.
    SlicePatternBinding,
    /// A peeling pattern under an ADT's field binds, and the field's declared type is not
    /// known well enough to say what it peels: [`Facts::field_lead`] gave `None` or
    /// [`FieldLead::Unread`] and the field is no bare type parameter ([`Facts::field_param`]).
    /// The record holds the subpattern's type after its peels only (typeck's
    /// `pat_adjustments`, omitted there), so the lowering rebuilds the field's type from these.
    PeelUnderAdtField,
    /// The binding's recorded type is not the place's type or a reference to it.
    BindingMode,
    /// [`Facts::field_regions`] gave a row for a field of `adt` that does not line up with
    /// the record: a lifetime or argument index past the ADT's, or a count of positions other
    /// than the field type's. A malformed fact, never related another way.
    FieldRegionsUnaligned { adt: ItemKey },
    /// [`Facts::copy_args`] gave a row for `adt` whose length is not its argument count in the
    /// record.
    CopyArgsUnaligned { adt: ItemKey },
    /// A guard over a by-value binding of a non-`Copy` type that the lowering could not bind by
    /// reference for the guard. Such guards are lowered now (pattern_forms.rs, "Match
    /// guards": shared references for the guard, the moves after it); kept for a form that
    /// cannot be split so.
    GuardMovesBinding,
    /// A call of `callee`, whose signature writes lifetimes, that no row of [`Facts`] let the
    /// lowering relate: `lacks` names the row that was missing, or that the rows given did not
    /// line up with the call (rule 19: the refusal names the callee and what it needs).
    CallWritesLifetimes { callee: ItemKey, lacks: CallLacks },
    /// A call of a KNOWN head `callee` that writes no lifetimes, where something carries a
    /// lifetime, that neither its signature nor its generic signature related (`lacks`: the
    /// row missing, or where the instantiation did not line up). It goes through
    /// `unify_call`'s one origin, a stricter relation that can carry a `&mut self` receiver's
    /// loan into the receiver's own type's regions: `c.step(); c.step();` with `C<'x>` made the
    /// first loan live as long as `c` (false E0499 at the second call, and "dropped while
    /// borrowed" at `c`'s drop: tempo's `for x in it` loops, `cursor.seek(..)` pairs,
    /// hub_call_tests.rs). Made only as [`Lowered::coarse`]: the body is refused by it only if
    /// it has a finding. The fix for each `lacks` is the row or the alignment.
    CallGenericUnaligned { callee: ItemKey, lacks: CallLacks },
    /// The callee's signature is not known (no head, or a lifetime part that does not line
    /// up) and an argument or the result carries a lifetime: one origin for all cannot say
    /// "this argument must be `'static`", so the body is not checked rather than accepted.
    CalleeUnknown,
    /// A call of `item`, or the body of `item` itself, whose head regions were not read
    /// ([`Facts::sig`] gave `Err`: `why` says no head holds them, the head was refused, or its
    /// record is of another form), with an argument or the result carrying a lifetime. The one
    /// refusal of a fn's regions (D148): never related under a guess, never a fresh origin in
    /// place of a declared region (rule 3).
    RegionsUnread { item: ItemKey, why: UnreadWhy },
    /// A call through a value (a fn pointer, a closure, a `dyn Fn`, an `F: Fn(..)`) whose own
    /// signature's lifetimes are not known, with an argument or result that carries one. Known
    /// are: a body parameter of fn-pointer type (`call_through_value`: its regions the body's
    /// own signature column's, D148), and a closure made in this body, whose result may hold
    /// anything the closure holds (callee_value.rs). Not known yet: a `dyn Fn` or `F: Fn(..)`
    /// parameter (its signature is a clause's column, pieces L4 and L5), a field holding a
    /// closure (`(self.f)(x)`).
    CalleeValueUnknown,
    /// A closure's captured place that `capture_places` cannot lower yet (a nested closure
    /// capturing a place of a place-captured variable, an enum variant field, or partial cover).
    CapturePlace,
    /// The callee's head names its generic parameter `param` (`PNode::Param`, parents first),
    /// but the call's argument list from the type checker has only `args`: a malformed record,
    /// never related another way (generic_call.rs `call_by_generic_signature`).
    CalleeParamPastArgs { callee: ItemKey, param: u32, args: u32 },
    /// A call of `callee` whose type argument for its parameter `param` is under a
    /// type-outlives bound this does not relate: the head declares `T: 'a` over an argument
    /// whose outlives components are unavailable (an opaque type, a projection, or a
    /// closure or future without known captures), or the argument carries a lifetime
    /// under a bound the reader did not resolve (the container's header declares one). Not
    /// checked rather than accepted (generic_call.rs `call_by_generic_signature`). `why`: which
    /// check refused (rule 19).
    CallOutlivesUnread { callee: ItemKey, param: u32, why: OutlivesUnreadWhy },
    /// A call of `callee` whose signature's regions include a trait lifetime of a bound on its
    /// parameter `param` (a trait method's `Self: Visitor<'de>`, a `V: Visitor<'de>`), which
    /// is the region the call's argument for `param` answers that bound with, not one the call
    /// may choose; and `why` says that answer is not known here (trait_ties.rs). Not checked
    /// rather than accepted with a fresh region.
    CallTieUnplaced { callee: ItemKey, param: u32, why: TieMiss },
    /// The body's type parameter `param` is required to outlive a lifetime its read bounds do
    /// not prove, and some bound on it was not read (a trait bound, its container's header, a
    /// type in its signature whose implied bounds are not read): not checked rather than
    /// reported (param_outlives.rs). Made by the borrow check's caller from
    /// [`Lowered::params`], not by the lowering.
    ParamOutlivesUnread { param: u32 },
    /// The signature's lifetime part does not have one region per origin position of the
    /// body's parameters and return type.
    SigUnaligned,
    /// The signature's region slice and the body's position count disagree. Both counts are
    /// retained so the refusal names the malformed record rather than indexing past the slice;
    /// `site` names which check refused (rule 19: nine checks shared this form, and tempo's
    /// `{ positions: 1, regions: 1 }` named none of them).
    SigPositionsUnaligned { positions: usize, regions: usize, site: SigSite },
    /// A fn's signature column is not laid over a fn pointer (`FnPtr(inputs.., output)`, D148):
    /// its root type in the columns' table ([`Facts::region_tys`]) is another node.
    SigColumnRoot,
    /// A call's result position `slot` holds a region of the callee's column that an input
    /// passed as a place also holds, but no instance of it was made by that input
    /// (`call_laid`'s invariant): the result would be related to no argument.
    CallOutputUntied { slot: u32 },
    /// A declared type of a head record's column is not in the columns' table
    /// ([`Facts::region_tys`]): read in the wrong table, never taken as another type.
    SigColumnType,
    /// The body of an `async fn` whose written return type's regions were not read
    /// (`BodyOut::AsyncUnread`): its value cannot be checked against them, so it is not checked.
    AsyncOutputUnread,
    /// A capture of an `async fn`'s root block that is not one of the fn's parameters by value
    /// (coroutine.rs `async_fn_root`): its regions are not the signature's to lay.
    AsyncFnCapture,
    /// A pre-2024 return-position opaque future has captures selected by its bounds (and any
    /// `use<..>` precise-capture clause), but the signature record does not carry that set.
    RpitCapturesUnread,
    ///The output has elided lifetimes but no single input lifetime.
    ElisionAmbiguous,
    /// The body's own signature writes lifetimes the record cannot read.
    LetOutsideCondition,
    Missing,
    UnknownAdt,
    UnknownLocal,
    UnknownField,
    UnknownVariant,
    BreakTarget,
    /// A type node the lowering does not place (a closure's, a future's).
    TypeNode,
    /// The record does not line up with the body: a table entry missing, positions that do not
    /// add up. Never a form of the program. (A closure capturing a by-reference binding once
    /// counted its capture by the pattern's peeled type, one position short: `npos` counts the
    /// variable's type, `Checked::local_ty`, as `closure_value` does.)
    Malformed,
    Bound,
    /// The builder had no blocks (`blaze_flow::FlowError::Empty`). Other builder
    /// failures retain their specific error in [`LowerCause::Builder`].
    Builder,
    /// Two locals saved across a suspension with one identity (identity.rs): the builder could
    /// not tell which one a slot holds. The fix is a role of its own for one, in the lowering.
    IdentityTwice,
    /// A `super let` form not placed: with an `else` block, or in a block no temporary scope
    /// holds (super_let.rs).
    SuperLet,
    /// A closure whose signature a clause expected (`SigFrom::Clause`) and whose clause column
    /// is not in the head's regions: the use names no item, or the item has no clause `nth`
    /// (closure.rs `sig_slots`). A malformed record, never guessed.
    ClosureClauseUnread { nth: u32 },
    /// The expecting clause binds a region (`for<..>`, `Fn(&T)`'s elided input) and a type
    /// parameter of it holds positions of the closure's signature, so which position the
    /// binder binds is not known from the column alone (closure.rs `sig_slots`).
    /// `why`: which step of the walk refused (rule 19; closure.rs `lay_sig_typed`).
    ClosureSigUnaligned { part: u32, why: ClosureSigWhy },
    /// A direct call of a closure value whose argument `arg` (`args.len()` itself: the call's
    /// argument count differs from the signature's; past the last: the result) does not lay
    /// one exact position per signature position it binds (closure.rs `closure_call_sig`).
    ClosureCallUnaligned { arg: u32 },
    /// A closure whose body needs a relation on a signature position its owner binds, passed
    /// to `callee`, a clause of which binds a region (`for<..>`, `Fn(&T)`): the callee may call
    /// it with a region no owner region stands for (closure.rs `tie_closure_sigs`).
    ClosureSigHigherRanked { callee: ItemKey },
    /// The same closure made into another type (a coercion to a trait object or a fn pointer,
    /// an opaque return type), whose calls may bind a region per call (closure.rs
    /// `closure_sig_kept`).
    ClosureSigErased,
    /// A closure whose signature a trait object expected (`SigFrom::Object`: `let f: &dyn
    /// Fn(&S<'a>) = &|s| ..`, through a type alias or not) whose expecting object's regions were
    /// not read (closure.rs `object_expectation` searches struct fields, call and method
    /// arguments and the owner's signature, never a `let`'s written type): which positions the
    /// object's `for<..>` binds and which name the owner's lifetimes (`'a` above) is not
    /// known, so every input position was laid per call, the stricter reading. Made only as
    /// [`Lowered::coarse`]: the body is refused by it only if it has a finding, never reported
    /// as the "borrowed data escapes" the stricter reading may have made.
    ClosureObjectSigUnread,
    /// The one call rule (one_call.rs, D156) did not relate the call of `callee`: why, by name.
    /// Made only under `one_call::OneRule`, never in production until the flip.
    OneRule { callee: ItemKey, why: one_call::OneRuleWhy },
    /// A projection `<S as trait_>::Name` of the body's own signature that the body's type
    /// has normalized, and that is not `Selected::Generic`, could not be laid through the impl
    /// selected for it ([`Lower::lay_through_impl`]): `why` names the step. Its positions are
    /// then placeholders, a stricter reading that reads regions the impl ties as unrelated (a
    /// false "a lifetime must outlive another": `get<'a>(x: <Wrap<'a> as Tr>::A) -> &'a u8`):
    /// made only as [`Lowered::coarse`], the body refused by it only if it has a finding.
    ProjectionUnbound { trait_: ItemKey, why: ProjectionUnbound, cause: Option<ProjectionCause> },
    /// A relation STRICTER than Rust's made outside a call's signature: three or more positions
    /// (or two of one value) made equal, or each made to outlive the others, where Rust
    /// relates them one way or through one of them only. `why` says which relation. Made only
    /// as [`Lowered::coarse`]: the body is refused by it only if it has a finding.
    Unified { why: Unified },
    /// A drop fact of `adt` ([`DropFact`]) was not answered where a value of it drops: the drop
    /// was related by the stricter reading (every argument dropped, every dropped argument
    /// strict, every lifetime observed, the instance dropping). Made only as
    /// [`Lowered::coarse`]: the body is refused by it only if it has a finding, never reported
    /// as an error the stricter reading may have made.
    DropFactUnread { adt: ItemKey, fact: DropFact },
    /// A drop fact row of `adt` whose length `row` is not the type's count `args` (its
    /// arguments, or for [`DropFact::Lifetimes`] its lifetime parameters): a malformed record,
    /// never guessed.
    DropFactUnaligned { adt: ItemKey, fact: DropFact, row: u32, args: u32 },
}

/// Which relation of the lowering made positions equal that Rust's rule does not
/// ([`Form::Unified`]). Each is a superset of the exact relation, recorded so that a finding it
/// may have made is never reported (the coarse-relations rule).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Unified {
    /// `dst = src` where either place is inexact (its positions its base's) or the counts
    /// differ (a coercion that changes the type's shape): lib.rs `relate`'s `unify`.
    ValueInexact,
    /// `&p` where `p` is inexact or its count is not the reference's referent's: lib.rs
    /// `borrow`'s hub.
    BorrowInexact,
    /// A value into some positions of an aggregate (a field, an element, a constructor's
    /// argument) where the value is inexact or its count is not the slot's: lib.rs `relate_at`.
    SlotInexact,
    /// A non-comparison binary operator: its operands and result made equal (lib.rs
    /// `binary`): `impl<'a, 'b> Add<&'b U> for &'a U` relates `'a` and `'b` to nothing.
    BinaryOperator,
    /// An overloaded deref's or index's `Target`/`Output` positions, each related to every
    /// position of the receiver's referent and the index operand (lib.rs `target_flow`): the
    /// true region is ONE of them (E0207).
    DerefTarget,
    /// An async block's future awaited where it is made: its value made equal to every
    /// capture (coroutine.rs `await_unrelated`).
    AsyncBlockOutput,
    /// A call of a closure value: every position of the value made equal to every position of
    /// the result (callee_value.rs).
    ClosureValueCall,
    /// A call of a closure value: two or more argument or result positions tied both ways to
    /// one binder variable of its signature (closure.rs `closure_call_sig`).
    ClosureCallSig,
    /// A closure passed to a generic call: its owner signature positions tied both ways to two
    /// or more positions of the call (closure.rs `tie_closure_sigs`).
    ClosureSigTies,
    /// An ADT whose declared variances are not known ([`Facts::adt_variances`] gave `None`, or
    /// a list shorter than its parameters): each such parameter taken as invariant where the
    /// path to it is not invariant already (variance.rs `position_variances`).
    VarianceUnknown { adt: ItemKey },
    /// An inexact place (its positions its base's) related at a call by variance: every
    /// position taken invariant (variance.rs `variances_for`).
    VarianceInexact,
    /// A struct or variant aggregate whose fields' declared regions are not known: its
    /// operands and its value made equal through one hub (lib.rs `aggregate`).
    AggregateHub,
}

/// Which step of laying a declared projection through its selected impl failed
/// ([`Form::ProjectionUnbound`]; lib.rs `lay_over_in`, `sig_impl`, `lay_through_impl`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionUnbound {
    /// No row at the body's root (`Checked::selected_at(root)`) names this trait and name.
    NoRow,
    /// A row says `Selected::NotImpl`: a builtin rule or a where-clause, no impl text.
    RowNotImpl,
    /// A row says `Selected::Unanswered`: the selection needed a fact not read.
    RowUnanswered,
    /// The rows onto this trait and name name two impls, or an impl and `Generic`: which one
    /// is this projection's is not told (the rows are per name, not per projection).
    RowsDisagree,
    /// The column's slots before the projection, or its own, were not counted (`why`: which
    /// count, rule 19), so its own slots are not found.
    SlotsUncounted { why: Uncounted },
    /// The projection is inside an impl's `type` value being laid: the signature's rows do
    /// not answer it.
    InsideImplValue,
    /// The impl's `impl_header` (its self type's column) was not read.
    ImplHeaderUnread,
    /// The impl's `type Name = ..;` column (`impl_assoc`) was not read.
    ImplAssocUnread,
    /// The impl's lifetime parameters were not read.
    ImplParamsUnread,
    /// The alias's own slots were not counted, or it has its own (a GAT's lifetimes, not
    /// numbered in the impl's value here).
    GatLifetimes,
    /// The alias node's children are not a list with a self type first, or its count is not
    /// known.
    SelfTypeUnread,
    /// The impl's self type column and the alias's self type slots differ in count
    /// (`impl<T> Tr for Vec<T>` with `Vec<&'a u8>`: `T`'s regions are not the impl's).
    SelfSlotsDiffer { imp: u32, declared: u32 },
    /// The impl's self type names a lifetime past its parameters, or a bound (`Late`) one.
    SelfRegionUnnumbered,
    /// One impl lifetime is bound to two different regions of the alias's self type.
    BoundTwice,
    /// The impl's value is not of the body's normalized type's shape.
    ValueUnaligned,
}

/// Which count `lay_over_in` could not make on the way to a declared projection's slots
/// ([`ProjectionUnbound::SlotsUncounted`]): blaze-borrow `Columns`' `Unknown`, by name, or the
/// input's column shorter than the counted range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Uncounted {
    /// `Facts::adt(adt)` answered nothing: the body's facts hold no row for an ADT its own
    /// signature names (one the type check normalized away, as `Wrap` in
    /// `<Wrap<'a> as Tr>::A`, is a candidate: UNSURE which one tempo misses).
    AdtLifetimes(ItemKey),
    OpaqueCaptures(ItemKey),
    /// `Facts::alias_lifetimes(trait_, name)` answered nothing.
    AliasLifetimes { trait_: ItemKey, name: Name },
    TraitLifetimes(ItemKey),
    /// A body's type (closure, future, coroutine) in a declared column.
    BodyType,
    Hole,
    /// The region table could not be read at a node.
    Table,
    Read(blaze_typeck::CheckError),
    Bound,
    Overflow,
    /// The counted range `lo..hi` is past the input's column of `len` slots.
    ColumnShort { lo: u32, hi: u32, len: u32 },
}

impl Uncounted {
    fn of(u: crate::Unknown) -> Uncounted {
        use crate::Why;
        use blaze_typeck::regions::Unknown as Fact;
        match u.why {
            Why::Fact(Fact::AdtLifetimes(k)) => Uncounted::AdtLifetimes(k),
            Why::Fact(Fact::OpaqueCaptures(k)) => Uncounted::OpaqueCaptures(k),
            Why::Fact(Fact::AliasLifetimes { trait_, name }) => Uncounted::AliasLifetimes { trait_, name },
            Why::Fact(Fact::TraitLifetimes(k)) => Uncounted::TraitLifetimes(k),
            Why::BodyType => Uncounted::BodyType,
            Why::Hole => Uncounted::Hole,
            Why::Table => Uncounted::Table,
            Why::Read(cause) => Uncounted::Read(cause),
            Why::Bound => Uncounted::Bound,
            Why::Overflow => Uncounted::Overflow,
        }
    }
}

/// What [`Lower::lay_through_impl`] did with a declared projection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Through {
    /// Laid through its selected impl: its positions pushed.
    Laid,
    /// Its normalization's positions are placeholders: exact for `Selected::Generic` (`<T as
    /// Tr>::A`, `T` the body's parameter: no impl is the projection's), stricter and noted
    /// ([`Lower::unbound`]) where it could not be laid. Nothing pushed.
    Placeholders,
}

/// Which fact a call of a head that writes lifetimes lacked ([`Form::CallWritesLifetimes`]):
/// relating it takes the head's lifetime part, its generic shape and its declared bounds. A
/// head whose lifetime part was not read never gets here: it is [`Form::RegionsUnread`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CallLacks {
    /// No generic shape for the callee ([`Facts::shape`] gave `None`).
    Shape,
    /// No declared type-outlives bounds for the callee ([`Facts::call_bounds`] gave `None`).
    Bounds,
    /// The call was related, but a normalized projection in its output was tied both ways to
    /// two or more positions of its joined arguments (generic_call.rs `Slot::Joined`). That is
    /// a superset of the one true input, and it makes those inputs equal. Made only as
    /// [`Lowered::coarse`] (`Form::CallGenericUnaligned`).
    JoinedSuperset,
    /// Every row was given, and they did not line up with the call: the [`Misfit`] says
    /// where (another count of inputs than the call has operands, a part's positions that do
    /// not match its place, a hidden region, a projection in an input).
    Unaligned(Misfit),
}

/// Why an `.await`'s value was not related through a written return type
/// ([`Form::AwaitValueUnrelated`]). Each case is one exit of await_call.rs `awaited_shadow` or
/// `relate_awaited`, or of coroutine.rs `await_done`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AwaitUnrelated {
    /// The operand is not a call lowered as a call of a head: a local, a field, a method
    /// chain's value held in a place, or a future of another body.
    NotACall,
    /// The operand is a call with no head (a callee value): no written return type to read.
    NoHead,
    /// The operand's `IntoFuture` is not the identity: the future is an impl's
    /// `into_future(self)` value, and its `Output` is that impl's to say.
    NotIdentity,
    /// The head's regions were not read ([`Facts::sig`] gave `Err`).
    HeadUnread,
    /// The head has no written return type column (`SigRegions::written_output`, an `async
    /// fn`'s) and its output is no opaque type (await_call.rs `opaque_output`): a future struct
    /// (`tokio::time::Timeout<F>`), a boxed `dyn Future`, a type parameter.
    NoWrittenReturn,
    /// The head's output is opaque `opaque` (`fn f(..) -> impl Future<Output = T>`, in a trait
    /// too) whose `Output = T` was not read: its clauses unread, or not exactly one `Output`
    /// binding with the opaque as `Self` among them.
    OpaqueOutputUnread { opaque: ItemKey },
    /// The `Output = T` clause of opaque `opaque` is not in the signature's numbering: its
    /// `Self` child's slots are not the signature's slots of the opaque, or it binds regions of
    /// its own (`for<'x>`).
    OpaqueOutputUnaligned { opaque: ItemKey },
    /// No declared bounds row for the head ([`Facts::call_bounds`] gave `None`), and a type
    /// argument carries a lifetime.
    NoBounds,
    /// The call's type argument for `param` carries a lifetime and is under a bound the reader
    /// did not resolve ([`CallBounds::unread_below`]).
    BoundUnread { param: u32 },
    /// The written return type's shape over the head's inputs was not read
    /// (generic_call.rs `awaited_shape`).
    ShapeUnread,
    /// The head's lifetime part did not line up with the call, with no type argument carrying
    /// a lifetime (`call_by_signature_to` related nothing).
    SignatureUnaligned,
    /// The generic signature did not line up with the call; the [`Misfit`] says where.
    GenericUnaligned(Misfit),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub form: Form,
    pub range: Range,
}

/// A failed input to lowering. Body-local operations use the body owner as the
/// item in `Form::OneRule`, just like a place count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LowerCause {
    Fact(crate::FactRefused),
    UnionTags { source: PTy, cause: blaze_own::AllocFailure },
    Builder(blaze_flow::FlowError),
    Saved(blaze_flow::Bound),
    SavedPlan(blaze_flow::Bound),
    LinearIndex(blaze_own::blaze_int::Narrowed),
    DropLifetimes { count: u32, cause: core::num::TryFromIntError },
    LocalCount { count: u32, cause: core::num::TryFromIntError },
    CaptureDeclared { node: PTy, cause: blaze_typeck::CheckError },
    CaptureValue { node: PTy, cause: blaze_typeck::CheckError },
    ClosureInputs { node: PTy, cause: blaze_typeck::CheckError },
    InteriorNode { node: PTy, cause: blaze_typeck::CheckError },
    RecordChildren { node: PTy, cause: blaze_typeck::CheckError },
    TargetChildren { node: PTy, cause: blaze_typeck::CheckError },
    InteriorRef { node: PTy, cause: blaze_typeck::CheckError },
    InteriorList(blaze_typeck::CheckError),
    InteriorTuple(blaze_typeck::CheckError),
}

impl Refusal {
    fn failure(callee: ItemKey, range: Range, cause: LowerCause) -> Self {
        Self { form: Form::OneRule { callee, why: OneRuleWhy::FactRefused(cause) }, range }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionCause {
    Regions(RegionsUnread),
    ParameterCount { count: u32, cause: core::num::TryFromIntError },
}

/// A callee's signature laid as the flow's positions (`Lower::call_laid`): one region per
/// position, each input's then the output's; input `i`'s end at `ends[i]`; the declared clauses
/// `(longer, shorter)`. Made from a head's column (`Lower::call_by_signature`) or from a
/// fn-pointer parameter's slots in the body's own column (`Lower::call_through_value`).
#[derive(Clone, Copy, Debug)]
struct Laid<'r> {
    regions: &'r [Region],
    ends: &'r [u32],
    bounds: &'r [(Region, Region)],
}

/// Whether two `FnPtr` region slices agree up to alpha-renaming of their own `Region::Late`
/// binder/variable pairs (e.g. `(&str, fn(&mut Fx, &Objs) -> PTy, fn(&mut Fx, &Objs) -> PTy)`
/// where the two identical `fn` pointer fields receive distinct binder numbers `1` and `2`).
fn fn_ptr_slots_alpha_eq<A: Allocator + Copy>(a: &[Region], b: &[Region], alloc: A) -> bool {
    if a.len() != b.len() {
        return false;
    }
    if a == b {
        return true;
    }
    let mut forward = blaze_own::BTreeMap::new_in(alloc);
    let mut reverse = blaze_own::BTreeMap::new_in(alloc);
    let mut binders = blaze_own::BTreeMap::new_in(alloc);
    let mut inverse_binders = blaze_own::BTreeMap::new_in(alloc);
    for (&left, &right) in a.iter().zip(b.iter()) {
        if let (Region::Late { binder: l, .. }, Region::Late { binder: r, .. }) = (left, right) {
            // Renaming variables must neither split a binder nor merge nested scopes.
            if *binders.entry(l).or_insert(r) != r || *inverse_binders.entry(r).or_insert(l) != l {
                return false;
            }
            if *forward.entry(left).or_insert(right) != right || *reverse.entry(right).or_insert(left) != left {
                return false;
            }
        } else if left != right {
            return false;
        }
    }
    true
}

/// The underlying callable kind expected by `Lower::call_through_source_callable`, peeled from
/// `callee_val`'s type in the body table (`self.tys`).
#[derive(Clone, Copy, Debug)]
enum WantCallable {
    /// A `PNode::Dynamic` trait object (`dyn Fn*`).
    Dyn(PTy),
    /// A `PNode::FnPtr` and the number of leading reference slots peeled off `callee_val`'s place.
    FnPtr(PTy, u32),
}

/// Continuation frame for [`Lower::trace_container_callable_root`]'s explicit worklist.
/// Pending projection while tracing a callable expression back to its declared head container.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HeadProj {
    None,
    /// Element `k` of a tuple container (e.g. `(self.0)(input)` on `&(fn1, fn2)`).
    TupleElem(u32),
    /// Type-parameter argument `param` of a generic ADT container (e.g. `(vtable.lhs)(..)` on
    /// `CmpExpr<C, L, R>` whose `lhs` field has declared type `Param(1)`).
    AdtArg { adt: ItemKey, param: u32 },
}

enum TraceCallableFrame<'r> {
    AfterReceiver {
        args: List,
        proj: HeadProj,
        depth: u8,
    },
    AfterArg {
        args: List,
        proj: HeadProj,
        next_idx: usize,
        depth: u8,
        found: Option<(PTy, &'r [Region], bool)>,
    },
    AfterMatchArm {
        arms: List,
        proj: HeadProj,
        next_idx: usize,
        depth: u8,
        found: Option<(PTy, &'r [Region], bool)>,
    },
    AfterIfElse {
        else_expr: ExprId,
        proj: HeadProj,
        depth: u8,
    },
    JoinIfElse {
        then_res: (PTy, &'r [Region], bool),
    },
}

/// Counts the census reports.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Calls related by elision.
    pub calls_elided: u32,
    /// Calls whose instantiation holds an origin, or whose callee is a value: every origin of
    /// their operands and destination made equal (a superset of any signature's relations).
    pub calls_unified: u32,
    /// Calls related by instantiating the callee's lifetime part ([`Facts::sig`]).
    pub calls_by_signature: u32,
    /// Calls of a known head whose lifetime part holds a hidden position (`Lower::sig_laid`
    /// false: an opaque type, or a projection over the head's own type parameter, `<T as
    /// Tr>::X`, whose impl is chosen per call), so not instantiated from the column: related
    /// per call (hidden_call.rs), or by elision or one origin, a superset for the output.
    pub calls_hidden: u32,
    /// Calls of a head with a hidden input whose impl the call fixes (no origin in its type
    /// arguments): each hidden input's argument positions demanded `'static` (E0207;
    /// hidden_call.rs).
    pub calls_hidden_static: u32,
    /// The body's own placeholders and known relations came from its lifetime part.
    pub sig_read: bool,
    /// The body's signature writes lifetimes: its placeholders are taken as all related.
    pub sig_writes_lifetimes: bool,
}

pub struct Lowered<A: Allocator + Copy> {
    pub flow: Flow<A>,
    pub stats: Stats,
    /// The placeholders standing for the body's type parameters (param_outlives.rs): an
    /// `UnprovenOutlives` from one is E0310 when `certain`, else `Form::ParamOutlivesUnread`.
    pub params: Vec<ParamOrigin, A>,
    /// STRICT RELATIONS REFUSE ONLY ON A FINDING. `Some`: the first place this flow related by
    /// a STRICTER relation than Rust's, because the precise one could not be made, named as
    /// the refusal it would be (`CallGenericUnaligned`, `AwaitValueUnrelated`,
    /// `ProjectionUnbound`): `unify_call`'s one origin, an awaited value made equal to its
    /// future, a projection's normalization as placeholders. Each only ADDS constraints (or
    /// knows less of a placeholder), so a body CLEAN under it is clean under Rust's rules and
    /// stands checked; a finding may be the relation's artifact, so a body with ANY finding
    /// and a `Some` here (in any of its flows) is refused by this name, its findings dropped
    /// (the checker's caller does that: blaze-ladder borrows.rs, region_fixture.rs `lower`).
    /// Per body, not per finding: coarser, sound, and no clean body is lost.
    pub coarse: Option<Refusal>,
}

/// A planted bug for the fixtures' controls; `None` outside them.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// Every place is read by copy: no move is ever lowered.
    AllCopy,
    /// An assignment relates no origins: a loan stays in the temporary it was made into.
    NoRelate,
    /// A call of unknown signature makes a reference operand's own lifetime equal to every
    /// other position (the form before the first position flowed one way).
    HubBothWays,
    /// A tuple is built with every position of its operands made equal (the form before each
    /// element was related to its own field).
    TupleUnified,
    /// The signature's implied and declared bounds are not given to the flow as known.
    NoKnown,
    /// A callee's `'static` is instantiated afresh at each call like any other region: a fn
    /// pointer's `fn(&'static T)` then takes a local's reference.
    StaticIgnored,
    /// A call of unknown head is related through one origin instead of refused (the form
    /// before `Form::CalleeUnknown`): census 1's "invalidated in a derived `fmt`" comes back.
    UnknownUnified,
    /// A closure's captures are not lowered: the closure value holds no loan and moves nothing.
    NoCaptures,
    /// A call of a head with a hidden input takes the coarse path as before sig-assoc-per-call
    /// (hidden_call.rs): `take::<Foo>(&local)` with `type Out = &'static S` is accepted.
    HiddenCoarse,
    /// A local's storage ends only where a drop runs (`needs_drop`): a parameter of a type with
    /// no drop glue is never ended, and `fn f(s: S) { keep(&s) }` with `keep(&'static S)` is
    /// accepted (the form before storage-end-loans).
    StorageEndTiedToDrop,
    /// A callee's trait lifetimes are instantiated afresh at each call, as every other region
    /// (the form before piece RB8, trait_ties.rs): `t.conv(x)` through `T: Conv<'b, 'a>` with
    /// `fn conv(self, x: &'a u8) -> &'b u8` is accepted in `fn g<'a, 'b, ..>(..) -> &'b u8`.
    TiesFresh,
    /// A closure's requirements ([`Facts::closure_requirements`]) are not emitted where it is
    /// made: `|| put(v, r)` needing `'b: 'a` in `fn f<'a, 'b>(v: &mut &'a u8, r: &'b u8)` is
    /// accepted (closure.rs `requirement`).
    NoRequirements,
    /// A call of a closure of this body relates nothing into its result (callee_value.rs):
    /// `let r = c();` with `c = || &s` holds no loan of `s`.
    ClosureCallUnrelated,
    /// A guarded arm's by-value bindings are moved BEFORE its guard, as if it had none
    /// (pattern_forms.rs): `Some(x) if take(x)` moves `x` in the guard unseen.
    GuardBindsByValue,
    /// A slice pattern's elements are projected as any index (`Proj::Index`), each overlapping
    /// every other (pattern_forms.rs): `let [x, y] = a;` with `a: &mut [S; 2]` then holds two
    /// conflicting mutable loans.
    SliceElementsOverlap,
    /// Every position below the top of a value related both ways, as before piece B13
    /// (variance.rs): the top reference one way, all else invariant, ADTs' variances unasked.
    NoVariance,
    /// A place evaluated and discarded is lowered as nothing, as before the flow had
    /// `StmtKind::Mention` (`let _ = place;`, `_ = place;`) and an expression statement's place
    /// was read (`place;`): `let r; { let a = 2; r = &a; } let _ = *r;` is accepted.
    MentionNothing,
    /// A constant argument at a hidden input expands to no position, as in the wave's L3 head
    /// (hidden_call.rs): `out.line(cx, "Hello")` at `what: impl Show` is refused
    /// (`HiddenWhy::OperandUnaligned`).
    HiddenConstantZero,
    /// A type holding two opaque or projection subtrees is not laid even when no slot lies
    /// under them, as in the wave's L3 head (lib.rs `lay_positions`): every `?`'s
    /// `Try::branch(e)` (`-> ControlFlow<Self::Residual, Self::Output>`) is refused
    /// (`CallHiddenInput { input: u32::MAX, why: NotLaid }`), the regression a real hello world
    /// met.
    HiddenSubtreesApart,
    /// A const argument in a declared type (`Fixed<32>`) is a node `lay_positions` does not
    /// know, as from D148 until tempo 1120: every head naming one is not laid (a call
    /// `CallHiddenInput { why: NotLaid }`, a body's own signature `SigPositionsUnaligned`).
    ConstArgUnlaid,
    /// A block's, `if`'s, `match`'s or `loop`'s result temporary is dropped where `dest_for`
    /// made it, below the temporaries its evaluation left (the form before `settle_dest`):
    /// `look_w(&{ vs(&mk()) })` before 2024 is a false E0597 at `mk()`'s storage end.
    DestDroppedLast,
    /// An `if`'s or `match`'s arm is no temporary scope: its temporaries live to the enclosing
    /// statement's end (the form before `close_arm_temps`): `look(match 0 { _ => make(&mk())
    /// })` is accepted.
    ArmTempsToStatement,
}

/// Extra language-trait identities provided alongside `blaze_typeck::borrow_air::Facts`.
pub trait LowerFacts: Facts {
    /// Body-wide metadata shared by the owner and separately lowered bodies.
    /// Closure callers must supply the same metadata validated by the owner.
    fn call_arguments(&self) -> (&[blaze_typeck::CallArgBinding], &[blaze_typeck::CallArgSpec]) {
        (&[], &[])
    }

    /// `core::convert::From`, when known (carries the coherent reflexive blanket
    /// `impl<T> From<T> for T`).
    fn from_trait(&self) -> Option<ItemKey> {
        None
    }
}

/// Lowers one checked body.
pub fn lower<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    lower_planted(body, ck, facts, Plant::None, alloc)
}

#[doc(hidden)]
pub fn lower_planted<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    plant: Plant,
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    let (bindings, specs) = facts.call_arguments();
    lower_body(body, ck, facts, plant, bindings, specs, alloc)
}

/// Lower with the successful source-to-parameter plans from type checking.
/// Call and argument IDs must refer to this body, including after erasure.
pub fn lower_with_bindings<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    bindings: &[blaze_typeck::CallArgBinding],
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    lower_body(body, ck, facts, Plant::None, bindings, &[], alloc)
}

/// Lower with the source argument metadata supplied to type checking. BodyView
/// and Checked omit labels, so callers with named arguments must pass the specs
/// alongside the plans, using expression IDs from the same projected body.
pub fn lower_with_arg_specs<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    bindings: &[blaze_typeck::CallArgBinding],
    specs: &[blaze_typeck::CallArgSpec],
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    if specs.is_empty() {
        if let Some(binding) = bindings.iter().find(|binding| !binding.plan.source_order.is_empty()) {
            return Err(Refusal { form: Form::Malformed, range: range_of(body, binding.call) });
        }
    }
    lower_body(body, ck, facts, Plant::None, bindings, specs, alloc)
}

fn lower_body<A: Allocator + Copy, F: LowerFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    plant: Plant,
    bindings: &[blaze_typeck::CallArgBinding],
    specs: &[blaze_typeck::CallArgSpec],
    alloc: A,
) -> Result<Lowered<A>, Refusal> {
    if body.coroutine.is_some() {
        return Err(Refusal { form: Form::Coroutine, range: range_of(body, body.root) });
    }
    let mut l: blaze_own::Box<Lower<'_, '_, F, A, one_call::Production>, A> = Lower::new(body, ck, facts, alloc);
    l.set_call_bindings(bindings, specs)?;
    let (shared, shared_specs) = facts.call_arguments();
    l.check_nested_plans(core::ptr::eq(shared, bindings) && shared_specs == specs)?;
    l.from_trait = facts.from_trait();
    l.plant = plant;
    l.run()?;
    let stats = l.stats;
    let flow = l.take_flow(range_of(body, body.root))?;
    l.verify_copy_unknown(&flow)?;
    let coarse = l.coarse.get();
    let params = core::mem::replace(&mut l.param_origs, Vec::new_in(alloc));
    Ok(Lowered { flow, stats, params, coarse })
}

fn range_of(body: &BodyView<'_>, e: ExprId) -> Range {
    body.expr_ranges.get(e.ix()).copied().unwrap_or(Range { start: 0, end: 0 })
}

/// A type as the lowering holds it: a checked type, or a reference to one (a temporary the
/// lowering makes for an overloaded deref or index, whose type the record does not name).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TyD {
    wrap: Option<Mutbl>,
    ty: PTy,
}

impl TyD {
    fn of(ty: PTy) -> TyD {
        TyD { wrap: None, ty }
    }
}

#[derive(Clone, Copy, Debug)]
enum At {
    Place(Place),
    Const,
}

#[derive(Clone, Copy, Debug)]
struct Val {
    at: At,
    ty: TyD,
}

/// A place's origins: `len` of the local's origins from `start` (an index into `origs`); exact
/// when they are the place's own type's positions, else the whole of an ADT's. An ADT field's
/// exact origins are a stretch of `origs` laid for it (`Lower::field_slot`): copies of the
/// value's origins in the field type's order, not a slice of the value's own stretch.
#[derive(Clone, Copy, Debug)]
struct PInfo {
    start: u32,
    len: u32,
    exact: bool,
    /// 0: not a deref; 1: deref of a shared reference; 2: of a mutable one; 3: of a raw pointer.
    deref: u8,
    /// 0: not a union field projection; 1: union field of a non-`Drop` union; 2: of a `Drop` union.
    union_field: u8,
    parent: u32,
    local: u32,
}

/// Which aggregate `Lower::aggregate` builds: a constructor call (`Some(x)`, `S(a, b)`), a
/// literal (a tuple, a struct, an array), or `format_args!`'s arguments.
#[derive(Clone, Copy, PartialEq, Eq)]
enum UnsizeDone {
    /// Owner signature slots tied by the object's signature or its selected impl's clauses.
    ClosureSigTied,
    /// Exact object unsizing that did not equate a closure's owner signature slots.
    Handled,
    /// Not handled here; fall back to `relate`.
    Fallback,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Agg {
    Ctor,
    Other,
    Fmt,
}

#[derive(Clone, Copy, Debug)]
enum Task {
    Eval(ExprId, bool),
    Adjust(ExprId, u32),
    Stmt(StmtId),
    OpenTemps,
    CloseTemps(ExprId),
    /// After an `if`'s non-`let` condition has branched: the temporaries above the top mark
    /// (the condition's) move from `temps` to `held`, the mark popped.
    HoldTemps(ExprId),
    /// On entry to an arm of that `if`: the held run dropped; `last` (the else side) ends it.
    DropHeld(ExprId, bool),
    /// A 2024 `if let`'s then-arm end: the value into `dest`, the temporaries above the top
    /// mark (the scrutinee's) dropped without popping it (the else side's `CloseTemps` ends
    /// it), then to `join`.
    ArmEndTemps(ExprId, Option<Local>, Block),
    OpenScope,
    CloseScope(ExprId),
    Start(Block),
    Goto(Block, ExprId),
    Unreachable(Block, ExprId),
    /// Ends the current block as unreachable (e.g. a `let ... else` block's diverging tail).
    EndUnreachable(ExprId),
    PushVal(Val),
    /// An `if`'s or `match`'s value complete in its result temporary: its drop moves after the
    /// temporaries its evaluation left ([`Lower::settle_dest`]).
    SettleDest(Local, ExprId),
    Discard,
    /// The value of place expression `e` discarded unread: `_ = e` ([`Lower::mention`]).
    Mention(ExprId),
    /// An expression statement's value discarded: a place expression's is read
    /// ([`Lower::discard_stmt`]).
    DiscardStmt(ExprId),
    Branch(ExprId, Block, Block),
    BranchOn(ExprId, Block, Block),
    LetBranch(PatId, ExprId, Block, Block),
    TailStore(Option<Local>, ExprId),
    BlockEnd(ExprId, Option<Local>, bool),
    ArmEnd(ExprId, Option<Local>, Block, bool),
    AssignConst(Local, ExprId),
    MatchDispatch(ExprId, Option<Local>),
    FakeBorrow(ExprId, Val),
    FakeUse(Local, ExprId),
    BindPat(PatId, Val),
    /// A guarded arm's bindings before its guard: by-value ones as shared references to their
    /// places (pattern_forms.rs, "Match guards").
    GuardRefs(PatId, Val, ExprId),
    /// The same arm's by-value bindings once its guard held: moved or copied then.
    GuardMoves(PatId, Val),
    LoopBack(ExprId),
    BreakDone(ExprId, bool),
    ReturnDone(ExprId, bool),
    /// Settles the top `n_vals` evaluated callee/argument values into fresh temps at `temp_mark..`
    /// and drops all locals and pre-`become` temps (below `temp_mark`) before transferring control
    /// to the tail-called callee (RFC 3407: locals drop before the call runs).
    BecomeDrops(ExprId, u32, u32),
    /// Finishes `become` after the tail call completes: assigns the return place, drops the
    /// settled argument temps from `temp_mark` up, and branches to `ret_block`.
    BecomeReturnDone(ExprId, u32),
    RootEnd(ExprId),
    CallDone(ExprId, u32, bool, u32),
    CtorDone(ExprId, u32),
    AggDone(ExprId, u32),
    OperatorRef(ExprId, Mutbl),
    AssignDone(ExprId),
    AssignOpDone(ExprId),
    RefDone(ExprId, Mutbl),
    RawDone(ExprId),
    DerefDone(ExprId, bool),
    FieldDone(ExprId),
    /// A struct update's base, its value on the stack: replaced by the fields it gives
    /// (`struct_base`).
    StructBase(ExprId),
    /// A struct update's base is a `Cover::Above` captured place whose taken fields are held
    /// directly in the closure's projected environment (`struct_base_from_env`).
    StructBaseEnv(ExprId, ExprId),
    /// One spread base of a multi-spread record literal (`.{ ..a, ..b, c: 3 }`), its value on
    /// the stack: replaced by only the target fields won by spread index `u32`
    /// (`record_spread_base`).
    RecordSpreadBase(ExprId, u32),
    /// A base-less struct expression's defaulted fields (`S { a: 1, .. }`): one constant
    /// operand per field it takes from its defaults (`field_defaults`).
    FieldDefaults(ExprId),
    IndexDone(ExprId, bool),
    FmtDone(ExprId, u32),
    /// An `asm!` expression whose runtime operands have been evaluated onto `vals`.
    AsmDone(ExprId, List, u16),
    LetInit(StmtId),
    /// An `.await`, its operand's value on the stack (coroutine.rs `await_done`).
    AwaitDone(ExprId),
    /// A `.do`, its request operand's value on the stack (`Lower::do_done`).
    DoDone(ExprId),
    /// An operand of a call, a tuple, an array or a struct expression just evaluated, another
    /// after it: its value read now ([`Lower::settle_operand`]).
    Settle(ExprId),
}

/// [`Lower::extended`]'s row of an expression whose temporary no `let` extends.
const NOT_EXTENDED: u32 = u32::MAX;

/// [`Lower::extended`]'s row of an expression whose temporary a constant initializer extends
/// to `'static` (rustc region.rs `resolve_body`: "temporaries and `super let` bindings in
/// constant initializers may be extended to have 'static lifetimes, using the same syntactical
/// rules used for `let` initializers"; `const X: ... = &f();` has "the result of `f()` live
/// for `'static`"): never dropped, its storage never ended.
const STATIC_EXTENDED: u32 = u32::MAX - 1;

/// What a live value of an opaque type keeps live, by the opaque's item bounds
/// ([`Lower::opaque_live`], rust-lang/rust#116733). Its TYPE still captures every region;
/// only liveness (and the outlives it is proven by: `'r: 'x` proves `Opaque: 'x`) follows this.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OpaqueLive {
    /// A `+ 'static` bound: no region.
    Nothing,
    /// Every `+ 'r` bound names this one region (the opaque's fn's numbering): only it.
    Only(Region),
    /// No bound, two different ones, or the head not read: every captured region.
    Captures,
}

/// Per-slot liveness mode for a local's origins ([`Lower::origin_live_mask`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OriginLive {
    /// Live on both value use and drop.
    Full,
    /// Live on value use, not on drop (RFC 1327 / dropck).
    NoDrop,
    /// Present in `self.origs` for subtyping/calls, but neither use nor drop keeps it live
    /// (opaque captured lifetimes excluded by the opaque's item outlives bound, rust-lang/rust#116733).
    None,
}

#[derive(Clone, Copy, Debug)]
struct Target {
    head: Option<Block>,
    outer_locals: usize,
    exit: Block,
    dest: Option<Local>,
    scopes: u32,
    temps: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UnwindEnd {
    /// Stop before running the retained scope's defers.
    ScopeBoundary,
    /// Run the retained scope's defers, leaving its variables for the shared chain.
    Cancel,
}

/// Binding inserted before a still-live temporary suffix. Both coordinates
/// are monotone: only the innermost mark can receive a new binding.
struct TempInsertion {
    depth: usize,
    physical: usize,
    logical: usize,
    local: Local,
}

#[derive(Clone, Copy)]
struct ScopeTemps {
    mark: usize,
    depth: usize,
    growth: usize,
}

/// Live temporaries in drop order, with a reverse index for operand settlement.
/// Each local has one stack entry. A pop or truncation needs no index writes
/// because lookup verifies the local still occupies its recorded position.
struct TempStack<A: Allocator> {
    /// Leading entries unchanged since the last cancellation chain was built.
    cancel_prefix: usize,
    locals: ScratchVec<Local, A>,
    insertions: ScratchVec<TempInsertion, A>,
    positions: ScratchVec<usize, A>,
}

impl<A: Allocator + Copy> TempStack<A> {
    fn new_in(alloc: A) -> Self {
        Self {
            cancel_prefix: 0,
            locals: ScratchVec::new_in(alloc),
            insertions: ScratchVec::new_in(alloc),
            positions: ScratchVec::new_in(alloc),
        }
    }

    fn len(&self) -> usize {
        self.locals.len() + self.insertions.len()
    }

    fn local(&self, i: usize) -> Local {
        if self.insertions.last().map_or(true, |x| x.logical < i) {
            return self.locals[i - self.insertions.len()];
        }
        let n = self.insertions.partition_point(|x| x.logical < i);
        match self.insertions.get(n) {
            Some(x) if x.logical == i => x.local,
            Some(_) | None => self.locals[i - n],
        }
    }

    fn index_of(&self, local: u32) -> Option<usize> {
        let &at = self.positions.get(crate::index32(local))?;
        if self.locals.get(at) == Some(&Local(local)) {
            if self.insertions.last().map_or(true, |x| x.physical <= at) {
                return Some(at + self.insertions.len());
            }
            return Some(at + self.insertions.partition_point(|x| x.physical <= at));
        }
        self.insertions.get(at).filter(|x| x.local == Local(local)).map(|x| x.logical)
    }

    fn push(&mut self, l: Local) {
        self.cancel_prefix = self.cancel_prefix.min(self.len());
        self.record(l, self.locals.len());
        self.locals.push(l);
    }

    fn record(&mut self, l: Local, at: usize) {
        let i = crate::index32(l.0);
        if i >= self.positions.len() {
            self.positions.resize(i + 1, usize::MAX);
        }
        self.positions[i] = at;
    }

    fn insert_before_temps(&mut self, depth: usize, mark: usize, bindings: &[Local]) {
        if mark == self.len() {
            self.extend_from_slice(bindings);
            return;
        }
        self.cancel_prefix = self.cancel_prefix.min(mark);
        let physical = mark - self.insertions.len();
        for &local in bindings {
            let at = self.insertions.len();
            self.record(local, at);
            self.insertions.push(TempInsertion { depth, physical, logical: physical + at, local });
        }
    }

    /// Merge the closing frame once, newest first so unread locals survive.
    /// A full merge (depth zero) also exposes contiguous slices for saved exits.
    fn materialize(&mut self, depth: usize) {
        let mut first = self.insertions.len();
        while first > 0 && self.insertions[first - 1].depth >= depth {
            first -= 1;
        }
        let Some(start) = self.insertions.get(first).map(|x| x.physical) else { return };
        let mut end = self.locals.len();
        self.locals.resize(end + self.insertions.len() - first, Local(0));
        for i in (first..self.insertions.len()).rev() {
            let x = &self.insertions[i];
            let dest = x.logical - first;
            self.locals.as_mut_slice().copy_within(x.physical..end, dest + 1);
            self.locals[dest] = x.local;
            end = x.physical;
        }
        self.insertions.truncate(first);
        self.reindex(start);
    }

    fn pop(&mut self) -> Option<Local> {
        if self.insertions.last().map_or(false, |x| x.physical == self.locals.len()) {
            return self.insertions.pop().map(|x| x.local);
        }
        self.locals.pop()
    }

    fn extend_from_slice(&mut self, locals: &[Local]) {
        for &l in locals {
            self.push(l);
        }
    }

    fn reindex(&mut self, start: usize) {
        for i in start..self.locals.len() {
            self.positions[crate::index32(self.locals[i].0)] = i;
        }
    }

    fn remove_shift(&mut self, at: usize) -> Local {
        self.cancel_prefix = self.cancel_prefix.min(at);
        if self.insertions.last().map_or(false, |x| x.logical >= at) {
            self.materialize(0);
        }
        let physical = at - self.insertions.len();
        let l = self.locals.remove_shift(physical);
        self.reindex(physical);
        l
    }
}

/// Inline LIFO work stack: zero heap allocation up to depth `N`, spilling to an explicit-allocator
/// `Vec` only past `N`.
pub(crate) struct SmallStack<T, const N: usize, A: Allocator> {
    inline: blaze_own::FixedVec<T, N>,
    spill: ScratchVec<T, A>,
}

impl<T, const N: usize, A: Allocator> SmallStack<T, N, A> {
    #[inline]
    pub(crate) fn new_in(alloc: A) -> Self {
        Self { inline: blaze_own::FixedVec::new(), spill: ScratchVec::new_in(alloc) }
    }

    #[inline]
    pub(crate) fn push(&mut self, value: T) {
        if self.spill.is_empty() {
            if let Err(full) = self.inline.push(value) {
                self.spill.push(full.value);
            }
        } else {
            self.spill.push(value);
        }
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        if let Some(v) = self.spill.pop() {
            return Some(v);
        }
        self.inline.pop()
    }
}

impl<T: Copy, const N: usize, A: Allocator> SmallStack<T, N, A> {
    #[inline]
    pub(crate) fn extend_from_slice(&mut self, slice: &[T]) {
        for &v in slice {
            self.push(v);
        }
    }
}

/// First row of a sorted `Checked` column matching `key` (`O(log N)` with zero allocation).
#[inline]
fn first_row<K: Ord>(col: &[K], key: K) -> Option<usize> {
    let i = col.partition_point(|x| *x < key);
    (col.get(i) == Some(&key)).then_some(i)
}

/// Per-pattern binding local (`u32::MAX` = unbound). Top-level bodies use a dense `Vec`; nested
/// closure/async bodies use a sparse `BTreeMap` so lowering `K` closures in a large enclosing
/// function never allocates `O(K * body.pats.len())` bytes in the bump frame.
enum PatLocals<A: Allocator> {
    Dense(ScratchVec<u32, A>),
    Sparse(blaze_own::BTreeMap<PatId, u32, A>),
}

impl<A: Allocator> PatLocals<A> {
    fn dense(n_pats: usize, alloc: A) -> Self {
        let mut v = ScratchVec::new_in(alloc);
        v.resize(n_pats, u32::MAX);
        Self::Dense(v)
    }

    fn sparse(alloc: A) -> Self {
        Self::Sparse(blaze_own::BTreeMap::new_in(alloc))
    }

    #[inline]
    fn get(&self, p: PatId) -> Option<u32> {
        match self {
            Self::Dense(v) => v.get(p.ix()).copied().filter(|&l| l != u32::MAX),
            Self::Sparse(m) => m.get(&p).copied().filter(|&l| l != u32::MAX),
        }
    }

    #[inline]
    fn set(&mut self, p: PatId, l: u32, n_pats: usize) -> bool {
        if p.ix() >= n_pats {
            return false;
        }
        match self {
            Self::Dense(v) => {
                let Some(slot) = v.get_mut(p.ix()) else { return false };
                *slot = l;
                true
            }
            Self::Sparse(m) => {
                m.insert(p, l);
                true
            }
        }
    }
}

/// Indexing walks skip missing rows, retaining all other children of the expression.
fn visit_expr_children(body: &BodyView<'_>, ex: Expr, tail_first: bool, visit: impl FnMut(ExprId)) {
    visit_children(body, ex, tail_first, visit, |_| {});
}

/// Visit immediate children in push order. Return false if any row is missing so
/// checked walks can refuse the enclosing expression at its original span.
fn visit_children(
    body: &BodyView<'_>,
    ex: Expr,
    tail_first: bool,
    mut visit: impl FnMut(ExprId),
    mut pattern: impl FnMut(PatId),
) -> bool {
    let mut valid = true;
    let span = |l: List| l.start.checked_add(l.len).map(|end| crate::index32(l.start)..crate::index32(end));
    match ex {
        Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. }
        | Expr::Underscore | Expr::OffsetOf { .. } => {}
        Expr::Paren(i) | Expr::Loop { body: i } | Expr::Become { value: i }
        | Expr::Field { base: i, .. } | Expr::TupleField { base: i, .. }
        | Expr::Unary { operand: i, .. } | Expr::Ref { operand: i, .. }
        | Expr::OutRef { operand: i } | Expr::RawRef { operand: i, .. } | Expr::Cast { operand: i, .. }
        | Expr::Closure { body: i, .. } | Expr::AsyncBlock { body: i, .. }
        | Expr::Await(i) | Expr::Do(i) | Expr::Defer(i) => visit(i),
        Expr::Let { pat, init } => {
            pattern(pat);
            visit(init);
        }
        Expr::Break { value, .. } | Expr::Return { value } => {
            if let Some(v) = value {
                visit(v);
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. }
        | Expr::Index { base: lhs, index: rhs } => {
            visit(lhs);
            visit(rhs);
        }
        Expr::If { cond, then, else_ } => {
            visit(cond);
            visit(then);
            if let Some(el) = else_ {
                visit(el);
            }
        }
        Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
            if tail_first {
                if let Some(t) = tail { visit(t) }
            }
            if let Some(ss) = span(stmts).and_then(|r| body.stmt_lists.get(r)) {
                for &sid in ss {
                    let Some(&st) = body.stmts.get(sid.ix()) else {
                        valid = false;
                        continue;
                    };
                    match st {
                        TStmt::Let { pat, init, else_, .. } => {
                            pattern(pat);
                            if let Some(i) = init {
                                visit(i);
                            }
                            if let Some(el) = else_ {
                                visit(el);
                            }
                        }
                        TStmt::Expr { expr, .. } => visit(expr),
                        TStmt::Item => {}
                    }
                }
            } else {
                valid = false;
            }
            if !tail_first {
                if let Some(t) = tail { visit(t) }
            }
        }
        Expr::Match { scrutinee, arms } => {
            visit(scrutinee);
            let Some(rows) = span(arms).and_then(|r| body.arms.get(r)) else { return false };
            for arm in rows {
                pattern(arm.pat);
                if let Some(g) = arm.guard {
                    visit(g);
                }
                visit(arm.body);
            }
        }
        Expr::Call { callee, args } | Expr::MethodCall { receiver: callee, args, .. } => {
            visit(callee);
            let Some(xs) = span(args).and_then(|r| body.expr_lists.get(r)) else { return false };
            for &x in xs {
                visit(x);
            }
        }
        Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
            let Some(xs) = span(elems).and_then(|r| body.expr_lists.get(r)) else { return false };
            for &x in xs {
                visit(x);
            }
        }
        Expr::Repeat { elem, count, .. } => {
            visit(elem);
            if let Some(c) = count {
                visit(c);
            }
        }
        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
            if let Some(fs) = span(fields).and_then(|r| body.field_inits.get(r)) {
                for f in fs {
                    visit(f.expr);
                }
            } else {
                valid = false;
            }
            if let Some(b) = base.expr() {
                visit(b);
            }
        }
        Expr::Asm { operands, .. } => {
            let Some(ops) = span(operands).and_then(|r| body.asm_operands.get(r)) else { return false };
            for op in ops {
                visit(op.expr);
                if let Some(out) = op.out_expr {
                    visit(out);
                }
            }
        }
    }
    valid
}

/// Sorted, deduplicated `ExprId`s targeted by any `Expr::Break` in the lowered body.
/// For nested closures/async blocks (`nested_root = Some(root)`), walks only `root`'s subtree
/// (stopping at inner `Closure`/`AsyncBlock` boundaries), avoiding `O(body.exprs.len())` work
/// and allocation per nested body.
fn collect_break_targets<A: Allocator + Copy>(body: &BodyView<'_>, nested_root: Option<ExprId>, alloc: A) -> ScratchVec<ExprId, A> {
    let mut targets: ScratchVec<ExprId, A> = ScratchVec::new_in(alloc);
    match nested_root {
        None => {
            for e in body.exprs {
                if let Expr::Break { target, .. } = *e {
                    targets.push(target);
                }
            }
        }
        Some(root) => {
            let mut stack: SmallStack<ExprId, 32, A> = SmallStack::new_in(alloc);
            stack.push(root);
            let mut steps = 0usize;
            let limit = body.exprs.len().saturating_add(1);
            while let Some(e) = stack.pop() {
                steps += 1;
                if steps > limit {
                    break;
                }
                let Some(expr) = body.exprs.get(e.ix()) else { continue };
                if let Expr::Break { target, .. } = *expr {
                    targets.push(target);
                }
                // Nested flows own their targets. A const block can itself be this flow's root.
                if matches!(*expr, Expr::Closure { .. } | Expr::AsyncBlock { .. })
                    || (e != root && matches!(*expr, Expr::ConstBlock { .. }))
                {
                    continue;
                }
                visit_expr_children(body, *expr, true, |child| stack.push(child));
            }
        }
    }
    if targets.len() > 1 {
        targets.sort_unstable();
        targets.dedup();
    }
    targets
}

/// Direct-mapped inline cache size (power of two) used for `PTy` memos in nested bodies so
/// lowering `K` closures never allocates `O(K * ck.types.len())` bytes in the bump frame.
const INLINE_MEMO: usize = 64;

/// Reusable scratch buffers for `Lower::call_done`.
struct CallDoneScratch<A: Allocator> {
    vs: ScratchVec<Val, A>,
    ops: ScratchVec<Operand, A>,
    ins: ScratchVec<Place, A>,
}

impl<A: Allocator + Copy> CallDoneScratch<A> {
    fn new_in(alloc: A) -> Self {
        Self { vs: ScratchVec::new_in(alloc), ops: ScratchVec::new_in(alloc), ins: ScratchVec::new_in(alloc) }
    }

    fn clear(&mut self) {
        self.vs.clear();
        self.ops.clear();
        self.ins.clear();
    }
}

enum PayloadEvidence {
    Unknown,
    Empty,
    Full,
    Interval { lo: u128, hi: u128, last: u128 },
}

#[derive(Clone, Copy)]
enum TagCoverage {
    Required,
    MaybeConsumed,
    Consumed,
}

// The allocator-owning Vec drops with the map on every exit, including allocation failure.
struct PayloadCoverage<A: Allocator> {
    state: TagCoverage,
    bits: [u64; 4],
    intervals: Vec<(u128, u128), A>,
}

impl<A: Allocator> PayloadCoverage<A> {
    fn record(
        &mut self, evidence: PayloadEvidence, limit: usize, range: Range,
        failed: impl FnOnce(blaze_own::AllocFailure) -> Refusal,
    ) -> Result<(), Refusal> {
        let bound = || Refusal { form: Form::Bound, range };
        let complete = match evidence {
            PayloadEvidence::Unknown => {
                self.state = TagCoverage::MaybeConsumed;
                return Ok(());
            }
            PayloadEvidence::Empty => return Ok(()),
            PayloadEvidence::Full => true,
            PayloadEvidence::Interval { lo, hi, last } if last <= u128::from(u8::MAX) => {
                let (Ok(lo), Ok(hi)) = (u8::try_from(lo), u8::try_from(hi)) else { return Err(bound()) };
                for rank in lo..=hi {
                    let word = self.bits.get_mut(usize::from(rank / 64)).ok_or_else(bound)?;
                    *word |= 1u64 << (rank % 64);
                }
                let count = self.bits.iter().map(|word| word.count_ones()).sum::<u32>();
                u128::from(count) == last + 1
            }
            PayloadEvidence::Interval { lo: 0, hi, last } if hi == last => true,
            PayloadEvidence::Interval { lo, hi, last } => {
                // Sorted disjoint runs have increasing ends. Merge all touching runs at once.
                let runs = &mut self.intervals;
                let start = runs.as_slice().partition_point(|&(_, b)| b.saturating_add(1) < lo);
                let end = runs.as_slice().partition_point(|&(a, _)| a <= hi.saturating_add(1));
                if start == end {
                    if runs.len() >= limit {
                        return Err(bound());
                    }
                    runs.try_insert_slice_shift(start, &[(lo, hi)]).map_err(failed)?;
                } else {
                    let touching = runs.get_mut(start..end).ok_or_else(bound)?;
                    let &(_, upper) = touching.last().ok_or_else(bound)?;
                    let first = touching.first_mut().ok_or_else(bound)?;
                    *first = (lo.min(first.0), hi.max(upper));
                    if start + 1 < end {
                        drop(runs.drain(start + 1..end));
                    }
                }
                runs.as_slice() == [(0, last)]
            }
        };
        // Unknown patterns never erase known ranks or prevent a later proof of completeness.
        if complete {
            self.state = TagCoverage::Consumed;
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum EnvTransfer {
    Value,
    Field(Proj),
    Borrow(Origin),
    CallResult,
}

/// An erased callable may own its environment even when invocation only reads it.
#[derive(Clone)]
struct CallableEnv<A: Allocator> {
    path: Vec<Proj, A>,
    origin: Origin,
    invoke: blaze_typeck::ClosureKind,
    non_copy: bool,
}

type CallableState<A> = BTreeMap<u32, Vec<CallableEnv<A>, A>, A>;

/// One body's lowering. `R` is the call rule (rule 78, D156: one_call.rs); a lowering named
/// without it is production's ([`one_call::Production`]).
struct Lower<'b, 'c, F: Facts, A: Allocator + Copy, R: one_call::CallRule = one_call::Production> {
    body: &'b BodyView<'b>,
    ck: &'c Checked<'c>,
    tys: PTys<'c>,
    facts: &'b F,
    /// The call-rule oracle can count the builder’s subset edges for each call.
    b: FlowBuilder<A>,
    rule: core::marker::PhantomData<R>,
    alloc: A,
    /// Per-`PTy` memo tables (0 = unknown, 1 = false, 2 = true; `u32::MAX` = unknown for `npos`).
    /// Empty for nested closure/async bodies (which use the inline direct-mapped caches below so
    /// lowering `K` closures never allocates `O(K * ck.types.len())` bytes in the bump frame).
    copy_memo: ScratchVec<core::cell::Cell<u8>, A>,
    drop_memo: ScratchVec<core::cell::Cell<u8>, A>,
    npos_memo: ScratchVec<core::cell::Cell<u32>, A>,
    /// Relative slot starts and lengths of aggregate children, shared by all projections.
    child_slots: BTreeMap<PTy, ScratchVec<(u32, u32), A>, A>,
    /// The portable FnPtr stores only the signature. Keep the erased environment
    /// per relative projection, outside the signature slots and the PTy Copy cache.
    callable_envs: CallableState<A>,
    incoming_envs: BTreeMap<Block, CallableState<A>, A>,
    /// Original field tags shared by all residual patterns of the same union.
    union_tags: BTreeMap<PTy, BTreeMap<PTy, u32, A>, A>,
    closure_counts: core::cell::RefCell<BTreeMap<usize, Option<u32>, A>>,
    closure_depth: core::cell::Cell<usize>,
    copy_inline: [core::cell::Cell<(u32, u8)>; INLINE_MEMO],
    drop_inline: [core::cell::Cell<(u32, u8)>; INLINE_MEMO],
    npos_inline: [core::cell::Cell<(u32, u32)>; INLINE_MEMO],
    /// Lazy single-pass `ExprId -> direct parent ExprId` table (`u32::MAX` = no parent),
    /// built once on demand in `O(exprs)` so closure expectation & write-order walks take
    /// `O(depth)` instead of `O(exprs * depth)`.
    expr_parents: core::cell::OnceCell<closure::ExprParents<A>>,
    local_writes: core::cell::OnceCell<BTreeMap<PatId, LocalWrites<A>, A>>,
    owner_params: core::cell::OnceCell<blaze_own::BTreeMap<PatId, usize, A>>,
    pat_fields: core::cell::OnceCell<ScratchVec<FieldSource, A>>,
    callable: core::cell::OnceCell<CallableIndex<A>>,
    written: core::cell::OnceCell<BTreeMap<(ExprId, u32), ScratchVec<&'b blaze_typeck::ClosureParamRegion, A>, A>>,
    /// Per pattern: the flow local of a binding (`Dense` for top-level, `Sparse` for nested).
    pat_local: PatLocals<A>,
    local_ty: ScratchVec<TyD, A>,
    /// Per local: its origins' range in `origs`.
    local_origs: ScratchVec<(u32, u32), A>,
    origs: ScratchVec<Origin, A>,
    pinfo: ScratchVec<PInfo, A>,
    vals: ScratchVec<Val, A>,
    tasks: ScratchVec<Task, A>,
    vars: ScratchVec<Local, A>,
    scope_marks: ScratchVec<usize, A>,
    /// While scope d is open, extensions of its parent accumulate immediately
    /// before d's mark in logical declaration order. Only splice them into
    /// vars once the child's own locals are gone.
    var_tails: ScratchVec<ScratchVec<Local, A>, A>,
    var_tail_count: usize,
    /// Per open variable scope, beside `scope_marks`: the count of `temps` and of `temp_marks`
    /// when it opened. The temporaries above the first were made inside the scope (its current
    /// statement's and deeper), so an exit drops them before its variables; those under it are
    /// of a statement around the scope, dropped after (`exit_drops`).
    scope_temps: ScratchVec<ScopeTemps, A>,
    /// Total insertions around scopes at each temporary depth. Each scope
    /// snapshots its own depth's counter, so siblings never inherit a shift.
    temp_growth: ScratchVec<usize, A>,
    /// Registered `defer { body }` cleanup expressions paired with `scope_marks.len()` at
    /// declaration (non-decreasing). Emitted in strict LIFO order whenever control leaves that
    /// scope (normal exit, `return`, `break`, `continue`, `?`, `become`, and suspend cancel).
    defer_scopes: ScratchVec<(u32, ExprId), A>,
    /// Nested cleanup bodies re-enter the task interpreter on the native stack.
    defer_depth: u8,
    temps: TempStack<A>,
    temp_marks: ScratchVec<u32, A>,
    /// The temporaries of `if` conditions that are not `let`s, taken out of `temps` once the
    /// condition has branched (`Task::HoldTemps`) and dropped on entry to each arm
    /// (`Task::DropHeld`); `held_marks` the start of each open `if`'s run.
    cond_temps: ScratchVec<Local, A>,
    held_marks: ScratchVec<u32, A>,
    targets: BTreeMap<ExprId, Target, A>,
    two_phase: ScratchVec<Loan, A>,
    call_bindings: &'b [blaze_typeck::CallArgBinding],
    /// Pending partial-borrow field views `(arg_expr, view)` attached to call/method arguments
    /// whose callee parameter has a non-whole `FieldView` (empty for bodies with no view calls).
    arg_views: BTreeMap<ExprId, ScratchVec<blaze_typeck::FieldView, A>, A>,
    /// For the operand of an extending borrow of a `let`'s initializer (`mark_extended`), the
    /// count of drop scopes open when that `let` was reached (its block is the innermost of them):
    /// where the operand's temporary goes ([`Lower::extend_temp`]). Stored sparsely so nested
    /// closures pay zero bytes when no temporary is extended.
    extended: blaze_own::BTreeMap<ExprId, u32, A>,
    /// Per block met as an extending expression of a `let` (`mark_extended`): the block and the
    /// drop scopes open then; where its `super let` bindings go (super_let.rs).
    super_ext: blaze_own::BTreeMap<ExprId, usize, A>,
    super_blocks: blaze_own::BTreeMap<u32, ExprId, A>,
    /// Sorted, deduplicated `ExprId`s targeted by `Expr::Break` in this body.
    break_targets: ScratchVec<ExprId, A>,
    /// Reusable scratch buffers across locals, relations, and calls (avoids per-call / per-local
    /// bump-frame leaks).
    live_mask_scratch: ScratchVec<OriginLive, A>,
    variances_scratch: ScratchVec<Variance, A>,
    call_done_scratch: Option<CallDoneScratch<A>>,
    call_scratch: Option<one_call::CallOneScratch<'b, A>>,
    /// The signature's regions and their placeholder origins (`'static` among them once met).
    uni: ScratchVec<(Region, Origin), A>,
    uni_index: blaze_own::BTreeMap<Region, Origin, A>,
    copy_graph: OriginGraph<A>,
    /// Closure parameter/return origins allocated for inner higher-ranked binder slots
    /// (`SigSlot::InnerBound` in `new_closure_sig_local`), recognized as bound fn-pointer origins.
    /// Fresh origins are appended in increasing order, so membership uses binary search.
    inner_bound_origs: ScratchVec<Origin, A>,
    /// Rigid binders of projected fields, in allocation order. A by-value read
    /// instantiates these without changing the storage type of the interned place.
    field_binders: ScratchVec<Origin, A>,
    /// The placeholders of the body's type parameters met so far (param_outlives.rs).
    param_origs: Vec<ParamOrigin, A>,
    param_index: blaze_own::BTreeMap<u32, Origin, A>,
    /// `(param, reference placeholder)`: the signature's `&'x U` implies `U: 'x`.
    param_implied: param_outlives::ParamBounds<A>,
    /// Parameters met in the signature where its implied bounds are not read.
    param_unsure: blaze_own::BTreeSet<u32, A>,
    /// No parameter's bounds are fully read: true until `signature` lays them, and set again
    /// when it meets a type whose implied bounds are not read.
    param_all_unsure: bool,
    /// `Facts::implied_bounds` answered: an ADT's and a trait object's or fn pointer's
    /// implied bounds on a parameter are then read (`sig_param_bounds` no longer marks them).
    implied_given: bool,
    ret_block: Block,
    stats: Stats,
    plant: Plant,
    /// The flow's arguments: the body's parameters, or an async block's captures.
    nargs: u32,
    /// The async block whose body is lowered (`lower_async`); `None` for a fn body.
    async_root: Option<ExprId>,
    /// True when lowering a nested closure or async block body (not a top-level fn/async fn).
    in_nested: bool,
    /// For RPIT / RPITIT outputs (`-> impl Trait` or nested `-> Result<impl Trait, E>`):
    /// Each opaque's free return positions and required bounds. Keep these
    /// separate so a wide opaque never materializes their Cartesian product.
    rpit_outs: ScratchVec<(ScratchVec<u32, A>, ScratchVec<Origin, A>), A>,
    /// Canonical rigid placeholders for `dyn for<..>` binder ordinals in invariant position
    /// (`Sink::dyn_placeholder`), shared across calls in this body.
    dyn_bound_placeholders: BTreeMap<u32, Origin, A>,
    /// True when the outer body is an `async fn` whose return place `Local(0)` holds the single
    /// opaque future region (`future_region`), so the root async block's capture origins flow one
    /// way into it without equating independent captures (`relate`).
    async_body: bool,
    /// The place and type read by `Expr::Local` for each by-reference capture
    /// or temporary guard binding, keyed by its first binding pattern.
    upvar_places: blaze_own::BTreeMap<PatId, (Place, TyD), A>,
    /// Environment fields of the closure currently being lowered (capture_places.rs).
    env_now: ScratchVec<blaze_typeck::EnvField, A>,
    captures_index: capture_places::CaptureIndex<A>,
    /// Upvar places of projected environment fields, indexed by field order (capture_places.rs).
    field_places: ScratchVec<Option<(Place, TyD, Option<Mutbl>)>, A>,
    /// Per suspension, in statement order, its `Expr::Await`.
    points: Vec<ExprId, A>,
    cancel: coroutine::Cancellation<A>,
    /// Per local: what it stands for (identity.rs): the one table of identities, emitted in
    /// `LoweredAsync::identity`.
    identity: Vec<Identity, A>,
    /// The linearity check's tables (linear.rs [`linear::Hooks`]): `Some` only when the check
    /// lowers the body ([`linear::check_linear`]); every other lowering writes none.
    lin: Option<linear::Hooks<A>>,
    /// Per `.await` being lowered, innermost last: `(operand, await)`, so the call that is the
    /// operand knows it is awaited (await_call.rs `awaited_shadow`).
    awaiting: ScratchVec<(ExprId, ExprId), A>,
    /// Per awaited call lowered and not yet awaited: the call's destination, and either the
    /// local whose positions are its awaited value's or why there is none, with the call's head
    /// when it has one (await_call.rs `awaited_shadow`, coroutine.rs `await_done`).
    awaited: ScratchVec<(Place, Result<Local, (AwaitUnrelated, Option<ItemKey>)>), A>,
    /// The first STRICTER relation this flow used where the precise one could not be made
    /// ([`Lowered::coarse`]): a `Cell` because the type walks that meet one take `&self`.
    coarse: core::cell::Cell<Option<Refusal>>,
    /// The first site where `Facts::inst_is_copy` returned `InstCopy::Unknown` and the lowering
    /// conservatively treated a value as moved (`Operand::Move` / moving pattern). Checked at the
    /// end of lowering via [`Lower::verify_copy_unknown`]: if the conservative `Move` caused zero
    /// move findings and zero loan invalidations, the body is sound under both `Copy` and `!Copy`;
    /// otherwise the body is refused with this `Form::Bound` refusal.
    copy_unknown: core::cell::Cell<Option<Refusal>>,
    unproven_call: Option<Refusal>,
    /// Places projected from an ADT field (`(place, adt, variant, field)`), so pattern bindings
    /// extracting a fn pointer (e.g. `let Some(dup) = self.duplicator`) can trace back to the
    /// field's declared region column.
    place_field_source: blaze_own::BTreeMap<u32, (ItemKey, u32, u32), A>,
    /// Pattern-bound `FnPtr` locals traced back to their source ADT field (`(pat, adt, variant, field)`).
    local_fn_field: blaze_own::BTreeMap<PatId, (ItemKey, u32, u32), A>,
    /// Multi-spread projections in operand order, shared by evaluation and aggregate layout.
    spread_fields: blaze_own::BTreeMap<ExprId, ScratchVec<(u32, u32, u32, PTy), A>, A>,
    /// Whether this body is a `const` or `static` item initializer (`Facts::constant_initializer`,
    /// or a parameterless body with no fn head): shared borrows of local-free `Freeze` non-drop
    /// temporaries in a constant initializer are implicitly promoted to `'static` (RFC 3027).
    const_init: bool,
    /// Cached RFC 1214 ADT-implied `Alias: Region` bounds extracted once from the body owner's
    /// head signature (e.g. `MutexGuard<'g, C::RawMutex, T>` -> `C::RawMutex: 'g`), exposed via
    /// `CallOwner::clauses` so `blaze-borrow`'s `alias_assumed_outlives` sees them.
    sig_alias_outlives: Option<ScratchVec<(blaze_typeck::regions::RegionCol<A>, Region), A>>,
    /// `core::convert::From`, when known (coherent reflexive `impl<T> From<T> for T`).
    pub(crate) from_trait: Option<ItemKey>,
}

#[derive(Clone, Copy)]
enum FieldSource { None, One((ItemKey, u32, u32)), Ambiguous }

/// Ordered pattern searches stop at a second hit. An error in the same root
/// as a hit is invisible (the old membership walk already found its target).
/// Thus only the first two failing roots can ever affect a query.
#[derive(Default)]
struct Failures([Option<(usize, Refusal)>; 2]);

impl Failures {
    fn add(&mut self, at: usize, err: Refusal) {
        if let Some(slot) = self.0.iter_mut().find(|slot| slot.is_none()) {
            *slot = Some((at, err));
        }
    }

    fn check(&self, from: usize, until: usize) -> Result<(), Refusal> {
        for &(i, err) in self.0.iter().flatten() {
            if from <= i && i < until { return Err(err) }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct Hits {
    first: Option<usize>,
    second: Option<usize>,
}

impl Hits {
    fn add(&mut self, at: usize) {
        if *self.first.get_or_insert(at) != at {
            self.second.get_or_insert(at);
        }
    }

    fn first(self, errors: &Failures) -> Result<Option<usize>, Refusal> {
        errors.check(0, self.first.unwrap_or(usize::MAX))?;
        Ok(self.first)
    }

    fn unique(self, first: usize, errors: &Failures) -> Result<bool, Refusal> {
        errors.check(first + 1, self.second.unwrap_or(usize::MAX))?;
        Ok(self.second.is_none())
    }
}

#[derive(Clone, Copy, Default)]
struct PatSources {
    direct: Hits,
    binding: Hits,
    matches: Hits,
    closure: Option<usize>,
    binding_slot: Option<u32>,
    closure_slot: Option<u32>,
    written: Option<(ExprId, usize)>,
}

struct BindingRoot {
    tuple_error: Option<Refusal>,
    init: ExprId,
    annotated: bool,
    param: Option<usize>,
}

impl BindingRoot {
    fn slot(&self, slot: Option<u32>) -> Result<Option<u32>, Refusal> {
        if slot.is_none() {
            if let Some(err) = self.tuple_error { return Err(err) }
        }
        Ok(slot.filter(|&k| k != u32::MAX))
    }
}

#[derive(Clone, Copy, Default)]
struct ClosureSite {
    call: Option<(ExprId, u32)>,
    receiver: Option<ExprId>,
}

struct CallableIndex<A: Allocator> {
    pats: ScratchVec<PatSources, A>,
    invalid: BTreeMap<PatId, PatSources, A>,
    roots: ScratchVec<BindingRoot, A>,
    bindings: Failures,
    matches: Failures,
    closures: Failures,
    sites: ScratchVec<ClosureSite, A>,
    call_error: Option<Refusal>,
}

impl<A: Allocator> CallableIndex<A> {
    fn closure(&self, p: PatId) -> Result<Option<(&BindingRoot, &ClosureSite)>, Refusal> {
        let at = self.row(p).closure;
        self.closures.check(0, at.unwrap_or(usize::MAX))?;
        let Some(root) = at.and_then(|i| self.roots.get(i)) else { return Ok(None) };
        Ok(self.sites.get(root.init.ix()).map(|site| (root, site)))
    }

    fn row(&self, p: PatId) -> PatSources {
        self.pats.get(p.ix()).or_else(|| self.invalid.get(&p)).copied().unwrap_or_default()
    }

    fn row_mut(&mut self, p: PatId) -> &mut PatSources {
        // A target is compared before dereferencing it, even for invalid IDs.
        self.pats.get_mut(p.ix()).unwrap_or_else(|| self.invalid.entry(p).or_insert(PatSources::default()))
    }
}

struct LocalWrites<A: Allocator> {
    assigns: ScratchVec<ExprId, A>,
    compound: bool,
    borrows: usize,
    raw_or_out: bool,
    captured: bool,
}

/// Adjacency for the two conditional Copy proofs. Known edges are directed.
/// Subsets are directed into existentials for outlives, undirected for finding
/// a late binder. The builder appends both columns until it finishes the flow.
#[derive(Clone, Copy)]
enum OriginEdge {
    Known,
    Subset,
    Reverse,
}

struct OriginGraph<A: Allocator> {
    // First edge, visited in the current search, bound by a fn pointer.
    rows: ScratchVec<(usize, bool, bool), A>,
    edges: ScratchVec<(usize, Origin, OriginEdge), A>,
    queue: ScratchVec<Origin, A>,
    known: usize,
    subsets: usize,
    universals: usize,
    inner: usize,
}

impl<A: Allocator + Copy> OriginGraph<A> {
    fn new_in(alloc: A) -> Self {
        Self {
            rows: ScratchVec::new_in(alloc),
            edges: ScratchVec::new_in(alloc),
            queue: ScratchVec::new_in(alloc),
            known: 0,
            subsets: 0,
            universals: 0,
            inner: 0,
        }
    }

    fn link(&mut self, from: Origin, into: Origin, kind: OriginEdge) {
        let Some(row) = self.rows.get_mut(from.index()) else { return };
        let next = row.0;
        row.0 = self.edges.len();
        self.edges.push((next, into, kind));
    }

    fn update(&mut self, b: &FlowBuilder<A>, uni: &[(Region, Origin)], inner: &[Origin]) {
        self.rows.resize(crate::index32(b.origins_len()), (usize::MAX, false, false));
        for &(from, into) in &b.known_edges()[self.known..] {
            self.link(from, into, OriginEdge::Known);
        }
        self.known = b.known_edges().len();
        for &(_, from, into) in &b.subset_edges()[self.subsets..] {
            self.link(from, into, OriginEdge::Subset);
            self.link(into, from, OriginEdge::Reverse);
        }
        self.subsets = b.subset_edges().len();
        for &(r, o) in &uni[self.universals..] {
            if matches!(r, Region::Late { .. }) {
                self.rows[o.index()].2 = true;
            }
        }
        self.universals = uni.len();
        for &o in &inner[self.inner..] {
            self.rows[o.index()].2 = true;
        }
        self.inner = inner.len();
    }

    /// With a target, prove reachability. Without one, require a late binder
    /// in the component and reject any non-static free placeholder touching it.
    fn search(&mut self, b: &FlowBuilder<A>, start: Origin, target: Option<Origin>, static_o: Option<Origin>) -> bool {
        for &o in self.queue.iter() {
            self.rows[o.index()].1 = false;
        }
        self.queue.clear();
        self.rows[start.index()].1 = true;
        self.queue.push(start);
        let mut at = 0;
        let mut late = false;
        while at < self.queue.len() {
            let cur = self.queue[at];
            at += 1;
            let (mut edge, _, bound) = self.rows[cur.index()];
            late |= bound;
            while edge != usize::MAX {
                let (next, into, kind) = self.edges[edge];
                edge = next;
                if let Some(goal) = target {
                    if matches!(kind, OriginEdge::Reverse) || (matches!(kind, OriginEdge::Subset) && b.is_placeholder(into)) {
                        continue;
                    }
                    if into == goal {
                        return true;
                    }
                } else {
                    if matches!(kind, OriginEdge::Known) {
                        continue;
                    }
                    if b.is_placeholder(into) {
                        if Some(into) != static_o {
                            return false;
                        }
                        continue;
                    }
                }
                if let Some(row) = self.rows.get_mut(into.index()).filter(|row| !row.1) {
                    row.1 = true;
                    self.queue.push(into);
                }
            }
        }
        target.is_none() && late
    }
}

/// Binder ordinals are keys, not lengths. An isolated high ordinal needs one
/// rigid origin, shared by calls and closure requirements in the same flow.
fn dyn_placeholder_origin<A: Allocator + Copy>(
    placeholders: &mut BTreeMap<u32, Origin, A>,
    builder: &mut FlowBuilder<A>,
    static_o: Origin,
    ordinal: u32,
) -> Origin {
    *placeholders.entry(ordinal).or_insert_with(|| {
        let o = builder.origin(true);
        builder.known(static_o, o);
        o
    })
}

/// A guarded binding carries a detached slice. A place can instead borrow its
/// origins on demand, even while the walk creates universal placeholders.
#[derive(Clone, Copy)]
enum CopySource<'a> {
    Place(Place),
    Binding(&'a [Origin]),
    Static,
}

/// Every type walk visits each node at most once per position: bounded by the table's size.
const MOST_POSITIONS: u32 = 4096;

/// Charge every scheduled node, including siblings still on the stack.
/// Checking only popped nodes lets nested wide tuples exhaust the arena.
struct TypeWalk<A: Allocator> {
    pending: TyStack<A>,
    remaining: usize,
    limit: Refusal,
}

impl<A: Allocator> TypeWalk<A> {
    fn new(root: PTy, alloc: A, range: Range) -> Self {
        Self {
            pending: TyStack::new(root, alloc),
            remaining: crate::index32(MOST_POSITIONS - 1),
            limit: Refusal { form: Form::Bound, range },
        }
    }

    fn pop(&mut self) -> Option<PTy> {
        self.pending.pop()
    }

    fn push(&mut self, ty: PTy) -> Result<(), Refusal> {
        self.remaining = self.remaining.checked_sub(1).ok_or(self.limit)?;
        self.pending.push(ty);
        Ok(())
    }

    fn extend(&mut self, items: &[PTy]) -> Result<(), Refusal> {
        self.remaining = self.remaining.checked_sub(items.len()).ok_or(self.limit)?;
        self.pending.extend_from_slice(items);
        Ok(())
    }
}

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: one_call::CallRule> Lower<'b, 'c, F, A, R> {
    fn take_flow(&mut self, range: Range) -> Result<Flow<A>, Refusal> {
        use blaze_flow::FlowError;

        let b = core::mem::replace(&mut self.b, FlowBuilder::new_in(1, 0, self.alloc));
        b.finish().map_err(|cause| match cause {
            FlowError::Empty => Refusal { form: Form::Builder, range },
            FlowError::UnfilledBlock(_) | FlowError::NotInBlock | FlowError::Unterminated(_)
            | FlowError::InvalidStageA | FlowError::InvalidSubsetStatement(_) => {
                Refusal::failure(self.body.owner, range, LowerCause::Builder(cause))
            }
        })
    }

    #[inline(never)]
    fn new(body: &'b BodyView<'b>, ck: &'c Checked<'c>, facts: &'b F, alloc: A) -> blaze_own::Box<Self, A> {
        Self::new_inner(body, ck, facts, None, alloc)
    }

    /// Lowering state for a nested closure or async block body (`inner`): avoids allocating
    /// enclosing-body-sized dense tables (`O(E + P + T)` per closure) so a function with hundreds
    /// of closures does not exhaust the bump frame.
    #[inline(never)]
    pub(crate) fn new_nested(
        body: &'b BodyView<'b>,
        ck: &'c Checked<'c>,
        facts: &'b F,
        inner: ExprId,
        alloc: A,
    ) -> blaze_own::Box<Self, A> {
        Self::new_inner(body, ck, facts, Some(inner), alloc)
    }

    #[inline(never)]
    fn new_inner(
        body: &'b BodyView<'b>,
        ck: &'c Checked<'c>,
        facts: &'b F,
        nested_root: Option<ExprId>,
        alloc: A,
    ) -> blaze_own::Box<Self, A> {
        let in_nested = nested_root.is_some();
        // run rejects oversized parameter tables before using the builder.
        let n = if in_nested { 0 } else {
            match u32::try_from(body.params.len()) {
                Ok(n) if n < u32::MAX => n,
                Ok(_) | Err(_) => 0,
            }
        };
        let b = FlowBuilder::new_in(1 + n, n, alloc);
        let tys = ck.types.view();
        let (copy_memo, drop_memo, npos_memo, pat_local) = if in_nested {
            (
                ScratchVec::new_in(alloc),
                ScratchVec::new_in(alloc),
                ScratchVec::new_in(alloc),
                PatLocals::sparse(alloc),
            )
        } else {
            let n_tys = tys.len();
            (
                ScratchVec::from_elem_in(core::cell::Cell::new(0u8), n_tys, alloc),
                ScratchVec::from_elem_in(core::cell::Cell::new(0u8), n_tys, alloc),
                ScratchVec::from_elem_in(core::cell::Cell::new(u32::MAX), n_tys, alloc),
                PatLocals::dense(body.pats.len(), alloc),
            )
        };
        let break_targets = collect_break_targets(body, nested_root, alloc);
        let l = Lower {
            body,
            ck,
            tys,
            facts,
            b,
            rule: core::marker::PhantomData,
            alloc,
            copy_memo,
            drop_memo,
            npos_memo,
            child_slots: BTreeMap::new_in(alloc),
            callable_envs: BTreeMap::new_in(alloc),
            incoming_envs: BTreeMap::new_in(alloc),
            union_tags: BTreeMap::new_in(alloc),
            closure_counts: core::cell::RefCell::new(BTreeMap::new_in(alloc)),
            closure_depth: core::cell::Cell::new(0),
            copy_inline: core::array::from_fn(|_| core::cell::Cell::new((u32::MAX, 0u8))),
            drop_inline: core::array::from_fn(|_| core::cell::Cell::new((u32::MAX, 0u8))),
            npos_inline: core::array::from_fn(|_| core::cell::Cell::new((u32::MAX, u32::MAX))),
            expr_parents: core::cell::OnceCell::new(),
            local_writes: core::cell::OnceCell::new(),
            owner_params: core::cell::OnceCell::new(),
            pat_fields: core::cell::OnceCell::new(),
            callable: core::cell::OnceCell::new(),
            written: core::cell::OnceCell::new(),
            pat_local,
            local_ty: ScratchVec::new_in(alloc),
            local_origs: ScratchVec::new_in(alloc),
            origs: ScratchVec::new_in(alloc),
            pinfo: ScratchVec::new_in(alloc),
            vals: ScratchVec::new_in(alloc),
            tasks: ScratchVec::new_in(alloc),
            vars: ScratchVec::new_in(alloc),
            scope_marks: ScratchVec::new_in(alloc),
            var_tails: ScratchVec::new_in(alloc),
            var_tail_count: 0,
            scope_temps: ScratchVec::new_in(alloc),
            temp_growth: ScratchVec::new_in(alloc),
            defer_scopes: ScratchVec::new_in(alloc),
            defer_depth: 0,
            temps: TempStack::new_in(alloc),
            temp_marks: ScratchVec::new_in(alloc),
            cond_temps: ScratchVec::new_in(alloc),
            held_marks: ScratchVec::new_in(alloc),
            targets: BTreeMap::new_in(alloc),
            two_phase: ScratchVec::new_in(alloc),
            call_bindings: &[],
            arg_views: BTreeMap::new_in(alloc),
            extended: blaze_own::BTreeMap::new_in(alloc),
            super_ext: blaze_own::BTreeMap::new_in(alloc),
            super_blocks: blaze_own::BTreeMap::new_in(alloc),
            break_targets,
            live_mask_scratch: ScratchVec::new_in(alloc),
            variances_scratch: ScratchVec::new_in(alloc),
            call_done_scratch: None,
            call_scratch: None,
            uni: ScratchVec::new_in(alloc),
            uni_index: blaze_own::BTreeMap::new_in(alloc),
            copy_graph: OriginGraph::new_in(alloc),
            inner_bound_origs: ScratchVec::new_in(alloc),
            field_binders: ScratchVec::new_in(alloc),
            param_origs: Vec::new_in(alloc),
            param_index: blaze_own::BTreeMap::new_in(alloc),
            param_implied: param_outlives::ParamBounds::new_in(alloc),
            param_unsure: blaze_own::BTreeSet::new_in(alloc),
            param_all_unsure: true,
            implied_given: false,
            ret_block: Block(0),
            stats: Stats::default(),
            plant: Plant::None,
            nargs: n,
            async_root: None,
            in_nested,
            rpit_outs: ScratchVec::new_in(alloc),
            dyn_bound_placeholders: BTreeMap::new_in(alloc),
            async_body: false,
            upvar_places: blaze_own::BTreeMap::new_in(alloc),
            env_now: ScratchVec::new_in(alloc),
            captures_index: capture_places::CaptureIndex::new_in(alloc),
            field_places: ScratchVec::new_in(alloc),
            points: Vec::new_in(alloc),
            cancel: coroutine::Cancellation::new_in(alloc),
            identity: Vec::new_in(alloc),
            lin: None,
            awaiting: ScratchVec::new_in(alloc),
            awaited: ScratchVec::new_in(alloc),
            coarse: core::cell::Cell::new(None),
            copy_unknown: core::cell::Cell::new(None),
            unproven_call: None,
            place_field_source: blaze_own::BTreeMap::new_in(alloc),
            local_fn_field: blaze_own::BTreeMap::new_in(alloc),
            spread_fields: blaze_own::BTreeMap::new_in(alloc),
            const_init: false,
            sig_alias_outlives: None,
            from_trait: None,
        };
        blaze_own::Box::new_in(l, alloc)
    }

    #[inline]
    pub(crate) fn get_pat_local(&self, p: PatId) -> Option<u32> {
        self.pat_local.get(p)
    }

    #[inline]
    pub(crate) fn set_pat_local(&mut self, p: PatId, l: u32) -> bool {
        self.pat_local.set(p, l, self.body.pats.len())
    }

    #[inline]
    fn is_break_target(&self, e: ExprId) -> bool {
        self.break_targets.binary_search(&e).is_ok()
    }

    #[inline]
    pub(crate) fn npos_cached(&self, t: PTy) -> Option<u32> {
        if let Some(cell) = self.npos_memo.get(crate::index32(t.0)) {
            let v = cell.get();
            return (v != u32::MAX).then_some(v);
        }
        let (k, v) = self.npos_inline[crate::index32(t.0) & (INLINE_MEMO - 1)].get();
        (k == t.0 && v != u32::MAX).then_some(v)
    }

    #[inline]
    pub(crate) fn npos_cache_set(&self, t: PTy, n: u32) {
        if n == u32::MAX {
            return;
        }
        if let Some(cell) = self.npos_memo.get(crate::index32(t.0)) {
            cell.set(n);
        } else {
            self.npos_inline[crate::index32(t.0) & (INLINE_MEMO - 1)].set((t.0, n));
        }
    }

    // ---- refusals and small reads ----

    fn refuse<T>(&self, form: Form, e: ExprId) -> Result<T, Refusal> {
        Err(Refusal { form, range: range_of(self.body, e) })
    }

    /// Notes that a STRICTER relation than Rust's stands at `e` where the precise one could not
    /// be made, named as `form` (the first one only: [`Lowered::coarse`]). The caller then
    /// relates by the stricter relation; the body is refused by this name only if it has a
    /// finding.
    fn coarse_step(&self, form: Form, e: ExprId) {
        if self.coarse.get().is_none() {
            self.coarse.set(Some(Refusal { form, range: range_of(self.body, e) }));
        }
    }

    /// A drop fact row of `adt` read for a value of `count` arguments (or, for
    /// [`DropFact::Lifetimes`], lifetimes): `Some` when answered, `None` when not read (the
    /// caller takes the stricter reading and notes it, [`Form::DropFactUnread`]). A row of
    /// another length is a malformed record, refused by name ([`Form::DropFactUnaligned`]).
    fn drop_row<'f>(&self, row: Option<&'f [bool]>, count: usize, adt: ItemKey, fact: DropFact, e: ExprId) -> Result<Option<&'f [bool]>, Refusal> {
        match row {
            Some(r) if r.len() == count => Ok(Some(r)),
            Some(r) => self.refuse(
                Form::DropFactUnaligned {
                    adt,
                    fact,
                    row: u32::try_from(r.len()).unwrap_or(u32::MAX),
                    args: u32::try_from(count).unwrap_or(u32::MAX),
                },
                e,
            ),
            None => Ok(None),
        }
    }

    /// Whether the instantiated type `ty` of ADT `adt` (structural glue, no `Drop` impl)
    /// drops ([`Facts::inst_needs_drop`]). Not known: it drops (the stricter reading), noted
    /// ([`Form::DropFactUnread`]).
    fn inst_drops(&self, ty: PTy, adt: ItemKey, e: ExprId) -> bool {
        match self.facts.inst_needs_drop(ty) {
            Some(drops) => drops,
            None => {
                self.coarse_step(Form::DropFactUnread { adt, fact: DropFact::Instance }, e);
                true
            }
        }
    }

    fn pat_range(&self, p: PatId) -> Range {
        self.body.pat_ranges.get(p.ix()).copied().unwrap_or(Range { start: 0, end: 0 })
    }

    fn refuse_pat<T>(&self, form: Form, p: PatId) -> Result<T, Refusal> {
        Err(Refusal { form, range: self.pat_range(p) })
    }

    fn span(&self, e: ExprId) -> Span {
        let r = range_of(self.body, e);
        Span { lo: r.start, hi: r.end }
    }

    fn node(&self, t: PTy, e: ExprId) -> Result<PNode, Refusal> {
        match self.tys.node(t) {
            Ok(n) => Ok(n),
            Err(_) => self.refuse(Form::Malformed, e),
        }
    }

    fn list(&self, l: List, e: ExprId) -> Result<&'c [PTy], Refusal> {
        match self.tys.list(l) {
            Ok(s) => Ok(s),
            Err(_) => self.refuse(Form::Malformed, e),
        }
    }

    fn expr(&self, e: ExprId) -> Result<Expr, Refusal> {
        match self.body.exprs.get(e.ix()) {
            Some(x) => Ok(*x),
            None => self.refuse(Form::Malformed, self.body.root),
        }
    }

    /// A valid chain visits each expression at most once. A cycle must not change
    /// the kind of call we lower (in particular, the drop order of a tail call).
    fn unparen(&self, mut e: ExprId) -> Result<(ExprId, Expr), Refusal> {
        for _ in 0..self.body.exprs.len() {
            let expr = self.expr(e)?;
            let Expr::Paren(inner) = expr else { return Ok((e, expr)) };
            e = inner;
        }
        self.refuse(Form::Bound, e)
    }

    fn expr_ty(&self, e: ExprId) -> Result<PTy, Refusal> {
        match self.ck.expr_ty.get(e.ix()) {
            Some(t) => Ok(*t),
            None => self.refuse(Form::Malformed, e),
        }
    }

    /// The type after the expression's adjustments.
    fn adjusted_ty(&self, e: ExprId) -> Result<PTy, Refusal> {
        let (lo, hi) = self.adjust_rows(e);
        if hi > lo {
            let tys = self.ck.adjusts.column::<2>();
            let Some(&ty) = tys.get(hi - 1) else { return self.refuse(Form::Malformed, e) };
            return Ok(ty);
        }
        self.expr_ty(e)
    }

    fn adjust_rows(&self, e: ExprId) -> (usize, usize) {
        let col = self.ck.adjusts.column::<0>();
        let lo = col.partition_point(|x| *x < e);
        let hi = col.partition_point(|x| *x <= e);
        (lo, hi)
    }

    #[inline]
    fn closure_row(&self, e: ExprId) -> Option<usize> {
        first_row(self.ck.closures.column::<0>(), e)
    }

    #[inline]
    fn expr_def(&self, e: ExprId) -> Option<Def> {
        let row = first_row(self.ck.expr_defs.column::<0>(), e)?;
        self.ck.expr_defs.column::<1>().get(row).copied()
    }

    #[inline]
    fn pat_def(&self, p: PatId) -> Option<Def> {
        let row = first_row(self.ck.pat_defs.column::<0>(), p)?;
        self.ck.pat_defs.column::<1>().get(row).copied()
    }

    #[inline]
    fn callee_of(&self, e: ExprId) -> Option<(ItemKey, List)> {
        let row = first_row(self.ck.callees.column::<0>(), e)?;
        Some((*self.ck.callees.column::<1>().get(row)?, *self.ck.callees.column::<2>().get(row)?))
    }

    #[inline]
    fn field_of(&self, e: ExprId) -> Option<u32> {
        let row = first_row(self.ck.fields.column::<0>(), e)?;
        self.ck.fields.column::<2>().get(row).copied()
    }

    fn adt_facts(&self, k: ItemKey, e: ExprId) -> Result<AdtFacts, Refusal> {
        match self.facts.adt(k) {
            Some(f) => Ok(f),
            None => self.refuse(Form::UnknownAdt, e),
        }
    }

    // ---- type facts, each a bounded work list ----

    /// The number of origin positions of `t`: one per reference, one per lifetime parameter of an ADT, one
    /// per opaque, alias or trait object; in pre-order, a node's own before its children's. A fn
    /// pointer's are its inputs' then its output's, as a tuple's: the layout is a function of the
    /// erased type (rule 21), and which of them the pointer's binder binds is a region of the
    /// head's column that holds the type (`Region::Late`, D148: the erased table cannot hold it).
    ///
    /// A node's OWN count is `blaze_typeck::regions::region_arity`, the one counter the head
    /// lowering's region column is laid by (RT1 piece P0); the walk below (which children, the
    /// closure and async-block captures) is still this lowering's.
    ///
    /// In the rule's grain (grain.rs): [`Lower::npos_positions`] under the positions, the
    /// type's region slots (grain.rs `region_slots`) under the one rule. Every layout walk
    /// counts by this one.
    fn npos(&self, t: PTy, e: ExprId) -> Result<u32, Refusal> {
        <R::Grain as grain::Grain>::count(self, t, e)
    }

    /// [`Lower::npos`] in the positions' grain (the old paths', unchanged).
    pub(crate) fn npos_positions(&self, root: PTy, e: ExprId) -> Result<u32, Refusal> {
        use blaze_typeck::regions::{Arity, Count, NotKnown, Unknown, region_arity};
        if let Some(cached) = self.npos_cached(root) {
            return Ok(cached);
        }
        let root_node = self.node(root, e)?;
        let quick = match root_node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::FnDef(..)
            | PNode::Param(_)
            | PNode::Infer
            | PNode::Error
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => Some(0),
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) if l.len == 0 => Some(0),
            PNode::Opaque(_, _) | PNode::Alias { .. } | PNode::Dynamic(_) => Some(1),
            PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::ExTrait(..) | PNode::ExProj { .. } => None,
        };
        if let Some(ans) = quick {
            self.npos_cache_set(root, ans);
            return Ok(ans);
        }
        /// The facts `region_arity` reads, from this lowering's `Facts`: an ADT's lifetime
        /// parameters as its head declares them. An opaque and an alias count ONE position as
        /// before; they take their true arity (an opaque's captured lifetimes, an alias's trait
        /// and associated-type lifetime arguments) when the head record carries it (RT1 piece
        /// P2), and this walk then descends into their arguments as `regions::slots` does.
        struct ByFacts<'f, G>(&'f G);
        impl<G: Facts> Arity for ByFacts<'_, G> {
            fn adt_lifetimes(&self, adt: ItemKey) -> Count {
                match self.0.adt(adt) {
                    Some(f) => Count::Known(f.lifetimes),
                    None => Count::NotKnown,
                }
            }
            fn opaque_captures(&self, _: ItemKey) -> Count {
                Count::Known(1)
            }
            fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count {
                Count::Known(1)
            }
            fn trait_lifetimes(&self, _: ItemKey) -> Count {
                Count::NotKnown
            }
        }
        let arity = ByFacts(self.facts);
        let mut stack = TyStack::new(root, self.alloc);
        let mut n = 0u64;
        // Budget queued nodes too, as in body_slots_in. Each push costs one
        // visit even when the child already has a cached count.
        let mut remaining = crate::index32(MOST_POSITIONS - 1);
        while let Some(t) = stack.pop() {
            if let Some(cached) = self.npos_cached(t) {
                n += u64::from(cached);
                continue;
            }
            let node = self.node(t, e)?;
            // Body types count their captures below instead of declared slots.
            if !matches!(node, PNode::Future(..) | PNode::Closure { .. } | PNode::Coroutine { .. }) {
                match region_arity(t, node, &arity) {
                    Ok(own) => n += u64::from(own),
                    Err(NotKnown { what: Unknown::AdtLifetimes(_), .. }) => return self.refuse(Form::UnknownAdt, e),
                    // `ByFacts` knows every opaque and alias (one each, above).
                    Err(NotKnown { what: Unknown::OpaqueCaptures(_) | Unknown::AliasLifetimes { .. } | Unknown::TraitLifetimes(_), .. }) => {
                        return self.refuse(Form::TypeNode, e);
                    }
                }
            }
            match node {
                PNode::Ref(_, i) | PNode::OutRef(i) | PNode::Ptr(_, i) | PNode::Slice(i)
                | PNode::Pat(i, _) | PNode::Array(i, _) => {
                    let Some(left) = remaining.checked_sub(1) else { return self.refuse(Form::Bound, e) };
                    remaining = left;
                    stack.push(i);
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) | PNode::Adt(_, l) => {
                    let kids = self.list(l, e)?;
                    let Some(left) = remaining.checked_sub(kids.len()) else { return self.refuse(Form::Bound, e) };
                    remaining = left;
                    stack.extend_from_slice(kids);
                }
                // Not descended into (as before P0): one position each, counted above.
                PNode::Opaque(_, _) | PNode::Alias { .. } | PNode::Dynamic(_) => {}
                // A closure of this body is its captures (the Reference, "Closure types": "A
                // closure expression produces a closure value with a unique, anonymous type",
                // "roughly" a struct of the captured variables): one position per capture by
                // reference, then the captured type's own.
                PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                    let ck: &'c Checked<'c> = self.ck;
                    let Some(&ce) = ck.closures.column::<0>().get(crate::index32(ordinal)) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    // After the captures', the signature positions its owner binds (D148:
                    // closure.rs `sig_slots`).
                    n += u64::from(self.owner_sig_count(crate::index32(ordinal), e)?);
                    for f in grain::capture_fields(ck, ce) {
                        let Some(left) = remaining.checked_sub(1) else { return self.refuse(Form::Bound, e) };
                        remaining = left;
                        if f.how != blaze_typeck::CaptureKind::ByValue {
                            n += 1;
                        }
                        match f.place_ty(ck) {
                            Some(t) => stack.push(t),
                            None => return self.refuse(Form::Malformed, e),
                        }
                    }
                }
                // An async block of this body is its captures, as a closure is (the Reference,
                // "Async blocks": "Async blocks capture variables from their environment using
                // the same capture modes as closures"): one position per capture by
                // reference, then the captured type's own.
                PNode::Future(fe, out, _) => {
                    if <R::Grain as grain::Grain>::SLOTS {
                        let Some(left) = remaining.checked_sub(1) else { return self.refuse(Form::Bound, e) };
                        remaining = left;
                        stack.push(out);
                    }
                    let ck: &'c Checked<'c> = self.ck;
                    for f in grain::capture_fields(ck, fe) {
                        let Some(left) = remaining.checked_sub(1) else { return self.refuse(Form::Bound, e) };
                        remaining = left;
                        if f.how != blaze_typeck::CaptureKind::ByValue {
                            n += 1;
                        }
                        match f.place_ty(ck) {
                            Some(t) => stack.push(t),
                            None => return self.refuse(Form::Malformed, e),
                        }
                    }
                }
                PNode::Closure { .. } | PNode::Coroutine { .. } => return self.refuse(Form::TypeNode, e),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::FnDef(..) | PNode::Param(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(..) | PNode::Foreign(..) => {}
            }
        }
        // Match region_slots_in: a single arity can exhaust the position
        // budget even when the type walk itself only took one step.
        let Ok(n) = u32::try_from(n) else { return self.refuse(Form::Bound, e) };
        if n > MOST_POSITIONS { return self.refuse(Form::Bound, e) }
        self.npos_cache_set(root, n);
        Ok(n)
    }

    /// What a value of opaque type `k` keeps live by its item bounds, the ONE home of the rule
    /// (rustc_borrowck liveness for an alias or opaque, rust-lang/rust#116733), read by
    /// [`Lower::opaques_live`] (the elision arm) and the generic signature path (generic_call.rs
    /// `Proj::live`): the opaque's `+ 'r` bounds (its head's `Outlives::Type`, preds.rs, in its
    /// fn's numbering). Any `'static`: nothing. Else all one region `'r`: only `'r`. Else (no
    /// bound, two different ones, the head not read): every captured region.
    fn opaque_live(&self, k: ItemKey) -> OpaqueLive {
        use blaze_typeck::region_facts::Outlives;
        let Ok(os) = self.facts.regions().outlives(k) else { return OpaqueLive::Captures };
        let mut one: Option<Region> = None;
        let mut some = false;
        for o in os.iter() {
            let Outlives::Type { region, .. } = *o else { continue };
            if region == Region::Static {
                return OpaqueLive::Nothing;
            }
            match one {
                None if !some => one = Some(region),
                Some(r) if r == region => {}
                Some(_) | None => one = None,
            }
            some = true;
        }
        one.map_or(OpaqueLive::Captures, OpaqueLive::Only)
    }

    /// A closure expression: an `Aggregate` of its captures, each a borrow or a move of the
    /// captured local at this point, as the type checker decided (the Reference, "Closure
    /// types", "Capture modes": "The compiler prefers to capture a closed-over variable by
    /// immutable borrow, followed by unique immutable borrow, by mutable borrow, and finally by
    /// move"; with `move`, "all captures are by move or, for `Copy` types, by copy"). The loans
    /// go into the closure value's own positions, so they are live as long as it is. The
    /// closure's BODY is not lowered here (see [`Facts::closure_bodies_checked`]).
    fn closure_value(&mut self, e: ExprId) -> Result<(), Refusal> {
        let ty = TyD::of(self.expr_ty(e)?);
        let c = self.temp(ty, e)?;
        let cp = self.place_of(c);
        let ci = self.info(cp);
        let ck: &'c Checked<'c> = self.ck;
        let mut ops: ScratchVec<Operand, A> = ScratchVec::new_in(self.alloc);
        // What each capture relates once the aggregate is made: its place, where its positions
        // start in the closure's, how many, and its type.
        let mut rel: ScratchVec<(Place, u32, u32, TyD), A> = ScratchVec::new_in(self.alloc);
        let mut at = ci.start;
        // Only a closure or an async block is made here (`eval`'s two arms): its environment's
        // fields, as the type check decided them (env_fields.rs, `Places`).
        if !matches!(self.expr(e)?, Expr::Closure { .. } | Expr::AsyncBlock { .. }) {
            return self.refuse(Form::Malformed, e);
        }
        let mut fields: ScratchVec<blaze_typeck::EnvField, A> = ScratchVec::new_in(self.alloc);
        for f in grain::capture_fields(ck, e) {
            fields.push(f);
        }
        for &f in &fields {
            let (pl, lt) = self.capture_source(f, e)?;
            let (src, st) = match f.how {
                blaze_typeck::CaptureKind::ByValue => (pl, lt),
                kind @ (blaze_typeck::CaptureKind::ByRef | blaze_typeck::CaptureKind::ByMutRef) => {
                    let (m, bk) = if kind == blaze_typeck::CaptureKind::ByRef { (Mutbl::Not, BorrowKind::Shared) } else { (Mutbl::Mut, BorrowKind::Mut) };
                    if lt.wrap.is_some() {
                        return self.refuse(Form::Closure { why: ClosureRefused::CaptureOfLaidReference { by: m } }, e);
                    }
                    let rt = TyD { ty: lt.ty, wrap: Some(m) };
                    let t = self.temp(rt, e)?;
                    if self.plant != Plant::NoCaptures {
                        self.borrow(pl, lt, bk, t, e)?;
                    }
                    (self.place_of(t), rt)
                }
            };
            let n = self.npos_d(st, e)?;
            if self.plant != Plant::NoCaptures {
                ops.push(self.operand(Val { at: At::Place(src), ty: st }, e)?);
                rel.push((src, at, n, st));
            }
            let Some(next) = at.checked_add(n) else { return self.refuse(Form::Bound, e) };
            at = next;
        }
        // After the captures', the signature positions the owner binds (closure.rs
        // `sig_slots`): no operand fills them; the calls and the requirements relate them.
        let caps = at - ci.start;
        let nsig = match self.closure_row(e) {
            Some(row) => self.owner_sig_count(row, e)?,
            None => {
                let node = self.node(ty.ty, e)?;
                if let (true, PNode::Future(_, out, _)) = (<R::Grain as grain::Grain>::SLOTS, node) {
                    self.npos(out, e)?
                } else {
                    0
                }
            }
        };
        if caps.checked_add(nsig) != Some(ci.len) {
            return self.refuse(Form::Malformed, e);
        }
        self.b.aggregate(cp, &ops, self.span(e));
        for &(src, start, n, st) in rel.iter() {
            self.relate_at(src, start, n, st, e)?;
        }
        // What the closure's body needs of its captures and does not prove itself (closure.rs
        // `Requirement`, the NLL RFC's closure requirements): each a subset among the value's
        // positions here, at the aggregate's statement, so one the owner cannot prove is the
        // owner's finding at the closure's range.
        if self.plant != Plant::NoRequirements && R::RELATES {
            let facts: &'b F = self.facts;
            for r in facts.closure_requirements(e) {
                let from = self.need_origin(r.from, ci, caps, e)?;
                let into = self.need_origin(r.into, ci, caps, e)?;
                self.b.subset(from, into);
            }
        }
        self.push_place(cp, ty);
        Ok(())
    }

    /// The origin a requirement's end names in the closure value laid at `ci`, whose first
    /// `caps` positions are its captures' and the rest its owner signature positions.
    fn need_origin(&mut self, n: Need, ci: PInfo, caps: u32, e: ExprId) -> Result<Origin, Refusal> {
        match n {
            Need::Static => Ok(self.universal(Region::Static)),
            Need::Capture(k) if ci.exact && k < caps && caps <= ci.len => {
                let Some(o) = ci.start.checked_add(k).and_then(|i| self.origs.get(crate::index32(i))) else {
                    return self.refuse(Form::Malformed, e);
                };
                Ok(*o)
            }
            Need::Sig(k) if ci.exact => {
                let Some(o) = caps.checked_add(k).filter(|&i| i < ci.len)
                    .and_then(|i| ci.start.checked_add(i)).and_then(|i| self.origs.get(crate::index32(i)))
                else { return self.refuse(Form::Malformed, e) };
                Ok(*o)
            }
            Need::OwnerParam(i) => Ok(self.universal(Region::Param(i))),
            Need::Param(u) => Ok(self.param_origin(u)),
            Need::DynPlaceholder(ord) => {
                let st = self.universal(Region::Static);
                Ok(dyn_placeholder_origin(&mut self.dyn_bound_placeholders, &mut self.b, st, ord))
            }
            Need::Capture(_) | Need::Sig(_) => self.refuse(Form::Malformed, e),
        }
    }

    fn npos_d(&self, t: TyD, e: ExprId) -> Result<u32, Refusal> {
        match self.npos(t.ty, e)?.checked_add(u32::from(t.wrap.is_some())) {
            Some(n) => Ok(n),
            None => self.refuse(Form::Bound, e),
        }
    }

    /// Both endpoints of every published PInfo range must fit in u32.
    fn origin_start(&self, count: u32, e: ExprId) -> Result<u32, Refusal> {
        let Ok(start) = u32::try_from(self.origs.len()) else { return self.refuse(Form::Bound, e) };
        if start.checked_add(count).is_none() {
            return self.refuse(Form::Bound, e);
        }
        Ok(start)
    }

    fn origin_range(&self, start: u32, len: usize, e: ExprId) -> Result<core::ops::Range<usize>, Refusal> {
        let Ok(start) = usize::try_from(start) else { return self.refuse(Form::Bound, e) };
        let Some(end) = start.checked_add(len) else { return self.refuse(Form::Bound, e) };
        if u32::try_from(end).is_err() { return self.refuse(Form::Bound, e) }
        if end > self.origs.len() {
            return self.refuse(Form::Malformed, e);
        }
        Ok(start..end)
    }

    /// Notes the first expression where `Facts::inst_is_copy` returned `InstCopy::Unknown` and
    /// lowering conservatively treated the value as moved.
    fn note_copy_unknown(&self, e: ExprId) -> Result<(), Refusal> {
        // A clean borrow check proves that a conservative move is permitted. It cannot
        // prove that linear consumption occurred or that a coroutine slot is dead.
        if self.lin.is_some() || !R::RELATES {
            return self.refuse(Form::Bound, e);
        }
        if self.copy_unknown.get().is_none() {
            self.copy_unknown.set(Some(Refusal { form: Form::Bound, range: range_of(self.body, e) }));
        }
        Ok(())
    }

    /// Verifies that any conservative `Move` emitted for `InstCopy::Unknown` caused no move
    /// finding or loan invalidation in `flow`. Because `Move` is strictly stronger than `Copy`
    /// (it triggers strictly more move errors and write-vs-borrow invalidations while preserving
    /// identical region constraints), a clean flow check proves the body sound under both `Copy`
    /// and `!Copy`; any move finding or loan invalidation refuses by name (`Form::Bound`) so we
    /// neither emit a false error nor silently accept an invalid copy/move.
    pub(crate) fn verify_copy_unknown(&self, flow: &Flow<A>) -> Result<(), Refusal> {
        // Keep definite move diagnostics for a returned pointer. Never
        // accept a clean flow without proof the callee preserved ownership.
        if let Some(refusal) = self.unproven_call {
            let Ok(record) = blaze_flow::check(flow, self.alloc) else { return Err(refusal) };
            if record.moves.is_empty() {
                return Err(refusal);
            }
        }
        let Some(refusal) = self.copy_unknown.get() else {
            return Ok(());
        };
        let Ok(rec) = blaze_flow::check(flow, self.alloc) else {
            return Err(refusal);
        };
        if !rec.moves.is_empty()
            || rec.borrows.iter().any(|b| matches!(b, blaze_flow::BorrowFinding::Invalidated { .. }))
        {
            return Err(refusal);
        }
        Ok(())
    }

    /// The Reference, "Moved and copied types": a value whose type implements `Copy` is copied.
    /// On `InstCopy::Unknown`, conservatively returns `false` (move) and records `copy_unknown`
    /// for end-of-body verification ([`Self::verify_copy_unknown`]).
    fn is_copy(&self, t: TyD, e: ExprId) -> Result<bool, Refusal> {
        if let Some(m) = t.wrap {
            return Ok(m == Mutbl::Not);
        }
        match self.is_copy_pty_ans(t.ty, e)? {
            CopyAns::Copy => Ok(true),
            CopyAns::NonCopy => Ok(false),
            CopyAns::InstUnknown => {
                self.note_copy_unknown(e)?;
                Ok(false)
            }
        }
    }

    fn is_copy_pty_ans(&self, root: PTy, e: ExprId) -> Result<CopyAns, Refusal> {
        let inline_slot = if self.copy_memo.is_empty() {
            let slot_opt = if let Ok(ix) = usize::try_from(root.0) {
                self.copy_inline.get(ix & (INLINE_MEMO - 1))
            } else {
                None
            };
            if let Some(slot) = slot_opt {
                let (k, v) = slot.get();
                if k == root.0 && v != 0 {
                    return Ok(if v == 2 { CopyAns::Copy } else { CopyAns::NonCopy });
                }
            }
            slot_opt
        } else {
            None
        };
        let ans = pty_is_copy_ans(
            CopyWalk {
                facts: self.facts,
                copy_memo: &self.copy_memo,
                adt_args: AdtCopyArgs::Facts,
                closures: ClosureCopy::ByValueCaptures {
                    owner: self.body.owner,
                    ck: self.ck,
                    cap_offsets: &[],
                    cap_rows: &[],
                },
                alloc: self.alloc,
            },
            root,
            |t| self.tys.node(t).ok(),
            |l| self.tys.list(l).ok(),
            &|err| match err {
                CopyWalkError::Malformed => Refusal { form: Form::Malformed, range: range_of(self.body, e) },
                CopyWalkError::UnknownAdt => Refusal { form: Form::UnknownAdt, range: range_of(self.body, e) },
                CopyWalkError::Bound => Refusal { form: Form::Bound, range: range_of(self.body, e) },
                CopyWalkError::CopyArgsUnaligned { adt } => {
                    Refusal { form: Form::CopyArgsUnaligned { adt }, range: range_of(self.body, e) }
                }
            },
        )?;
        if let Some(slot) = inline_slot {
            match ans {
                CopyAns::Copy => slot.set((root.0, 2)),
                CopyAns::NonCopy => slot.set((root.0, 1)),
                CopyAns::InstUnknown => {}
            }
        }
        Ok(ans)
    }

    /// Whether dropping a value of `t` may run code (more is safe: a `Drop` of a value that needs
    /// none is a deep write the borrow check may refuse, never a missed one).
    fn needs_drop(&self, t: TyD, e: ExprId) -> Result<bool, Refusal> {
        if t.wrap.is_some() {
            return Ok(false);
        }
        self.needs_drop_pty(t.ty, e)
    }

    fn needs_drop_pty(&self, root: PTy, e: ExprId) -> Result<bool, Refusal> {
        let inline_slot = if self.drop_memo.is_empty() {
            let slot = &self.drop_inline[crate::index32(root.0) & (INLINE_MEMO - 1)];
            let (k, v) = slot.get();
            if k == root.0 && v != 0 {
                return Ok(v == 2);
            }
            Some(slot)
        } else {
            None
        };
        // An unanswered drop fact taken as "drops" reads regions a drop may not: noted, so a
        // finding it makes is refused by its name, never reported (`Form::DropFactUnread`).
        let ans = pty_needs_drop_noting(
            DropWalk {
                facts: self.facts,
                copy_memo: &self.copy_memo,
                drop_memo: &self.drop_memo,
                // A moved capture can run a destructor when its closure dies.
                // origin_live_mask excludes shared captures and signature slots.
                closures: ClosureDrop::ByValueCaptures { owner: self.body.owner, ck: self.ck },
                alloc: self.alloc,
            },
            root,
            || match self.is_copy_pty_ans(root, e)? {
                CopyAns::Copy => Ok(true),
                // `is_copy` is only an early `!needs_drop` shortcut; an `InstCopy::Unknown`
                // conditional `Copy` proof (e.g. `generic-array`'s `GenericArray<u8, U32>`, #3162)
                // declines the shortcut and lets the drop walk consult `inst_needs_drop` /
                // `drop_args` (while real `MOST_POSITIONS` overflow still propagates `Form::Bound`).
                CopyAns::NonCopy | CopyAns::InstUnknown => Ok(false),
            },
            |t| self.tys.node(t).ok(),
            |l| self.tys.list(l).ok(),
            |err| match err {
                DropWalkError::Malformed => Refusal { form: Form::Malformed, range: range_of(self.body, e) },
                DropWalkError::UnknownAdt => Refusal { form: Form::UnknownAdt, range: range_of(self.body, e) },
                DropWalkError::Bound => Refusal { form: Form::Bound, range: range_of(self.body, e) },
            },
            |adt, fact| self.coarse_step(Form::DropFactUnread { adt, fact }, e),
        )?;
        if let Some(slot) = inline_slot {
            slot.set((root.0, if ans { 2 } else { 1 }));
        }
        Ok(ans)
    }

    fn is_unit_or_never(&self, t: PTy, e: ExprId) -> Result<bool, Refusal> {
        Ok(match self.node(t, e)? {
            PNode::Never => true,
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => l.len == 0,
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
            | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
            | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => false,
        })
    }

    // ---- locals, places, origins ----

    fn ensure_pinfo(&mut self, p: Place, info: PInfo) {
        let i = crate::index32(p.0);
        if self.pinfo.len() <= i {
            self.pinfo.resize(i + 1, PInfo { start: 0, len: 0, exact: true, deref: 0, union_field: 0, parent: u32::MAX, local: 0 });
        }
        self.pinfo[i] = info;
    }

    /// Per position of `t` (in `npos_d` / `position_variances` pre-order), whether using or
    /// dropping a value of type `t` keeps that origin live:
    /// - `OriginLive::Full`: live on both use and drop.
    /// - `OriginLive::NoDrop`: live on use, not on drop (RFC 1327 / dropck: references, raw
    ///   pointers, fn pointers, Rust unions without Drop, non-dropping fields/args of structural ADTs).
    /// - `OriginLive::None`: kept in `self.origs` for subtyping/calls, but neither use nor drop
    ///   keeps it live (captured lifetimes of an `Opaque` whose item outlives bound excludes them,
    ///   rust-lang/rust#116733).
    fn origin_live_mask(&self, t: TyD, out: &mut ScratchVec<OriginLive, A>, e: ExprId) -> Result<(), Refusal> {
        out.clear();
        let n = self.npos_d(t, e)?;
        if n == 0 {
            return Ok(());
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum DropMode {
            /// Behind `&`/`&mut`/`*const`/`fn(..)` or a non-dropping field: no drop runs.
            None,
            /// Structural drop glue or `#[may_dangle]` `Drop` parameter: only inner `Drop` impls
            /// keep origins live; references and by-ref closure captures are `OriginLive::NoDrop`.
            Glue,
            /// Inside a non-`#[may_dangle]` parameter of a `Drop` impl (e.g. `BufWriter<W>`):
            /// `Drop::drop` may dereference any lifetime inside `W`, so every origin is `Full`.
            Strict,
        }
        enum Step {
            Ty(PTy, DropMode),
            Pos(OriginLive),
        }
        let mut todo: SmallStack<Step, 16, A> = SmallStack::new_in(self.alloc);
        if t.wrap.is_some() {
            // A reference itself never runs a destructor on its referent, while inner opaques
            // still respect their item outlives bounds.
            todo.push(Step::Ty(t.ty, DropMode::None));
            todo.push(Step::Pos(OriginLive::NoDrop));
        } else {
            todo.push(Step::Ty(t.ty, DropMode::Glue));
        }
        let mut steps = 0u32;
        while let Some(step) = todo.pop() {
            steps += 1;
            if steps > MOST_POSITIONS || out.len() > crate::index32(MOST_POSITIONS) {
                return self.refuse(Form::Bound, e);
            }
            let (ty, mode) = match step {
                Step::Pos(m) => {
                    out.push(m);
                    continue;
                }
                Step::Ty(ty, mode) => (ty, mode),
            };
            let live = match mode {
                DropMode::None => OriginLive::NoDrop,
                DropMode::Glue | DropMode::Strict => OriginLive::Full,
            };
            match self.node(ty, e)? {
                PNode::Ref(_, i) | PNode::OutRef(i) => {
                    if mode == DropMode::Strict {
                        todo.push(Step::Ty(i, DropMode::Strict));
                        todo.push(Step::Pos(OriginLive::Full));
                    } else {
                        todo.push(Step::Ty(i, DropMode::None));
                        todo.push(Step::Pos(OriginLive::NoDrop));
                    }
                }
                PNode::Ptr(_, i) => {
                    todo.push(Step::Ty(i, if mode == DropMode::Strict { DropMode::Strict } else { DropMode::None }));
                }
                PNode::FnPtr(l, _) => {
                    let next = if mode == DropMode::Strict { DropMode::Strict } else { DropMode::None };
                    let xs = self.list(l, e)?;
                    for &x in xs.iter().rev() {
                        todo.push(Step::Ty(x, next));
                    }
                }
                PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => todo.push(Step::Ty(i, mode)),
                // A structural value union drops its active member, just as
                // pty_needs_drop_noting walks all possible member types.
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                    for &x in self.list(l, e)?.iter().rev() {
                        todo.push(Step::Ty(x, mode));
                    }
                }
                PNode::Adt(k, l) => {
                    let af = self.adt_facts(k, e)?;
                    let args = self.list(l, e)?;
                    if af.lifetimes > MOST_POSITIONS - steps {
                        return self.refuse(Form::Bound, e);
                    }
                    if mode == DropMode::Strict {
                        for &x in args.iter().rev() {
                            todo.push(Step::Ty(x, DropMode::Strict));
                        }
                        for _ in 0..af.lifetimes {
                            todo.push(Step::Pos(OriginLive::Full));
                        }
                    } else if mode == DropMode::None || (!af.drop_impl && (af.union || (af.needs_drop && !self.inst_drops(ty, k, e)))) {
                        // A Rust union has no field glue, but its own Drop
                        // implementation may still observe the union's borrows.
                        for &x in args.iter().rev() {
                            todo.push(Step::Ty(x, DropMode::None));
                        }
                        for _ in 0..af.lifetimes {
                            todo.push(Step::Pos(OriginLive::NoDrop));
                        }
                    } else if af.drop_impl || af.needs_drop {
                        // Not read: every argument strict but a `Box`'s `#[may_dangle] T`
                        // (the stricter reading), noted (`Form::DropFactUnread`).
                        let strict = self.drop_row(self.facts.drop_strict(k), args.len(), k, DropFact::Strict, e)?;
                        if strict.is_none() && !args.is_empty() {
                            self.coarse_step(Form::DropFactUnread { adt: k, fact: DropFact::Strict }, e);
                        }
                        for (j, &x) in args.iter().enumerate().rev() {
                            // The row's length is the arguments' (`drop_row`).
                            let is_strict = match strict {
                                Some(s) => s.get(j).copied().unwrap_or(true),
                                None => !(af.is_box && j == 0),
                            };
                            todo.push(Step::Ty(x, if is_strict { DropMode::Strict } else { DropMode::Glue }));
                        }
                        let lts = usize::try_from(af.lifetimes).map_err(|cause| {
                            Refusal::failure(k, range_of(self.body, e), LowerCause::DropLifetimes { count: af.lifetimes, cause })
                        })?;
                        let drop_lts = self.drop_row(self.facts.drop_lifetimes(k), lts, k, DropFact::Lifetimes, e)?;
                        // A `Drop` impl's lifetimes are each observed (RFC 1327) unless
                        // `#[may_dangle]`, which the answerer does not read on lifetimes; for
                        // structural glue an unread row is the stricter reading, noted.
                        if drop_lts.is_none() && lts > 0 && !af.drop_impl {
                            self.coarse_step(Form::DropFactUnread { adt: k, fact: DropFact::Lifetimes }, e);
                        }
                        for j in (0..lts).rev() {
                            let live_lt = match drop_lts {
                                // The row's length is the lifetimes' (`drop_row`).
                                Some(d) => d.get(j).copied().unwrap_or(true),
                                None => true,
                            };
                            todo.push(Step::Pos(if live_lt { OriginLive::Full } else { OriginLive::NoDrop }));
                        }
                    } else {
                        let drop_args = self.drop_row(self.facts.drop_args(k), args.len(), k, DropFact::Args, e)?;
                        let strict = self.drop_row(self.facts.drop_strict(k), args.len(), k, DropFact::Strict, e)?;
                        for (j, &x) in args.iter().enumerate().rev() {
                            // Rows' lengths are the arguments' (`drop_row`). Not read: the
                            // argument dropped, and strict (the stricter readings), noted.
                            let arg_drops = match drop_args {
                                Some(d) => d.get(j).copied().unwrap_or(true),
                                None => {
                                    self.coarse_step(Form::DropFactUnread { adt: k, fact: DropFact::Args }, e);
                                    true
                                }
                            };
                            let arg_strict = arg_drops
                                && match strict {
                                    Some(s) => s.get(j).copied().unwrap_or(true),
                                    None => {
                                        self.coarse_step(Form::DropFactUnread { adt: k, fact: DropFact::Strict }, e);
                                        true
                                    }
                                };
                            let next = if !arg_drops {
                                DropMode::None
                            } else if arg_strict {
                                DropMode::Strict
                            } else {
                                DropMode::Glue
                            };
                            todo.push(Step::Ty(x, next));
                        }
                        for _ in 0..af.lifetimes {
                            todo.push(Step::Pos(OriginLive::NoDrop));
                        }
                    }
                }
                PNode::Opaque(k, l) if R::ONE => {
                    if let Ok(caps) = self.facts.regions().opaque_captures(k) {
                        if caps > MOST_POSITIONS - steps {
                            return self.refuse(Form::Bound, e);
                        }
                        let ol = self.opaque_live(k);
                        let args = self.list(l, e)?;
                        for &x in args.iter().rev() {
                            todo.push(Step::Ty(x, mode));
                        }
                        for j in (0..caps).rev() {
                            let m = match ol {
                                OpaqueLive::Nothing => OriginLive::None,
                                OpaqueLive::Only(Region::Param(p)) if p < caps => {
                                    if j == p { live } else { OriginLive::None }
                                }
                                OpaqueLive::Only(_) | OpaqueLive::Captures => live,
                            };
                            todo.push(Step::Pos(m));
                        }
                    } else {
                        let cnt = self.npos(ty, e)?;
                        for _ in 0..cnt {
                            out.push(live);
                        }
                    }
                }
                PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                    let Some(&ce) = self.ck.closures.column::<0>().get(usize::try_from(ordinal).unwrap_or(usize::MAX)) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    // Matches `npos` and `closure_value` pre-order: capture fields first, then
                    // owner-bound signature positions. Under `DropMode::Strict` (non-`#[may_dangle]`
                    // `Drop` impl), every origin is `Full`; under `DropMode::Glue`, only by-value
                    // captures drop; reference captures and signature slots are `OriginLive::NoDrop`.
                    let nsig = self.owner_sig_count(usize::try_from(ordinal).unwrap_or(usize::MAX), e)?;
                    if nsig > MOST_POSITIONS - steps { return self.refuse(Form::Bound, e) }
                    let sig_live = if mode == DropMode::Strict { OriginLive::Full } else { OriginLive::NoDrop };
                    for _ in 0..nsig {
                        todo.push(Step::Pos(sig_live));
                    }
                    let mut fields: ScratchVec<blaze_typeck::EnvField, A> = ScratchVec::new_in(self.alloc);
                    for f in grain::capture_fields(self.ck, ce) {
                        fields.push(f);
                    }
                    for f in fields.iter().rev() {
                        let Some(ft) = f.place_ty(self.ck) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        match f.how {
                            blaze_typeck::CaptureKind::ByValue => todo.push(Step::Ty(ft, mode)),
                            blaze_typeck::CaptureKind::ByRef | blaze_typeck::CaptureKind::ByMutRef => {
                                if mode == DropMode::Strict {
                                    todo.push(Step::Ty(ft, DropMode::Strict));
                                    todo.push(Step::Pos(OriginLive::Full));
                                } else {
                                    todo.push(Step::Ty(ft, DropMode::None));
                                    todo.push(Step::Pos(OriginLive::NoDrop));
                                }
                            }
                        }
                    }
                }
                PNode::Dynamic(_) | PNode::Opaque(..) | PNode::Alias { .. } | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::FnDef(..) => {
                    let cnt = self.npos(ty, e)?;
                    for _ in 0..cnt {
                        out.push(live);
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Param(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                | PNode::Foreign(..) => {}
            }
        }
        if out.len() != crate::index32(n) {
            out.clear();
            for _ in 0..n {
                out.push(OriginLive::Full);
            }
        }
        Ok(())
    }

    /// A new local of type `t`, each of its positions a fresh origin (a placeholder for the
    /// signature's).
    fn new_local_with(&mut self, t: TyD, placeholder: bool, at: Option<Local>, e: ExprId) -> Result<Local, Refusal> {
        let l = match at {
            Some(l) => l,
            None => self.b.add_local(),
        };
        let n = self.npos_d(t, e)?;
        let mut live_mask = core::mem::replace(&mut self.live_mask_scratch, ScratchVec::new_in(self.alloc));
        let mask_res = if n > 0 {
            self.origin_live_mask(t, &mut live_mask, e)
        } else {
            Ok(())
        };
        if let Err(err) = mask_res {
            self.live_mask_scratch = live_mask;
            return Err(err);
        }
        let start = self.origin_start(n, e)?;
        for k in 0..crate::index32(n) {
            let o = self.b.origin(placeholder);
            self.push_local_origin(l, o, &live_mask, k);
        }
        self.live_mask_scratch = live_mask;
        let identity = match at {
            Some(Local(0)) => Identity::Return,
            Some(a) => Identity::Arg(a.0),
            None => Identity::Temp(e, Role::Value),
        };
        self.set_local(l, t, start, n, identity);
        Ok(l)
    }

    /// Names local `l` in the table of identities (identity.rs; `LoweredAsync::identity`).
    /// Rows not yet named hold `Return` until their `set_local` names them.
    fn name_local(&mut self, l: Local, id: Identity) {
        let i = crate::index32(l.0);
        if self.identity.len() <= i {
            self.identity.resize(i + 1, Identity::Return);
        }
        self.identity[i] = id;
    }

    // DropWith traces region pins through argument identities even when a
    // declared signature supplies the origins instead of new_local_with.
    fn set_local(&mut self, l: Local, t: TyD, start: u32, n: u32, identity: Identity) {
        self.name_local(l, identity);
        let i = crate::index32(l.0);
        if self.local_ty.len() <= i {
            self.local_ty.resize(i + 1, t);
            self.local_origs.resize(i + 1, (0, 0));
        }
        self.local_ty[i] = t;
        self.local_origs[i] = (start, n);
        let p = self.b.local(l.0);
        if let Some(h) = self.lin.as_mut() {
            h.place_ty(p, t.wrap.is_none().then_some(t.ty));
        }
        self.ensure_pinfo(p, PInfo { start, len: n, exact: true, deref: 0, union_field: 0, parent: u32::MAX, local: l.0 });
    }

    fn temp(&mut self, t: TyD, e: ExprId) -> Result<Local, Refusal> {
        let l = self.new_local_with(t, false, None, e)?;
        self.b.stmt(StmtKind::StorageLive(l), self.span(e));
        self.temps.push(l);
        Ok(l)
    }

    fn place_of(&self, l: Local) -> Place {
        self.b.local(l.0)
    }

    fn info(&self, p: Place) -> PInfo {
        self.pinfo[crate::index32(p.0)]
    }

    /// Compute the prefix sums once, including an ADT's leading lifetime slots.
    fn index_child_slots(&mut self, ty: PTy, children: List, first: u32, len: u32, e: ExprId) -> Result<(), Refusal> {
        if !self.child_slots.contains_key(&ty) {
            let mut at = first;
            let mut slots = ScratchVec::new_in(self.alloc);
            for &child in self.list(children, e)? {
                let n = self.npos(child, e)?;
                slots.push((at, n));
                let Some(end) = at.checked_add(n) else { return self.refuse(Form::Bound, e) };
                at = end;
            }
            if at != len {
                return self.refuse(Form::Malformed, e);
            }
            self.child_slots.insert(ty, slots);
        }
        Ok(())
    }

    /// `parent` projected by `proj`, whose type is `child`; `parent_ty` says which positions it has.
    fn project(&mut self, parent: Place, parent_ty: TyD, proj: Proj, child: TyD, drop_type: bool, e: ExprId) -> Result<Place, Refusal> {
        let mark = if drop_type { blaze_flow::flow::PlaceMark::DropField } else { blaze_flow::flow::PlaceMark::None };
        self.project_mark(parent, parent_ty, proj, child, mark, e)
    }

    /// As [`Self::project`], the new place marked `mark` (blaze-flow `PlaceMark`: a field of a
    /// `Drop` type, an element of an unsized `[T]`, a deref of `&T` / raw pointer).
    fn project_mark(&mut self, parent: Place, parent_ty: TyD, proj: Proj, child: TyD, mark: blaze_flow::flow::PlaceMark, e: ExprId) -> Result<Place, Refusal> {
        let mark = if proj == Proj::Deref && mark == blaze_flow::flow::PlaceMark::None {
            let shared_or_ptr = match parent_ty.wrap {
                Some(Mutbl::Not) => true,
                Some(Mutbl::Mut) => false,
                None => matches!(self.node(parent_ty.ty, e)?, PNode::Ref(Mutbl::Not, _) | PNode::Ptr(..)),
            };
            if shared_or_ptr { blaze_flow::flow::PlaceMark::SharedDeref } else { mark }
        } else {
            mark
        };
        let p = self.b.project_in(parent, proj, mark);
        if let Some(h) = self.lin.as_mut() {
            h.place_ty(p, child.wrap.is_none().then_some(child.ty));
        }
        let pi = self.info(parent);
        let mut union_field = 0;
        if parent_ty.wrap.is_none() {
            if let (Proj::Subslice { from, to, from_end: false }, PNode::Adt(k, _)) = (proj, self.node(parent_ty.ty, e)?) {
                if from == to {
                    let f = self.adt_facts(k, e)?;
                    if f.union {
                        union_field = if f.drop_impl { 2 } else { 1 };
                    }
                }
            }
        }
        let mut info = PInfo { start: pi.start, len: pi.len, exact: false, deref: 0, union_field, parent: parent.0, local: pi.local };
        if pi.exact {
            match (proj, parent_ty.wrap) {
                (Proj::Deref, Some(m)) => {
                    let Some(len) = pi.len.checked_sub(1) else { return self.refuse(Form::Malformed, e) };
                    info = PInfo { start: pi.start + 1, len, exact: true, deref: if m == Mutbl::Mut { 2 } else { 1 }, ..info };
                }
                (_, Some(_)) => return self.refuse(Form::Malformed, e),
                (_, None) => match (proj, self.node(parent_ty.ty, e)?) {
                    (Proj::Deref, PNode::Ref(m, _)) => {
                        let len = self.npos_d(child, e)?;
                        if len >= pi.len { return self.refuse(Form::Malformed, e) }
                        info = PInfo { start: pi.start + 1, len, exact: true, deref: if m == Mutbl::Mut { 2 } else { 1 }, ..info };
                    }
                    (Proj::Deref, PNode::OutRef(_)) => {
                        let len = self.npos_d(child, e)?;
                        if len >= pi.len { return self.refuse(Form::Malformed, e) }
                        info = PInfo { start: pi.start + 1, len, exact: true, deref: 2, ..info };
                    }
                    (Proj::Deref, PNode::Ptr(..)) => {
                        let len = self.npos_d(child, e)?;
                        if len > pi.len { return self.refuse(Form::Malformed, e) }
                        info = PInfo { start: pi.start, len, exact: len == pi.len, deref: 3, ..info };
                    }
                    (Proj::DerefBox, _) | (Proj::Index, _) => {
                        let len = self.npos_d(child, e)?;
                        if len > pi.len { return self.refuse(Form::Malformed, e) }
                        info = PInfo { start: pi.start, len, exact: true, ..info };
                    }
                    (Proj::ConstantIndex { .. } | Proj::Subslice { .. }, PNode::Array(..) | PNode::Slice(_)) => {
                        let len = self.npos_d(child, e)?;
                        if len > pi.len { return self.refuse(Form::Malformed, e) }
                        info = PInfo { start: pi.start, len, exact: len == pi.len, ..info };
                    }
                    (Proj::Field(i), PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l)) => {
                        self.index_child_slots(parent_ty.ty, l, 0, pi.len, e)?;
                        let Some(&(off, width)) = self.child_slots.get(&parent_ty.ty).and_then(|row| row.get(crate::index32(i))) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        let len = self.npos_d(child, e)?;
                        if len != width || off.checked_add(len).map_or(true, |end| end > pi.len) {
                            return self.refuse(Form::Malformed, e);
                        }
                        info = PInfo { start: pi.start + off, len, exact: true, ..info };
                    }
                    // A variant of the value is the value: the same type, the same positions.
                    (Proj::Downcast(_), PNode::Adt(..)) => {
                        info = PInfo { start: pi.start, len: pi.len, exact: true, ..info };
                    }
                    // A field of a struct, or of an enum's variant (its parent the downcast),
                    // is exactly the positions its declared type names (`Facts::field_regions`).
                    // Coarse (all of the ADT's), `self.held.push(..)` with `self: &mut
                    // Buffered<'f, 'a>` and `held: Bytes<'a>` tied the loan to `'f` too.
                    (Proj::Field(i), PNode::Adt(k, _)) => {
                        let variant = if let Some(Proj::Downcast(v)) = self.b.proj_of(parent) {
                            Some(v)
                        } else {
                            (!self.adt_facts(k, e)?.is_enum).then_some(0)
                        };
                        if let Some(variant) = variant {
                            if let Some((start, len)) = self.field_slot(pi, parent_ty.ty, variant, i, child, e)? {
                                info = PInfo { start, len, exact: true, ..info };
                            }
                        }
                    }
                    // A field of a `union` (`Proj::Subslice { from: i, to: i, from_end: false }`
                    // so distinct union fields overlap in `blaze-flow::loans::overlap` while
                    // distinct subfields of the same union field stay disjoint): exact origins
                    // come from `Facts::field_regions`, or 0 when the field type carries none.
                    (Proj::Subslice { from: i, to, from_end: false }, PNode::Adt(..)) if union_field != 0 && to == i => {
                        if let Some((start, len)) = self.field_slot(pi, parent_ty.ty, 0, i, child, e)? {
                            info = PInfo { start, len, exact: true, ..info };
                        } else if self.npos_d(child, e)? == 0 {
                            info = PInfo { start: pi.start, len: 0, exact: true, ..info };
                        }
                    }
                    (Proj::Deref | Proj::Field(_) | Proj::Fields(_) | Proj::Downcast(_)
                    | Proj::ConstantIndex { .. } | Proj::Subslice { .. }, _) => {}
                },
            }
        } else if proj == Proj::Deref {
            // A deref below an ADT's field (a peeled pattern's `*(opt as Some).0`): a `&mut`
            // there is a mutable deref, so a reborrow through it walks on to the prefixes above
            // and takes their references' regions too (RFC 2094, "Reborrow constraints": the
            // walk stops after a deref of a shared reference only). Taken as shared, the walk
            // stopped here and dropped `'a: 'r` for `&'r mut *(*s).f` with `s: &'a mut W`.
            let node = self.node(parent_ty.ty, e)?;
            let mutable = match parent_ty.wrap {
                Some(m) => m == Mutbl::Mut,
                None => matches!(node, PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_)),
            };
            info.deref = if mutable { 2 } else { 1 };
        }
        // Under the slot grain (`RegionSlots`), any projected place whose type carries zero region
        // slots (e.g. an associated-type field `self.len: O::Len` or `self.remaining: F::Bits`
        // whose declared `PNode::Alias` has no `field_regions` row, or a zero-slot subfield under
        // an inexact parent) has an exact empty slot slice. Its `parent`, `deref`, `union_field`,
        // and `local` remain intact so reborrow and loan walks through enclosing places stay
        // exact, while any type-parameter outlives on `child` (such as `O::Len: 'static`) is
        // checked via `Owner::param` in `blaze-borrow`.
        if !info.exact && <R::Grain as grain::Grain>::SLOTS && self.npos_d(child, e)? == 0 {
            info.len = 0;
            info.exact = true;
        }
        let _range = self.origin_range(info.start, crate::index32(info.len), e)?;
        self.ensure_pinfo(p, info);
        Ok(p)
    }

    /// Both projection and a guard's conditional Copy check see the field's
    /// declared binder. Keep one rigid placeholder per variable in this row.
    fn field_bound(&mut self, bound: &mut BTreeMap<u32, Origin, A>, var: u32) -> Origin {
        *bound.entry(var).or_insert_with(|| {
            let ph = self.hidden_placeholder();
            self.field_binders.push(ph);
            ph
        })
    }

    /// The positions of field `field` of `variant` of a value whose positions are `of` (exact)
    /// and whose type is the ADT `adt_ty`, laid out as the field's own type `field_ty` counts
    /// them: a new stretch of `origs` holding, per [`FieldRegion`], the value's origin of that
    /// lifetime parameter, the body's `'static`, or each of that type argument's origins.
    /// `(start, len)` of the stretch; `None` when [`Facts::field_regions`] gives no row (the
    /// caller keeps its coarse form). The field's positions ARE the value's (the field's type
    /// is its declared type at the value's arguments), so a loan into one reaches exactly the
    /// value's positions that type names, and a write of the field relates into them.
    fn field_slot(&mut self, of: PInfo, adt_ty: PTy, variant: u32, field: u32, field_ty: TyD, e: ExprId) -> Result<Option<(u32, u32)>, Refusal> {
        // Region-erased witness lowering (`Erased`: `!R::RELATES`, `Positions` grain) never relates
        // origins and counts in `Positions`, whereas `field_regions` is laid in `RegionSlots`.
        if !R::RELATES || !<R::Grain as grain::Grain>::SLOTS || !of.exact {
            return Ok(None);
        }
        let PNode::Adt(k, l) = self.node(adt_ty, e)? else { return Ok(None) };
        let facts: &'b F = self.facts;
        let unaligned = Form::FieldRegionsUnaligned { adt: k };
        // Some providers only file the full column. Preserve each binder's
        // identity there too: normalizing an invariant field against an erased
        // place cannot recover a bound variable from its slot count.
        let mut expanded = ScratchVec::new_in(self.alloc);
        let regions = if let Some(row) = facts.field_regions(k, variant, field) {
            row
        } else if let Ok(col) = facts.regions().field(k, variant, field) {
            if !col.as_slice().iter().any(|r| matches!(r, Region::Late { .. })) {
                return self.field_slot_via_borrow(of, k, l, variant, field, field_ty, e);
            }
            if col.as_slice().len() > crate::index32(MOST_POSITIONS) {
                return self.refuse(Form::Bound, e);
            }
            // Walk the declaration before substitution. A parameter consumes
            // no declared slots but can contribute many actual positions.
            let tys = facts.region_tys().unwrap_or(self.tys);
            let arity = one_call::FactsArity { facts };
            let mut stack = ScratchVec::new_in(self.alloc);
            let mut vars = BTreeMap::new_in(self.alloc);
            let mut next = 0u32;
            let mut needs_relation = false;
            let mut has_pointer = false;
            if let Err(form) = param_outlives::walk_column(tys, &arity, col.ty(), col.as_slice(), (), &mut stack, |node, own, ()| {
                has_pointer |= matches!(node, PNode::FnPtr(..));
                needs_relation |= matches!(node, PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(_));
                if let PNode::Param(i) = node {
                    expanded.push(FieldRegion::Arg(i));
                }
                for &r in own {
                    expanded.push(match r {
                        Region::Static => FieldRegion::Static,
                        Region::Param(i) => FieldRegion::Lifetime(i),
                        late @ Region::Late { .. } => {
                            // At most one entry per declared slot, bounded above.
                            FieldRegion::Bound(*vars.entry(late).or_insert_with(|| {
                                let id = next;
                                next += 1;
                                id
                            }))
                        }
                    });
                }
            }) {
                return self.refuse(form, e);
            }
            if needs_relation || !has_pointer {
                // A projection can reorder or discard slots even when its
                // normalized type happens to have exactly the same arity.
                return match self.field_slot_via_borrow(of, k, l, variant, field, field_ty, e)? {
                    None if has_pointer => self.refuse(unaligned, e),
                    None => Ok(None),
                    Some(row) => Ok(Some(row)),
                };
            }
            if field_ty.wrap.is_some() {
                return self.refuse(unaligned, e);
            }
            &expanded[..]
        } else {
            return self.field_slot_via_borrow(of, k, l, variant, field, field_ty, e);
        };
        let lifetimes = self.adt_facts(k, e)?.lifetimes;
        self.index_child_slots(adt_ty, l, lifetimes, of.len, e)?;
        if lifetimes > of.len || of.start.checked_add(of.len).map_or(true, |end| crate::index32(end) > self.origs.len()) {
            return self.refuse(unaligned, e);
        }
        let want = self.npos_d(field_ty, e)?;
        let start = self.origin_start(want, e)?;
        let mut bound = blaze_own::BTreeMap::new_in(self.alloc);
        for &r in regions {
            if self.origs.len() - crate::index32(start) > crate::index32(MOST_POSITIONS) {
                return self.refuse(Form::Bound, e);
            }
            match r {
                FieldRegion::Lifetime(i) if i < lifetimes => {
                    let o = self.origs[crate::index32(of.start + i)];
                    self.origs.push(o);
                }
                FieldRegion::Static => {
                    let o = self.universal(Region::Static);
                    self.origs.push(o);
                }
                FieldRegion::Arg(i) => {
                    let Some(&(off, n)) = self.child_slots.get(&adt_ty).and_then(|row| row.get(crate::index32(i))) else {
                        return self.refuse(unaligned, e);
                    };
                    if off.checked_add(n).map_or(true, |end| end > of.len) {
                        return self.refuse(unaligned, e);
                    }
                    for j in 0..n {
                        let o = self.origs[crate::index32(of.start + off + j)];
                        self.origs.push(o);
                    }
                }
                // Writes (including struct literals) must work at every instance
                // of the field's binder. Only a read may choose an instance.
                FieldRegion::Bound(v) => {
                    let o = self.field_bound(&mut bound, v);
                    self.origs.push(o);
                }
                FieldRegion::Lifetime(_) => return self.refuse(unaligned, e),
            }
        }
        if self.origs.len() - crate::index32(start) != crate::index32(want) {
            return self.refuse(unaligned, e);
        }
        Ok(Some((start, want)))
    }

    fn origins(&self, p: Place) -> &[Origin] {
        let i = self.info(p);
        &self.origs[crate::index32(i.start)..crate::index32(i.start + i.len)]
    }

    /// Every origin of `places` made equal through one new origin: a superset of any relation a
    /// signature or an aggregate's type could state among them.
    fn unify(&mut self, places: &[Place]) {
        let mut any = false;
        for &p in places {
            any |= self.info(p).len > 0;
        }
        if !any {
            return;
        }
        let hub = self.b.origin(false);
        for &p in places {
            let i = self.info(p);
            for k in i.start..i.start + i.len {
                let o = self.origs[crate::index32(k)];
                self.b.subset(o, hub);
                self.b.subset(hub, o);
            }
        }
    }

    /// A call whose signature is not known: every position of its operands and its destination
    /// made equal through one origin (a superset of any signature's relations among them),
    /// except the first position of an operand that is itself a reference, which only flows
    /// in. The callee holds that reference by value: its lifetime is covariant there, and
    /// nothing the callee writes can put a loan into it (RFC 2094, "Subtyping": `&'a T` is
    /// covariant in `'a`). What this cannot state is a callee that demands `'static`: a callee
    /// whose head is known and writes lifetimes is refused before it comes here.
    fn unify_call(&mut self, vs: &[Val], dest: Place, e: ExprId) -> Result<(), Refusal> {
        let mut any = self.info(dest).len > 0;
        for v in vs {
            if let At::Place(p) = v.at {
                any |= self.info(p).len > 0;
            }
        }
        if !any {
            return Ok(());
        }
        let hub = self.b.origin(false);
        for i in 0..=vs.len() {
            let (p, one_way) = if i < vs.len() {
                let v = vs[i];
                let At::Place(p) = v.at else { continue };
                let top_ref = v.ty.wrap.is_some() || matches!(self.node(v.ty.ty, e)?, PNode::Ref(..));
                (p, top_ref && self.info(p).exact && self.plant != Plant::HubBothWays)
            } else {
                (dest, false)
            };
            let s = self.info(p);
            for k in s.start..s.start + s.len {
                let o = self.origs[crate::index32(k)];
                self.b.subset(o, hub);
                if !(one_way && k == s.start) {
                    self.b.subset(hub, o);
                }
            }
        }
        Ok(())
    }

    fn with_variances<T>(
        &mut self,
        t: TyD,
        e: ExprId,
        f: impl FnOnce(&mut Self, &mut ScratchVec<Variance, A>) -> Result<T, Refusal>,
    ) -> Result<T, Refusal> {
        let mut vs = core::mem::replace(&mut self.variances_scratch, ScratchVec::new_in(self.alloc));
        let res = match self.position_variances(t, &mut vs, e) {
            Ok(()) => f(self, &mut vs),
            Err(err) => Err(err),
        };
        self.variances_scratch = vs;
        res
    }

    /// Open a source field once per read. Repeated occurrences of one variable
    /// must still agree, e.g. the input and output of `for<'a> fn(&'a T) -> &'a T`.
    /// A mutable borrow uses `relate_by` directly so a write through the reference
    /// is checked against the rigid storage type too.
    fn relate_read_by(&mut self, src: u32, dst: u32, vs: &[Variance], e: ExprId) -> Result<(), Refusal> {
        if self.field_binders.is_empty() || !self.facts.fn_binders() {
            return self.relate_by(src, dst, vs, e);
        }
        let source = self.origin_range(src, vs.len(), e)?;
        let target = self.origin_range(dst, vs.len(), e)?;
        let mut instances = BTreeMap::new_in(self.alloc);
        // An invariant path (e.g. a raw mutable address) can write back.
        // Pin the entire variable, even if another occurrence is covariant.
        for (k, &v) in vs.iter().enumerate() {
            let o = self.origs[source.start + k];
            if v == Variance::In && self.field_binders.binary_search(&o).is_ok() {
                instances.insert(o, o);
            }
        }
        for (k, &v) in vs.iter().enumerate() {
            let mut from = self.origs[source.start + k];
            if self.field_binders.binary_search(&from).is_ok() {
                from = *instances.entry(from).or_insert_with(|| self.b.origin(false));
            }
            self.relate_one(from, self.origs[target.start + k], v);
        }
        Ok(())
    }

    // Relative paths survive whole-value moves, even for zero-slot siblings.
    fn env_path(&self, mut p: Place) -> Vec<Proj, A> {
        let mut path = Vec::new_in(self.alloc);
        while let Some(proj) = self.b.proj_of(p) {
            match proj {
                Proj::Field(_) | Proj::Deref | Proj::DerefBox => path.push(proj),
                Proj::Index | Proj::ConstantIndex { .. } => path.push(Proj::Index),
                Proj::Fields(_) | Proj::Downcast(_) | Proj::Subslice { .. } => {}
            }
            p = Place(self.info(p).parent);
        }
        path.reverse();
        path
    }

    fn value_envs(&self, p: Place) -> impl Iterator<Item = (&CallableEnv<A>, &[Proj])> + '_ {
        let rows = self.callable_envs.get(&self.info(p).local);
        let path = rows.map(|_| self.env_path(p));
        rows.into_iter().flat_map(|v| v.iter()).filter_map(move |env| {
            let rest = env.path.strip_prefix(path.as_ref()?.as_slice())?;
            Some((env, rest))
        })
    }

    fn owns_non_copy_env(&self, p: Place) -> bool {
        self.value_envs(p).any(|(env, rest)| env.non_copy && !rest.contains(&Proj::Deref))
    }

    fn add_env(&mut self, local: u32, path: Vec<Proj, A>, invoke: blaze_typeck::ClosureKind, non_copy: bool) -> Origin {
        // A returned callable has no declared environment lifetime.
        let origin = if local == 0 { self.universal(Region::Static) } else { self.b.origin(false) };
        self.b.mentions_no_drop(local, origin);
        let alloc = self.alloc;
        self.callable_envs.entry(local).or_insert_with(|| Vec::new_in(alloc))
            .push(CallableEnv { path, origin, invoke, non_copy });
        origin
    }

    fn transfer_callable_env(&mut self, src: Place, dst: Place, transfer: EnvTransfer) {
        if !self.callable_envs.contains_key(&self.info(src).local) {
            return;
        }
        let local = self.info(dst).local;
        let mut prefix = self.env_path(dst);
        match transfer {
            EnvTransfer::Field(step) => prefix.push(step),
            EnvTransfer::Borrow(_) => prefix.push(Proj::Deref),
            EnvTransfer::Value | EnvTransfer::CallResult => {}
        }
        let mut pending = Vec::new_in(self.alloc);
        for (env, rest) in self.value_envs(src) {
            let mut path = prefix.clone();
            if !matches!(transfer, EnvTransfer::CallResult) {
                path.extend_from_slice(rest);
            }
            pending.push((path, env.origin, env.invoke, env.non_copy));
        }
        for (path, origin, invoke, non_copy) in pending {
            let target = self.add_env(local, path, invoke, non_copy);
            self.b.subset(origin, target);
            if let EnvTransfer::Borrow(o) = transfer {
                self.b.subset(origin, o);
            }
        }
    }

    // Keep each incoming origin at a join. A write in one arm must not
    // erase the other arm's captures.
    fn env_edge(&mut self, target: Block) {
        let Some(state) = self.incoming_envs.get_mut(&target) else {
            self.incoming_envs.insert(target, self.callable_envs.clone());
            return;
        };
        for (&local, rows) in self.callable_envs.iter() {
            let alloc = self.alloc;
            let incoming = state.entry(local).or_insert_with(|| Vec::new_in(alloc));
            for row in rows.iter() {
                if !incoming.iter().any(|old| old.origin == row.origin && old.path.as_slice() == row.path.as_slice()
                    && old.invoke == row.invoke && old.non_copy == row.non_copy)
                {
                    incoming.push(row.clone());
                }
            }
        }
    }

    // The loop head has already been lowered. A newly captured environment
    // reaching it would require revisiting the earlier Copy and invocation
    // decisions. Refuse that case instead of silently dropping the back edge.
    fn loop_back(&mut self, head: Block, outer_locals: usize, e: ExprId) -> Result<(), Refusal> {
        let Some(entry) = self.incoming_envs.get(&head) else { return self.refuse(Form::Malformed, e) };
        for (&local, rows) in self.callable_envs.iter() {
            if crate::index32(local) < outer_locals && rows.iter().any(|row| {
                !entry.get(&local).is_some_and(|old| old.iter().any(|prior| prior.origin == row.origin))
            }) {
                return self.refuse(Form::CalleeValueUnknown, e);
            }
        }
        self.b.goto(head, self.span(e));
        Ok(())
    }

    fn switch_with_envs(&mut self, p: Place, targets: &[Block], span: Span) -> blaze_flow::flow::Stmt {
        for &target in targets {
            self.env_edge(target);
        }
        self.b.switch(p, targets, span)
    }

    fn goto_with_envs(&mut self, target: Block, span: Span) -> blaze_flow::flow::Stmt {
        self.env_edge(target);
        self.b.goto(target, span)
    }

    fn start_with_envs(&mut self, block: Block) {
        if let Some(state) = self.incoming_envs.remove(&block) {
            self.callable_envs = state;
        }
        self.b.start(block);
    }

    /// `dst = src` relates `src`'s type to `dst`'s at the statement just added: position by
    /// position when both are exact, each by its variance in `dst`'s type (variance.rs: the
    /// Reference's "Subtyping and Variance"; an unknown one invariant: more relations refuse
    /// more, never less); else all made equal.
    fn relate(&mut self, src: Place, dst: Place, dst_ty: TyD, e: ExprId) -> Result<(), Refusal> {
        let (s, d) = (self.info(src), self.info(dst));
        if src != dst {
            if self.value_envs(src).next().is_some() && self.env_path(dst).contains(&Proj::Deref) {
                return self.refuse(Form::CalleeValueUnknown, e);
            }
            self.transfer_callable_env(src, dst, EnvTransfer::Value);
        }
        if s.len == 0 || d.len == 0 || self.plant == Plant::NoRelate {
            return Ok(());
        }
        if s.exact && d.exact && s.len == d.len {
            return self.with_variances(dst_ty, e, |this, vs| {
                if vs.len() != crate::index32(s.len) {
                    return this.refuse(Form::Malformed, e);
                }
                this.relate_read_by(s.start, d.start, vs, e)
            });
        }
        // An `async fn`'s outer body returns its root async block into `Local(0)`'s single
        // `future_region`: each captured lifetime outlives that future region (one way), without
        // equating independent captures or tripping `Unified::ValueInexact`.
        if self.async_body && dst == self.place_of(Local(0)) && s.exact && d.exact && d.len == 1 {
            let range = self.origin_range(s.start, crate::index32(s.len), e)?;
            let Some(&o) = self.origs.get(crate::index32(d.start)) else { return self.refuse(Form::Malformed, e) };
            for &src_o in &self.origs[range] {
                self.b.subset(src_o, o);
            }
            return Ok(());
        }
        if s.len.saturating_add(d.len) > 2 {
            self.coarse_step(Form::Unified { why: Unified::ValueInexact }, e);
        }
        self.unify(&[src, dst]);
        Ok(())
    }

    /// Whether `long: short` is provably known in this flow (`long == short`, `long` is the
    /// universal `'static` placeholder, or `(long, short)` is reachable through `self.b.known_edges()`
    /// and existential-target `self.b.subset_edges()`, never traversing unproven universal-to-universal
    /// subset constraints).
    fn origin_outlives_known(&mut self, long: Origin, short: Origin) -> bool {
        if long == short || self.uni_index.get(&Region::Static) == Some(&long) {
            return true;
        }
        let n = crate::index32(self.b.origins_len());
        if long.index() >= n || short.index() >= n || (self.b.known_edges().is_empty() && self.b.subset_edges().is_empty()) {
            return false;
        }
        self.copy_graph.update(&self.b, &self.uni, &self.inner_bound_origs);
        self.copy_graph.search(&self.b, long, Some(short), None)
    }

    /// A directly bound fn-pointer origin is late even if uses later constrain it.
    fn is_fn_ptr_late_origin(&mut self, o: Origin) -> bool {
        if !self.facts.fn_binders() || o.index() >= crate::index32(self.b.origins_len()) {
            return false;
        }
        if self.b.is_placeholder(o) {
            return self.field_binders.binary_search(&o).is_ok();
        }
        self.copy_graph.update(&self.b, &self.uni, &self.inner_bound_origs);
        self.copy_graph.rows[o.index()].2
            || self.copy_graph.search(&self.b, o, None, self.uni_index.get(&Region::Static).copied())
    }

    /// Verifies that every free-region origin component of `arg_ty` (at flattened offset
    /// `start_off` inside `source`) outlives `target`, skipping higher-ranked `Region::Late`
    /// binder origins inside `PNode::FnPtr` while still requiring free regions (e.g. `'short` in
    /// `fn(&'short u8)`) to outlive `target`, matching rustc's RFC 1214 outlives rules.
    fn arg_origins_outlive_known(
        &mut self,
        arg_ty: PTy,
        start_off: u32,
        source: CopySource<'_>,
        target: Origin,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let mut stack: SmallStack<(PTy, u32, bool), 16, A> = SmallStack::new_in(self.alloc);
        stack.push((arg_ty, start_off, false));
        let mut steps = 0u32;
        while let Some((t, cur_off, in_fn_ptr)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let check_origin = |s: &mut Self, pos: u32| -> bool {
                let Some(origs) = s.copy_origins(source) else { return false };
                let Some(&o) = usize::try_from(pos).ok().and_then(|ix| origs.get(ix)) else {
                    return false;
                };
                if in_fn_ptr && s.is_fn_ptr_late_origin(o) {
                    return true;
                }
                s.origin_outlives_known(o, target)
            };
            let node = self.node(t, e)?;
            match node {
                PNode::Ref(_, inner) => {
                    if !check_origin(self, cur_off) {
                        return Ok(false);
                    }
                    let Some(next) = cur_off.checked_add(1) else {
                        return Ok(false);
                    };
                    stack.push((inner, next, in_fn_ptr));
                }
                PNode::Ptr(_, inner) | PNode::Slice(inner) | PNode::Array(inner, _) | PNode::Pat(inner, _) => {
                    stack.push((inner, cur_off, in_fn_ptr));
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) | PNode::Adt(_, l) => {
                    let own = if let PNode::Adt(k, _) = node { self.adt_facts(k, e)?.lifetimes } else { 0 };
                    for j in 0..own {
                        let Some(pos) = cur_off.checked_add(j) else { return Ok(false) };
                        if !check_origin(self, pos) {
                            return Ok(false);
                        }
                    }
                    let Some(mut offset) = cur_off.checked_add(own) else { return Ok(false) };
                    let bound = in_fn_ptr || matches!(node, PNode::FnPtr(..));
                    for &child in self.list(l, e)? {
                        let n = self.npos(child, e)?;
                        stack.push((child, offset, bound));
                        let Some(next) = offset.checked_add(n) else { return Ok(false) };
                        offset = next;
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::OutRef(..) | PNode::FnDef(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {
                    let n = self.npos(t, e)?;
                    for j in 0..n {
                        let Some(pos) = cur_off.checked_add(j) else {
                            return Ok(false);
                        };
                        if !check_origin(self, pos) {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        Ok(true)
    }

    fn copy_origins<'a>(&'a self, source: CopySource<'a>) -> Option<&'a [Origin]> {
        match source {
            CopySource::Place(p) => {
                let pi = self.info(p);
                if !pi.exact {
                    return None;
                }
                let start = usize::try_from(pi.start).ok()?;
                let end = start.checked_add(usize::try_from(pi.len).ok()?)?;
                self.origs.get(start..end)
            }
            CopySource::Binding(slice) => Some(slice),
            CopySource::Static => None,
        }
    }

    fn check_copy_outlives(
        &mut self,
        adt_ty: PTy,
        adt_off: u32,
        source: CopySource<'_>,
        args: &[PTy],
        offsets: &[u32],
        obs: &[CopyOutlives],
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let promoted = matches!(source, CopySource::Static);
        let adt_npos = if promoted { 0 } else { self.npos(adt_ty, e)? };
        let static_origin = if promoted { Some(self.universal(Region::Static)) } else { None };
        let region_orig = |s: &mut Self, idx: u32| -> Option<Origin> {
            if promoted {
                static_origin
            } else if idx == u32::MAX {
                Some(s.universal(Region::Static))
            } else if idx < adt_npos {
                let pos = adt_off.checked_add(idx)?;
                s.copy_origins(source)?.get(usize::try_from(pos).ok()?).copied()
            } else {
                None
            }
        };
        let mut params = ScratchVec::new_in(self.alloc);
        for &ob in obs {
            match ob {
                CopyOutlives::Region { long, short } | CopyOutlives::FnPtrRegion { long, short } => {
                    if promoted {
                        continue;
                    }
                    let (Some(ol), Some(os)) = (region_orig(self, long), region_orig(self, short)) else {
                        return Ok(false);
                    };
                    if matches!(ob, CopyOutlives::FnPtrRegion { .. }) && self.is_fn_ptr_late_origin(ol) {
                        continue;
                    }
                    if !self.origin_outlives_known(ol, os) {
                        return Ok(false);
                    }
                }
                CopyOutlives::Arg { arg, region } => {
                    let Some(os) = region_orig(self, region) else {
                        return Ok(false);
                    };
                    let Ok(arg_ix) = usize::try_from(arg) else {
                        return Ok(false);
                    };
                    let Some(&arg_ty) = args.get(arg_ix) else {
                        return Ok(false);
                    };
                    if !promoted {
                        let Some(&off) = offsets.get(arg_ix) else { return Ok(false) };
                        let Some(arg_start) = adt_off.checked_add(off) else { return Ok(false) };
                        if !self.arg_origins_outlive_known(arg_ty, arg_start, source, os, e)? {
                            return Ok(false);
                        }
                    }
                    params.clear();
                    if self.outlives_components(arg_ty, e, &mut params)? {
                        return Ok(false);
                    }
                    for &u in params.iter() {
                        let pu = self.param_origin(u);
                        if !self.origin_outlives_known(pu, os) {
                            return Ok(false);
                        }
                    }
                }
                CopyOutlives::SlotEqOwner { slot, owner_region } => {
                    if promoted {
                        if owner_region != u32::MAX {
                            return Ok(false);
                        }
                        continue;
                    }
                    let Some(os) = region_orig(self, slot) else {
                        return Ok(false);
                    };
                    let owner_r = if owner_region == u32::MAX {
                        Region::Static
                    } else {
                        Region::Param(owner_region)
                    };
                    let oo = self.universal(owner_r);
                    if !(self.origin_outlives_known(os, oo) && self.origin_outlives_known(oo, os)) {
                        return Ok(false);
                    }
                }
                CopyOutlives::Param { param, region } => {
                    let Some(os) = region_orig(self, region) else {
                        return Ok(false);
                    };
                    let pu = self.param_origin(param);
                    if !self.origin_outlives_known(pu, os) {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn ty_origs_is_copy(&mut self, root_ty: PTy, origs: &[Origin], e: ExprId) -> Result<bool, Refusal> {
        self.copy_with_origins(root_ty, CopySource::Binding(origs), e)
    }

    /// Promotion needs no slot counts and declines unknown proofs. Live values
    /// instead record unknowns and check by-value captures at their actual offsets.
    fn copy_with_origins(&mut self, root_ty: PTy, source: CopySource<'_>, e: ExprId) -> Result<bool, Refusal> {
        // Two values of the same portable FnPtr can own different environments.
        if let CopySource::Place(p) = source {
            if self.owns_non_copy_env(p) {
                return Ok(false);
            }
        }
        let promoted = matches!(source, CopySource::Static);
        match self.is_copy_pty_ans(root_ty, e)? {
            CopyAns::Copy => return Ok(true),
            CopyAns::InstUnknown => {
                if !promoted {
                    self.note_copy_unknown(e)?;
                }
                return Ok(false);
            }
            CopyAns::NonCopy => {}
        }
        if !promoted && self.copy_origins(source).is_none() {
            return Ok(false);
        }
        let mut offsets = ScratchVec::new_in(self.alloc);
        let mut stack: SmallStack<(PTy, u32), 16, A> = SmallStack::new_in(self.alloc);
        stack.push((root_ty, 0));
        let mut steps = 0u32;
        let mut saw_unknown = false;
        while let Some((t, off)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match self.node(t, e)? {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Never
                | PNode::Ptr(..)
                | PNode::FnDef(..)
                | PNode::FnPtr(..)
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::Ref(Mutbl::Not, _) => {}
                PNode::Ref(Mutbl::Mut, _) => return Ok(false),
                PNode::Array(elem, _) | PNode::Pat(elem, _) => stack.push((elem, off)),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                    let elems = self.list(l, e)?;
                    let mut cur_off = off;
                    for &el in elems {
                        let n = if promoted { 0 } else { self.npos(el, e)? };
                        stack.push((el, cur_off));
                        cur_off = cur_off.saturating_add(n);
                    }
                }
                PNode::Adt(k, l) => {
                    let f = self.adt_facts(k, e)?;
                    if !f.copy {
                        return Ok(false);
                    }
                    let args = self.list(l, e)?;
                    // Count all live arguments before consulting the mask, even those
                    // the impl ignores. Reuse the same offsets for every obligation.
                    offsets.clear();
                    if !promoted {
                        let mut next = f.lifetimes;
                        for &arg in args {
                            offsets.push(next);
                            next = next.saturating_add(self.npos(arg, e)?);
                        }
                    }
                    let facts: &'b F = self.facts;
                    let mask = facts.copy_args(k);
                    if let Some(need) = mask {
                        if need.len() != args.len() {
                            return self.refuse(Form::CopyArgsUnaligned { adt: k }, e);
                        }
                    } else if let Some(answer) = facts.inst_is_copy(t) {
                        match answer {
                            InstCopy::Yes => {}
                            InstCopy::No => return Ok(false),
                            InstCopy::IfOutlives(obs) => {
                                if !self.check_copy_outlives(t, off, source, args, &offsets, obs, e)? {
                                    return Ok(false);
                                }
                            }
                            InstCopy::Unknown if promoted => return Ok(false),
                            InstCopy::Unknown => saw_unknown = true,
                        }
                        continue;
                    }
                    for (i, &arg) in args.iter().enumerate() {
                        if mask.map_or(true, |need| need[i]) {
                            let start = if promoted { 0 } else { off.saturating_add(offsets[i]) };
                            stack.push((arg, start));
                        }
                    }
                }
                PNode::Param(i) => {
                    if !self.facts.param_copy(i) {
                        return Ok(false);
                    }
                }
                PNode::Alias { .. } | PNode::Opaque(..) => {
                    if !self.facts.alias_copy(t) {
                        return Ok(false);
                    }
                }
                PNode::Closure { owner, ordinal, .. } if !promoted && owner == self.body.owner => {
                    let ck: &'c Checked<'c> = self.ck;
                    let Ok(ord_ix) = usize::try_from(ordinal) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    let Some(&ce) = ck.closures.column::<0>().get(ord_ix) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    let mut cap_off = off;
                    for f in grain::capture_fields(ck, ce) {
                        let Some(ct) = f.place_ty(ck) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        let n = self.npos(ct, e)?;
                        match f.how {
                            blaze_typeck::CaptureKind::ByMutRef => return Ok(false),
                            blaze_typeck::CaptureKind::ByRef => {
                                cap_off = cap_off.saturating_add(1).saturating_add(n);
                            }
                            blaze_typeck::CaptureKind::ByValue => {
                                stack.push((ct, cap_off));
                                cap_off = cap_off.saturating_add(n);
                            }
                        }
                    }
                }
                PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Future(..) | PNode::Str
                | PNode::Slice(_) | PNode::OutRef(_) | PNode::Dynamic(_) | PNode::ExAuto(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::Foreign(_) | PNode::Infer
                | PNode::Error => return Ok(false),
            }
        }
        if saw_unknown {
            self.note_copy_unknown(e)?;
            return Ok(false);
        }
        Ok(true)
    }

    /// Region-aware `Copy` check for a place `p` of type `ty`: identical to [`Self::is_copy`],
    /// except that an ADT whose `Copy` impl returned [`InstCopy::IfOutlives`] verifies its extra
    /// outlives obligations against `p`'s live origins and `self.b.known_edges()`.
    fn place_is_copy(&mut self, p: Place, ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if let Some(m) = ty.wrap {
            return Ok(m == Mutbl::Not);
        }
        self.copy_with_origins(ty.ty, CopySource::Place(p), e)
    }

    fn operand(&mut self, v: Val, e: ExprId) -> Result<Operand, Refusal> {
        Ok(match v.at {
            At::Const => Operand::Const,
            At::Place(p) => {
                if self.plant == Plant::AllCopy || self.place_is_copy(p, v.ty, e)? {
                    Operand::Copy(p)
                } else {
                    // Moving a non-`Copy` field out of a `union` moves the whole union place
                    // (so reading any overlapping sibling field afterwards is `UseOfMoved`,
                    // E0382); moving a field out of a `Drop` union is forbidden (E0509).
                    let mut cur = p;
                    let mut move_p = p;
                    let mut steps = 0u32;
                    loop {
                        let pi = self.info(cur);
                        if pi.deref != 0 || pi.parent == u32::MAX {
                            break;
                        }
                        if pi.union_field == 2 {
                            return self.refuse(Form::Union, e);
                        }
                        if pi.union_field == 1 {
                            move_p = Place(pi.parent);
                        }
                        cur = Place(pi.parent);
                        steps += 1;
                        if steps > MOST_POSITIONS {
                            return self.refuse(Form::Bound, e);
                        }
                    }
                    Operand::Move(move_p)
                }
            }
        })
    }

    /// `dest = v`, with its origins related.
    fn assign_val(&mut self, dest: Place, dest_ty: TyD, v: Val, e: ExprId) -> Result<(), Refusal> {
        let op = self.operand(v, e)?;
        // Only definite writes kill a subtree. Index paths may alias.
        let local = self.info(dest).local;
        if self.callable_envs.contains_key(&local) && !matches!(v.at, At::Place(src) if src == dest) {
            let path = self.env_path(dest);
            if let At::Place(src) = v.at {
                if self.info(src).local == local && self.env_path(src).starts_with(&path)
                    && self.value_envs(src).next().is_some()
                {
                    return self.refuse(Form::CalleeValueUnknown, e);
                }
            }
            if dest == self.place_of(Local(local)) {
                self.callable_envs.remove(&local);
            } else if !path.is_empty() && !path.contains(&Proj::Deref) && !path.contains(&Proj::Index) {
                if let Some(rows) = self.callable_envs.get_mut(&local) {
                    rows.retain(|env| !env.path.starts_with(&path));
                }
            }
        }
        self.b.assign(dest, op, self.span(e));
        if let At::Place(p) = v.at {
            self.relate(p, dest, dest_ty, e)?;
        }
        Ok(())
    }

    fn as_place(&mut self, v: Val, e: ExprId) -> Result<Place, Refusal> {
        match v.at {
            At::Place(p) => Ok(p),
            At::Const => {
                let t = self.temp(v.ty, e)?;
                let p = self.place_of(t);
                self.b.assign(p, Operand::Const, self.span(e));
                Ok(p)
            }
        }
    }

    /// A writable constant place denotes static storage. A write through
    /// either assignment syntax or a mutable operator receiver must preserve it.
    fn write_place(&mut self, v: Val, e: ExprId) -> Result<Place, Refusal> {
        let p = self.as_place(v, e)?;
        if matches!(v.at, At::Const) {
            let st = self.universal(Region::Static);
            let pi = self.info(p);
            for k in pi.start..pi.start + pi.len {
                let Some(&o) = self.origs.get(crate::index32(k)) else { return self.refuse(Form::Malformed, e) };
                self.b.subset(o, st);
                self.b.subset(st, o);
            }
        }
        Ok(p)
    }

    /// A raw pointer adds no reference slot. Its pointee slots follow
    /// pointer variance, including invariance under `*mut`.
    fn raw_borrow(&mut self, v: Val, out: TyD, e: ExprId) -> Result<Place, Refusal> {
        let PNode::Ptr(m, _) = self.node(out.ty, e)? else { return self.refuse(Form::Malformed, e) };
        let p = match m {
            Mutbl::Not => self.as_place(v, e)?,
            Mutbl::Mut => self.write_place(v, e)?,
        };
        let t = self.temp(out, e)?;
        self.name_local(t, Identity::Temp(e, Role::Borrow));
        let tp = self.place_of(t);
        self.b.raw_address(tp, p, m == Mutbl::Mut, self.span(e));
        self.relate(p, tp, out, e)?;
        Ok(tp)
    }

    fn pop(&mut self, e: ExprId) -> Result<Val, Refusal> {
        match self.vals.pop() {
            Some(v) => Ok(v),
            None => self.refuse(Form::Malformed, e),
        }
    }

    fn push_place(&mut self, p: Place, ty: TyD) {
        self.vals.push(Val { at: At::Place(p), ty });
    }

    fn fresh(&mut self) {
        self.callable_envs.clear();
        let b = self.b.block();
        self.start_with_envs(b);
    }

    /// `t = &kind p`: a loan into `t`'s first origin, `p`'s type related to `t`'s referent, and
    /// for a reborrow `subset(r, t)` for each deref of a reference `r` in `p`'s supporting
    /// prefixes (RFC 2094: stop after the deref of a shared reference).
    fn borrow(&mut self, p: Place, pty: TyD, kind: BorrowKind, t: Local, e: ExprId) -> Result<Loan, Refusal> {
        self.borrow_place(p, p, pty, kind, t, e)
    }

    /// The root validates the body's plans and labels once. Nested closures
    /// reuse those bindings without scanning the enclosing body again.
    fn inherit_call_bindings(&mut self, bindings: &'b [blaze_typeck::CallArgBinding]) {
        self.call_bindings = bindings;
    }

    fn set_call_bindings(
        &mut self,
        bindings: &'b [blaze_typeck::CallArgBinding],
        specs: &[blaze_typeck::CallArgSpec],
    ) -> Result<(), Refusal> {
        if specs.windows(2).any(|pair| matches!(pair, [left, right] if left.expr >= right.expr)) {
            return self.refuse(Form::Malformed, self.body.root);
        }
        let mut prev = None;
        for binding in bindings {
            let e = binding.call;
            let plan = &binding.plan;
            let (Expr::Call { args, .. } | Expr::MethodCall { args, .. }) = self.expr(e)? else {
                return self.refuse(Form::Malformed, e);
            };
            let args = self.body_rows(self.body.expr_lists, args, e)?;
            if prev.is_some_and(|id| id >= e) || args.len() != plan.source_order.len() {
                return self.refuse(Form::Malformed, e);
            }
            if args.len() < plan.param_to_source.len() && !self.can_omit_call_inputs(e) {
                return self.refuse(Form::Malformed, e);
            }
            prev = Some(e);
            let mut named = false;
            for (i, slot) in plan.source_order.iter().enumerate() {
                if slot.source_index != i || args.get(i) != Some(&slot.expr)
                    || plan.param_to_source.get(slot.param_index) != Some(&i)
                    || (!slot.labeled && (named || slot.param_index != i))
                {
                    return self.refuse(Form::Malformed, e);
                }
                named |= slot.labeled;
                // Specs cover the body, while source_index restarts at each call.
                if !specs.is_empty() {
                    let Ok(index) = specs.binary_search_by_key(&slot.expr, |spec| spec.expr) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    if !specs.get(index).is_some_and(|spec| spec.expr == slot.expr && spec.label.is_some() == slot.labeled) {
                        return self.refuse(Form::Malformed, e);
                    }
                }
            }
            for (param, &source) in plan.param_to_source.iter().enumerate() {
                if source != usize::MAX && plan.source_order.get(source).map(|slot| slot.param_index) != Some(param) {
                    return self.refuse(Form::Malformed, e);
                }
            }
        }
        self.call_bindings = bindings;
        // Validate before any closure tracing or positional fast path can
        // inspect a call. Labels live in the checker's companion specs.
        let mut labeled = blaze_own::BTreeSet::new_in(self.alloc);
        for spec in specs {
            if spec.label.is_some() {
                labeled.insert(spec.expr);
            }
        }
        if !labeled.is_empty() {
            for (i, &expr) in self.body.exprs.iter().enumerate() {
                if let Expr::Call { args, .. } | Expr::MethodCall { args, .. } = expr {
                    let Ok(e) = u32::try_from(i).map(ExprId) else { return self.refuse(Form::Bound, self.body.root) };
                    let ids = self.body_rows(self.body.expr_lists, args, e)?;
                    if self.call_plan(e).is_none() && ids.iter().any(|id| labeled.contains(id)) {
                        return self.refuse(Form::Malformed, e);
                    }
                }
            }
        }
        Ok(())
    }

    /// Nested flows are checked separately. Never trust a positional check
    /// for a named call when that entry point lacks the owner's plans.
    fn check_nested_plans(&self, shared: bool) -> Result<(), Refusal> {
        if self.call_bindings.is_empty() {
            return Ok(());
        }
        let mut pending: SmallStack<ExprId, 32, A> = SmallStack::new_in(self.alloc);
        for expr in self.body.exprs {
            if let Expr::AsyncBlock { body, .. } = expr {
                pending.push(*body);
            } else if let Expr::Closure { body, .. } = expr {
                if !shared {
                    pending.push(*body);
                }
            }
        }
        let mut fuel = self.body.exprs.len();
        while let Some(e) = pending.pop() {
            let Some(next) = fuel.checked_sub(1) else { return self.refuse(Form::Bound, e) };
            fuel = next;
            if self.call_plan(e).is_some_and(|plan| plan.source_order.iter().any(|slot| slot.labeled)) {
                return self.refuse(Form::Malformed, e);
            }
            let expr = self.expr(e)?;
            if !matches!(expr, Expr::Closure { .. } | Expr::AsyncBlock { .. })
                && !visit_children(self.body, expr, false, |child| pending.push(child), |_| {})
            {
                return self.refuse(Form::Malformed, e);
            }
        }
        Ok(())
    }

    fn call_plan(&self, e: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        let Ok(i) = self.call_bindings.binary_search_by_key(&e, |binding| binding.call) else { return None };
        Some(&self.call_bindings.get(i)?.plan)
    }

    /// Both indices exclude the receiver and trailing ambient capabilities.
    fn call_explicit_slot(&self, e: ExprId, source: usize) -> Option<usize> {
        let Some(plan) = self.call_plan(e) else { return Some(source) };
        Some(plan.source_order.get(source)?.param_index)
    }

    fn can_omit_call_inputs(&self, e: ExprId) -> bool {
        self.body.package_edition().allows_fn_param_defaults() && self.ck.diags.is_empty() && self.callee_of(e).is_some()
    }

    /// Without a companion plan only positional calls can be represented. A clean
    /// direct call has already passed typeck's default check for every omitted slot.
    fn validate_call_slots(&self, e: ExprId, supplied: usize, formal: usize) -> Result<bool, Refusal> {
        let plan = self.call_plan(e);
        if supplied == formal && plan.is_none() {
            return Ok(false);
        }
        let expr = self.expr(e)?;
        let (Expr::Call { args, .. } | Expr::MethodCall { args, .. }) = expr else {
            return self.refuse(Form::Malformed, e);
        };
        let recv = usize::from(matches!(expr, Expr::MethodCall { .. }));
        let offset = self.ck.call_using_args_of(e).len().checked_add(recv);
        if supplied > formal || offset.and_then(|n| n.checked_add(crate::index32(args.len))) != Some(supplied)
            || plan.is_some_and(|p| offset.and_then(|n| n.checked_add(p.param_to_source.len())) != Some(formal))
        {
            return self.refuse(Form::Malformed, e);
        }
        if supplied < formal && !self.can_omit_call_inputs(e) {
            return self.refuse(Form::Malformed, e);
        }
        Ok(true)
    }

    fn call_param_slot(&self, e: ExprId, source: usize, supplied: usize, formal: usize) -> Result<usize, Refusal> {
        if source >= supplied || supplied > formal {
            return self.refuse(Form::Malformed, e);
        }
        let recv = usize::from(matches!(self.expr(e)?, Expr::MethodCall { .. }));
        let Some(end) = supplied.checked_sub(self.ck.call_using_args_of(e).len()) else {
            return self.refuse(Form::Malformed, e);
        };
        if source >= end {
            return Ok(formal - (supplied - source));
        }
        let Some(slot) = self.call_input_slot(e, source, recv) else { return self.refuse(Form::Malformed, e) };
        if slot >= formal {
            return self.refuse(Form::Malformed, e);
        }
        Ok(slot)
    }

    fn call_input_slot(&self, e: ExprId, source: usize, recv: usize) -> Option<usize> {
        if source < recv { return Some(source) }
        self.call_explicit_slot(e, source - recv)?.checked_add(recv)
    }

    /// Register any non-whole partial-borrow `FieldView`s declared/inferred on `call_e`'s callee
    /// onto the corresponding argument expressions so their borrows emit `Proj::Fields` loans.
    fn register_call_arg_views(&mut self, call_e: ExprId, callee_expr: Option<ExprId>, recv: Option<ExprId>, args: &[ExprId]) -> Result<(), Refusal> {
        let callee_key = self.callee_of(call_e).map(|(k, _)| k).or_else(|| {
            callee_expr.and_then(|ce| {
                let Some(Def::Fn(k)) = self.expr_def(ce) else { return None };
                Some(k)
            })
        });
        let Some(k) = callee_key else { return Ok(()) };
        let offset = usize::from(recv.is_some());
        if self.call_plan(call_e).is_some() {
            if let Ok(sig) = self.facts.sig(k) {
                if !sig.well_formed() {
                    return self.refuse(Form::Malformed, call_e);
                }
                let Some(n) = args.len().checked_add(offset).and_then(|v| v.checked_add(self.ck.call_using_args_of(call_e).len())) else {
                    return self.refuse(Form::Bound, call_e);
                };
                self.validate_call_slots(call_e, n, crate::index32(sig.inputs()))?;
            }
        }
        for (j, a) in recv.into_iter().chain(args.iter().copied()).enumerate() {
            let Some(slot) = self.call_input_slot(call_e, j, offset) else { return self.refuse(Form::Malformed, call_e) };
            let Ok(idx) = u16::try_from(slot) else { return self.refuse(Form::Bound, call_e) };
            if let Some(v) = self.facts.callee_param_view(k, idx) {
                if !v.is_whole() {
                    self.arg_views.entry(a).or_insert_with(|| ScratchVec::new_in(self.alloc)).push(v);
                }
            }
        }
        Ok(())
    }

    /// Consume the pending `FieldView` attached to expression `e`, if any.
    fn take_arg_view(&mut self, e: ExprId) -> Option<blaze_typeck::FieldView> {
        self.arg_views.get_mut(&e)?.pop()
    }

    /// `parent` projected onto the partial-borrow field bitmask `mask` (`Proj::Fields`),
    /// registering the new place row in `self.lin` (`Slot::Ref`: a borrow-view projection never
    /// owns a separate linear value) and `self.pinfo`.
    fn project_fields(&mut self, parent: Place, mask: blaze_flow::flow::FieldMask) -> Place {
        let p = self.b.project_fields(parent, mask);
        if let Some(h) = self.lin.as_mut() {
            h.place_ty(p, None);
        }
        let pi = self.info(parent);
        self.ensure_pinfo(p, PInfo { start: pi.start, len: pi.len, exact: false, deref: 0, union_field: 0, parent: parent.0, local: pi.local });
        p
    }

    /// Borrow `p` with an optional partial-borrow `FieldView`:
    /// - Whole / `None`: plain `self.borrow(p, ...)`.
    /// - Empty (`&self.{}`): one `Shared` loan on `Proj::Fields(EMPTY)` (conflicts with nothing).
    /// - Shared-only (`&self.{a, b}`): one `Shared` loan on `Proj::Fields(shared_mask)`.
    /// - Mut-only (`&mut self.{b}`): one `kind` (`Mut`/`TwoPhase`) loan on `Proj::Fields(mut_mask)`.
    /// - Mixed (`&self.{a, mut b}`): one `Shared` loan on `Proj::Fields(shared_only)` tied via
    ///   `subset(o_s, o)` + one `kind` loan on `Proj::Fields(writable)` into `t`.
    fn borrow_with_view(
        &mut self,
        p: Place,
        pty: TyD,
        kind: BorrowKind,
        view: Option<blaze_typeck::FieldView>,
        t: Local,
        e: ExprId,
    ) -> Result<(Loan, bool), Refusal> {
        let Some(v) = view else {
            return Ok((self.borrow(p, pty, kind, t, e)?, kind == BorrowKind::TwoPhase));
        };
        if v.is_whole() {
            return Ok((self.borrow(p, pty, kind, t, e)?, kind == BorrowKind::TwoPhase));
        }
        use blaze_flow::flow::FieldMask;
        let shared_mask = FieldMask(v.shared_only().0);
        let mut_mask = FieldMask(v.writable.0);
        if mut_mask.is_empty() {
            let p_view = self.project_fields(p, shared_mask);
            let loan = self.borrow_place(p_view, p, pty, BorrowKind::Shared, t, e)?;
            return Ok((loan, false));
        }
        if shared_mask.is_empty() {
            let p_view = self.project_fields(p, mut_mask);
            let loan = self.borrow_place(p_view, p, pty, kind, t, e)?;
            return Ok((loan, kind == BorrowKind::TwoPhase));
        }
        // Mixed view `&self.{a, mut b}`: emit shared loan for `a` tied into `t`'s primary origin,
        // then mutable/two-phase loan for `b` directly into `t`.
        let tp = self.place_of(t);
        let ti = self.info(tp);
        if ti.len == 0 {
            return self.refuse(Form::Malformed, e);
        }
        let primary_origin = self.origs[crate::index32(ti.start)];
        let p_shared = self.project_fields(p, shared_mask);
        let t_s = self.b.add_local();
        let o_s = self.b.origin(false);
        let start = self.origin_start(1, e)?;
        self.origs.push(o_s);
        self.set_local(t_s, TyD { wrap: Some(Mutbl::Not), ty: pty.ty }, start, 1, Identity::Temp(e, Role::Borrow));
        self.b.borrow(self.place_of(t_s), BorrowKind::Shared, p_shared, o_s, self.span(e));
        self.b.subset(o_s, primary_origin);
        let p_mut = self.project_fields(p, mut_mask);
        let loan = self.borrow_place(p_mut, p, pty, kind, t, e)?;
        Ok((loan, kind == BorrowKind::TwoPhase))
    }

    fn borrow_place(
        &mut self,
        borrowed_place: Place,
        info_place: Place,
        pty: TyD,
        kind: BorrowKind,
        t: Local,
        e: ExprId,
    ) -> Result<Loan, Refusal> {
        let tp = self.place_of(t);
        let ti = self.info(tp);
        if ti.len == 0 {
            return self.refuse(Form::Malformed, e);
        }
        let o = self.origs[crate::index32(ti.start)];
        let loan = self.b.borrow(tp, kind, borrowed_place, o, self.span(e));
        let pi = self.info(info_place);
        self.transfer_callable_env(info_place, tp, EnvTransfer::Borrow(o));
        if pi.len > 0 && ti.len > 1 {
            if pi.exact && pi.len == ti.len - 1 {
                // A borrow of a trait object `dyn Tr + 'p` (its one position is the object
                // lifetime): the borrow may name any shorter `'q`, `&'r mut (dyn Tr + 'q)` with
                // `'p: 'q`, even when mutable (the Reference, "Type coercions", unsized
                // coercions: `T: Unsize<U>` holds for `dyn Tr + 'p` to `dyn Tr + 'q`, and
                // `&mut T` coerces to `&mut U`). Sound: an unsized place cannot be written as a
                // whole, so nothing of the shorter `'q` can be stored where `'p` is assumed.
                // Related both ways, every `out.put(..)` through a `&mut dyn Buf` tied its loan to
                // `out`'s own object lifetime, live for the whole body (tempo class B, E0499).
                let object = pty.wrap.is_none() && matches!(self.node(pty.ty, e)?, PNode::Dynamic(_));
                if object {
                    // In the slot grain (grain.rs) only the FIRST slot is the object lifetime;
                    // the rest are its predicates' (`dyn Tr<'a> + 'p`'s `'a`), which unsizing
                    // keeps equal (`dyn Tr<'a> + 'p: Unsize<dyn Tr<'a> + 'q>`, never another
                    // `'a`): related both ways. In the positions' grain the one position is
                    // the object lifetime (or stands for more and is related one way, as before).
                    for k in 0..pi.len {
                        let (a, b) = (self.origs[crate::index32(pi.start + k)], self.origs[crate::index32(ti.start + 1 + k)]);
                        self.b.subset(a, b);
                        if <R::Grain as grain::Grain>::SLOTS && k > 0 {
                            self.b.subset(b, a);
                        }
                    }
                } else {
                    // `&'r P` is covariant in `P` and `&'r mut P` invariant (the Reference,
                    // "Subtyping and Variance"): a shared borrow's referent positions are
                    // related by their variance in `P` (variance.rs), a mutable one's both ways.
                    self.with_variances(pty, e, |this, vs| {
                        if vs.len() != crate::index32(pi.len) {
                            return this.refuse(Form::Malformed, e);
                        }
                        if kind != BorrowKind::Shared || this.plant == Plant::NoVariance {
                            for v in vs.iter_mut() {
                                *v = Variance::In;
                            }
                            this.relate_by(pi.start, ti.start + 1, vs, e)
                        } else {
                            this.relate_read_by(pi.start, ti.start + 1, vs, e)
                        }
                    })?;
                }
            } else {
                if pi.len.saturating_add(ti.len) > 3 {
                    self.coarse_step(Form::Unified { why: Unified::BorrowInexact }, e);
                }
                let hub = self.b.origin(false);
                for k in pi.start..pi.start + pi.len {
                    let x = self.origs[crate::index32(k)];
                    self.b.subset(x, hub);
                    self.b.subset(hub, x);
                }
                for k in ti.start + 1..ti.start + ti.len {
                    let x = self.origs[crate::index32(k)];
                    self.b.subset(x, hub);
                    self.b.subset(hub, x);
                }
            }
        }
        let mut q = pi;
        let mut steps = 0u32;
        while q.parent != u32::MAX {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            if q.deref == 3 {
                // Dereferencing a raw pointer breaks the borrow chain: any outer reference
                // holding the raw pointer itself does not bound the resulting reference.
                break;
            }
            let Some(&up) = self.pinfo.get(crate::index32(q.parent)) else { return self.refuse(Form::Malformed, e) };
            if q.deref == 1 || q.deref == 2 {
                if up.len > 0 {
                    let r = self.origs[crate::index32(up.start)];
                    self.b.subset(r, o);
                    if !up.exact {
                        if up.len > 1 {
                            self.coarse_step(Form::Unified { why: Unified::ValueInexact }, e);
                        }
                        for k in up.start + 1..up.start + up.len {
                            let x = self.origs[crate::index32(k)];
                            self.b.subset(x, o);
                        }
                    }
                }
                if q.deref == 1 {
                    break;
                }
            }
            q = up;
        }
        Ok(loan)
    }

    /// The end of local `l`'s scope: its `Drop` when its type needs one, then its storage's end
    /// WHATEVER its type (the Reference, "Drop scopes"): the end invalidates every loan of it
    /// still live (blaze-flow loans.rs, `StorageDead` is a shallow write). `needs_drop` decides
    /// only the `Drop`.
    fn drop_local(&mut self, l: Local, e: ExprId) -> Result<(), Refusal> {
        let Some(&t) = self.local_ty.get(crate::index32(l.0)) else { return self.refuse(Form::Malformed, e) };
        let drops = self.needs_drop(t, e)?;
        if drops {
            let p = self.place_of(l);
            self.b.stmt(StmtKind::Drop(p), self.span(e));
        }
        // CONTROL (`Plant::StorageEndTiedToDrop`): no storage end without a drop.
        if drops || self.plant != Plant::StorageEndTiedToDrop {
            self.b.stmt(StmtKind::StorageDead(l), self.span(e));
        }
        Ok(())
    }

    /// Whether any `defer` cleanup block is registered inside scopes deeper than `scopes`.
    #[inline]
    fn has_defers_above(&self, scopes: u32) -> bool {
        self.defer_scopes.last().map_or(false, |&(d, _)| d > scopes)
    }

    /// Evaluates one popped `defer { body }` cleanup expression inside its own isolated scope
    /// and temporary frame on `self.tasks`, discarding its result.
    fn eval_defer_body(&mut self, defer_body: ExprId, e: ExprId) -> Result<(), Refusal> {
        let tasks_base = self.tasks.len();
        let vals_base = self.vals.len();
        let temps_base = self.temps.len();
        self.tasks.push(Task::CloseScope(defer_body));
        self.tasks.push(Task::CloseTemps(defer_body));
        self.tasks.push(Task::Discard);
        self.tasks.push(Task::Eval(defer_body, false));
        self.tasks.push(Task::OpenTemps);
        self.tasks.push(Task::OpenScope);
        let nodes = self.body.exprs.len().saturating_add(self.body.pats.len()).saturating_add(self.body.stmts.len());
        let mut fuel = nodes.saturating_mul(32).saturating_add(256);
        while self.tasks.len() > tasks_base {
            if fuel == 0 {
                return self.refuse(Form::Bound, e);
            }
            fuel -= 1;
            let Some(t) = self.tasks.pop() else { break };
            self.step(t)?;
        }
        if self.vals.len() != vals_base || self.temps.len() != temps_base {
            return self.refuse(Form::Malformed, e);
        }
        Ok(())
    }

    /// Pops and runs all `defer` bodies registered at `depth >= min_depth` in strict LIFO order.
    fn run_defers_closing(&mut self, min_depth: u32, e: ExprId) -> Result<(), Refusal> {
        const MAX_DEFER_STEPS: usize = 4096;
        const MAX_DEFER_DEPTH: u8 = 32;
        let mut steps = 0usize;
        while self.defer_scopes.last().map_or(false, |&(d, _)| d >= min_depth) {
            let Some((_, defer_body)) = self.defer_scopes.pop() else { break };
            steps += 1;
            if steps > MAX_DEFER_STEPS || self.defer_depth >= MAX_DEFER_DEPTH {
                return self.refuse(Form::Bound, e);
            }
            self.defer_depth += 1;
            let result = self.eval_defer_body(defer_body, e);
            self.defer_depth -= 1;
            result?;
        }
        Ok(())
    }

    /// The drops of leaving every scope above `scopes` and every temporary above `temps`
    /// (a `break`, `continue` or `return`): the Reference's reverse order, nothing truncated.
    /// Scopes unwind innermost first ("Destructors": "When control flow leaves a drop scope
    /// all variables associated to that scope are freed"; scopes nest, a statement's
    /// temporaries around a block inside it): per variable scope from the innermost, the
    /// temporaries made inside it, then its `defer` blocks in LIFO order, then its variables;
    /// last the temporaries around the outermost one left. Before, every temporary went first
    /// and every variable after: `for x in read()?.lines() { f(x)?; }` dropped `read()`'s
    /// `String` (the `for` statement's temporary) at the `?` before the iterator variable
    /// borrowing it, a false "goes out of scope while the borrow is live" (tempo corpus
    /// fuzz.rs:390, :391; precompiles storage_tests/vecs.rs:28, tip403_registry/mod.rs:1147).
    fn exit_drops(&mut self, scopes: u32, temps: u32, e: ExprId) -> Result<(), Refusal> {
        if self.scope_temps.len() != self.scope_marks.len()
            || self.var_tails.len() != self.scope_marks.len()
            || crate::index32(scopes) > self.scope_marks.len()
        {
            return self.refuse(Form::Malformed, e);
        }
        let tlo = crate::index32(temps);
        if !self.has_defers_above(scopes) {
            let (mut tend, mut vend) = (self.temps.len(), self.vars.len());
            // Marks are nondecreasing. Without variables to interleave, only
            // the final temporary sweep is needed. Without temporaries one
            // sweep down to the outermost departing variable mark suffices.
            let first = crate::index32(scopes);
            let depth = match self.scope_marks.get(first) {
                Some(&mark) if mark > vend => return self.refuse(Form::Malformed, e),
                Some(&mark) if mark == vend && self.var_tail_count == 0 => first,
                Some(_) if tlo >= tend && self.var_tail_count == 0 => first + 1,
                Some(_) => self.scope_marks.len(),
                None => first,
            };
            for d in (first..depth).rev() {
                let (vm, tm) = (self.scope_marks[d], self.scope_temp_mark(d));
                let inside = tm.clamp(tlo, tend.max(tlo));
                for i in (inside..tend).rev() {
                    let l = self.temps.local(i);
                    self.drop_local(l, e)?;
                }
                tend = tend.min(inside);
                if d + 1 < self.var_tails.len() {
                    for i in (0..self.var_tails[d + 1].len()).rev() {
                        let l = self.var_tails[d + 1][i];
                        self.drop_local(l, e)?;
                    }
                }
                let vlo = vm.min(vend);
                for i in (vlo..vend).rev() {
                    let l = self.vars[i];
                    // A parameter (or a closure's or async block's argument) too: its drop when it
                    // needs one, and its storage's end whatever its type (storage-end-loans:
                    // before, a parameter of a type with no drop glue was never ended, and a loan
                    // of it that must outlive the function was accepted).
                    self.drop_local(l, e)?;
                }
                vend = vlo;
            }
            for i in (tlo..tend).rev() {
                let l = self.temps.local(i);
                self.drop_local(l, e)?;
            }
            return Ok(());
        }

        self.unwind_defers(scopes, tlo, e, UnwindEnd::ScopeBoundary)
    }

    fn unwind_defers(&mut self, scopes: u32, tlo: usize, e: ExprId, end: UnwindEnd) -> Result<(), Refusal> {
        // At least one `defer` block is active inside the scopes being exited: unwind scope by
        // scope so each defer sees the exact live outer scopes/locals (and already-popped inner
        // defers), then restore the stacks unconditionally for sibling branches and normal exits.
        self.temps.materialize(0);
        let scopes_ix = crate::index32(scopes);
        if scopes_ix > self.scope_marks.len() || self.scope_marks.len() != self.scope_temps.len()
            || self.var_tails.len() != self.scope_marks.len()
        {
            return self.refuse(Form::Malformed, e);
        }
        let vars_keep = self
            .scope_marks
            .get(scopes_ix)
            .map_or(self.vars.len(), |&m| m.min(self.vars.len()));
        let temps_keep = tlo.min(self.temps.len());
        let defer_keep = match end {
            UnwindEnd::ScopeBoundary => self.defer_scopes.partition_point(|&(dep, _)| dep <= scopes),
            UnwindEnd::Cancel => 0,
        };

        let saved_scope_marks = ScratchVec::from_slice_in(&self.scope_marks[scopes_ix..], self.alloc);
        let mut saved_scope_temps = ScratchVec::from_slice_in(&self.scope_temps[scopes_ix..], self.alloc);
        for (i, s) in saved_scope_temps.iter_mut().enumerate() {
            s.mark = self.scope_temp_mark(scopes_ix + i);
        }
        let saved_vars = ScratchVec::from_slice_in(&self.vars[vars_keep..], self.alloc);
        let saved_temps = ScratchVec::from_slice_in(&self.temps.locals[temps_keep..], self.alloc);
        let saved_defers = ScratchVec::from_slice_in(&self.defer_scopes[defer_keep..], self.alloc);
        let mut saved_tails = ScratchVec::new_in(self.alloc);
        let saved_tail_count = self.var_tail_count;

        let res = (|| -> Result<(), Refusal> {
            while self.scope_marks.len() > scopes_ix {
                let d = self.scope_marks.len() - 1;
                let vm = self.scope_marks[d].min(self.vars.len());
                let tm = self.scope_temp_mark(d).min(self.temps.len());
                let inside = tm.max(temps_keep);
                while self.temps.len() > inside {
                    if let Some(l) = self.temps.pop() {
                        self.drop_local(l, e)?;
                    }
                }
                let Ok(depth) = u32::try_from(d + 1) else { return self.refuse(Form::Bound, e) };
                self.run_defers_closing(depth, e)?;
                self.scope_marks.pop();
                self.scope_temps.pop();
                let Some(tail) = self.var_tails.pop() else { return self.refuse(Form::Malformed, e) };
                self.cancel.close_scope(vm, d);
                let Some(count) = self.var_tail_count.checked_sub(tail.len()) else { return self.refuse(Form::Malformed, e) };
                self.var_tail_count = count;
                saved_tails.push(tail);
                while self.vars.len() > vm {
                    if let Some(l) = self.vars.pop() {
                        self.drop_local(l, e)?;
                    }
                }
                if d > scopes_ix || end == UnwindEnd::Cancel {
                    // As on normal close, the parent now sees its whole tail,
                    // including during a nested exit inside a defer.
                    let Some(tail) = saved_tails.last() else { return self.refuse(Form::Malformed, e) };
                    self.vars.extend_from_slice(tail);
                }
            }
            while self.temps.len() > temps_keep {
                if let Some(l) = self.temps.pop() {
                    self.drop_local(l, e)?;
                }
            }
            match end {
                UnwindEnd::ScopeBoundary => Ok(()),
                UnwindEnd::Cancel => self.run_defers_closing(scopes, e),
            }
        })();

        self.scope_marks.truncate(scopes_ix);
        self.scope_marks.extend_from_slice(&saved_scope_marks);
        let Some(retained) = self.scope_marks.len().checked_sub(saved_tails.len()) else { return self.refuse(Form::Malformed, e) };
        self.var_tails.truncate(retained);
        self.var_tail_count = saved_tail_count;
        while let Some(tail) = saved_tails.pop() {
            self.var_tails.push(tail);
        }
        self.scope_temps.truncate(scopes_ix);
        for s in saved_scope_temps.iter_mut() {
            s.growth = self.growth_at(s.depth);
        }
        self.scope_temps.extend_from_slice(&saved_scope_temps);
        // A defer may itself have suspended with the unwound stack.
        self.cancel.close_scope(vars_keep, scopes_ix);
        self.vars.truncate(vars_keep);
        self.vars.extend_from_slice(&saved_vars);
        // A refused defer can leave its innermost temporary frame open.
        // Pending entries all belong to this unwind, never to the saved stack.
        self.temps.insertions.clear();
        self.temps.locals.truncate(temps_keep);
        self.temps.extend_from_slice(&saved_temps);
        self.defer_scopes.truncate(defer_keep);
        self.defer_scopes.extend_from_slice(&saved_defers);
        res
    }

    // ---- the walk ----

    fn run(&mut self) -> Result<(), Refusal> {
        let body = self.body;
        let root = body.root;
        if self.ck.captures.column::<0>().windows(2).any(|pair| pair[0] > pair[1]) {
            return self.refuse(Form::Malformed, root);
        }
        self.start_body();
        let Ok(nparams) = u32::try_from(body.params.len()) else { return self.refuse(Form::Bound, root) };
        if nparams == u32::MAX {
            return self.refuse(Form::Bound, root);
        }
        let facts: &'b F = self.facts;
        // A constant initializer (a `const`, `static` or associated const's): as the facts say
        // (its head is a fn of no inputs, `Facts::constant_initializer`), or a body with no
        // parameter and no signature in its owner's head (below).
        let mut const_init = nparams == 0 && facts.constant_initializer();
        match facts.sig(body.owner) {
            Ok(sig) => {
                self.signature(sig, nparams, root)?;
            }
            // Regions not read. Laid without them only where no region could be guessed: a body
            // with no parameter whose owner's head holds no signature (a `const` or `static`
            // initializer: its return place's placeholders all related, `return_place`), or one
            // where no parameter and not the return type carries a lifetime. Any other is not
            // checked rather than checked under guessed placeholders (D148, rule 3).
            Err(unread) => {
                let no_fn = nparams == 0 && unread.why == UnreadWhy::NoHead;
                const_init |= no_fn;
                let mut carries = !no_fn && self.npos_d(TyD::of(self.adjusted_ty(root)?), root)? > 0;
                for &p in body.params.iter() {
                    let t = TyD::of(self.pattern_type(p)?);
                    carries |= self.npos_d(t, root)? > 0;
                }
                if carries {
                    return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, root);
                }
                for (slot, &p) in (1..=nparams).zip(body.params.iter()) {
                    let t = TyD::of(self.pattern_type(p)?);
                    let l = Local(slot);
                    self.new_local_with(t, true, Some(l), root)?;
                    self.vars.push(l);
                }
                self.return_place(root)?;
            }
        }
        for (slot, &p) in (1..=nparams).zip(body.params.iter()) {
            let l = Local(slot);
            let Some(&ty) = self.local_ty.get(l.index()) else { return self.refuse(Form::Malformed, root) };
            if ty.wrap.is_none() && matches!(self.tys.node(ty.ty), Ok(PNode::OutRef(_))) {
                self.b.mark_out_param(l);
            }
            self.bind_argument(p, l, ty)?;
        }
        // A constant initializer's extending borrows (the `let` rules, applied to the
        // initializer: rustc region.rs `resolve_body`) make `'static` temporaries: `const X:
        // &[T] = &[..];`, `static S: &C = &mk();` hold them past the body's end. Before, they
        // were dropped at its end under the returned borrow: a false "a reference to a local or
        // temporary value is returned" (tempo evm handler/config.rs:60, zones contract_creation.rs
        // :24, :113, nitro-attestation lib.rs:45, shadow_replay expectations.rs:208, precompiles
        // tip20/mod.rs:147, tip403_registry/mod.rs:42, xtask check_abi.rs:43,
        // zones/check_abi.rs:147). A borrow that is no extending one (`g(&f())`) still dies at
        // the body's end, as rustc's does.
        self.const_init = const_init;
        if const_init {
            self.mark_extended(root, STATIC_EXTENDED)?;
        }
        self.tasks.push(Task::RootEnd(root));
        self.tasks.push(Task::Eval(root, false));
        self.drain_tasks(root)
    }

    fn bind_argument(&mut self, p: PatId, l: Local, ty: TyD) -> Result<(), Refusal> {
        if matches!(self.body.pats.get(p.ix()), Some(Pat::Bind { ann, sub: None, .. }) if ann.by_ref.is_none()) {
            self.set_pat_local(p, l.0);
            return Ok(());
        }
        let pl = self.place_of(l);
        self.bind_pattern(p, Val { at: At::Place(pl), ty })
    }

    fn start_body(&mut self) {
        // Block 0 is the flow's entry; the return block follows it.
        let entry = self.b.block();
        self.ret_block = self.b.block();
        self.start_with_envs(entry);
        self.scope_marks.push(0);
        self.var_tails.push(ScratchVec::new_in(self.alloc));
        self.record_scope_temps();
    }

    fn drain_tasks(&mut self, root: ExprId) -> Result<(), Refusal> {
        // exit_drops pops vars in reverse order, emitting StorageDead even for Copy
        // parameters. Keep handles, references and proven providers without
        // drop glue available through the last argument drop. Preserve the
        // relative order of destructors and the ABI slots.
        if self.lin.is_some() && self.nargs > 1 {
            let mut converted = blaze_own::BTreeSet::new_in(self.alloc);
            for arg in self.ck.call_using_args.iter() {
                if matches!(arg.pass, UsingPassMode::Convert { .. }) {
                    if let Some(local) = self.get_pat_local(arg.binding) {
                        converted.insert(local);
                    }
                }
            }
            let mut end = crate::index32(self.nargs);
            for i in (0..end).rev() {
                let Some(&local) = self.vars.get(i) else { return self.refuse(Form::Malformed, root) };
                let Some(&ty) = self.local_ty.get(local.index()) else { return self.refuse(Form::Malformed, root) };
                if ty.wrap.is_some() || matches!(self.tys.node(ty.ty), Ok(PNode::Ref(..)))
                    || matches!(self.is_copy_pty_ans(ty.ty, root)?, CopyAns::Copy)
                {
                    continue;
                }
                if converted.contains(&local.0) && !self.needs_drop(ty, root)? {
                    continue;
                }
                end -= 1;
                self.vars.as_mut_slice().swap(i, end);
            }
        }
        let body = self.body;
        let mut fuel = body.exprs.len().saturating_add(body.pats.len()).saturating_add(body.stmts.len())
            .saturating_mul(32).saturating_add(256);
        while let Some(t) = self.tasks.pop() {
            let Some(left) = fuel.checked_sub(1) else { return self.refuse(Form::Bound, root) };
            fuel = left;
            self.step(t)?;
        }
        Ok(())
    }

    fn pattern_type(&self, p: PatId) -> Result<PTy, Refusal> {
        match self.ck.pat_ty.get(p.ix()) {
            Some(&ty) => Ok(ty),
            None => self.refuse_pat(Form::Malformed, p),
        }
    }

    /// Without a signature, only a parameterless initializer can have output
    /// positions. No input origin is available for lifetime elision.
    fn return_place(&mut self, root: ExprId) -> Result<(), Refusal> {
        let rt = TyD::of(self.adjusted_ty(root)?);
        let n = self.npos_d(rt, root)?;
        self.new_local_with(rt, true, Some(Local(0)), root)?;
        if n > 0 {
            self.stats.sig_writes_lifetimes = true;
            let Some((&first, rest)) = self.origs.split_first() else { return self.refuse(Form::Malformed, root) };
            for &o in rest {
                self.b.known(first, o);
                self.b.known(o, first);
            }
        }
        Ok(())
    }

    /// The placeholder origin of a region of the body's own signature. `'static` outlives every
    /// other (the Reference, "Lifetime bounds": `'static` "outlives all other lifetimes").
    fn universal(&mut self, r: Region) -> Origin {
        if let Some(&o) = self.uni_index.get(&r) {
            return o;
        }
        // A lifetime a fn-pointer type of the signature binds (`Region::Late`, D148): no
        // region of the fn, so no placeholder. The body may use such a parameter at any
        // instance of its binder (`for<'r> fn(&'r u8)` is a subtype of `fn(&'a u8)`: the
        // Reference, "Subtyping and Variance", higher-ranked fn pointers), which an existential
        // origin says: it takes whatever region its uses ask, one per binder variable. Under the
        // control (`Facts::fn_binders` false) it is a placeholder like a named lifetime.
        if matches!(r, Region::Late { .. }) && self.facts.fn_binders() {
            let o = self.b.origin(false);
            self.uni.push((r, o));
            self.uni_index.insert(r, o);
            return o;
        }
        let o = self.b.origin(true);
        if r == Region::Static {
            for &(region, x) in self.uni.iter() {
                // An existential of a bound lifetime is not a placeholder: `'static` is known
                // to outlive the placeholders only.
                if matches!(region, Region::Late { .. }) && self.facts.fn_binders() {
                    continue;
                }
                self.b.known(o, x);
            }
        } else if let Some(&st) = self.uni_index.get(&Region::Static) {
            self.b.known(st, o);
        }
        self.uni.push((r, o));
        self.uni_index.insert(r, o);
        o
    }

    /// Every reference of `t` and how many positions its referent has, positions counted from
    /// `t`'s first: `&'a T` is well formed only when `T: 'a` (the Reference, "Lifetime bounds"),
    /// so each position in the referent outlives the reference's. A signature's types are well
    /// formed by assumption in its body (an implied bound) and by proof at each call.
    fn ref_ranges(&mut self, t: TyD, e: ExprId, out: &mut ScratchVec<(u32, u32), A>) -> Result<(), Refusal> {
        out.clear();
        self.walk_refs(t, e, Some(out), 0)
    }

    /// After checking the closure's ranges, record RFC 1214 bounds on parameters.
    fn ref_param_implied(&mut self, t: TyD, start: u32, e: ExprId) -> Result<(), Refusal> {
        self.walk_refs(t, e, None, start)
    }

    /// Both passes use the same references and offsets. Keep their order so a
    /// malformed referent is refused before reading an ADT's implied bounds.
    fn walk_refs(&mut self, t: TyD, e: ExprId, mut ranges: Option<&mut ScratchVec<(u32, u32), A>>, start: u32) -> Result<(), Refusal> {
        let mut stack: SmallStack<(PTy, u32, Option<u32>), 16, A> = SmallStack::new_in(self.alloc);
        if t.wrap.is_some() {
            if let Some(out) = ranges.as_deref_mut() {
                out.push((0, self.npos(t.ty, e)?));
            }
            stack.push((t.ty, 1, Some(0)));
        } else {
            stack.push((t.ty, 0, None));
        }
        let mut steps = 0u32;
        while let Some((cur, at, ref_at)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let node = self.node(cur, e)?;
            match node {
                PNode::Param(p) => {
                    if let (None, Some(ra)) = (ranges.as_ref(), ref_at) {
                        let Some(slot) = start.checked_add(ra) else { return self.refuse(Form::Bound, e) };
                        let Some(&outer) = self.origs.get(crate::index32(slot)) else { return self.refuse(Form::Malformed, e) };
                        if self.inner_bound_origs.binary_search(&outer).is_err() {
                            self.param_implied.insert(p, outer);
                        }
                    }
                }
                PNode::Ref(_, i) | PNode::OutRef(i) => {
                    if let Some(out) = ranges.as_deref_mut() {
                        out.push((at, self.npos(i, e)?));
                    }
                    let Some(next) = at.checked_add(1) else { return self.refuse(Form::Bound, e) };
                    stack.push((i, next, Some(at)));
                }
                PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => stack.push((i, at, ref_at)),
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => {
                    let mut off = at;
                    if let PNode::Adt(k, _) = node {
                        let adt = self.adt_facts(k, e)?;
                        if ranges.is_none() {
                            let Some(base) = start.checked_add(at) else { return self.refuse(Form::Bound, e) };
                            self.adt_implied_param_bounds(k, l, base, adt.lifetimes, adt.is_enum, e)?;
                        }
                        let Some(next) = off.checked_add(adt.lifetimes) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                    for &x in self.list(l, e)? {
                        stack.push((x, off, ref_at));
                        let Some(next) = off.checked_add(self.npos(x, e)?) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Foreign(_) => {}
            }
        }
        Ok(())
    }

    /// The parameters and the return place from the signature's lifetime part: one placeholder
    /// per region, each position of each parameter and of the return type taking its region's;
    /// known among them exactly what the signature states: its declared bounds, `'static`, and
    /// the bounds implied by its types being well formed. Nothing else is known, so a `subset`
    /// the body derives between two placeholders beyond these is a finding (flow.md section 3).
    /// The column is the head record's (D148; [`Facts::sig`]): input `k`'s positions are laid
    /// from child `k`, the return place's from the last ([`Lower::lay_positions`] maps each
    /// position to its slot). A position the flow gives an opaque type or a projection of a
    /// parameter's type is a placeholder of its own, related to nothing but `'static`. A
    /// column that does not line up with the body's types is refused by name
    /// (`SigPositionsUnaligned`), never laid by a guess.
    ///
    /// The body's FUTURE is the exception (an `async fn`'s, or a return-position `impl Future`
    /// whose body is an async block): the declared output is an opaque type, its slots the
    /// lifetimes it captures (edition rules and `use<..>` applied by the definer). The future
    /// has one region of its own, a placeholder that each captured lifetime outlives (the
    /// Reference, "Async functions": the future "holds its arguments"; "Impl trait",
    /// "Capturing"), and no relation between two captured lifetimes.
    fn signature(&mut self, sig: SigLife<'_>, nparams: u32, root: ExprId) -> Result<(), Refusal> {
        let facts: &'b F = self.facts;
        let c_variadic = facts.callee(self.body.owner).map_or(false, |c| c.c_variadic);
        let sig_inputs = sig.inputs();
        let expected_params = if c_variadic { sig_inputs.saturating_add(1) } else { sig_inputs };
        let nparams_usize = usize::try_from(nparams).unwrap_or(usize::MAX);
        let sig_inputs_usize = usize::try_from(sig_inputs).unwrap_or(usize::MAX);
        if !sig.well_formed() || expected_params != nparams || self.body.params.len() != nparams_usize {
            return self.refuse(Form::SigPositionsUnaligned { positions: nparams_usize, regions: sig_inputs_usize, site: SigSite::Arity }, root);
        }
        // The signature is laid: its types' implied bounds on the type parameters are read
        // below (`sig_param_bounds` sets this again where it cannot read them).
        self.load_implied_bounds();
        let mut ranges: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
        let mut laid: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        for i in 0..=nparams {
            let is_out = i == nparams;
            // The trailing `...` parameter of a C-variadic fn definition has type `VaList<'_>`
            // inside the body but no slot in the external C signature column: give each of its
            // lifetime positions a fresh placeholder unrelated to `'static` or other parameters.
            if c_variadic && i == sig_inputs {
                self.signature_c_variadic_param(i, root)?;
                continue;
            }
            let Some(regions) = (if is_out { sig.output() } else { sig.input(i) }) else {
                let site = SigSite::NoChild { input: (!is_out).then_some(i) };
                return self.refuse(Form::SigPositionsUnaligned { positions: nparams_usize, regions: sig_inputs_usize, site }, root);
            };
            let declared = self.sig_declared(sig, if is_out { sig_inputs } else { i }, root)?;
            let (l, t) = if is_out {
                (Local(0), TyD::of(self.adjusted_ty(root)?))
            } else {
                let (p, pat_ty) = self.signature_pattern(i, root)?;
                // A parameter pattern that peels a reference via default binding modes
                // (`fn f([a, b]: &[T; 2])`, `fn f((a, b): &(A, B))`): `pat_ty` holds the
                // type AFTER peeling `&`/`&mut`, whereas the signature's declared input
                // carries the outer reference. Restore that outer `&`/`&mut` via `TyD::wrap`
                // so signature regions align and `bind_pattern` peels it properly.
                let peels = matches!(
                    self.body.pats.get(p.ix()),
                    Some(Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. })
                );
                let mut ty = TyD::of(pat_ty);
                if peels {
                    if let PNode::Ref(dm, _) = self.head_node(declared, root)? {
                        if !matches!(self.node(pat_ty, root)?, PNode::Ref(..)) {
                            ty.wrap = Some(dm);
                        }
                    }
                }
                (Local(1 + i), ty)
            };
            let async_body = is_out && sig.body() != BodyOut::Output;
            if async_body {
                self.async_body = true;
            }
            let rpit_future = is_out && !async_body && matches!(self.node(t.ty, root)?, PNode::Future(..));
            // A non-async RPIT (`fn each(&self) -> impl Iterator<Item = &str>`): the declared
            // output is `PNode::Opaque` whose column slots `regions` are its captured lifetimes
            // and whose head's `Outlives::Type` clauses are its declared `+ 'r` / `+ 'static`
            // item bounds. Every free region of the concrete return type sits inside that opaque,
            // so it must outlive `future_region(regions)` (capturing / E0700) AND every declared
            // `+ 'r` / `+ 'static` item bound of the opaque.
            let future = async_body || rpit_future;
            let mut opaque = None;
            if is_out && !future {
                if let PNode::Opaque(k, _) = self.head_node(declared, root)? {
                    opaque = Some(k);
                }
            }
            // An `async fn`'s body returns its future, the root async block's value (the
            // Reference, "Async functions"; `BodyOut`): ONE region. What the future yields is
            // checked in the root block's own flow, against the written return type
            // (coroutine.rs `async_fn_root`).
            let n = if async_body { 1 } else { self.npos_d(t, root)? };
            if is_out && n == 0 {
                // The body's value has no origin position (it diverges, or the output has
                // none): nothing borrowed can reach the return place.
                self.set_local(l, t, self.origin_start(0, root)?, 0, Identity::Return);
                break;
            }
            let input = (!is_out).then_some(i);
            let unaligned = |site| Form::SigPositionsUnaligned { positions: crate::index32(n), regions: regions.len(), site };
            let mut rpit_laid = grain::RpitLaid::new_in(self.alloc);
            if future {
                let PNode::Opaque(k, _) = self.head_node(declared, root)? else {
                    return self.refuse(unaligned(SigSite::FutureNotOpaque), root);
                };
                opaque = rpit_future.then_some(k);
            } else if opaque.is_none() {
                // A synthetic wrapper occurs only for a peeled input pattern.
                let (inner, slots, first) = if let Some(wm) = t.wrap {
                    let PNode::Ref(dm, inner) = self.head_node(declared, root)? else {
                        return self.refuse(unaligned(SigSite::Wrapped { input }), root);
                    };
                    if dm != wm {
                        return self.refuse(unaligned(SigSite::Wrapped { input }), root);
                    }
                    let Some((&r, rest)) = regions.split_first() else {
                        return self.refuse(unaligned(SigSite::Unlaid { input }), root);
                    };
                    (inner, rest, Some(r))
                } else {
                    (declared, regions, None)
                };
                if !self.lay_over_rpit(inner, t.ty, slots, &mut laid, is_out.then_some(&mut rpit_laid), root)? {
                    return self.refuse(unaligned(SigSite::Unlaid { input }), root);
                }
                if first.is_some() {
                    laid.push(first);
                    laid.as_mut_slice().rotate_right(1);
                }
                if u32::try_from(laid.len()) != Ok(n) {
                    return self.refuse(unaligned(SigSite::Count { input }), root);
                }
            }
            let start = self.signature_bind_origins(l, t, n, regions, &laid, &rpit_laid, async_body, opaque, input, root)?;
            let identity = if is_out { Identity::Return } else { Identity::Arg(l.0) };
            self.set_local(l, t, start, n, identity);
            if !is_out {
                self.vars.push(l);
            }
            self.sig_param_bounds(t, start, root)?;
            self.ref_ranges(t, root, &mut ranges)?;
            self.signature_record_ref_ranges(start, n, &mut ranges, |_| false, root)?;
        }
        // The declared outlives clauses (`'a: 'b` and concrete structural `T: 'r` components).
        self.load_declared_bounds(sig, root)?;
        self.stats.sig_read = true;
        Ok(())
    }

    fn signature_pattern(&self, i: u32, root: ExprId) -> Result<(PatId, PTy), Refusal> {
        let Some(&p) = usize::try_from(i).ok().and_then(|idx| self.body.params.get(idx)) else {
            return self.refuse(Form::Malformed, root);
        };
        Ok((p, self.pattern_type(p)?))
    }

    fn push_local_origin(&mut self, l: Local, o: Origin, mask: &[OriginLive], k: usize) {
        match mask.get(k).copied().unwrap_or(OriginLive::Full) {
            OriginLive::Full => self.b.mentions(l.0, o),
            OriginLive::NoDrop => self.b.mentions_no_drop(l.0, o),
            OriginLive::None => {}
        }
        self.origs.push(o);
    }

    #[inline(never)]
    fn signature_c_variadic_param(&mut self, i: u32, root: ExprId) -> Result<(), Refusal> {
        let t = TyD::of(self.signature_pattern(i, root)?.1);
        let l = Local(1 + i);
        let n = self.npos_d(t, root)?;
        let start = self.origin_start(n, root)?;
        let mut live_mask: ScratchVec<OriginLive, A> = ScratchVec::new_in(self.alloc);
        if n > 0 {
            self.origin_live_mask(t, &mut live_mask, root)?;
        }
        for k in 0..n {
            let o = self.hidden_placeholder();
            self.push_local_origin(l, o, &live_mask, crate::index32(k));
        }
        self.set_local(l, t, start, n, Identity::Arg(l.0));
        self.vars.push(l);
        Ok(())
    }

    #[inline(never)]
    fn signature_bind_origins(
        &mut self,
        l: Local,
        t: TyD,
        n: u32,
        regions: &[Region],
        laid: &[Option<Region>],
        rpit_laid: &grain::RpitLaid<A>,
        async_body: bool,
        top_opaque_key: Option<ItemKey>,
        input: Option<u32>,
        root: ExprId,
    ) -> Result<u32, Refusal> {
        let rpit_opaque = top_opaque_key.is_some();
        let start = self.origin_start(n, root)?;
        let unaligned = |site| Form::SigPositionsUnaligned { positions: crate::index32(n), regions: regions.len(), site };
        // The return value's slots an opaque output relates (each into its region below):
        // its outlives components, never a `dyn`'s predicate slots, which hold the object's
        // own `for<..>` regions (a rigid `dyn_bound_placeholders` entry once the body calls
        // through it or hands it to a generic callee). Rust's hidden-type check reads the
        // type's FREE regions; a region its binder binds is none. Before, every slot was
        // related: `fn granted<'s>(&'s self, on: &'s dyn Fn(&str) -> bool) -> impl Iterator
        // + 's { self.inputs.iter().filter(move |i| i.granted(on)) }` (blaze-manifest
        // native.rs) was "a lifetime must outlive another" at the body: the captured `on`'s
        // predicate placeholder into the opaque's region. KNOWN LOOSENESS (diagnostic only,
        // not soundness: `dyn Tr<'r> + 'o: 'x` iff `'o: 'x`): a NAMED region in a dyn's
        // predicate that the opaque does not capture (`use<..>`) is not reported (E0700).
        let mut free: ScratchVec<bool, A> = ScratchVec::new_in(self.alloc);
        if rpit_opaque || !rpit_laid.slots.is_empty() {
            let walked = self.outlives_slots(t.ty, n, false, &mut free, root)?;
            if walked != n || free.len() != crate::index32(n) {
                return self.refuse(unaligned(SigSite::Count { input }), root);
            }
        }
        if let Some(opaque_k) = top_opaque_key {
            let mut bounds: ScratchVec<Origin, A> = ScratchVec::new_in(self.alloc);
            self.collect_opaque_out_bounds(opaque_k, regions, &mut bounds, root)?;
            let mut slots = ScratchVec::new_in(self.alloc);
            for k in 0..n {
                if free[crate::index32(k)] {
                    slots.push(k);
                }
            }
            self.rpit_outs.push((slots, bounds));
        }
        for &(cap_start, cap_len, opaque_k) in rpit_laid.groups.iter() {
            let Some(end) = cap_start.checked_add(cap_len) else { return self.refuse(Form::Malformed, root) };
            let Some(caps) = rpit_laid.caps.get(crate::index32(cap_start)..crate::index32(end)) else { return self.refuse(Form::Malformed, root) };
            let mut bounds = ScratchVec::new_in(self.alloc);
            self.collect_opaque_out_bounds(opaque_k, caps, &mut bounds, root)?;
            self.rpit_outs.push((ScratchVec::new_in(self.alloc), bounds));
        }
        let mut live_mask: ScratchVec<OriginLive, A> = ScratchVec::new_in(self.alloc);
        if n > 0 && !async_body {
            self.origin_live_mask(t, &mut live_mask, root)?;
        }
        let mut out_late_phs = blaze_own::BTreeMap::new_in(self.alloc);
        // lay_slots appends in output order and drops any suffix it rolls back.
        let mut nested = rpit_laid.slots.iter().copied().peekable();
        for k in 0..crate::index32(n) {
            let o = if async_body {
                self.future_region(regions)
            } else if rpit_opaque {
                // The concrete future's or RPIT opaque's positions: distinct existentials,
                // never one shared placeholder (that would relate independent captures or
                // conflict with invariant positions like `&'static` in a closure). For
                // `rpit_opaque`, each return constrains every free position one-way into
                // `self.rpit_outs` (`future_region(regions)` and each `+ 'r` / `+ 'static`
                // item outlives bound on the opaque).
                self.b.origin(false)
            } else if nested.peek().map_or(false, |&(slot, _)| crate::index32(slot) == k) {
                let Some((slot, gid)) = nested.next() else { return self.refuse(Form::Malformed, root) };
                let Some((slots, _)) = self.rpit_outs.get_mut(crate::index32(gid)) else { return self.refuse(Form::Malformed, root) };
                // A slot under a nested opaque: related into its group's capture region and
                // declared item outlives bounds when it is an outlives component (`free`).
                if free[k] {
                    slots.push(slot);
                }
                self.b.origin(false)
            } else {
                match laid.get(k) {
                    Some(&Some(r)) => {
                        if input.is_none() && matches!(r, Region::Late { .. }) && self.facts.fn_binders() {
                            // Return-position higher-ranked binder (`-> for<'x> fn(...)` or
                            // `-> &dyn for<'x> Fn(...)`): supertype position requires a rigid
                            // placeholder (rust-lang/rust#25860), never an existential.
                            if let Some(&existing) = out_late_phs.get(&r) {
                                existing
                            } else {
                                let ph = self.b.origin(true);
                                let st = self.universal(Region::Static);
                                self.b.known(st, ph);
                                out_late_phs.insert(r, ph);
                                ph
                            }
                        } else {
                            self.universal(r)
                        }
                    }
                    // An opaque type's or a projection's one position (`lay_positions`).
                    Some(&None) => self.hidden_placeholder(),
                    None => return self.refuse(Form::Malformed, root),
                }
            };
            self.push_local_origin(l, o, &live_mask, k);
        }
        if nested.next().is_some() {
            return self.refuse(Form::Malformed, root);
        }
        Ok(start)
    }

    /// Reference spans nest or are disjoint. Link each free position to its
    /// closest enclosing reference. Transitivity supplies the other ancestors.
    fn ref_edges(
        &mut self,
        len: u32,
        ranges: &mut [(u32, u32)],
        skip: impl Fn(usize) -> bool,
        mut edge: impl FnMut(&mut Self, usize, usize),
        e: ExprId,
    ) -> Result<(), Refusal> {
        if ranges.is_empty() {
            return Ok(());
        }
        ranges.sort_unstable();
        let mut parents: SmallStack<(u32, u32), 16, A> = SmallStack::new_in(self.alloc);
        let mut current: Option<(u32, u32)> = None;
        let mut next = 0;
        for k in 0..len {
            while current.map_or(false, |(_, end)| k > end) {
                current = parents.pop();
            }
            let bound = skip(crate::index32(k));
            if let Some((at, _)) = current {
                if !bound {
                    edge(self, crate::index32(k), crate::index32(at));
                }
            }
            if let Some(&(at, inner)) = ranges.get(next) {
                if at != k {
                    continue;
                }
                next += 1;
                let Some(end) = at.checked_add(inner) else { return self.refuse(Form::Malformed, e) };
                if end >= len || current.map_or(false, |(_, last)| end > last) {
                    return self.refuse(Form::Malformed, e);
                }
                if !bound && inner != 0 {
                    if let Some(parent) = current {
                        parents.push(parent);
                    }
                    current = Some((at, end));
                }
            }
        }
        if next != ranges.len() {
            return self.refuse(Form::Malformed, e);
        }
        Ok(())
    }

    fn signature_record_ref_ranges(
        &mut self,
        start: u32,
        len: u32,
        ranges: &mut [(u32, u32)],
        bound: impl Fn(usize) -> bool,
        root: ExprId,
    ) -> Result<(), Refusal> {
        if start.checked_add(len).map_or(true, |end| crate::index32(end) > self.origs.len()) {
            return self.refuse(Form::Malformed, root);
        }
        let start = crate::index32(start);
        self.ref_edges(len, ranges, |k| bound(start + k), |this, k, at| {
            let (o, outer) = (this.origs[start + k], this.origs[start + at]);
            if o != outer && this.plant != Plant::NoKnown {
                this.b.known(o, outer);
            }
        }, root)
    }

    /// The declared type of child `k` of `sig`'s column: input `k`, or the output at
    /// `sig.inputs()` (the column is laid over `FnPtr(inputs.., output)`, D148; the head
    /// record's types are the store's table, the lowering's `tys`).
    fn sig_declared(&self, sig: SigLife<'_>, k: u32, e: ExprId) -> Result<PTy, Refusal> {
        let PNode::FnPtr(l, _) = self.head_node(sig.regions().col.ty(), e)? else {
            return self.refuse(Form::SigColumnRoot, e);
        };
        let kids = self.head_list(l, e)?;
        match kids.get(crate::index32(k)) {
            Some(&t) => Ok(t),
            None => self.refuse(Form::SigPositionsUnaligned { positions: crate::index32(k).saturating_add(1), regions: kids.len(), site: SigSite::ColumnShort }, e),
        }
    }

    /// A declared type of a head record's column, read in the columns' table
    /// ([`Facts::region_tys`]; the checked record's when the facts give none). Never a type of
    /// the body's: its `PTy`s number another table.
    fn head_node(&self, t: PTy, e: ExprId) -> Result<PNode, Refusal> {
        let tys = self.facts.region_tys().unwrap_or(self.tys);
        match tys.node(t) {
            Ok(n) => Ok(n),
            Err(_) => self.refuse(Form::SigColumnType, e),
        }
    }

    /// [`Lower::head_node`]'s list.
    fn head_list(&self, l: List, e: ExprId) -> Result<&[PTy], Refusal> {
        match self.facts.region_tys().unwrap_or(self.tys).list(l) {
            Ok(s) => Ok(s),
            Err(_) => self.refuse(Form::SigColumnType, e),
        }
    }

    /// Map a declared type's column onto the flow's origin positions. Most types
    /// consume the column unchanged. Only hidden subtrees require a second walk:
    /// a trait object keeps its object lifetime, a projection or opaque gets one
    /// placeholder, and a fn item has no position. Their children are skipped.
    fn lay_positions(&self, t: PTy, slots: &[Region], out: &mut ScratchVec<Option<Region>, A>, e: ExprId) -> Result<bool, Refusal> {
        out.clear();
        let arity = one_call::FactsArity { facts: self.facts };
        let heads = crate::Columns::new(self.facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let mut stack: SmallStack<PTy, 16, A> = SmallStack::new_in(self.alloc);
        let mut regular = 0u32;
        let mut apart = 0u32;
        let mut extent = 0u32;
        let mut at = 0usize;
        for laying in [false, true] {
            let mut steps = 0u32;
            stack.push(t);
            while let Some(x) = stack.pop() {
                steps += 1;
                if steps > MOST_POSITIONS {
                    return self.refuse(Form::Bound, e);
                }
                let node = self.head_node(x, e)?;
                let own = match node {
                    PNode::Ref(_, i) | PNode::OutRef(i) => {
                        stack.push(i);
                        1
                    }
                    PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => {
                        stack.push(i);
                        0
                    }
                    PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) | PNode::Adt(_, l) => {
                        let n = if let PNode::Adt(k, _) = node { self.adt_facts(k, e)?.lifetimes } else { 0 };
                        let children = self.head_list(l, e)?;
                        if laying {
                            for &child in children.iter().rev() {
                                stack.push(child);
                            }
                        } else {
                            stack.extend_from_slice(children);
                        }
                        n
                    }
                    PNode::Dynamic(_) | PNode::Opaque(..) | PNode::Alias { .. } | PNode::FnDef(..) => {
                        let object = u32::from(matches!(node, PNode::Dynamic(_)));
                        if !laying {
                            apart += 1;
                            let Some(next) = regular.checked_add(object) else { return Ok(false) };
                            regular = next;
                            continue;
                        }
                        if object != 0 {
                            let Some(&r) = slots.get(at) else { return Ok(false) };
                            out.push(Some(r));
                        } else if !matches!(node, PNode::FnDef(..)) {
                            out.push(None);
                        }
                        // A single subtree consumes the remainder. Several can share
                        // a nonempty remainder only if every exact count is known.
                        if apart > 1 && extent != 0 {
                            let Ok(n) = crate::RegionTypes::count(&heads, x) else { return Ok(false) };
                            if n.get() < object {
                                return Ok(false);
                            }
                            let Some(next) = at.checked_add(n.len()) else { return Ok(false) };
                            at = next;
                        } else {
                            let Some(next) = at.checked_add(crate::index32(object)).and_then(|i| i.checked_add(crate::index32(extent))) else { return Ok(false) };
                            at = next;
                        }
                        continue;
                    }
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                    | PNode::Never | PNode::Param(_) => 0,
                    PNode::ConstValue { .. } | PNode::ConstParam(_) if self.plant != Plant::ConstArgUnlaid => 0,
                    PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Closure { .. } | PNode::Future(..)
                    | PNode::Coroutine { .. } | PNode::Infer | PNode::Error | PNode::ExTrait(..) | PNode::ExProj { .. }
                    | PNode::ExAuto(_) | PNode::Foreign(_) => return Ok(false),
                };
                if laying {
                    for _ in 0..own {
                        let Some(&r) = slots.get(at) else { return Ok(false) };
                        out.push(Some(r));
                        at += 1;
                    }
                } else {
                    let Some(next) = regular.checked_add(own) else { return Ok(false) };
                    regular = next;
                }
            }
            if !laying {
                let Ok(count) = u32::try_from(slots.len()) else { return self.refuse(Form::Bound, e) };
                let Some(rest) = count.checked_sub(regular) else { return Ok(false) };
                extent = rest;
                if apart == 0 {
                    if extent != 0 {
                        return Ok(false);
                    }
                    for &r in slots {
                        out.push(Some(r));
                    }
                    return Ok(true);
                }
                if apart > 1 && self.plant == Plant::HiddenSubtreesApart {
                    return Ok(false);
                }
            }
        }
        Ok(at == slots.len())
    }

    /// [`Lower::lay_positions`] carried over to the BODY's type `body_t` of the same value (a
    /// parameter's, the return place's), position by position in the flow's order. The two
    /// walks agree everywhere but under a declared projection or opaque type: the head keeps
    /// `<TempoNode as Node<A>>::ComponentsBuilder` (ONE position, its slots apart), the checked
    /// body has its normalization (an ADT of any count of positions, often none). Each of the
    /// normalized subtree's positions is then a hidden position (`None`: a placeholder of its
    /// own, related to nothing but `'static`, as the projection's one was): the signature says
    /// nothing of a region inside a normalization, and knowing less of a placeholder is never
    /// unsound. Laid by the declared walk alone, the counts differed and the body was refused
    /// `SigPositionsUnaligned` (tempo node-launcher `launch(builder: TempoLaunchBuilder)`).
    /// `false` where the two types differ in shape anywhere else (the caller refuses by name).
    ///
    /// A declared projection whose impl the type checker selected (design B, head VERSION 26:
    /// the column lays `<T as Tr>::Name` as the alias node, its slots the trait's lifetimes,
    /// the GAT's own, then each argument's, the self type first) is laid THROUGH that impl
    /// ([`Lower::lay_through_impl`]): `get<'a>(x: <Wrap<'a> as Tr>::A) -> &'a u8 { x.0 }` with
    /// `impl<'i> Tr for Wrap<'i> { type A = Inner<'i>; }` lays `x`'s `Inner` position as `'a`,
    /// as rustc's normalized signature has it. `Selected::Generic` (`<T as Tr>::A`, `T` a
    /// parameter): the placeholders above, exactly the signature's word. Anything else that
    /// cannot be laid (no row, an unanswered or disagreeing row, a head not read, a binding
    /// that does not map) is placeholders noted as stricter ([`Form::ProjectionUnbound`] in
    /// [`Lowered::coarse`]): they read regions the impl ties as unrelated, so a body with a
    /// finding is refused by that name, never given the finding (rule 3).
    ///
    /// In the rule's grain (grain.rs `Grain::lay`): this walk under the positions; under the
    /// slot grain grain.rs `lay_slots`, the same rule over every slot.
    fn lay_over(&self, declared: PTy, body_t: PTy, slots: &[Region], out: &mut ScratchVec<Option<Region>, A>, e: ExprId) -> Result<bool, Refusal> {
        <R::Grain as grain::Grain>::lay(self, declared, body_t, slots, out, None, e)
    }

    fn lay_over_rpit(
        &self,
        declared: PTy,
        body_t: PTy,
        slots: &[Region],
        out: &mut ScratchVec<Option<Region>, A>,
        rpit: Option<&mut grain::RpitLaid<A>>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        <R::Grain as grain::Grain>::lay(self, declared, body_t, slots, out, rpit, e)
    }

    /// [`Lower::lay_over`]; `through_impls` false inside an impl's value (its projections are
    /// not the signature's, so the signature's rows do not answer them: a normalized one there
    /// is refused, `ProjectionUnbound::InsideImplValue`).
    fn lay_over_in(&self, declared: PTy, body_t: PTy, slots: &[Region], out: &mut ScratchVec<Option<Region>, A>, through_impls: bool, e: ExprId) -> Result<bool, Refusal> {
        use crate::RegionTypes;
        let mut laid: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        if !self.lay_positions(declared, slots, &mut laid, e)? {
            return Ok(false);
        }
        out.clear();
        let facts: &'b F = self.facts;
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        // The cursor into `slots` (the column's pre-order: a node's own slots, then its
        // children's in order, as this walk visits them). `Err(why)` once a count is not known:
        // then no projection after it is laid through its impl (placeholders noted
        // `SlotsUncounted { why }`).
        let mut sc: Result<usize, Uncounted> = Ok(0);
        let mut stack: SmallStack<(PTy, PTy), 16, A> = SmallStack::new_in(self.alloc);
        stack.push((declared, body_t));
        let mut at = 0usize;
        let mut steps = 0u32;
        while let Some((d, b)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let (dn, bn) = (self.head_node(d, e)?, self.node(b, e)?);
            // The slots of `d` this walk does not descend into (all of them for a node it
            // does not open), and its own (for one it opens).
            let here = sc;
            let opens = matches!(
                (dn, bn),
                (PNode::Ref(..), PNode::Ref(..))
                    | (PNode::OutRef(_), PNode::OutRef(_))
                    | (PNode::Ptr(..), PNode::Ptr(..))
                    | (PNode::Slice(_), PNode::Slice(_))
                    | (PNode::Pat(..), PNode::Pat(..))
                    | (PNode::Array(..), PNode::Array(..))
                    | (PNode::Tuple(_), PNode::Tuple(_))
                    | (PNode::Union(_), PNode::Union(_))
                    | (PNode::FnPtr(..), PNode::FnPtr(..))
                    | (PNode::Adt(..), PNode::Adt(..))
            ) || matches!((dn, bn), (PNode::Record(s1, _), PNode::Record(s2, _)) if s1 == s2);
            let step = if opens { heads.own(d) } else { heads.count(d) };
            sc = match (sc, step) {
                (Ok(s), Ok(n)) => s.checked_add(n.len()).ok_or(Uncounted::Overflow),
                (Err(why), _) => Err(why),
                (Ok(_), Err(unknown)) => Err(Uncounted::of(unknown)),
            };
            match (dn, bn) {
                (PNode::Opaque(..) | PNode::Alias { .. }, PNode::Opaque(..) | PNode::Alias { .. })
                | (PNode::Dynamic(_), PNode::Dynamic(_)) => {
                    let Some(&r) = laid.get(at) else { return Ok(false) };
                    out.push(r);
                    at += 1;
                }
                (PNode::Opaque(..) | PNode::Alias { .. }, _) => {
                    if laid.get(at).is_none() {
                        return Ok(false);
                    }
                    at += 1;
                    let before = out.len();
                    let mine = match (here, sc) {
                        (Ok(lo), Ok(hi)) => slots.get(lo..hi).ok_or_else(|| {
                            match (u32::try_from(lo), u32::try_from(hi), u32::try_from(slots.len())) {
                                (Ok(lo), Ok(hi), Ok(len)) => Uncounted::ColumnShort { lo, hi, len },
                                (Err(_), _, _) | (_, Err(_), _) | (_, _, Err(_)) => Uncounted::Overflow,
                            }
                        }),
                        (Err(why), _) | (_, Err(why)) => Err(why),
                    };
                    // An opaque type keeps its placeholders (only its bounds are known); a
                    // projection is laid through its selected impl, placeholders where it is
                    // `Selected::Generic` (exact), and placeholders NOTED as stricter where it
                    // could not be laid (`Lower::unbound`: refused only on a finding).
                    let through = if let PNode::Alias { trait_, name, .. } = dn {
                        match mine {
                            Ok(_) | Err(_) if !through_impls => self.unbound(trait_, ProjectionUnbound::InsideImplValue, e),
                            Err(why) => self.unbound(trait_, ProjectionUnbound::SlotsUncounted { why }, e),
                            Ok(mine) => self.lay_through_impl(&heads, (trait_, name), d, b, mine, out, e)?,
                        }
                    } else {
                        Through::Placeholders
                    };
                    if through == Through::Placeholders {
                        out.truncate(before);
                        for _ in 0..self.npos(b, e)? {
                            out.push(None);
                        }
                    }
                }
                // A fn item has no position in the flow, nor a type parameter; what the body has
                // in their place (a normalization, an impl's `Self` substituted) is hidden as
                // above: the signature names no region inside it.
                (PNode::FnDef(..), _) | (PNode::Param(_), _) if dn != bn => {
                    for _ in 0..self.npos(b, e)? {
                        out.push(None);
                    }
                }
                (PNode::Ref(_, di), PNode::Ref(_, bi)) | (PNode::OutRef(di), PNode::OutRef(bi)) => {
                    let Some(&r) = laid.get(at) else { return Ok(false) };
                    out.push(r);
                    at += 1;
                    stack.push((di, bi));
                }
                (PNode::Ptr(_, di), PNode::Ptr(_, bi))
                | (PNode::Slice(di), PNode::Slice(bi))
                | (PNode::Pat(di, _), PNode::Pat(bi, _))
                | (PNode::Array(di, _), PNode::Array(bi, _)) => stack.push((di, bi)),
                (PNode::Tuple(dl), PNode::Tuple(bl))
                | (PNode::Union(dl), PNode::Union(bl))
                | (PNode::FnPtr(dl, _), PNode::FnPtr(bl, _))
                | (PNode::Record(_, dl), PNode::Record(_, bl))
                | (PNode::Adt(_, dl), PNode::Adt(_, bl)) => {
                    if matches!((dn, bn), (PNode::Record(a, _), PNode::Record(b, _)) if a != b) {
                        return Ok(false);
                    }
                    if let (PNode::Adt(dk, _), PNode::Adt(bk, _)) = (dn, bn) {
                        if dk != bk {
                            return Ok(false);
                        }
                        let Some(end) = at.checked_add(crate::index32(self.adt_facts(dk, e)?.lifetimes)) else { return Ok(false) };
                        let Some(own) = laid.get(at..end) else { return Ok(false) };
                        out.extend_from_slice(own);
                        at = end;
                    }
                    let (ds, bs) = (self.head_list(dl, e)?, self.list(bl, e)?);
                    if ds.len() != bs.len() {
                        return Ok(false);
                    }
                    for (&x, &y) in ds.iter().zip(bs.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Param(_),
                    _,
                ) if dn == bn => {}
                (PNode::ConstValue { .. } | PNode::ConstParam(_), PNode::ConstValue { .. } | PNode::ConstParam(_)) => {}
                (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_), _) => return Ok(false),
            }
        }
        Ok(at == laid.len())
    }

    /// The impl the type checker selected for the body's own signature's projections onto
    /// `trait_`'s `name`: its rows at the body's root (`Checked::selected_at(root)`, filed by
    /// the type check for the signature it normalized, D-sig-rows). Order-free: EVERY such row
    /// must name the same impl (`Ok(Some(imp))`), or every one be `Selected::Generic`
    /// (`Ok(None)`: placeholders). When multiple rows for `(trait_, name)` exist for distinct
    /// projected arguments (e.g. two concrete `SolType::Token` elements in one tuple), `key_args`
    /// disambiguates by matching each argument's erased head/structure against `r.args`.
    fn sig_impl(
        &self,
        heads: &crate::Columns<'_>,
        trait_: ItemKey,
        name: Name,
        key_args: Option<&[PTy]>,
    ) -> Result<Option<ItemKey>, ProjectionUnbound> {
        use crate::RegionTypes;
        use blaze_typeck::Selected;
        let classify = |filter: bool| -> Result<Option<ItemKey>, ProjectionUnbound> {
            let mut found: Option<ItemKey> = None;
            let (mut any, mut generic) = (false, false);
            for r in self.ck.selected_at(self.body.root).iter().filter(|r| r.trait_ == trait_ && r.name == Some(name)) {
                if filter && key_args.map_or(false, |want| !self.sig_args_match(heads, want, r.args)) {
                    continue;
                }
                any = true;
                match r.selected {
                    Selected::Impl { imp, .. } if found.map_or(true, |f| f == imp) => found = Some(imp),
                    Selected::Impl { .. } => return Err(ProjectionUnbound::RowsDisagree),
                    // FROZEN path (D190): the sources the record now names read as before they
                    // were named (`Generic`, `NotImpl`).
                    Selected::Generic | Selected::ParamEnv { .. } | Selected::OpaqueBound | Selected::ObjectBound => generic = true,
                    Selected::NotImpl | Selected::Builtin => return Err(ProjectionUnbound::RowNotImpl),
                    Selected::Unanswered => return Err(ProjectionUnbound::RowUnanswered),
                }
            }
            match (any, generic, found) {
                (true, true, Some(_)) => Err(ProjectionUnbound::RowsDisagree),
                (true, true, None) => Ok(None),
                (true, false, Some(imp)) => Ok(Some(imp)),
                // No row (an `Impl` row always sets `found`).
                (false, ..) | (true, false, None) => Err(ProjectionUnbound::NoRow),
            }
        };
        match classify(false) {
            Err(ProjectionUnbound::RowsDisagree) if key_args.is_some() => classify(true).or(Err(ProjectionUnbound::RowsDisagree)),
            Err(ProjectionUnbound::NoRow) => {
                if let Some(oti) = self.facts.owner_trait_impl(trait_) {
                    let self_ok = match key_args.and_then(|ks| ks.first().copied()) {
                        None => true,
                        Some(st) => heads.node(st).map_or(false, |node| match oti.self_shape {
                            SelfShape::Adt(k) => matches!(node, PNode::Adt(a, _) if k == a),
                            SelfShape::Ref(m) => matches!(node, PNode::Ref(n, _) if m == n),
                            SelfShape::Ptr(m) => matches!(node, PNode::Ptr(n, _) if m == n),
                            SelfShape::Tuple(n) => matches!(node, PNode::Tuple(_)) && heads.kids(st).map_or(false, |ks| ks.len() == n),
                            SelfShape::Bool => node == PNode::Bool,
                            SelfShape::Char => node == PNode::Char,
                            SelfShape::Int(i) => node == PNode::Int(i),
                            SelfShape::Uint(u) => node == PNode::Uint(u),
                            SelfShape::Float(f) => node == PNode::Float(f),
                            SelfShape::Str => node == PNode::Str,
                            SelfShape::Slice => matches!(node, PNode::Slice(_)),
                            SelfShape::Array => matches!(node, PNode::Array(..)),
                        }),
                    };
                    if self_ok {
                        return Ok(Some(oti.imp));
                    }
                }
                Err(ProjectionUnbound::NoRow)
            }
            other => other,
        }
    }

    /// Whether erased argument list `want` (in `heads`) structurally matches `row_args` (in
    /// `self.tys`). Both sides share the body owner's rigid type-parameter numbering (`Param(p)`
    /// matches only `Param(p)` via `head_eq`); an unnormalized `Alias` or `Infer` on either side
    /// does not prove a mismatch (returns `true` for that position so the caller falls back to
    /// `RowsDisagree` if ambiguous).
    fn sig_args_match(&self, heads: &crate::Columns<'_>, want: &[PTy], row_args: List) -> bool {
        let Ok(rargs) = self.tys.list(row_args) else { return false };
        let arity = one_call::FactsArity { facts: self.facts };
        let body = crate::Columns::new(self.tys, &arity, &arity);
        self.projection_args_match(heads, want, rargs, Some(&body))
    }

    /// A selected row uses the body's erased types. Two owner clauses use the
    /// same head table and require exact structural equality instead.
    fn projection_args_match(&self, heads: &crate::Columns<'_>, want: &[PTy], args: &[PTy], body: Option<&crate::Columns<'_>>) -> bool {
        use crate::RegionTypes;
        if want.len() != args.len() {
            return false;
        }
        let rhs = body.unwrap_or(heads);
        let mut stack: SmallStack<(PTy, PTy), 16, A> = SmallStack::new_in(self.alloc);
        for (&a, &b) in want.iter().zip(args.iter()) {
            stack.push((a, b));
        }
        let mut steps = 0u32;
        while let Some((a, b)) = stack.pop() {
            steps += 1;
            if steps > 128 {
                return false;
            }
            let (Ok(na), Ok(nb)) = (heads.node(a), rhs.node(b)) else { return false };
            if body.is_some() {
                if matches!(na, PNode::Alias { .. } | PNode::Infer) || matches!(nb, PNode::Alias { .. } | PNode::Infer) {
                    continue;
                }
                if matches!(na, PNode::ConstValue { .. } | PNode::ConstParam(_)) && matches!(nb, PNode::ConstValue { .. } | PNode::ConstParam(_)) {
                    continue;
                }
            }
            if !crate::head_eq(na, nb) {
                return false;
            }
            let (Ok(ka), Ok(kb)) = (heads.kids(a), rhs.kids(b)) else { return false };
            if ka.len() != kb.len() {
                return false;
            }
            for k in 0..ka.len() {
                let (Some(ca), Some(cb)) = (ka.get(k), kb.get(k)) else { return false };
                stack.push((ca, cb));
            }
        }
        true
    }

    /// One declared projection `<S as trait_>::name` (`alias`: its trait and name;
    /// `d` its node, `mine` its slots in the signature's column) laid over the body's
    /// normalization `b` through the selected impl's head record (D148, design B):
    ///
    /// 1. The impl's lifetimes are bound from the alias's self-type slots against the impl's
    ///    self type column (`RegionFacts::impl_header`: `Wrap<'i>` is `[Param(0)]`, so `'i` is
    ///    the alias's `Wrap<'a>` slot, `'a`). The Reference, "Generic implementations" (E0207):
    ///    an impl's lifetime appears in its self type or trait reference; one only in the
    ///    trait's arguments stays unbound (its positions placeholders).
    /// 2. The `type name = U;` value's column (`RegionFacts::impl_assoc`, the impl's numbering)
    ///    is laid over `b` as the flow's positions, each `Param(i)` replaced by its binding,
    ///    `'static` kept, anything unbound a placeholder (`None`).
    ///
    /// [`Through::Placeholders`] exactly where every row is `Selected::Generic`. Placeholders
    /// NOTED as stricter ([`Lower::unbound`]: [`Form::ProjectionUnbound`], each step its
    /// [`ProjectionUnbound`], the body refused by it only if it has a finding): no row or no
    /// impl selected; the impl's head not read; a GAT's own lifetimes (not numbered here); a
    /// self type of another slot count (`impl<T> Tr for Vec<T>` with `Vec<&'a u8>`: `T`'s
    /// regions are not the impl's); one impl lifetime bound to two regions; the value not of
    /// `b`'s shape. Placeholders are sound (they know less) but make false findings there
    /// (`get` above: its `'a` and `x`'s position unrelated, "a lifetime must outlive another"):
    /// those are now the refusal, never a finding.
    ///
    /// UNSURE (not run): which of these steps names front2_impl_reads.rs `get`.
    ///
    /// Read list (rule 21): the impl's `impl_header` and `impl_assoc` are its head record's,
    /// so the impl's regions digest must be in the body's reads (blaze-ladder borrows.rs files
    /// a head read for every impl a `selected` row names: an edit to `type A = ..;` rechecks
    /// the body).
    #[expect(clippy::too_many_arguments, reason = "one projection, every part named")]
    fn lay_through_impl(
        &self,
        heads: &crate::Columns<'_>,
        alias: (ItemKey, Name),
        d: PTy,
        b: PTy,
        mine: &[Region],
        out: &mut ScratchVec<Option<Region>, A>,
        e: ExprId,
    ) -> Result<Through, Refusal> {
        use crate::{Kids, RegionTypes};
        let (trait_, name) = alias;
        let key_args = match heads.kids(d) {
            Ok(Kids::List(args)) => Some(args),
            Ok(Kids::None | Kids::One(_) | Kids::ListThen(..)) | Err(_) => None,
        };
        let imp = match self.sig_impl(heads, trait_, name, key_args) {
            Ok(Some(imp)) => imp,
            Ok(None) => {
                if self.lay_through_owner_exproj(heads, trait_, name, d, b, mine, out, e)? {
                    return Ok(Through::Laid);
                }
                return Ok(Through::Placeholders);
            }
            Err(ProjectionUnbound::NoRow) => {
                if self.lay_through_owner_exproj(heads, trait_, name, d, b, mine, out, e)? {
                    return Ok(Through::Laid);
                }
                return Ok(self.unbound(trait_, ProjectionUnbound::NoRow, e));
            }
            Err(why) => return Ok(self.unbound(trait_, why, e)),
        };
        let regions = self.facts.regions();
        let Ok((self_col, trait_col)) = regions.impl_header(imp) else { return Ok(self.unbound(trait_, ProjectionUnbound::ImplHeaderUnread, e)) };
        let Ok(value) = regions.impl_assoc(imp, name) else { return Ok(self.unbound(trait_, ProjectionUnbound::ImplAssocUnread, e)) };
        let Ok(params) = regions.lifetime_params(imp) else { return Ok(self.unbound(trait_, ProjectionUnbound::ImplParamsUnread, e)) };
        let Ok(own) = heads.own(d) else { return Ok(self.unbound(trait_, ProjectionUnbound::GatLifetimes, e)) };
        let own_len = own.len();
        let trait_own: &[Region] = match trait_col {
            Some(tc) => tc.own(),
            None if own_len == 0 => &[],
            None => return Ok(self.unbound(trait_, ProjectionUnbound::GatLifetimes, e)),
        };
        let tl = trait_own.len();
        if own_len < tl {
            return Ok(self.unbound(trait_, ProjectionUnbound::GatLifetimes, e));
        }
        let Some(decl_trait_lts) = mine.get(..tl) else { return Ok(self.unbound(trait_, ProjectionUnbound::GatLifetimes, e)) };
        let Some(decl_gat_lts) = mine.get(tl..own_len) else { return Ok(self.unbound(trait_, ProjectionUnbound::GatLifetimes, e)) };
        let Some(after_own) = mine.get(own_len..) else { return Ok(self.unbound(trait_, ProjectionUnbound::GatLifetimes, e)) };
        let Some(&self_ty) = key_args.and_then(|args| args.first()) else { return Ok(self.unbound(trait_, ProjectionUnbound::SelfTypeUnread, e)) };
        let Ok(self_n) = heads.count(self_ty) else { return Ok(self.unbound(trait_, ProjectionUnbound::SelfTypeUnread, e)) };
        let Ok(imp_slots) = u32::try_from(self_col.as_slice().len()) else { return self.refuse(Form::Bound, e) };
        let differ = ProjectionUnbound::SelfSlotsDiffer { imp: imp_slots, declared: self_n.get() };
        let Some(decl_self) = after_own.get(..self_n.len()) else { return Ok(self.unbound(trait_, differ, e)) };
        if self_col.as_slice().len() != decl_self.len() {
            return Ok(self.unbound(trait_, differ, e));
        }
        // Allocate only bindings present in the header, even for a sparse parameter numbering.
        let mut bind = blaze_own::BTreeMap::new_in(self.alloc);
        let count = params.count();
        for (&ir, &dr) in trait_own.iter().zip(decl_trait_lts.iter()).chain(self_col.as_slice().iter().zip(decl_self.iter())) {
            match ir {
                Region::Param(i) => {
                    if i >= count {
                        return Ok(self.unbound(trait_, ProjectionUnbound::SelfRegionUnnumbered, e));
                    }
                    if bind.insert(i, dr).map_or(false, |x| x != dr) {
                        return Ok(self.unbound(trait_, ProjectionUnbound::BoundTwice, e));
                    }
                }
                // `impl Tr for Wrap<'static>`: the alias's region there is shown `'static` by
                // the selection itself; nothing is bound.
                Region::Static => {}
                Region::Late { .. } => return Ok(self.unbound(trait_, ProjectionUnbound::SelfRegionUnnumbered, e)),
            }
        }
        let mut vlaid: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        if !self.lay_over_in(value.ty(), b, value.as_slice(), &mut vlaid, false, e)? {
            return Ok(self.unbound(trait_, ProjectionUnbound::ValueUnaligned, e));
        }
        for &v in vlaid.iter() {
            out.push(match v {
                Some(Region::Param(i)) => bind.get(&i).copied(),
                Some(Region::Static) => Some(Region::Static),
                Some(Region::Late { binder: u32::MAX, var }) => usize::try_from(var).ok().and_then(|idx| decl_gat_lts.get(idx)).copied(),
                Some(Region::Late { .. }) | None => None,
            });
        }
        Ok(Through::Laid)
    }

    /// Lays a declared signature projection `<S as trait_>::name` (`d`, `mine`) over the body's
    /// normalized type `b` through a unique matching `ExProj` `where`-clause on the body's own
    /// head (e.g. `where V: Visitor<'de, Value = Content<'de>>` in `serde`, `tokio-util`,
    /// `brotli` where typeck recorded `Selected::ParamEnv`). Returns `Ok(true)` iff a unique
    /// unambiguous `ExProj` clause matched both erased arguments and input region slots and its
    /// term column aligned with `b`; returns `Ok(false)` otherwise so the caller keeps sound
    /// placeholders.
    #[expect(clippy::too_many_arguments, reason = "one signature projection laid through owner ExProj")]
    fn lay_through_owner_exproj(
        &self,
        heads: &crate::Columns<'_>,
        trait_: ItemKey,
        name: Name,
        d: PTy,
        b: PTy,
        mine: &[Region],
        out: &mut ScratchVec<Option<Region>, A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        use crate::{Kids, RegionTypes};
        let Ok(owner_clauses) = self.facts.regions().clauses(self.body.owner) else {
            return Ok(false);
        };
        let Ok(Kids::List(d_args)) = heads.kids(d) else {
            return Ok(false);
        };
        let Ok(own) = heads.own(d) else {
            return Ok(false);
        };
        let mut matched: Option<(PTy, &[Region], u32, blaze_own::BTreeMap<u32, Region, A>, ScratchVec<Option<Region>, A>)> = None;
        'clauses: for cv in owner_clauses {
            let Ok(PNode::ExProj { trait_: ct, name: cn, .. }) = heads.node(cv.col.ty()) else {
                continue;
            };
            if ct != trait_ || cn != name {
                continue;
            }
            let Ok(Kids::ListThen(c_args, c_term)) = heads.kids(cv.col.ty()) else {
                continue;
            };
            if c_args.len() != d_args.len() || cv.col.own().len() != own.len() {
                continue;
            }
            // Preserve the independent step budget for each argument.
            if !d_args.iter().zip(c_args.iter()).all(|(&dk, &ck)| self.projection_args_match(heads, &[dk], &[ck], None)) {
                continue;
            }
            let Ok(c_args_u32) = u32::try_from(c_args.len()) else {
                continue;
            };
            let Some(c_term_slots) = cv.col.child(c_args_u32) else {
                continue;
            };
            let all = cv.col.as_slice();
            if all.len().checked_sub(c_term_slots.len()) != Some(mine.len()) {
                continue;
            }
            let mut late_map = blaze_own::BTreeMap::new_in(self.alloc);
            for (&clause_r, &arg_r) in all.iter().zip(mine.iter()) {
                match clause_r {
                    Region::Late { binder: 0, var } if var < cv.binders => {
                        if late_map.insert(var, arg_r).map_or(false, |prev| prev != arg_r) {
                            continue 'clauses;
                        }
                    }
                    Region::Late { .. } | Region::Static | Region::Param(_) => {
                        if clause_r != arg_r {
                            continue 'clauses;
                        }
                    }
                }
            }
            let mut resolved_sig = ScratchVec::with_capacity_in(c_term_slots.len(), self.alloc);
            for &r in c_term_slots {
                resolved_sig.push(match r {
                    Region::Late { binder: 0, var } if var < cv.binders => {
                        let Some(&sub) = late_map.get(&var) else { continue 'clauses };
                        Some(sub)
                    }
                    Region::Param(_) | Region::Static => Some(r),
                    Region::Late { .. } => None,
                });
            }
            match &matched {
                None => matched = Some((c_term, c_term_slots, cv.binders, late_map, resolved_sig)),
                Some((pt, _, _, _, pr)) if *pt == c_term && pr.as_slice() == resolved_sig.as_slice() => {}
                Some(_) => return Ok(false),
            }
        }
        let Some((c_term, c_term_slots, cv_binders, late_map, _)) = matched else {
            return Ok(false);
        };
        let mut vlaid: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        if !self.lay_over_in(c_term, b, c_term_slots, &mut vlaid, false, e)? {
            return Ok(false);
        }
        for &v in vlaid.iter() {
            out.push(match v {
                Some(Region::Late { binder: 0, var }) if var < cv_binders => late_map.get(&var).copied(),
                Some(Region::Param(i)) => Some(Region::Param(i)),
                Some(Region::Static) => Some(Region::Static),
                Some(Region::Late { .. }) | None => None,
            });
        }
        Ok(true)
    }

    /// A projection of `trait_` that could not be laid through its impl (`why`): its
    /// normalization's positions are placeholders, a STRICTER reading than Rust's (a
    /// placeholder is known to outlive nothing but what outlives `'static`, so knowing less of
    /// it only adds findings), noted as `Form::ProjectionUnbound` ([`Lowered::coarse`]): the
    /// body is refused by that name only if it has a finding.
    fn unbound(&self, trait_: ItemKey, why: ProjectionUnbound, e: ExprId) -> Through {
        self.coarse_step(Form::ProjectionUnbound { trait_, why, cause: None }, e);
        Through::Placeholders
    }

    /// A placeholder of the body's own signature standing for an opaque type's or a
    /// projection's position ([`Lower::lay_positions`]'s `None`): related to nothing but
    /// `'static`, which outlives it. Knowing less of a placeholder is never unsound.
    fn hidden_placeholder(&mut self) -> Origin {
        let st = self.universal(Region::Static);
        let o = self.b.origin(true);
        self.b.known(st, o);
        o
    }

    /// The one region of the body's future (an `async fn`'s): a placeholder that each lifetime
    /// the declared opaque output captures (`captured`, the output child's slots) outlives,
    /// and `'static` too. No relation between two captured lifetimes is made.
    fn future_region(&mut self, captured: &[Region]) -> Origin {
        let o = self.hidden_placeholder();
        if self.plant == Plant::NoKnown {
            return o;
        }
        for &r in captured {
            // `'static` is known to outlive it already; a `Late` is bound inside the output (a
            // fn pointer's), no lifetime of the fn's.
            if matches!(r, Region::Static | Region::Late { .. }) {
                continue;
            }
            let c = self.universal(r);
            self.b.known(c, o);
        }
        o
    }

    /// Collects every region origin that a free region inside opaque `opaque_k` (with captured
    /// lifetimes `caps`) must outlive:
    /// 1. `future_region(caps)` (enforcing opaque lifetime capturing / E0700), and
    /// 2. every declared `+ 'r` / `+ 'static` item outlives bound (`Outlives::Type`) on
    ///    `opaque_k`'s head (enforcing `-> impl Trait + 'static` and `-> impl Trait + 'r`).
    /// Refuses by name (`Form::RegionsUnread`) if `opaque_k`'s outlives bounds cannot be read.
    fn collect_opaque_out_bounds(
        &mut self,
        opaque_k: ItemKey,
        caps: &[Region],
        out: &mut ScratchVec<Origin, A>,
        root: ExprId,
    ) -> Result<(), Refusal> {
        use blaze_typeck::region_facts::Outlives;
        out.push(self.future_region(caps));
        let facts: &'b F = self.facts;
        let os = match facts.regions().outlives(opaque_k) {
            Ok(os) => os,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, root),
        };
        let mut seen = blaze_own::BTreeSet::new_in(self.alloc);
        for o in os.iter() {
            let Outlives::Type { region, .. } = *o else { continue };
            if !matches!(region, Region::Late { .. }) && seen.insert(region) {
                out.push(self.universal(region));
            }
        }
        Ok(())
    }

    /// The origin a callee's region takes at one call: `'static` is the body's; every other is
    /// fresh for the call.
    fn instance(&mut self, inst: &mut blaze_own::BTreeMap<Region, Option<Origin>, A>, r: Region) -> Origin {
        if r == Region::Static && self.plant != Plant::StaticIgnored {
            return self.universal(r);
        }
        let slot = inst.entry(r).or_insert(None);
        *slot.get_or_insert_with(|| self.b.origin(false))
    }

    /// Relates a call through a signature already laid as the flow's positions ([`Laid`]),
    /// with some of the callee's regions already the caller's origins (`seed`): a call through
    /// a fn-pointer or callable value, whose free regions are that value's own positions
    /// (`call_through_value`); every other `Param` and each `Late` is one fresh origin a call
    /// ([`Lower::instance`]), `'static` the body's.
    fn call_laid(&mut self, laid: Laid<'_>, seed: &[(Region, Origin)], vs: &[Val], dest: Place, dest_ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        let Laid { regions, ends, bounds } = laid;
        if ends.len() != vs.len() {
            return Ok(false);
        }
        // A present but uninstantiated parameter is held by an input place.
        // Preserve the first seed when a callable mentions a region twice.
        let mut inst = blaze_own::BTreeMap::new_in(self.alloc);
        for &(r, o) in seed {
            inst.entry(r).or_insert(Some(o));
        }
        let mut lo = 0usize;
        for (v, &end) in vs.iter().zip(ends.iter()) {
            let hi = crate::index32(end);
            // Each operand's positions, counted in the body's own table, are the column's
            // child's (laid in the head records' table, `lay_positions`): a place's by its
            // info, a constant's by its type.
            let n = match v.at {
                At::Place(p) => {
                    let s = self.info(p);
                    if !s.exact {
                        return Ok(false);
                    }
                    crate::index32(s.len)
                }
                At::Const => crate::index32(self.npos_d(v.ty, e)?),
            };
            let Some(input) = regions.get(lo..hi) else { return Ok(false) };
            if n != input.len() {
                return Ok(false);
            }
            if matches!(v.at, At::Place(_)) {
                for &r in input {
                    if matches!(r, Region::Param(_)) {
                        inst.entry(r).or_insert(None);
                    }
                }
            }
            lo = hi;
        }
        let d = self.info(dest);
        let Some(output) = regions.get(lo..) else { return Ok(false) };
        if !d.exact || crate::index32(d.len) != output.len() {
            return Ok(false);
        }
        let out_at = lo;
        let mut ranges: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
        let mut vars: ScratchVec<Variance, A> = ScratchVec::new_in(self.alloc);
        lo = 0;
        for i in 0..=vs.len() {
            // The operands, then the destination.
            let (place, ty, into_callee) = if i < vs.len() {
                let v = vs[i];
                match v.at {
                    At::Place(p) => (p, v.ty, true),
                    At::Const => {
                        lo = crate::index32(ends[i]);
                        continue;
                    }
                }
            } else {
                // INVARIANT (D148): an output region that the column also gives an input
                // passed as a place was instanced by that input, so the result is tied to
                // what the argument holds. A result position of such a region with no instance
                // yet would be a fresh origin related to no argument: refused by name, never
                // a silent pass. (A region of no input is the caller's choice, free: `fn
                // f<'a>() -> &'a u8`.)
                for (slot, r) in (0..d.len).zip(output.iter()) {
                    if matches!(inst.get(r), Some(None)) {
                        return self.refuse(Form::CallOutputUntied { slot }, e);
                    }
                }
                lo = out_at;
                (dest, dest_ty, false)
            };
            let s = self.info(place);
            // An argument's type is a subtype of the callee's input there, the callee's output
            // of the destination's: each position by its variance (variance.rs).
            self.variances_for(ty, s.len, &mut vars, e)?;
            let Some(end) = s.start.checked_add(s.len) else { return self.refuse(Form::Bound, e) };
            if crate::index32(end) > self.origs.len() || vars.len() != crate::index32(s.len) {
                return self.refuse(Form::Malformed, e);
            }
            let hi = ends.get(i).map_or(regions.len(), |&end| crate::index32(end));
            let Some(span) = regions.get(lo..hi) else { return self.refuse(Form::Malformed, e) };
            if span.len() != vars.len() {
                return self.refuse(Form::Malformed, e);
            }
            for ((idx, &variance), &region) in (s.start..end).zip(vars.iter()).zip(span.iter()) {
                let Some(&here) = self.origs.get(crate::index32(idx)) else { return self.refuse(Form::Malformed, e) };
                let there = self.instance(&mut inst, region);
                let (from, into) = if into_callee { (here, there) } else { (there, here) };
                self.relate_one(from, into, variance);
            }
            self.ref_ranges(ty, e, &mut ranges)?;
            self.ref_edges(s.len, &mut ranges, |_| false, |this, k, at| {
                // ref_edges only emits positions below s.len, the checked width of span.
                let outer = this.instance(&mut inst, span[at]);
                let o = this.instance(&mut inst, span[k]);
                if o != outer {
                    this.b.subset(o, outer);
                }
            }, e)?;
            lo = hi;
        }
        // The declared clauses `(longer, shorter)`, demanded of the call's instances.
        for &(a, b) in bounds {
            let (oa, ob) = (self.instance(&mut inst, a), self.instance(&mut inst, b));
            self.b.subset(oa, ob);
        }
        Ok(true)
    }

    fn store_tail(&mut self, dest: Option<Local>, e: ExprId) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        if let Some(d) = dest {
            let dp = self.place_of(d);
            let Some(&dt) = self.local_ty.get(d.index()) else { return self.refuse(Form::Malformed, e) };
            self.assign_val(dp, dt, v, e)?;
        }
        Ok(())
    }

    /// Every exit assigns the return place and enforces the same closure and opaque bounds.
    fn store_return(&mut self, e: ExprId, has_value: bool) -> Result<(), Refusal> {
        let Some(&rt) = self.local_ty.first() else { return self.refuse(Form::Malformed, e) };
        let v = if has_value { self.pop(e)? } else { Val { at: At::Const, ty: rt } };
        let rp = self.place_of(Local(0));
        if v.ty != rt {
            self.closure_sig_kept(v.ty.ty, e)?;
        }
        self.assign_val(rp, rt, v, e)?;
        if !self.rpit_outs.is_empty() {
            let ri = self.info(rp);
            let Some(end) = ri.start.checked_add(ri.len) else { return self.refuse(Form::Malformed, e) };
            let Some(ret) = self.origs.get(crate::index32(ri.start)..crate::index32(end)) else { return self.refuse(Form::Malformed, e) };
            for (slots, bounds) in self.rpit_outs.iter() {
                // Fresh for this exit. No constraint flows back into a return slot.
                let hub = (slots.len() > 1 && bounds.len() > 1).then(|| self.b.origin(false));
                for &slot in slots.iter() {
                    let Some(&orig) = ret.get(crate::index32(slot)) else { return self.refuse(Form::Malformed, e) };
                    if let Some(h) = hub {
                        self.b.subset(orig, h);
                    } else {
                        for &out_o in bounds.iter() {
                            self.b.subset(orig, out_o);
                        }
                    }
                }
                if let Some(h) = hub {
                    for &out_o in bounds.iter() {
                        self.b.subset(h, out_o);
                    }
                }
            }
        }
        Ok(())
    }

    fn return_done(&mut self, e: ExprId, has_value: bool, tail_mark: Option<u32>) -> Result<(), Refusal> {
        self.store_return(e, has_value)?;
        match tail_mark {
            // The tail call already dropped the enclosing scopes before transferring control.
            Some(mark) => self.drop_temps_from(crate::index32(mark), e)?,
            None => self.exit_drops(0, 0, e)?,
        }
        self.goto_with_envs(self.ret_block, self.span(e));
        self.fresh();
        self.push_dest(None, e)
    }

    /// Emit the drops without consuming the stack, so sibling edges see the same locals.
    fn drop_temps_from(&mut self, mark: usize, e: ExprId) -> Result<(), Refusal> {
        if mark > self.temps.len() {
            return self.refuse(Form::Malformed, e);
        }
        for i in (mark..self.temps.len()).rev() {
            let l = self.temps.local(i);
            self.drop_local(l, e)?;
            self.callable_envs.remove(&l.0);
        }
        Ok(())
    }

    /// After this frame's insertions have been merged, all pending ones
    /// precede the mark. Thus its own suffix is physically contiguous.
    fn pop_temp_mark(&mut self, e: ExprId) -> Result<usize, Refusal> {
        let Some(mark) = self.temp_marks.pop() else { return self.refuse(Form::Malformed, e) };
        self.temps.materialize(self.temp_marks.len() + 1);
        let mark = crate::index32(mark);
        if mark < self.temps.insertions.len() || mark > self.temps.len() || self.temps.insertions.last().map_or(false, |x| x.logical >= mark) {
            return self.refuse(Form::Malformed, e);
        }
        Ok(mark)
    }

    fn step(&mut self, t: Task) -> Result<(), Refusal> {
        match t {
            Task::Eval(e, m) => self.eval(e, m),
            Task::Adjust(e, skip) => self.adjust(e, skip),
            Task::Stmt(s) => self.stmt(s),
            Task::OpenTemps => {
                let Ok(mark) = u32::try_from(self.temps.len()) else { return self.refuse(Form::Bound, self.body.root) };
                self.temp_marks.push(mark);
                Ok(())
            }
            Task::CloseTemps(e) => {
                let mark = self.pop_temp_mark(e)?;
                self.drop_temps_from(mark, e)?;
                self.temps.locals.truncate(mark - self.temps.insertions.len());
                Ok(())
            }
            Task::HoldTemps(e) => {
                let mark = self.pop_temp_mark(e)? - self.temps.insertions.len();
                let Ok(held) = u32::try_from(self.cond_temps.len()) else { return self.refuse(Form::Bound, e) };
                let Some(tail) = self.temps.locals.get(mark..) else { return self.refuse(Form::Malformed, e) };
                self.held_marks.push(held);
                self.cond_temps.extend_from_slice(tail);
                self.temps.locals.truncate(mark);
                Ok(())
            }
            Task::DropHeld(e, last) => {
                let Some(&mark) = self.held_marks.last() else { return self.refuse(Form::Malformed, e) };
                let mark = crate::index32(mark);
                for i in (mark..self.cond_temps.len()).rev() {
                    let l = self.cond_temps[i];
                    self.drop_local(l, e)?;
                }
                if last {
                    self.cond_temps.truncate(mark);
                    self.held_marks.pop();
                }
                Ok(())
            }
            Task::ArmEndTemps(e, dest, join) => {
                self.store_tail(dest, e)?;
                // The arm's own temporaries first (`close_arm_temps`), then the scrutinee's.
                self.close_arm_temps(e)?;
                let Some(&mark) = self.temp_marks.last() else { return self.refuse(Form::Malformed, e) };
                self.drop_temps_from(crate::index32(mark), e)?;
                self.goto_with_envs(join, self.span(e));
                Ok(())
            }
            Task::OpenScope => {
                self.open_scope();
                Ok(())
            }
            Task::CloseScope(e) => self.close_scope(e),
            Task::Start(b) => {
                self.start_with_envs(b);
                Ok(())
            }
            Task::Goto(b, e) => {
                self.goto_with_envs(b, self.span(e));
                Ok(())
            }
            Task::Unreachable(b, e) => {
                self.start_with_envs(b);
                self.b.stmt(StmtKind::Unreachable, self.span(e));
                Ok(())
            }
            Task::EndUnreachable(e) => {
                self.b.stmt(StmtKind::Unreachable, self.span(e));
                Ok(())
            }
            Task::PushVal(v) => {
                self.vals.push(v);
                Ok(())
            }
            Task::SettleDest(d, e) => self.settle_dest(d, e),
            Task::Discard => {
                self.vals.pop();
                Ok(())
            }
            // As `Discard`, an absent value (none was pushed) is nothing to mention.
            Task::Mention(e) => match self.vals.pop() {
                Some(v) => self.mention(v, e),
                None => Ok(()),
            },
            Task::DiscardStmt(e) => self.discard_stmt(e),
            Task::Branch(e, t, f) => self.branch(e, t, f),
            Task::BranchOn(e, t, f) => {
                let v = self.pop(e)?;
                let mark = self.pop_temp_mark(e)?;
                if self.temps.len() == mark {
                    let p = self.as_place(v, e)?;
                    self.switch_with_envs(p, &[t, f], self.span(e));
                    return Ok(());
                }
                // Copy the boolean result out before dropping this operand's temporaries so a
                // place projected from one of them (e.g. `guard(&v).flag` or `*guard(&v)`) is
                // read while still live; then end the copy's storage on each outgoing edge.
                let span = self.span(e);
                let c = self.new_local_with(v.ty, false, None, e)?;
                self.b.stmt(StmtKind::StorageLive(c), span);
                let cp = self.place_of(c);
                self.assign_val(cp, v.ty, v, e)?;
                while self.temps.len() > mark {
                    let Some(l) = self.temps.pop() else { break };
                    self.drop_local(l, e)?;
                }
                let (te, fe) = (self.b.block(), self.b.block());
                self.switch_with_envs(cp, &[te, fe], span);
                for (edge, target) in [(te, t), (fe, f)] {
                    self.start_with_envs(edge);
                    self.drop_local(c, e)?;
                    self.goto_with_envs(target, span);
                }
                Ok(())
            }
            Task::LetBranch(pat, e, t, f) => {
                let v = self.pop(e)?;
                let p = self.as_place(v, e)?;
                let bind = self.b.block();
                let switch = self.switch_with_envs(p, &[bind, f], self.span(e));
                if let Some(h) = self.lin.as_mut() {
                    h.let_branch(switch, pat);
                }
                self.start_with_envs(bind);
                self.bind_pattern(pat, Val { at: At::Place(p), ty: v.ty })?;
                self.goto_with_envs(t, self.span(e));
                Ok(())
            }
            Task::TailStore(dest, e) => self.store_tail(dest, e),
            Task::BlockEnd(e, dest, target) => {
                self.close_scope(e)?;
                if target {
                    let Some(Target { head: None, exit, .. }) = self.targets.remove(&e) else {
                        return self.refuse(Form::BreakTarget, e);
                    };
                    self.goto_with_envs(exit, self.span(e));
                    self.start_with_envs(exit);
                }
                self.push_dest(dest, e)
            }
            Task::ArmEnd(e, dest, join, close) => {
                self.store_tail(dest, e)?;
                self.close_arm_temps(e)?;
                if close {
                    self.close_scope(e)?;
                }
                self.goto_with_envs(join, self.span(e));
                Ok(())
            }
            Task::AssignConst(d, e) => {
                let p = self.place_of(d);
                self.b.assign(p, Operand::Const, self.span(e));
                Ok(())
            }
            Task::MatchDispatch(e, dest) => self.match_dispatch(e, dest),
            Task::FakeBorrow(e, v) => {
                // A shallow borrow of the scrutinee across the guard, so the guard cannot
                // overwrite what was matched (flow.md section 1).
                let (pty, p) = match v.at {
                    At::Place(p) => (v.ty, p),
                    At::Const => return self.refuse(Form::Malformed, e),
                };
                let t = self.new_local_with(TyD { wrap: Some(Mutbl::Not), ty: pty.ty }, false, None, e)?;
                self.name_local(t, Identity::Temp(e, Role::Borrow));
                self.b.stmt(StmtKind::StorageLive(t), self.span(e));
                self.vars.push(t);
                self.borrow(p, pty, BorrowKind::Shallow, t, e)?;
                let Some(&ty) = self.local_ty.get(t.index()) else { return self.refuse(Form::Malformed, e) };
                self.vals.push(Val { at: At::Place(self.place_of(t)), ty });
                Ok(())
            }
            Task::FakeUse(_, e) => {
                // The guard's fake borrow is used once the guard is done.
                let v = self.pop(e)?;
                if let At::Place(p) = v.at {
                    self.b.assign(p, Operand::Copy(p), self.span(e));
                }
                Ok(())
            }
            Task::BindPat(p, v) => self.bind_pattern(p, v),
            Task::GuardRefs(p, v, g) => self.bind_walk(p, v, None, BindPass::GuardRefs(g)),
            Task::GuardMoves(p, v) => self.bind_walk(p, v, None, BindPass::GuardMoves),
            Task::LoopBack(e) => {
                self.pop(e)?;
                let Some(Target { head: Some(head), exit, dest, outer_locals, .. }) = self.targets.remove(&e) else {
                    return self.refuse(Form::BreakTarget, e);
                };
                self.loop_back(head, outer_locals, e)?;
                self.incoming_envs.remove(&head);
                self.start_with_envs(exit);
                self.push_dest(dest, e)
            }
            Task::BreakDone(e, has) => self.break_done(e, has),
            Task::ReturnDone(e, has) => self.return_done(e, has, None),
            Task::BecomeDrops(e, temp_mark, n_vals) => {
                // Move/copy every evaluated callee and argument value (including those with
                // lifetime positions, which `settle_operand` leaves in place) into a fresh temp
                // above `temp_mark` BEFORE dropping all locals and pre-`become` temps.
                let n = crate::index32(n_vals);
                let Some(start) = self.vals.len().checked_sub(n) else {
                    return self.refuse(Form::Malformed, e);
                };
                let mark = crate::index32(temp_mark);
                if mark > self.temps.len() {
                    return self.refuse(Form::Malformed, e);
                }
                for idx in start..self.vals.len() {
                    let v = self.vals[idx];
                    let At::Place(p) = v.at else { continue };
                    let pi = self.info(p);
                    if pi.parent == u32::MAX && self.temps.index_of(pi.local).map_or(false, |i| i >= mark) {
                        continue;
                    }
                    let t = self.temp(v.ty, e)?;
                    let tp = self.place_of(t);
                    self.assign_val(tp, v.ty, v, e)?;
                    self.vals[idx] = Val { at: At::Place(tp), ty: v.ty };
                }
                self.temps.materialize(0);
                let Some(tail) = self.temps.locals.get(mark..) else { return self.refuse(Form::Malformed, e) };
                let saved = ScratchVec::from_slice_in(tail, self.alloc);
                self.temps.locals.truncate(mark);
                let res = self.exit_drops(0, 0, e);
                self.temps.extend_from_slice(&saved);
                res
            }
            Task::BecomeReturnDone(e, mark) => self.return_done(e, true, Some(mark)),
            Task::RootEnd(e) => {
                self.store_return(e, true)?;
                self.exit_drops(0, 0, e)?;
                self.goto_with_envs(self.ret_block, self.span(e));
                self.start_with_envs(self.ret_block);
                self.b.ret(self.span(e));
                Ok(())
            }
            Task::CallDone(e, n, value_callee, mark) => self.call_done(e, n, value_callee, mark),
            Task::Settle(e) => self.settle_operand(e),
            Task::CtorDone(e, n) => self.aggregate(e, n, Agg::Ctor),
            Task::AggDone(e, n) => self.aggregate(e, n, Agg::Other),
            Task::FmtDone(e, n) => self.aggregate(e, n, Agg::Fmt),
            Task::AsmDone(e, operands, options) => self.asm_done(e, operands, options),
            Task::OperatorRef(e, m) => {
                let v = self.pop(e)?;
                let p = match m {
                    Mutbl::Mut => self.write_place(v, e)?,
                    Mutbl::Not => self.as_place(v, e)?,
                };
                let ty = TyD { wrap: Some(m), ty: v.ty.ty };
                let t = self.temp(ty, e)?;
                match m {
                    Mutbl::Mut => {
                        let loan = self.borrow(p, v.ty, BorrowKind::TwoPhase, t, e)?;
                        self.two_phase.push(loan);
                    }
                    Mutbl::Not => {
                        self.borrow(p, v.ty, BorrowKind::Shared, t, e)?;
                    }
                }
                self.push_place(self.place_of(t), ty);
                Ok(())
            }
            Task::AssignDone(e) | Task::AssignOpDone(e) => {
                let lhs = self.pop(e)?;
                let rhs = self.pop(e)?;
                let lp = self.write_place(lhs, e)?;
                if matches!(t, Task::AssignOpDone(_)) {
                    let r = self.operand(rhs, e)?;
                    self.b.aggregate(lp, &[Operand::Copy(lp), r], self.span(e));
                    if let At::Place(rp) = rhs.at {
                        self.relate(rp, lp, lhs.ty, e)?;
                    }
                } else {
                    if self.needs_drop(lhs.ty, e)? {
                        // The Reference: "Assignment also runs the destructor of its left-hand
                        // operand, if it's initialized."
                        self.b.stmt(StmtKind::Drop(lp), self.span(e));
                    }
                    self.assign_val(lp, lhs.ty, rhs, e)?;
                }
                self.push_dest(None, e)
            }
            Task::RefDone(e, m) => self.ref_done(e, m),
            Task::RawDone(e) => {
                let v = self.pop(e)?;
                let ty = TyD::of(self.expr_ty(e)?);
                let tp = self.raw_borrow(v, ty, e)?;
                self.push_place(tp, ty);
                Ok(())
            }
            Task::DerefDone(e, m) => {
                let v = self.pop(e)?;
                let ty = TyD::of(self.expr_ty(e)?);
                // An overloaded `*x` (`Box`, `Rc`, any `Deref`) is the type check's adjustment of
                // the OPERAND (`Deref { overloaded: Some(_) }`, typeck rules/op.rs): the operand's
                // value is already the place `*Deref::deref(&x)` (or `*x` of a box, `deref`),
                // of the expression's type. Derefed again here, `*Box::from_raw(p)` was a deref
                // of the `T` and a move out of it E0507 (lane B11's class H; blaze-build's
                // walk.rs `deref_on_operand` reads the same row).
                if let Expr::Unary { operand, .. } = self.expr(e)? {
                    let (lo, hi) = self.adjust_rows(operand);
                    let ck: &'c Checked<'c> = self.ck;
                    let Some(rows) = ck.adjusts.column::<1>().get(lo..hi) else { return self.refuse(Form::Malformed, e) };
                    if matches!(rows.last(), Some(AdjustKind::Deref { overloaded: Some(_) })) {
                        let p = self.as_place(v, e)?;
                        self.push_place(p, ty);
                        return Ok(());
                    }
                }
                let p = self.deref(v, ty, m, None, false, e)?;
                self.push_place(p, ty);
                Ok(())
            }
            Task::FieldDone(e) => self.field_done(e),
            Task::StructBase(e) => self.struct_base(e),
            Task::StructBaseEnv(e, b) => self.struct_base_from_env(e, b),
            Task::RecordSpreadBase(e, spread_idx) => self.record_spread_base(e, spread_idx),
            Task::FieldDefaults(e) => {
                self.field_defaults(e);
                Ok(())
            }
            Task::IndexDone(e, m) => self.index_done(e, m),
            Task::LetInit(s) => self.let_init(s),
            Task::AwaitDone(e) => self.await_done(e),
            Task::DoDone(e) => self.do_done(e),
        }
    }

    fn push_dest(&mut self, dest: Option<Local>, e: ExprId) -> Result<(), Refusal> {
        let at = match dest {
            Some(d) => {
                self.settle_dest(d, e)?;
                At::Place(self.place_of(d))
            }
            None => At::Const,
        };
        self.vals.push(Val { at, ty: TyD::of(self.expr_ty(e)?) });
        Ok(())
    }

    /// The result temporary `d` of a block, `if`, `match` or `loop` (`dest_for`), its value
    /// now complete: its drop moves after every temporary its evaluation left in the enclosing
    /// scope. rustc `as_temp` (rustc_mir_build builder/expr/as_temp.rs) schedules the temporary's
    /// storage end before it evaluates the expression into it and its VALUE drop after, so at
    /// the scope's end the value is dropped before the temporaries it was made from: before
    /// 2024 a block's tail temporaries (the Reference, "Temporary scopes"), an `if let`'s or a
    /// `match`'s scrutinee temporaries, a `super let`'s binding. `dest_for` creates `d` before
    /// the operands (its `StorageLive` must come first), so in `temps` it sat below them and was
    /// dropped last: with a `Drop` (every non-`Copy` ADT is taken to need one) its loans of
    /// them were drop-live past their storage end, a false E0505 and E0597 on tracing's
    /// `dispatch(&valueset!(..))`, a 2018 macro's block borrowed for a call. The storage end
    /// moves with the drop: nothing can borrow `d` before its value is complete, and a loan
    /// of it taken after is of a later temporary, dropped before it.
    fn settle_dest(&mut self, d: Local, e: ExprId) -> Result<(), Refusal> {
        if self.plant == Plant::DestDroppedLast {
            return Ok(());
        }
        let Some(at) = self.temps.index_of(d.0) else {
            return self.refuse(Form::Malformed, e);
        };
        let l = self.temps.remove_shift(at);
        self.temp_left(at);
        self.temps.push(l);
        Ok(())
    }

    /// The end of an arm's temporary scope (its `OpenTemps` pushed before the arm's `Eval`),
    /// once its value is in the destination: its temporaries dropped, newest first, before the
    /// arm's bindings (`close_scope` after). The Reference, "Temporary scopes": "the body
    /// expression for a match arm", "the body of an `if`", "the `else` block of an `if`" are
    /// temporary scopes in every edition (rustc region.rs: the arm and both `if` branches are
    /// terminating scopes). Before, an arm's temporaries lived to the enclosing statement's
    /// end: `look(match 0 { _ => make(&mk()) })`, E0716 in rustc, was accepted.
    /// CONTROL: `Plant::ArmTempsToStatement` keeps them to the statement's end (the mark is
    /// popped, its temporaries left to the scope below).
    fn close_arm_temps(&mut self, e: ExprId) -> Result<(), Refusal> {
        let mark = self.pop_temp_mark(e)?;
        if self.plant == Plant::ArmTempsToStatement {
            return Ok(());
        }
        self.drop_temps_from(mark, e)?;
        self.temps.locals.truncate(mark - self.temps.insertions.len());
        Ok(())
    }

    /// A variable scope opens: its variables start at `vars`' end, and what `temps` and
    /// `temp_marks` hold now is around it (`scope_temps`).
    pub(crate) fn open_scope(&mut self) {
        self.scope_marks.push(self.vars.len());
        self.var_tails.push(ScratchVec::new_in(self.alloc));
        self.record_scope_temps();
    }

    fn growth_at(&self, depth: usize) -> usize {
        self.temp_growth.get(depth).copied().unwrap_or(0)
    }

    fn record_scope_temps(&mut self) {
        let depth = self.temp_marks.len();
        let growth = self.growth_at(depth);
        self.scope_temps.push(ScopeTemps { mark: self.temps.len(), depth, growth });
    }

    fn scope_temp_mark(&self, d: usize) -> usize {
        let s = self.scope_temps[d];
        s.mark.saturating_add(self.growth_at(s.depth).saturating_sub(s.growth))
    }

    /// `temps[at]` leaves its place (removed, or moved to the end once its value is whole): a
    /// scope opened after it was made has one fewer temporary around it.
    fn temp_left(&mut self, at: usize) {
        // Scope marks are nondecreasing. Only the innermost suffix moved.
        for d in (0..self.scope_temps.len()).rev() {
            let mark = self.scope_temp_mark(d);
            if mark <= at {
                break;
            }
            let depth = self.scope_temps[d].depth;
            self.scope_temps[d] = ScopeTemps { mark: mark - 1, depth, growth: self.growth_at(depth) };
        }
    }

    fn close_scope(&mut self, e: ExprId) -> Result<(), Refusal> {
        let Ok(min_depth) = u32::try_from(self.scope_marks.len()) else { return self.refuse(Form::Bound, e) };
        self.run_defers_closing(min_depth, e)?;
        let (Some(_), Some(mark)) = (self.scope_temps.pop(), self.scope_marks.pop()) else {
            return self.refuse(Form::Malformed, e);
        };
        if mark > self.vars.len() {
            return self.refuse(Form::Malformed, e);
        }
        for i in (mark..self.vars.len()).rev() {
            let l = self.vars[i];
            self.drop_local(l, e)?;
            self.callable_envs.remove(&l.0);
        }
        self.vars.truncate(mark);
        let Some(tail) = self.var_tails.pop() else { return self.refuse(Form::Malformed, e) };
        self.cancel.close_scope(mark, self.var_tails.len());
        let Some(remaining) = self.var_tail_count.checked_sub(tail.len()) else { return self.refuse(Form::Malformed, e) };
        self.var_tail_count = remaining;
        self.vars.extend_from_slice(&tail);
        Ok(())
    }

    /// Lowers `Expr::Do(req)` (`req.do`, one-shot lexical algebraic effect suspension):
    /// 1. Consumes the evaluated request operand `v` before suspending (moving linear requests
    ///    into the handler so borrow/move/linear checks see `req` consumed before `Suspend`).
    /// 2. Emits `StmtKind::Suspend { resume, cancel }` and records `e` in `self.points`.
    /// 3. In `cancel`: runs active `defer` blocks and local/temp drops in strict LIFO order,
    ///    initializes `_0 = Const`, and returns.
    /// 4. In `resume`: binds the resumed `<R as Request>::Answer` value in a fresh temporary
    ///    (propagating request lifetimes into the answer when both carry lifetime positions).
    fn do_done(&mut self, e: ExprId) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        let span = self.span(e);
        let out = TyD::of(self.expr_ty(e)?);

        // Consume the request operand before suspending so linear requests are ended prior to
        // `StmtKind::Suspend` and not kept live across the suspension boundary.
        let req_op = self.operand(v, e)?;
        let sink = self.new_local_with(TyD { wrap: Some(Mutbl::Not), ty: v.ty.ty }, false, None, e)?;
        self.name_local(sink, Identity::Temp(e, Role::Value));
        self.b.stmt(StmtKind::StorageLive(sink), span);
        let sp = self.place_of(sink);
        self.b.call(&[req_op], sp, span);
        self.b.stmt(StmtKind::StorageDead(sink), span);

        let (resume, cancel) = (self.b.block(), self.b.block());
        self.env_edge(resume);
        self.b.suspend(resume, cancel);
        self.points.push(e);

        self.cancel_drops(cancel, e)?;

        // Resume path: bind the resumed answer value.
        self.start_with_envs(resume);
        let r = self.new_local_with(out, false, None, e)?;
        self.name_local(r, Identity::Temp(e, Role::Result));
        self.b.stmt(StmtKind::StorageLive(r), span);
        let rp = self.place_of(r);
        self.b.call(&[], rp, span);
        if let At::Place(vp) = v.at {
            if R::RELATES && self.info(rp).len > 0 && self.info(vp).len > 0 {
                self.unify(&[vp, rp]);
            }
        }
        if out.wrap.is_none() && matches!(self.node(out.ty, e)?, PNode::Never) {
            self.b.stmt(StmtKind::StorageDead(r), span);
            self.b.stmt(StmtKind::Unreachable, span);
            self.fresh();
            self.vals.push(Val { at: At::Const, ty: out });
        } else {
            self.temps.push(r);
            self.push_place(rp, out);
        }
        Ok(())
    }

    fn dest_for(&mut self, e: ExprId) -> Result<Option<Local>, Refusal> {
        let ty = self.expr_ty(e)?;
        if self.is_unit_or_never(ty, e)? {
            return Ok(None);
        }
        Ok(Some(self.temp(TyD::of(ty), e)?))
    }

    /// A binding in this flow, including a capture reached through the environment.
    fn binding_place(&self, p: PatId, e: ExprId) -> Result<(Place, TyD), Refusal> {
        if let Some(at) = self.upvar_place(p) {
            return Ok(at);
        }
        match self.get_pat_local(p) {
            Some(l) => {
                let Some(&ty) = self.local_ty.get(crate::index32(l)) else { return self.refuse(Form::Malformed, e) };
                Ok((self.place_of(Local(l)), ty))
            }
            None => self.refuse(Form::UnknownLocal, e),
        }
    }

    fn open_target(&mut self, e: ExprId, head: Option<Block>, exit: Block, dest: Option<Local>) -> Result<(), Refusal> {
        let (Ok(scopes), Ok(temps)) = (u32::try_from(self.scope_marks.len()), u32::try_from(self.temps.len())) else {
            return self.refuse(Form::Bound, e);
        };
        if self.targets.insert(e, Target { head, exit, dest, scopes, temps, outer_locals: self.local_ty.len() }).is_some() {
            return self.refuse(Form::BreakTarget, e);
        }
        Ok(())
    }

    /// The tasks of block `e` (`stmts`, then `tail`): a scope of its own, its value left on
    /// `vals` by `BlockEnd`. A block expression's (`eval`), and an inline const block's body at
    /// the root of its own flow (const_block.rs `run_const_block`), whose expression's
    /// adjustments are its owner's, not its body's.
    pub(crate) fn eval_block(&mut self, e: ExprId, stmts: List, tail: Option<ExprId>) -> Result<(), Refusal> {
        let body = self.body;
        let target = self.is_break_target(e);
        let dest = if tail.is_some() || target {
            self.dest_for(e)?
        } else {
            None
        };
        if target {
            let exit = self.b.block();
            self.open_target(e, None, exit, dest)?;
        }
        self.tasks.push(Task::BlockEnd(e, dest, target));
        if let Some(t) = tail {
            // The edition of the block's own `{` (rustc `resolve_block`: the block
            // span's edition): a macro's block is in its defining crate's edition,
            // whatever the body's (tracing's `valueset!`, 2018, in a 2024 body).
            let own_temps = body.expr_edition(e) >= Edition::E2024;
            if own_temps {
                self.tasks.push(Task::CloseTemps(t));
            }
            self.tasks.push(Task::TailStore(dest, t));
            self.tasks.push(Task::Eval(t, false));
            if own_temps {
                self.tasks.push(Task::OpenTemps);
            }
        }
        let ss = match Self::indexed_slice(body.stmt_lists, stmts) {
            Some(s) => s,
            None => return self.refuse(Form::Malformed, e),
        };
        for &s in ss.iter().rev() {
            self.note_super_stmt(s, e)?;
            self.tasks.push(Task::Stmt(s));
        }
        self.tasks.push(Task::OpenScope);
        Ok(())
    }

    /// Push operands in reverse execution order. Each except the last must be read before
    /// evaluation of the next begins (see `settle_operand`).
    fn schedule_operands(&mut self, args: &[ExprId]) {
        for (j, &a) in args.iter().enumerate().rev() {
            if j + 1 < args.len() {
                self.tasks.push(Task::Settle(a));
            }
            self.tasks.push(Task::Eval(a, false));
        }
    }

    /// The same call setup serves plain and tail calls. A method's head is argument zero,
    /// while a value callee is evaluated separately. For `become`, retain the outer expression
    /// and its unpeeled operand so constructors still return through normal evaluation.
    fn schedule_call(&mut self, e: ExprId, head: ExprId, args: List, method: bool, tail: Option<(ExprId, ExprId)>) -> Result<(), Refusal> {
        let body = self.body;
        let Some(n) = args.len.checked_add(u32::from(method)) else { return self.refuse(Form::Bound, e) };
        let Ok(mark) = u32::try_from(self.two_phase.len()) else { return self.refuse(Form::Bound, e) };
        let Some(args) = Self::indexed_slice(body.expr_lists, args) else { return self.refuse(Form::Malformed, e) };
        let def = if !method && matches!(self.expr(head)?, Expr::Path(_)) { self.expr_def(head) } else { None };
        let ctor = matches!(def, Some(Def::Ctor { .. }));
        let value_callee = !method && !ctor && !matches!(def, Some(Def::Fn(_)));
        if let Some((outer, value)) = tail {
            if ctor {
                self.tasks.push(Task::ReturnDone(outer, true));
                self.tasks.push(Task::Eval(value, false));
                return Ok(());
            }
            let Ok(temp_mark) = u32::try_from(self.temps.len()) else { return self.refuse(Form::Bound, e) };
            let Some(n_vals) = n.checked_add(u32::from(value_callee)) else { return self.refuse(Form::Bound, e) };
            self.tasks.push(Task::BecomeReturnDone(outer, temp_mark));
            let (lo, hi) = self.adjust_rows(e);
            if lo < hi {
                self.tasks.push(Task::Adjust(e, 0));
            }
            self.tasks.push(Task::CallDone(e, n, value_callee, mark));
            self.tasks.push(Task::BecomeDrops(outer, temp_mark, n_vals));
        } else if ctor {
            self.tasks.push(Task::CtorDone(e, n));
        } else {
            self.tasks.push(Task::CallDone(e, n, value_callee, mark));
        }
        self.register_call_arg_views(e, (!method).then_some(head), method.then_some(head), args)?;
        self.schedule_operands(args);
        if method {
            if !args.is_empty() {
                self.tasks.push(Task::Settle(head));
            }
            let (lo, hi) = self.adjust_rows(head);
            let kinds = self.ck.adjusts.column::<1>();
            let Some(rows) = kinds.get(lo..hi) else { return self.refuse(Form::Malformed, e) };
            let recv_mut = rows.iter().any(|k| {
                matches!(k, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. } | AdjustKind::Deref { overloaded: Some(Mutbl::Mut) })
            });
            self.tasks.push(Task::Eval(head, recv_mut));
        } else if value_callee {
            self.tasks.push(Task::Eval(head, false));
        }
        Ok(())
    }

    fn eval(&mut self, e: ExprId, m: bool) -> Result<(), Refusal> {
        let captured = self.place_capture_use(e)?;
        self.tasks.push(Task::Adjust(e, captured.unwrap_or(0)));
        if captured.is_some() {
            return Ok(());
        }
        let ty = TyD::of(self.expr_ty(e)?);
        let body = self.body;
        match self.expr(e)? {
            Expr::Missing => return self.refuse(Form::Missing, e),
            Expr::Lit(_) | Expr::OffsetOf { .. } | Expr::Path(_) => self.vals.push(Val { at: At::Const, ty }),
            // An anonymous constant (the Reference, "Const blocks"): its body is a flow of its
            // own (const_block.rs `lower_const_block`), checked by the caller, and its value a
            // constant here, as a path to a `const` item is: it names none of this flow's locals
            // and borrows nothing of them. Taken only when the facts say each such body is
            // checked. The witness lowering (`R::RELATES` false: which locals a future stores
            // across a suspension) needs none of it: a const block holds no local of the owner's.
            Expr::ConstBlock { .. } => {
                if R::RELATES && !self.facts.const_block_bodies_checked() {
                    return self.refuse(Form::ConstBlockBodyUnchecked, e);
                }
                self.vals.push(Val { at: At::Const, ty });
            }
            Expr::Local(p) => {
                let (pl, lt) = self.binding_place(p, e)?;
                self.push_place(pl, lt);
            }
            Expr::Paren(i) => self.tasks.push(Task::Eval(i, m)),
            Expr::Block { stmts, tail, .. } => self.eval_block(e, stmts, tail)?,
            Expr::If { cond, then, else_ } => {
                let dest = self.dest_for(e)?;
                let (tb, eb, join) = (self.b.block(), self.b.block(), self.b.block());
                // Exec order: open scope (the condition's bindings), branch, then-arm, else-arm,
                // join, close scope, the value.
                let value = match dest {
                    Some(d) => Val { at: At::Place(self.place_of(d)), ty },
                    None => Val { at: At::Const, ty },
                };
                // The condition's temporaries (the Reference, "Destructors", "Temporary
                // scopes"; rustc region.rs `resolve_expr`):
                // - a condition with no `let` is a temporary scope of its own in every edition
                //   (rustc's `DropTemps`): its temporaries are dropped before either arm runs
                //   (`HoldTemps`, then `DropHeld` at the start of each arm);
                // - from 2024, "the pattern-matching condition(s) and consequent body of if"
                //   are one (`ScopeData::IfThenRescope`): the scrutinee's temporaries live
                //   through the then-arm and are dropped at its end (`ArmEndTemps`) and before
                //   the else-arm runs (`CloseTemps` at its start);
                // - before 2024 an `if let`'s scrutinee temporaries are the enclosing scope's
                //   (`IfThen`): nothing here.
                // The edition is the `if`'s own (its span's: a macro's `if` is its crate's).
                let has_let = self.cond_has_let(cond)?;
                let rescope = has_let && body.expr_edition(e) >= Edition::E2024;
                self.tasks.push(Task::PushVal(value));
                if let Some(d) = dest {
                    self.tasks.push(Task::SettleDest(d, e));
                }
                self.tasks.push(Task::CloseScope(e));
                self.tasks.push(Task::Start(join));
                match else_ {
                    // Each arm a temporary scope of its own, closed by its `ArmEnd`
                    // (`close_arm_temps`).
                    Some(x) => {
                        self.tasks.push(Task::ArmEnd(x, dest, join, false));
                        self.tasks.push(Task::Eval(x, false));
                        self.tasks.push(Task::OpenTemps);
                    }
                    None => self.tasks.push(Task::Goto(join, e)),
                }
                if rescope {
                    self.tasks.push(Task::CloseTemps(e));
                } else if !has_let {
                    self.tasks.push(Task::DropHeld(e, true));
                }
                self.tasks.push(Task::Start(eb));
                if rescope {
                    self.tasks.push(Task::ArmEndTemps(then, dest, join));
                } else {
                    self.tasks.push(Task::ArmEnd(then, dest, join, false));
                }
                self.tasks.push(Task::Eval(then, false));
                self.tasks.push(Task::OpenTemps);
                if !has_let {
                    self.tasks.push(Task::DropHeld(e, false));
                }
                self.tasks.push(Task::Start(tb));
                if !has_let {
                    self.tasks.push(Task::HoldTemps(e));
                }
                self.tasks.push(Task::Branch(cond, tb, eb));
                if rescope || !has_let {
                    self.tasks.push(Task::OpenTemps);
                }
                self.tasks.push(Task::OpenScope);
            }
            Expr::Let { .. } => return self.refuse(Form::LetOutsideCondition, e),
            Expr::Match { scrutinee, .. } => {
                let dest = self.dest_for(e)?;
                self.tasks.push(Task::MatchDispatch(e, dest));
                self.tasks.push(Task::Eval(scrutinee, false));
            }
            Expr::Loop { body: lb } => {
                let dest = self.dest_for(e)?;
                let (head, exit) = (self.b.block(), self.b.block());
                self.goto_with_envs(head, self.span(e));
                // Retain the entry snapshot for checking back edges.
                self.b.start(head);
                self.open_target(e, Some(head), exit, dest)?;
                self.tasks.push(Task::LoopBack(e));
                self.tasks.push(Task::Eval(lb, false));
            }
            Expr::Break { value, .. } => {
                self.tasks.push(Task::BreakDone(e, value.is_some()));
                if let Some(v) = value {
                    self.tasks.push(Task::Eval(v, false));
                }
            }
            Expr::Continue { target } => {
                let tg = match self.targets.get(&target) {
                    Some(t) => *t,
                    None => return self.refuse(Form::BreakTarget, e),
                };
                self.exit_drops(tg.scopes, tg.temps, e)?;
                match tg.head {
                    Some(h) => self.loop_back(h, tg.outer_locals, e)?,
                    None => return self.refuse(Form::BreakTarget, e),
                };
                self.fresh();
                self.vals.push(Val { at: At::Const, ty });
            }
            Expr::Return { value } => {
                self.tasks.push(Task::ReturnDone(e, value.is_some()));
                if let Some(v) = value {
                    self.tasks.push(Task::Eval(v, false));
                }
            }
            Expr::Become { value } => {
                let (call_e, call) = self.unparen(value)?;
                let tail = Some((e, value));
                if let Expr::Call { callee, args } = call {
                    self.schedule_call(call_e, callee, args, false, tail)?;
                } else if let Expr::MethodCall { receiver, args, .. } = call {
                    self.schedule_call(call_e, receiver, args, true, tail)?;
                } else {
                    self.tasks.push(Task::ReturnDone(e, true));
                    self.tasks.push(Task::Eval(value, false));
                }
            }
            Expr::Call { callee, args } => self.schedule_call(e, callee, args, false, None)?,
            Expr::MethodCall { receiver, args, .. } => self.schedule_call(e, receiver, args, true, None)?,
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                self.tasks.push(Task::FieldDone(e));
                self.tasks.push(Task::Eval(base, m));
            }
            Expr::Unary { op: UnOp::Deref, operand } => {
                self.tasks.push(Task::DerefDone(e, m));
                self.tasks.push(Task::Eval(operand, m));
            }
            Expr::Unary { op: UnOp::Neg | UnOp::Not, operand } => {
                self.schedule_operator(e, &[operand])?;
                self.tasks.push(Task::Eval(operand, false));
            }
            Expr::Cast { operand, .. } => {
                self.tasks.push(Task::AggDone(e, 1));
                self.tasks.push(Task::Eval(operand, false));
            }
            Expr::Binary { op: BinOp::And | BinOp::Or, .. } => {
                let d = self.temp(ty, e)?;
                let (tb, fb, join) = (self.b.block(), self.b.block(), self.b.block());
                self.tasks.push(Task::PushVal(Val { at: At::Place(self.place_of(d)), ty }));
                self.tasks.push(Task::Start(join));
                for arm in [fb, tb] {
                    self.tasks.push(Task::Goto(join, e));
                    self.tasks.push(Task::AssignConst(d, e));
                    self.tasks.push(Task::Start(arm));
                }
                self.tasks.push(Task::Branch(e, tb, fb));
            }
            Expr::Binary { op, lhs, rhs } => {
                let call = self.schedule_operator(e, &[lhs, rhs])?;
                if call && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    // Typeck records the method but leaves both shared borrows implicit.
                    for arg in [rhs, lhs] {
                        self.tasks.push(Task::OperatorRef(arg, Mutbl::Not));
                        self.tasks.push(Task::Eval(arg, false));
                    }
                } else {
                    self.schedule_operands(&[lhs, rhs]);
                }
            }
            Expr::Assign { lhs, rhs } => {
                if matches!(self.expr(lhs)?, Expr::Underscore) {
                    // The Reference, "Underscore expressions": `_ = rhs` "ignores" the value,
                    // as `let _ = rhs;` does: the place is mentioned, not read.
                    self.tasks.push(Task::PushVal(Val { at: At::Const, ty }));
                    self.tasks.push(Task::Mention(rhs));
                    self.tasks.push(Task::Eval(rhs, false));
                } else {
                    if !self.is_place_expr(lhs)? {
                        return self.refuse(Form::DestructuringAssign, e);
                    }
                    // The Reference, "Assignment expressions": "evaluates its right hand operand
                    // first, then the left hand place". Materialize `rhs` before evaluating `lhs`
                    // so `funcs[kept] = funcs[at]` ends the shared borrow of `funcs` before
                    // `IndexMut` borrows `funcs` mutably.
                    self.tasks.push(Task::AssignDone(e));
                    self.tasks.push(Task::Eval(lhs, true));
                    self.tasks.push(Task::Settle(rhs));
                    self.tasks.push(Task::Eval(rhs, false));
                }
            }
            Expr::AssignOp { lhs, rhs, .. } if self.operator_is_call(e, &[lhs, rhs])? => {
                // The overloaded form evaluates the receiver first. Reserve its
                // mutable borrow now and activate it in call_done after the RHS.
                let Ok(mark) = u32::try_from(self.two_phase.len()) else { return self.refuse(Form::Bound, e) };
                self.tasks.push(Task::CallDone(e, 2, false, mark));
                self.tasks.push(Task::Eval(rhs, false));
                self.tasks.push(Task::OperatorRef(lhs, Mutbl::Mut));
                self.tasks.push(Task::Eval(lhs, true));
            }
            Expr::AssignOp { lhs, rhs, .. } => {
                // The Reference, "Compound assignment expressions": "the right-hand operand is
                // evaluated first, then the left-hand operand". Settle `rhs` before evaluating
                // `lhs` so `starts[b + 1] += starts[b]` ends the shared borrow of `starts` before
                // `IndexMut` borrows `starts` mutably.
                self.tasks.push(Task::AssignOpDone(e));
                self.tasks.push(Task::Eval(lhs, true));
                self.tasks.push(Task::Settle(rhs));
                self.tasks.push(Task::Eval(rhs, false));
            }
            // The Reference, "Constant promotion": a borrow the checker promoted
            // (`Checked::promoted`) is of a `'static` slot: no loan of the body's, and the
            // operand's code does not run here (the builder reads the evaluator's value).
            Expr::Ref { operand, .. } if self.ck.promoted.binary_search_by_key(&e.0, |x| x.0).is_ok() => {
                let t = self.temp(ty, e)?;
                let tp = self.place_of(t);
                self.b.assign(tp, Operand::Const, self.span(e));
                // If the promoted rvalue is a non-capturing closure, still enforce any owner
                // signature requirements its body emitted.
                let (inner, expr) = self.unparen(operand)?;
                if matches!(expr, Expr::Closure { .. }) && self.plant != Plant::NoRequirements && R::RELATES {
                    let mut ci = self.info(tp);
                    if ci.len > 0 {
                        let Some(start) = ci.start.checked_add(1) else { return self.refuse(Form::Bound, e) };
                        ci.start = start;
                        ci.len -= 1;
                    }
                    let facts: &'b F = self.facts;
                    for r in facts.closure_requirements(inner) {
                        let from = self.need_origin(r.from, ci, 0, inner)?;
                        let into = self.need_origin(r.into, ci, 0, inner)?;
                        self.b.subset(from, into);
                    }
                }
                self.push_place(tp, ty);
            }
            Expr::Ref { mutbl, operand } => {
                self.tasks.push(Task::RefDone(e, mutbl));
                self.tasks.push(Task::Eval(operand, mutbl == Mutbl::Mut));
            }
            Expr::OutRef { operand } => {
                self.tasks.push(Task::RefDone(e, Mutbl::Mut));
                self.tasks.push(Task::Eval(operand, true));
            }
            Expr::RawRef { mutbl, operand } => {
                self.tasks.push(Task::RawDone(e));
                self.tasks.push(Task::Eval(operand, mutbl == Mutbl::Mut));
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let es = match Self::indexed_slice(body.expr_lists, elems) {
                    Some(a) => a,
                    None => return self.refuse(Form::Malformed, e),
                };
                self.tasks.push(Task::AggDone(e, elems.len));
                self.schedule_operands(es);
            }
            Expr::Repeat { elem, .. } => {
                self.tasks.push(Task::AggDone(e, 1));
                self.tasks.push(Task::Eval(elem, false));
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                let fs = match Self::indexed_slice(body.field_inits, fields) {
                    Some(a) => a,
                    None => return self.refuse(Form::Malformed, e),
                };
                if let Some(spreads) = blaze_typeck::zir::multi_spread_bases(body, e, base) {
                    // Multi-spread structural record literal (`.{ ..a, ..b, c: 3 }`): evaluate
                    // explicit written fields first (settling each before spreads run), then each
                    // spread base once in left-to-right order, projecting only the target fields
                    // won by that spread so overridden fields on earlier place bases stay unmoved.
                    let winners = self.multi_spread_winners(e, fs, spreads)?;
                    let Ok(fs_len) = u32::try_from(fs.len()) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    let Ok(win_len) = u32::try_from(winners.len()) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    let Some(n) = fs_len.checked_add(win_len) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    self.spread_fields.insert(e, winners);
                    self.tasks.push(Task::AggDone(e, n));
                    for (k, &spread_expr) in spreads.iter().enumerate().rev() {
                        let Ok(k32) = u32::try_from(k) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        self.tasks.push(Task::RecordSpreadBase(e, k32));
                        self.tasks.push(Task::Eval(spread_expr, false));
                    }
                    for f in fs.iter().rev() {
                        self.tasks.push(Task::Settle(f.expr));
                        self.tasks.push(Task::Eval(f.expr, false));
                    }
                    return Ok(());
                }
                // A struct update (`S { a: x, ..base }`, the Reference, "Functional update
                // syntax"): the written fields in source order, then the base as a place, then
                // one operand per field the update takes from it (`Checked::fru_fields`), each
                // `base.f` moved or copied by its own type as `let x = base.f;` is: a partial
                // move, so the written fields of a place base stay usable. A temporary base is
                // taken the same way: its fields not taken are still dropped with it.
                // A base-less `S { a: 1, .. }` (RFC 3681): each unwritten field is its default,
                // a constant (`Checked::default_fields`): a value of no place, no borrow and no
                // move; its operand is a constant of the field's type (`fru_fields` row).
                let extra = match base {
                    blaze_typeck::StructBase::Expr(_) => self.ck.fru_fields_of(e).0.len(),
                    blaze_typeck::StructBase::Defaults | blaze_typeck::StructBase::None => self.ck.default_fields_of(e).0.len(),
                };
                let Ok(extra) = u32::try_from(extra) else { return self.refuse(Form::Bound, e) };
                let Some(count) = fields.len.checked_add(extra) else {
                    return self.refuse(Form::Bound, e);
                };
                self.tasks.push(Task::AggDone(e, count));
                if extra > 0 && base.expr().is_none() {
                    self.tasks.push(Task::FieldDefaults(e));
                }
                if let Some(b) = base.expr() {
                    if self.fru_base_from_env(b, e)?.is_some() {
                        self.tasks.push(Task::StructBaseEnv(e, b));
                    } else {
                        self.tasks.push(Task::StructBase(e));
                        self.tasks.push(Task::Eval(b, false));
                    }
                }
                // Each written field's value but the last read where it is evaluated
                // ([`Lower::settle_operand`]).
                for (j, f) in fs.iter().enumerate().rev() {
                    if j + 1 < fs.len() {
                        self.tasks.push(Task::Settle(f.expr));
                    }
                    self.tasks.push(Task::Eval(f.expr, false));
                }
            }
            Expr::Index { base, index } => {
                self.tasks.push(Task::IndexDone(e, m));
                self.tasks.push(Task::Eval(index, false));
                self.tasks.push(Task::Eval(base, m));
            }
            // An async closure is a closure VALUE (the Reference, "Closure expressions", "Async
            // closures", RFC 3668): its captures are taken as a closure's (the type check's
            // capture rows for it), and calling it returns a future of its body, a coroutine
            // body of its own. The witness lowering (`R::RELATES` false: which locals an
            // enclosing future stores across a suspension, no region related) needs only that
            // value: laid as any closure's, its captures alone (closure.rs `owner_sig_count` is
            // 0 there). The borrow lowering needs what the body requires of its captures, which
            // no lowering of an async closure's body gives yet (closure.rs
            // `lower_closure_with`): refused there by name, never related as if it needed
            // nothing. tempo bin/tempo/src/tempo_cmd.rs `Info::run`, `ClaimFees::run` (an
            // EXTERNAL_WITNESS_GAP at `execute`), crates/node/src/rpc/simulate.rs.
            Expr::Closure { is_async: true, .. } if !R::RELATES => self.closure_value(e)?,
            Expr::Closure { is_async: true, .. } => return self.refuse(Form::AsyncClosure, e),
            Expr::Closure { .. } => {
                if !self.facts.closure_bodies_checked() {
                    return self.refuse(Form::Closure { why: ClosureRefused::BodiesUnchecked }, e);
                }
                self.closure_value(e)?;
            }
            // An async block is the aggregate of its captures, as a closure is (closure_value);
            // its body is checked on its own (`lower_async`), or the block is refused.
            Expr::AsyncBlock { .. } => {
                if !self.facts.async_bodies_checked() {
                    return self.refuse(Form::AsyncBlock, e);
                }
                self.closure_value(e)?;
            }
            // `.await` only inside the body `lower_async` lowers (the Reference, "Await
            // expressions": "only allowed within an async context").
            Expr::Await(op) => {
                if self.async_root.is_none() {
                    return self.refuse(Form::Await, e);
                }
                // The operand under its parentheses: the call `awaited_shadow` looks for.
                let (call, _) = self.unparen(op)?;
                self.awaiting.push((call, e));
                self.tasks.push(Task::AwaitDone(e));
                self.tasks.push(Task::Eval(op, false));
            }
            Expr::Do(op) => {
                self.tasks.push(Task::DoDone(e));
                self.tasks.push(Task::Eval(op, false));
            }
            Expr::Defer(defer_body) => {
                let Ok(depth) = u32::try_from(self.scope_marks.len()) else { return self.refuse(Form::Bound, e) };
                self.defer_scopes.push((depth, defer_body));
                self.vals.push(Val { at: At::Const, ty });
            }
            Expr::Underscore => return self.refuse(Form::Malformed, e),
            Expr::Asm { operands, options, .. } => {
                let Some(ops) = Self::indexed_slice(body.asm_operands, operands) else {
                    return self.refuse(Form::Malformed, e);
                };
                if ops.iter().any(|o| o.kind == blaze_typeck::AsmKind::Label) {
                    return self.refuse(Form::InlineAsm, e);
                }
                self.tasks.push(Task::AsmDone(e, operands, options));
                for o in ops.iter().rev() {
                    match (o.kind, o.out_expr) {
                        (blaze_typeck::AsmKind::In, _) => self.tasks.push(Task::Eval(o.expr, false)),
                        (blaze_typeck::AsmKind::Out | blaze_typeck::AsmKind::LateOut, _) => {
                            if !matches!(self.expr(o.expr)?, Expr::Underscore) {
                                self.tasks.push(Task::Eval(o.expr, true));
                            }
                        }
                        (blaze_typeck::AsmKind::InOut | blaze_typeck::AsmKind::InLateOut, Some(out)) => {
                            if !matches!(self.expr(out)?, Expr::Underscore) {
                                self.tasks.push(Task::Eval(out, true));
                            }
                            self.tasks.push(Task::Eval(o.expr, false));
                        }
                        (blaze_typeck::AsmKind::InOut | blaze_typeck::AsmKind::InLateOut, None) => {
                            self.tasks.push(Task::Eval(o.expr, true));
                        }
                        (blaze_typeck::AsmKind::Sym | blaze_typeck::AsmKind::Const | blaze_typeck::AsmKind::Label, _) => {}
                    }
                }
            }
            Expr::FormatArgs { args, .. } => {
                let es = match Self::indexed_slice(body.expr_lists, args) {
                    Some(a) => a,
                    None => return self.refuse(Form::Malformed, e),
                };
                self.tasks.push(Task::FmtDone(e, args.len));
                for &a in es.iter().rev() {
                    self.tasks.push(Task::Eval(a, false));
                }
            }
        }
        Ok(())
    }

    fn is_place_expr(&self, e: ExprId) -> Result<bool, Refusal> {
        let (_, expr) = self.unparen(e)?;
        Ok(matches!(expr,
            Expr::Local(_) | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Index { .. }
            | Expr::Unary { op: UnOp::Deref, .. } | Expr::Path(_)
        ))
    }

    /// `v`, the value of `e`, evaluated and discarded unread (`let _ = e;`, `_ = e;`): when `e`
    /// is a place expression, the place is mentioned (blaze-flow `StmtKind::Mention`: no access,
    /// no move; a liveness use of its local when it passes through a `Deref`). The Reference,
    /// "Wildcard pattern": it "does not copy, move or borrow the value it matches"; "Place
    /// expressions and value expressions": the place expression is still evaluated, and
    /// evaluating `*r` dereferences `r`. A value expression's temporary is left to its scope.
    fn mention(&mut self, v: Val, e: ExprId) -> Result<(), Refusal> {
        if self.plant == Plant::MentionNothing || !self.is_place_expr(e)? {
            return Ok(());
        }
        if let At::Place(p) = v.at {
            self.b.mention(p, self.span(e));
        }
        Ok(())
    }

    /// An expression statement's value discarded (`e;`). The Reference, "Expression
    /// statements": it "evaluates an expression and ignores its result"; "Place expressions and
    /// value expressions": a place expression in a value context is read, "copied" or "moved"
    /// (`s;` moves a `String`, `*r;` of a `&String` is a move out of a borrow). So a place
    /// expression's value is read into a temporary, closed with the statement's temporaries;
    /// any other value was already made in its own temporary.
    fn discard_stmt(&mut self, e: ExprId) -> Result<(), Refusal> {
        let Some(v) = self.vals.pop() else {
            return Ok(());
        };
        if self.plant == Plant::MentionNothing || !self.is_place_expr(e)? {
            return Ok(());
        }
        if let At::Place(_) = v.at {
            let t = self.temp(v.ty, e)?;
            let tp = self.place_of(t);
            self.assign_val(tp, v.ty, v, e)?;
        }
        Ok(())
    }

    /// Whether `p` is an EXTENDING pattern (the Reference, "Temporary lifetime extension",
    /// "Extending based on patterns"): "an identifier pattern that binds by reference or mutable
    /// reference", or a struct, tuple, tuple struct or slice pattern "where at least one of the
    /// direct subpatterns is an extending pattern"; a binding's `@` subpattern counts as its own
    /// (rustc region.rs `is_binding_pat`). The `ref` must be written: a binding by reference that
    /// match ergonomics chose binds a part of a reference, not of a temporary. An `|` pattern, a
    /// `&` pattern and every other form do not extend.
    fn pat_extends(&self, p: PatId) -> Result<bool, Refusal> {
        let mut stack: SmallStack<PatId, 16, A> = SmallStack::new_in(self.alloc);
        stack.push(p);
        let mut remaining = self.body.pats.len().saturating_add(1);
        while let Some(p) = stack.pop() {
            let Some(left) = remaining.checked_sub(1) else { return self.refuse_pat(Form::Bound, p) };
            remaining = left;
            let pat = match self.body.pats.get(p.ix()) {
                Some(x) => *x,
                None => return self.refuse_pat(Form::Malformed, p),
            };
            match pat {
                Pat::Bind { ann, sub, .. } => {
                    if ann.by_ref.is_some() {
                        return Ok(true);
                    }
                    if let Some(s) = sub {
                        stack.push(s);
                    }
                }
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => match Self::indexed_slice(self.body.pat_lists, elems) {
                    Some(l) => stack.extend_from_slice(l),
                    None => return self.refuse_pat(Form::Malformed, p),
                },
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => match Self::indexed_slice(self.body.field_pats, fields) {
                    Some(fs) => {
                        for f in fs {
                            stack.push(f.pat);
                        }
                    }
                    None => return self.refuse_pat(Form::Malformed, p),
                },
                Pat::Missing
                | Pat::Wild
                | Pat::Ref { .. }
                | Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::Or { .. }
                | Pat::Range { .. }
                | Pat::Regex { .. } => {}
            }
        }
        Ok(false)
    }

    /// The expression's adjustments, in order, on its value.
    fn adjust(&mut self, e: ExprId, skip: u32) -> Result<(), Refusal> {
        let (lo, hi) = self.adjust_rows(e);
        let lo = lo.saturating_add(usize::try_from(skip).unwrap_or(usize::MAX)).min(hi);
        if lo == hi {
            return Ok(());
        }
        let mut v = self.pop(e)?;
        for i in lo..hi {
            let Some(&kind) = self.ck.adjusts.column::<1>().get(i) else { return self.refuse(Form::Malformed, e) };
            let Some(&target) = self.ck.adjusts.column::<2>().get(i) else { return self.refuse(Form::Malformed, e) };
            let out = TyD::of(target);
            v = match kind {
                AdjustKind::NeverToAny => Val { at: v.at, ty: out },
                AdjustKind::Deref { overloaded } => {
                    let promoted = i == lo
                        && overloaded == Some(Mutbl::Not)
                        && !matches!(self.body.exprs.get(e.ix()), Some(Expr::Ref { .. } | Expr::Index { .. }))
                        && self.ck.promoted.binary_search_by_key(&e.0, |x| x.0).is_ok();
                    let p = self.deref(v, out, overloaded == Some(Mutbl::Mut), overloaded, promoted, e)?;
                    Val { at: At::Place(p), ty: out }
                }
                AdjustKind::Borrow { raw: true, .. } => {
                    let tp = self.raw_borrow(v, out, e)?;
                    Val { at: At::Place(tp), ty: out }
                }
                // A promoted autoref (`Checked::promoted` — shared autorefs of constants/promotable
                // values and mutable autorefs of empty arrays `[T; 0]` such as `[].iter_mut()`) is
                // a borrow of a `'static` slot, as `&C` is (`ref_done`, the Reference, "Constant
                // promotion"): no loan of the body's. Through a temporary,
                // `RNG.with_borrow_mut(..)` (a `thread_local!` is a `const` `LocalKey` whose
                // methods take `&'static self`) tied the temporary's loan to `'static` (tempo
                // test_utils.rs:32, a false E0505 and E0597).
                AdjustKind::Borrow { mutbl, raw: false, .. }
                    if (mutbl == Mutbl::Not && matches!(v.at, At::Const))
                        || (i == lo
                            && !matches!(self.body.exprs.get(e.ix()), Some(Expr::Ref { .. } | Expr::Index { .. }))
                            && self.ck.promoted.binary_search_by_key(&e.0, |x| x.0).is_ok()) =>
                {
                    let t = self.temp(out, e)?;
                    let tp = self.place_of(t);
                    self.b.assign(tp, Operand::Const, self.span(e));
                    Val { at: At::Place(tp), ty: out }
                }
                AdjustKind::Borrow { mutbl, two_phase, raw: false } => {
                    let p = self.as_place(v, e)?;
                    let t = self.temp(out, e)?;
                    self.name_local(t, Identity::Temp(e, Role::Borrow));
                    let kind = match (mutbl, two_phase) {
                        (Mutbl::Not, _) => BorrowKind::Shared,
                        (Mutbl::Mut, true) => BorrowKind::TwoPhase,
                        (Mutbl::Mut, false) => BorrowKind::Mut,
                    };
                    let view = self.take_arg_view(e);
                    let (loan, is_two_phase) = self.borrow_with_view(p, v.ty, kind, view, t, e)?;
                    if is_two_phase {
                        self.two_phase.push(loan);
                    }
                    if self.const_init && mutbl == Mutbl::Not && i == lo {
                        self.promote_const_init_temp(p, e, e)?;
                    }
                    // An extending format_args! borrows its operands via adjustments.
                    // Extend the borrowed place, not the autoref temporary.
                    if mutbl == Mutbl::Not {
                        self.extend_root(p, e)?;
                    }
                    Val { at: At::Place(self.place_of(t)), ty: out }
                }
                AdjustKind::ReifyFnPointer
                | AdjustKind::ClosureFnPointer
                | AdjustKind::UnsafeFnPointer
                | AdjustKind::MutToConstPointer
                | AdjustKind::UnionInject { .. }
                | AdjustKind::UnionWiden
                | AdjustKind::RecordProject
                | AdjustKind::UniformityWiden
                | AdjustKind::Unsize => {
                    // A closure whose signature was laid from the very fn pointer it is coerced
                    // to (closure.rs `sig_laid_from_fn_ptr`): its owner positions are that fn
                    // pointer's free regions and its per-call ones its binder's, so tying them
                    // slot by slot below (`relate_closure_fn_ptr`) erases nothing; any other
                    // closure is held to `closure_sig_kept` first.
                    let fn_ptr_laid = kind == AdjustKind::ClosureFnPointer && self.sig_laid_from_fn_ptr(v.ty.ty, e)?;
                    if kind == AdjustKind::ClosureFnPointer && !fn_ptr_laid {
                        self.closure_sig_kept(v.ty.ty, e)?;
                    }
                    let op = self.operand(v, e)?;
                    let t = self.temp(out, e)?;
                    let tp = self.place_of(t);
                    self.b.aggregate(tp, &[op], self.span(e));
                    if kind == AdjustKind::ReifyFnPointer && self.reify_fn_def_to_fn_ptr(v, tp, out, e)? {
                        v = Val { at: At::Place(tp), ty: out };
                        continue;
                    }
                    let mut closure_sig_tied = false;
                    if kind == AdjustKind::Unsize {
                        let p = self.as_place(v, e)?;
                        match self.unsize_to_object(p, v.ty, tp, out, e)? {
                            UnsizeDone::ClosureSigTied => closure_sig_tied = true,
                            UnsizeDone::Handled => {}
                            UnsizeDone::Fallback => self.relate(p, tp, out, e)?,
                        }
                    } else if let At::Place(p) = v.at {
                        if kind != AdjustKind::ClosureFnPointer || !self.relate_closure_fn_ptr(p, v.ty.ty, tp, e)? {
                            if fn_ptr_laid {
                                self.closure_sig_kept(v.ty.ty, e)?;
                            }
                            self.relate(p, tp, out, e)?;
                        }
                    } else if fn_ptr_laid {
                        self.closure_sig_kept(v.ty.ty, e)?;
                    }
                    if kind == AdjustKind::Unsize && !closure_sig_tied {
                        self.closure_sig_kept(v.ty.ty, e)?;
                    }
                    Val { at: At::Place(tp), ty: out }
                }
            };
        }
        self.vals.push(v);
        Ok(())
    }

    /// `*v` as a place of type `out`: a builtin deref of a reference or pointer, `DerefBox` of a
    /// `Box`, or `Deref::deref(&v)` / `DerefMut::deref_mut(&mut v)` then the builtin deref of
    /// its result (whose lifetime is the receiver's, by elision).
    fn deref(&mut self, v: Val, out: TyD, m: bool, overloaded: Option<Mutbl>, promoted: bool, e: ExprId) -> Result<Place, Refusal> {
        // `*b` of a `Box` is builtin whatever the type check recorded (it records the operand's
        // deref as overloaded, `Deref for Box`): the Reference, "Dereference expressions":
        // "On non-pointer types `*x` is equivalent to `*core::ops::Deref::deref(&x)`" except for
        // `Box`, whose deref is a place that may be moved out of ("Moved and copied types").
        if v.ty.wrap.is_none() {
            let node = self.node(v.ty.ty, e)?;
            // The final array-to-slice lookup step of an overloaded index
            // is recorded as an unoverloaded adjustment by typeck. It keeps
            // the same place and element slots and calls no Deref impl.
            if overloaded.is_none() && matches!(node, PNode::Array(..)) && matches!(self.node(out.ty, e)?, PNode::Slice(_)) {
                return self.as_place(v, e);
            }
            if matches!(node, PNode::Adt(k, _) if self.adt_facts(k, e)?.is_box) {
                let p = self.as_place(v, e)?;
                return self.project(p, v.ty, Proj::DerefBox, out, false, e);
            }
            if overloaded.is_none() && matches!(node, PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)) {
                let p = self.as_place(v, e)?;
                return self.project(p, v.ty, Proj::Deref, out, false, e);
            }
        } else if overloaded.is_none() {
            let p = self.as_place(v, e)?;
            return self.project(p, v.ty, Proj::Deref, out, false, e);
        }
        let mutbl = if m { Mutbl::Mut } else { Mutbl::Not };
        let bt = self.temp(TyD { wrap: Some(mutbl), ty: v.ty.ty }, e)?;
        self.name_local(bt, Identity::Temp(e, Role::Borrow));
        // An immutable `static` item (`static S: LazyLock<Mutex<T>>`) lives in `'static` storage
        // directly, and a promoted `Freeze` non-drop `const`/rvalue (`&*TEST_DATA`,
        // `Checked::promoted`) is promoted to a `'static` slot: `Deref::deref(&x)` borrows
        // `'static` storage rather than materializing a stack temporary that would drop at
        // statement end.
        if !m && (promoted || (matches!(v.at, At::Const) && self.static_mutability(e)? == Some(Mutbl::Not))) {
            self.b.assign(self.place_of(bt), Operand::Const, self.span(e));
        } else {
            let p = self.as_place(v, e)?;
            // `*ET` of an extending borrow's operand: the overloaded deref borrows the temporary
            // (`&mut *cell.borrow_mut()`'s `RefMut`), so it lives as the borrow's result does.
            self.extend_root(p, e)?;
            let kind = if m { BorrowKind::Mut } else { BorrowKind::Shared };
            self.borrow(p, v.ty, kind, bt, e)?;
        }
        let result_ty = TyD { wrap: Some(mutbl), ty: out.ty };
        let rt = self.temp(result_ty, e)?;
        self.name_local(rt, Identity::Temp(e, Role::Result));
        let (bp, rp) = (self.place_of(bt), self.place_of(rt));
        let op = if m { Operand::Move(bp) } else { Operand::Copy(bp) };
        self.b.call(&[op], rp, self.span(e));
        let (bi, ri) = (self.info(bp), self.info(rp));
        if bi.len == 0 || ri.len == 0 {
            return self.refuse(Form::Malformed, e);
        }
        let (Some(&ob), Some(&or)) = (self.origs.get(crate::index32(bi.start)), self.origs.get(crate::index32(ri.start))) else {
            return self.refuse(Form::Malformed, e);
        };
        self.b.subset(ob, or);
        self.prove_place_operator(v.ty, bi, None, out, m, e)?;
        if ri.len > 1 {
            let imp = if let PNode::Adt(adt, _) = self.node(v.ty.ty, e)? {
                self.facts.deref_impl(adt)
            } else {
                None
            };
            let slots = if let Some(imp) = imp {
                self.map_impl_assoc_slots(imp, Name::of("Target"), v.ty.ty, bi.len - 1, ri.len - 1, e)?
            } else {
                None
            };
            self.target_flow(bi, None, ri, result_ty, slots.as_deref(), e)?;
        }
        self.project(rp, result_ty, Proj::Deref, out, false, e)
    }

    /// Typeck omits auto traits from unsize_rows. Structural auto traits on
    /// built-in types cannot add a lifetime predicate, but an explicit impl on
    /// a captured or nested ADT can. In that case require a real witness.
    fn structural_object_auto(&self, root: PTy, e: ExprId) -> Result<bool, Refusal> {
        let mut stack = TypeWalk::new(root, self.alloc, range_of(self.body, e));
        while let Some(t) = stack.pop() {
            match self.node(t, e)? {
                PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _)
                | PNode::Ptr(_, c) => stack.push(c)?,
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => stack.extend(self.list(l, e)?)?,
                PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                    let Some(&ce) = self.ck.closures.column::<0>().get(crate::index32(ordinal)) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    for field in grain::capture_fields(self.ck, ce) {
                        let Some(ty) = field.place_ty(self.ck) else { return self.refuse(Form::Malformed, e) };
                        stack.push(ty)?;
                    }
                }
                PNode::Future(fe, _, _) => {
                    for field in grain::capture_fields(self.ck, fe) {
                        let Some(ty) = field.place_ty(self.ck) else { return self.refuse(Form::Malformed, e) };
                        stack.push(ty)?;
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                | PNode::Str | PNode::Never | PNode::FnPtr(..) | PNode::FnDef(..) => {}
                PNode::Adt(..) | PNode::Param(..) | PNode::Closure { .. } | PNode::Coroutine { .. }
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(..) | PNode::Foreign(..)
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(..) | PNode::Infer | PNode::Error => {
                    if !self.closed_call_type(TyD::of(t), e)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// Peel matching wrappers to prove the inner object coercion. A failed proof
    /// cannot be recovered by relating slots: an impl can demand `Self: 'static`
    /// even when the destination only has the object lifetime.
    fn unsize_to_object(&mut self, src: Place, from: TyD, dst: Place, to: TyD, e: ExprId) -> Result<UnsizeDone, Refusal> {
        if !R::RELATES {
            return Ok(UnsizeDone::Fallback);
        }
        // A wrapper we cannot peel may conceal an object coercion. Refuse that
        // case before any positional relation can erase the obligation.
        let not_object = || {
            if self.contains_dynamic(to.ty, e)? {
                let why = OneRuleWhy::PositionsNotSlots { node: to.ty };
                self.refuse(Form::OneRule { callee: self.body.owner, why }, e)
            } else {
                Ok(UnsizeDone::Fallback)
            }
        };
        let (s, d) = (self.info(src), self.info(dst));
        if !s.exact || !d.exact {
            return not_object();
        }
        // Every wrapper and predicate offset below is bounded by its enclosing slot range.
        if s.start.checked_add(s.len).map_or(true, |end| crate::index32(end) > self.origs.len())
            || d.start.checked_add(d.len).map_or(true, |end| crate::index32(end) > self.origs.len())
        {
            return self.refuse(Form::Malformed, e);
        }
        // A coercion cast is recorded on the operand. Its enclosing Cast
        // then copies the already adjusted value, including dyn predicates.
        if from == to {
            self.relate(src, dst, to, e)?;
            return Ok(UnsizeDone::Handled);
        }
        let facts: &'b F = self.facts;
        // Peel matching outer `CoerceUnsized` wrappers: `&T -> &dyn ...`, `*const T -> *const dyn ...`,
        // `Box<T, A> -> Box<dyn ..., A>`, `Pin<Box<T, A>> -> Pin<Box<dyn ..., A>>`, `Pin<&mut T>`,
        // `Arc<T, A>`, etc. The one changing ADT argument need not come first.
        // Count every slot before and after it, including the ADT's own lifetimes.
        let mut ref_skip = 0u32;
        let mut tail_slots = 0u32;
        let mut from_cur = from;
        let mut to_cur = to;
        for _ in 0..MOST_POSITIONS {
            if matches!(to_cur.wrap, None) && matches!(self.node(to_cur.ty, e)?, PNode::Dynamic(_)) {
                break;
            }
            // A dyn nested in the unchanged element is not an object coercion.
            // E.g. &[&dyn Debug; N] -> &[&dyn Debug] keeps all element slots.
            if from_cur.wrap.is_none() && to_cur.wrap.is_none()
                && matches!((self.node(from_cur.ty, e)?, self.node(to_cur.ty, e)?),
                    (PNode::Array(a, _), PNode::Slice(b)) if a == b)
            {
                return Ok(UnsizeDone::Fallback);
            }
            let from_ref = match from_cur.wrap {
                Some(m) => Some((m, from_cur.ty)),
                None => if let PNode::Ref(m, i) = self.node(from_cur.ty, e)? {
                    Some((m, i))
                } else {
                    None
                },
            };
            let to_ref = match to_cur.wrap {
                Some(m) => Some((m, to_cur.ty)),
                None => if let PNode::Ref(m, i) = self.node(to_cur.ty, e)? {
                    Some((m, i))
                } else {
                    None
                },
            };
            if let (Some((fm, fi)), Some((tm, ti))) = (from_ref, to_ref) {
                if fm == tm {
                    let Some(next) = ref_skip.checked_add(1) else { return self.refuse(Form::Bound, e) };
                    ref_skip = next;
                    from_cur = TyD::of(fi);
                    to_cur = TyD::of(ti);
                    continue;
                }
            }
            if from_cur.wrap.is_some() || to_cur.wrap.is_some() {
                return not_object();
            }
            let pair = (self.node(from_cur.ty, e)?, self.node(to_cur.ty, e)?);
            if let (PNode::Ptr(fm, fi), PNode::Ptr(tm, ti)) = pair {
                if fm != tm {
                    return not_object();
                }
                from_cur = TyD::of(fi);
                to_cur = TyD::of(ti);
                continue;
            }
            let (PNode::Adt(fk, fl), PNode::Adt(tk, tl)) = pair else { return not_object() };
            if fk != tk {
                return not_object();
            }
            let Some(adt) = facts.adt(fk) else { return not_object() };
            let (flist, tlist) = (self.list(fl, e)?, self.list(tl, e)?);
            let Some(i) = flist.iter().zip(tlist.iter()).position(|(a, b)| a != b) else {
                return not_object();
            };
            // The zipped position belongs to both lists.
            let (prefix, [f, ftail @ ..]) = flist.split_at(i) else { return not_object() };
            let Some([t, ttail @ ..]) = tlist.get(i..) else { return not_object() };
            if ftail != ttail {
                return not_object();
            }
            let Some(next) = ref_skip.checked_add(adt.lifetimes) else { return self.refuse(Form::Bound, e) };
            ref_skip = next;
            for &a in prefix {
                let Some(next) = ref_skip.checked_add(self.npos(a, e)?) else { return self.refuse(Form::Bound, e) };
                ref_skip = next;
            }
            for &a in ftail {
                let Some(next) = tail_slots.checked_add(self.npos(a, e)?) else { return self.refuse(Form::Bound, e) };
                tail_slots = next;
            }
            from_cur = TyD::of(*f);
            to_cur = TyD::of(*t);
        }
        let Some(outer) = ref_skip.checked_add(tail_slots) else { return self.refuse(Form::Bound, e) };
        if from_cur.wrap.is_some()
            || to_cur.wrap.is_some()
            || s.len < outer
            || d.len <= outer
        {
            return not_object();
        }
        let (from_inner, obj) = (from_cur.ty, to_cur.ty);
        let PNode::Dynamic(preds) = self.node(obj, e)? else {
            return not_object();
        };
        let s_inner_len = s.len - ref_skip - tail_slots;
        let d_inner_end = d.len - tail_slots;
        let mut structural_auto = true;
        let mut has_auto = false;
        for &pred in self.list(preds, e)? {
            if let PNode::ExAuto(tr) = self.node(pred, e)? {
                has_auto = true;
                for row in self.ck.call_selections(e) {
                    if row.trait_ == tr && matches!(row.selected, blaze_typeck::Selected::Impl { .. })
                        && self.list(row.args, e)? == [from_inner]
                    {
                        structural_auto = false;
                        break;
                    }
                }
            }
        }
        if has_auto && structural_auto {
            structural_auto = self.structural_object_auto(from_inner, e)?;
        }
        let relate_wrappers = |this: &mut Self| {
            this.with_variances(to, e, |this, vs| {
                if vs.len() != crate::index32(d.len) {
                    return this.refuse(Form::Malformed, e);
                }
                this.relate_by(s.start, d.start, &vs[..crate::index32(ref_skip)], e)?;
                this.relate_by(s.start + s.len - tail_slots, d.start + d_inner_end, &vs[crate::index32(d_inner_end)..], e)
            })
        };
        // A partial capture walk may have stopped before a caller parameter.
        // Only specialize a complete walk. Otherwise require the full object proof.
        let mut cap_params: ScratchVec<u32, A> = ScratchVec::new_in(self.alloc);
        let exact_captures = structural_auto && <R::Grain as grain::Grain>::SLOTS
            && matches!(self.node(from_inner, e)?, PNode::Future(..) | PNode::Closure { .. })
            && !self.outlives_components(from_inner, e, &mut cap_params)?;
        // Exact async-block `PNode::Future -> dyn Future<Output = T> + 'q` unsizing (e.g.
        // `Pin<Box<async move { .. }, A>> -> Pin<Box<dyn Future<Output = T> + 'q, A>>`):
        // only the future's captures outlive `'q` (never forcing unrelated captures to outlive
        // `Output`'s lifetimes like `'static`), and the future's trailing output slots equate with
        // `ExProj(Future::Output)`'s term slots.
        if let (true, PNode::Future(_, out_ty, _)) = (exact_captures, self.node(from_inner, e)?) {
            let nout = self.npos(out_ty, e)?;
            if s_inner_len >= nout {
                let ncap = s_inner_len - nout;
                let out_name = Name::of("Output");
                let mut out_ties: ScratchVec<u32, A> = ScratchVec::new_in(self.alloc);
                let mut dyn_at = ref_skip + 1;
                let mut ok = true;
                for &p in self.list(preds, e)? {
                    let pn = self.npos(p, e)?;
                    match self.node(p, e)? {
                        PNode::ExAuto(_) if pn == 0 => {}
                        PNode::ExTrait(k, args) if facts.is_future_trait(k) && self.list(args, e)?.is_empty() && pn == 0 => {}
                        PNode::ExProj { trait_: k, name, args, term }
                            if facts.is_future_trait(k) && name == out_name && self.list(args, e)?.is_empty() && self.npos(term, e)? == nout && pn == nout =>
                        {
                            out_ties.push(dyn_at);
                        }
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                        | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                        | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                        | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                        | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                        | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                        | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                        | PNode::ExAuto(..) | PNode::Foreign(..) => {
                            ok = false;
                            break;
                        }
                    }
                    let Some(next) = dyn_at.checked_add(pn) else { return self.refuse(Form::Bound, e) };
                    dyn_at = next;
                }
                if ok && dyn_at == d_inner_end {
                    relate_wrappers(self)?;
                    let q = self.origs[crate::index32(d.start + ref_skip)];
                    self.emit_outlives_origins(from_inner, s.start + ref_skip, ncap, q, true, e)?;
                    for &u in cap_params.iter() {
                        let rho = self.param_origin(u);
                        self.b.subset(rho, q);
                    }
                    for &dyn_off in out_ties.iter() {
                        for k in 0..nout {
                            let f_orig = self.origs[crate::index32(s.start + ref_skip + ncap + k)];
                            let d_orig = self.origs[crate::index32(d.start + dyn_off + k)];
                            self.b.subset(f_orig, d_orig);
                            self.b.subset(d_orig, f_orig);
                        }
                    }
                    return Ok(UnsizeDone::Handled);
                }
            }
        }
        // Exact closure-to-`dyn Fn*(Args) -> Ret + 'q` unsizing (both HRTB and non-HRTB):
        // `'r_src: 'r_dst` (when `&`/`&mut`), every capture slot outlives `'q` (one-way), and every
        // `dyn` `Fn*` / `FnOnce::Output` predicate slot equates with the closure's corresponding
        // signature slot (`SigSlot::Owner` / `SigSlot::Static`).
        if let (true, PNode::Closure { owner, ordinal, .. }) = (exact_captures, self.node(from_inner, e)?) {
            if owner != self.body.owner {
                return self.refuse(Form::Malformed, e);
            }
            let Some(&ce) = self.ck.closures.column::<0>().get(crate::index32(ordinal)) else { return self.refuse(Form::Malformed, e) };
            let mut sig_slots: ScratchVec<closure::SigSlot, A> = ScratchVec::new_in(self.alloc);
            self.sig_slots(crate::index32(ordinal), ce, &mut sig_slots)?;
            {
                let nsig = self.owner_sig_count(crate::index32(ordinal), e)?;
                if s_inner_len >= nsig {
                    let ncap = s_inner_len - nsig;
                    let out_name = Name::of("Output");
                    // `(dyn_off, sig_base, count)` pairs to equate after validating every predicate.
                    let mut ties: ScratchVec<(u32, usize, u32), A> = ScratchVec::new_in(self.alloc);
                    let mut dyn_at = ref_skip + 1;
                    let mut ok = true;
                    for &p in self.list(preds, e)? {
                        let pn = self.npos(p, e)?;
                        match self.node(p, e)? {
                            PNode::ExAuto(_) if pn == 0 => {}
                            PNode::ExTrait(k, args) if facts.is_fn_trait(k) => {
                                let al = self.list(args, e)?;
                                if al.len() != 1 || self.npos(al[0], e)? != pn || crate::index32(pn) > sig_slots.len() {
                                    ok = false;
                                    break;
                                }
                                ties.push((dyn_at, 0, pn));
                            }
                            PNode::ExProj { trait_: k, name, args, term } if facts.is_fn_trait(k) && name == out_name => {
                                let al = self.list(args, e)?;
                                if al.len() != 1 {
                                    ok = false;
                                    break;
                                }
                                let in_n = self.npos(al[0], e)?;
                                let out_n = self.npos(term, e)?;
                                if in_n.checked_add(out_n) != Some(pn) || crate::index32(pn) != sig_slots.len() {
                                    ok = false;
                                    break;
                                }
                                ties.push((dyn_at, 0, in_n));
                                let Some(out_at) = dyn_at.checked_add(in_n) else { return self.refuse(Form::Bound, e) };
                                ties.push((out_at, crate::index32(in_n), out_n));
                            }
                            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                            | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                            | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
                            | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {
                                ok = false;
                                break;
                            }
                        }
                        let Some(next) = dyn_at.checked_add(pn) else { return self.refuse(Form::Bound, e) };
                        dyn_at = next;
                    }
                    if ok && dyn_at == d_inner_end {
                        relate_wrappers(self)?;
                        let q = self.origs[crate::index32(d.start + ref_skip)];
                        self.emit_outlives_origins(from_inner, s.start + ref_skip, ncap, q, true, e)?;
                        for &u in cap_params.iter() {
                            let rho = self.param_origin(u);
                            self.b.subset(rho, q);
                        }
                        let Ok(nsig_usize) = usize::try_from(nsig) else { return self.refuse(Form::Bound, e) };
                        let mut tied: ScratchVec<bool, A> = ScratchVec::with_capacity_in(nsig_usize, self.alloc);
                        tied.resize(nsig_usize, false);
                        for &(dyn_off, sig_base, count) in ties.iter() {
                            for i in 0..count {
                                let d_orig = self.origs[crate::index32(d.start + dyn_off + i)];
                                match sig_slots[sig_base + crate::index32(i)] {
                                    closure::SigSlot::Owner(k) if k < nsig => {
                                        let c_orig = self.origs[crate::index32(s.start + ref_skip + ncap + k)];
                                        self.b.subset(c_orig, d_orig);
                                        self.b.subset(d_orig, c_orig);
                                        if let Some(slot) = usize::try_from(k).ok().and_then(|ki| tied.get_mut(ki)) {
                                            *slot = true;
                                        }
                                    }
                                    closure::SigSlot::Static => {
                                        let st = self.universal(Region::Static);
                                        self.b.subset(st, d_orig);
                                        self.b.subset(d_orig, st);
                                    }
                                    closure::SigSlot::Late(_) | closure::SigSlot::InnerBound(..) => {}
                                    closure::SigSlot::Owner(_) => return self.refuse(Form::Malformed, e),
                                }
                            }
                        }
                        return Ok(if tied.iter().all(|&b| b) { UnsizeDone::ClosureSigTied } else { UnsizeDone::Handled });
                    }
                }
            }
        }
        // Predicate slot counts say nothing about constraints in an impl or a
        // supertrait. Prove the entire object, then relate every wrapper once.
        let s_sub = PInfo { start: s.start + ref_skip, len: s_inner_len, ..s };
        let d_sub = PInfo { start: d.start + ref_skip, len: d_inner_end - ref_skip, ..d };
        let proof = self.unsize_via_borrow(s_sub, from_inner, d_sub, obj, preds, structural_auto, e)?;
        relate_wrappers(self)?;
        Ok(proof)
    }

    /// Emits `origin: target` for every RFC 1214 outlives-component origin of `root` laid in
    /// `self.origs[start..start + len]` (exact `npos` pre-order; which slots those are:
    /// [`Lower::outlives_slots`]). When `captures_only` is true on a top-level `Closure`, only
    /// its `len` capture slots are walked (excluding trailing owner-signature slots).
    fn emit_outlives_origins(
        &mut self,
        root: PTy,
        start: u32,
        len: u32,
        target: Origin,
        captures_only: bool,
        e: ExprId,
    ) -> Result<(), Refusal> {
        if len == 0 {
            return Ok(());
        }
        let mut mask: ScratchVec<bool, A> = ScratchVec::new_in(self.alloc);
        let walked = self.outlives_slots(root, len, captures_only, &mut mask, e)?;
        if walked != len || start.checked_add(len).map_or(true, |end| crate::index32(end) > self.origs.len()) {
            return self.refuse(Form::Malformed, e);
        }
        for (k, &component) in mask.iter().enumerate() {
            if component {
                let idx = crate::index32(start) + k;
                self.b.subset(self.origs[idx], target);
            }
        }
        Ok(())
    }

    /// Which of the first `len` slots of a value of type `root` (exact `npos` pre-order) are its
    /// RFC 1214 outlives components, into `out` (exactly `len` entries; `true`: a component).
    /// For `dyn Tr + 'o` only the object lifetime `'o` (slot 0) is one, NEVER the `dyn`'s
    /// predicate slots `1..`: they hold the object's own `for<..>` regions (rigid
    /// `dyn_bound_placeholders`; blaze-borrow relate.rs "`dyn Tr + 'o: 'r` iff `'o: 'r`"), no
    /// region of the value an outlives relation reaches. `captures_only` on a top-level
    /// `Closure` or async block: only its captures' slots are walked. Returns how many slots the
    /// walk counted (components or not, past `len` too), so a caller can require it to be the
    /// value's whole count. The ONE home of the walk: [`Lower::emit_outlives_origins`] and the
    /// return relation of a body whose output is an opaque type ([`Lower::signature`]).
    fn outlives_slots(&self, root: PTy, len: u32, captures_only: bool, out: &mut ScratchVec<bool, A>, e: ExprId) -> Result<u32, Refusal> {
        out.clear();
        let want = crate::index32(len);
        let mut walked = 0u32;
        enum Item {
            Ty(PTy),
            Emit(u32),
            Skip(u32),
        }
        let mut stack: ScratchVec<Item, A> = ScratchVec::new_in(self.alloc);
        stack.push(Item::Ty(root));
        let mut steps = 0u32;
        let mut top = true;
        while let Some(item) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match item {
                Item::Emit(n) => {
                    let Some(next) = walked.checked_add(n) else { return self.refuse(Form::Bound, e) };
                    walked = next;
                    for _ in 0..n {
                        if out.len() >= want {
                            break;
                        }
                        out.push(true);
                    }
                }
                Item::Skip(n) => {
                    let Some(next) = walked.checked_add(n) else { return self.refuse(Form::Bound, e) };
                    walked = next;
                    for _ in 0..n {
                        if out.len() >= want {
                            break;
                        }
                        out.push(false);
                    }
                }
                Item::Ty(t) => {
                    let is_top = top;
                    top = false;
                    match self.node(t, e)? {
                        PNode::Ref(_, inner) | PNode::OutRef(inner) => {
                            stack.push(Item::Ty(inner));
                            stack.push(Item::Emit(1));
                        }
                        PNode::Ptr(_, inner) | PNode::Slice(inner) | PNode::Array(inner, _) | PNode::Pat(inner, _) => {
                            stack.push(Item::Ty(inner));
                        }
                        PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                            for &child in self.list(l, e)?.iter().rev() {
                                stack.push(Item::Ty(child));
                            }
                        }
                        PNode::Adt(k, l) => {
                            let nl = self.adt_facts(k, e)?.lifetimes;
                            for &child in self.list(l, e)?.iter().rev() {
                                stack.push(Item::Ty(child));
                            }
                            if nl > 0 {
                                stack.push(Item::Emit(nl));
                            }
                        }
                        PNode::Dynamic(_) => {
                            // `dyn Tr + 'o: 'q` iff `'o: 'q`: emit slot 0 (`'o`), skip predicate
                            // slots `1..` (which may hold higher-ranked `dyn_bound_placeholders`).
                            let total = self.npos(t, e)?;
                            if total > 1 {
                                stack.push(Item::Skip(total - 1));
                            }
                            if total > 0 {
                                stack.push(Item::Emit(1));
                            }
                        }
                        PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                            let ck: &'c Checked<'c> = self.ck;
                            let Some(&ce) = ck.closures.column::<0>().get(crate::index32(ordinal)) else {
                                return self.refuse(Form::Malformed, e);
                            };
                            if !(is_top && captures_only) {
                                let nsig = self.owner_sig_count(crate::index32(ordinal), e)?;
                                if nsig > 0 {
                                    stack.push(Item::Emit(nsig));
                                }
                            }
                            let mut fields: ScratchVec<(bool, PTy), A> = ScratchVec::new_in(self.alloc);
                            for f in grain::capture_fields(ck, ce) {
                                let Some(ct) = f.place_ty(ck) else {
                                    return self.refuse(Form::Malformed, e);
                                };
                                fields.push((f.how != blaze_typeck::CaptureKind::ByValue, ct));
                            }
                            for &(by_ref, ct) in fields.iter().rev() {
                                stack.push(Item::Ty(ct));
                                if by_ref {
                                    stack.push(Item::Emit(1));
                                }
                            }
                        }
                        PNode::Future(fe, out_ty, _) => {
                            let ck: &'c Checked<'c> = self.ck;
                            if !(is_top && captures_only) && <R::Grain as grain::Grain>::SLOTS {
                                stack.push(Item::Ty(out_ty));
                            }
                            let mut fields: ScratchVec<(bool, PTy), A> = ScratchVec::new_in(self.alloc);
                            for f in grain::capture_fields(ck, fe) {
                                let Some(ct) = f.place_ty(ck) else {
                                    return self.refuse(Form::Malformed, e);
                                };
                                fields.push((f.how != blaze_typeck::CaptureKind::ByValue, ct));
                            }
                            for &(by_ref, ct) in fields.iter().rev() {
                                stack.push(Item::Ty(ct));
                                if by_ref {
                                    stack.push(Item::Emit(1));
                                }
                            }
                        }
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                        | PNode::Never | PNode::FnDef(..) | PNode::FnPtr(..)
                        | PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                        | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                        | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                        | PNode::Foreign(..) => {
                            let n = self.npos(t, e)?;
                            if n > 0 {
                                stack.push(Item::Emit(n));
                            }
                        }
                    }
                }
            }
        }
        // Slots the walk did not reach are no component (as the emitter before the split left
        // them unrelated).
        while out.len() < want {
            out.push(false);
        }
        Ok(walked)
    }

    /// Whether type `t` contains a `PNode::Dynamic` anywhere inside its structural wrappers.
    fn contains_dynamic(&self, t: PTy, e: ExprId) -> Result<bool, Refusal> {
        let mut stack = TypeWalk::new(t, self.alloc, range_of(self.body, e));
        while let Some(cur) = stack.pop() {
            match self.node(cur, e)? {
                PNode::Dynamic(_) => return Ok(true),
                PNode::Ref(_, i) | PNode::OutRef(i) | PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Array(i, _) | PNode::Pat(i, _) => stack.push(i)?,
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) => stack.extend(self.list(l, e)?)?,
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {}
            }
        }
        Ok(false)
    }

    /// Both operators return a reference whose first slot has already been
    /// tied to the receiver. Use its full variance, including nested function
    /// inputs and mutable pointees, even when the associated type is opaque.
    fn target_flow(
        &mut self,
        base: PInfo,
        index: Option<PInfo>,
        result: PInfo,
        reference: TyD,
        slots: Option<&[generic_call::ImplAssocSlot]>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        self.with_variances(reference, e, |this, vars| {
            if vars.len() != crate::index32(result.len) || slots.map_or(false, |s| s.len() + 1 != vars.len()) {
                return this.refuse(Form::Malformed, e);
            }
            let (Some(base_end), Some(result_end)) = (base.start.checked_add(base.len), result.start.checked_add(result.len)) else {
                return this.refuse(Form::Malformed, e);
            };
            if base.len == 0 || crate::index32(base_end) > this.origs.len() || crate::index32(result_end) > this.origs.len()
                || index.map_or(false, |i| i.start.checked_add(i.len).map_or(true, |end| crate::index32(end) > this.origs.len()))
            {
                return this.refuse(Form::Malformed, e);
            }
            let inputs = u64::from(base.len - 1) + u64::from(index.map_or(0, |i| i.len));
            if slots.is_none() && inputs > 1 {
                this.coarse_step(Form::Unified { why: Unified::DerefTarget }, e);
            }
            // A shared bidirectional hub would equate independent inputs in
            // a target with both covariant and contravariant positions.
            let factor = slots.is_none() && inputs > 1 && vars.len() > 2;
            let forward = (factor && vars.iter().skip(1).any(|&v| v != Variance::Contra)).then(|| this.b.origin(false));
            let reverse = (factor && vars.iter().skip(1).any(|&v| v != Variance::Co)).then(|| this.b.origin(false));
            let sources = || (base.start + 1..base_end).chain(index.into_iter().flat_map(|i| i.start..i.start + i.len));
            if factor {
                for j in sources() {
                    let from = this.origs[crate::index32(j)];
                    if let Some(hub) = forward {
                        this.b.subset(from, hub);
                    }
                    if let Some(hub) = reverse {
                        this.b.subset(hub, from);
                    }
                }
            }
            for (k, &variance) in vars.iter().enumerate().skip(1) {
                let to = this.origs[crate::index32(result.start) + k];
                if let Some(mapping) = slots {
                    let from = match mapping[k - 1] {
                        generic_call::ImplAssocSlot::SelfPos(pos) => {
                            if pos >= base.len - 1 {
                                return this.refuse(Form::Malformed, e);
                            }
                            this.origs[crate::index32(base.start + 1 + pos)]
                        }
                        generic_call::ImplAssocSlot::Static => this.universal(Region::Static),
                    };
                    this.relate_one(from, to, variance);
                } else {
                    // An unmapped target can also contain a fixed 'static
                    // slot. Covariance discharges it automatically.
                    if variance != Variance::Co {
                        let st = this.universal(Region::Static);
                        this.relate_one(st, to, variance);
                    }
                    if factor {
                        if let Some(hub) = forward.filter(|_| variance != Variance::Contra) {
                            this.b.subset(hub, to);
                        }
                        if let Some(hub) = reverse.filter(|_| variance != Variance::Co) {
                            this.b.subset(to, hub);
                        }
                    } else {
                        for j in sources() {
                            this.relate_one(this.origs[crate::index32(j)], to, variance);
                        }
                    }
                }
            }
            Ok(())
        })
    }

    fn ref_done(&mut self, e: ExprId, m: Mutbl) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        let ty = TyD::of(self.expr_ty(e)?);
        let t = self.temp(ty, e)?;
        let tp = self.place_of(t);
        match v.at {
            // The Reference, "Constant promotion": a borrow of a constant expression is a
            // borrow of a `'static` slot: no loan of the body's.
            At::Const => {
                self.b.assign(tp, Operand::Const, self.span(e));
                if m == Mutbl::Mut
                    && matches!(self.expr(e)?, Expr::Ref { operand, .. } if self.static_mutability(operand)?.is_some())
                {
                    // `&mut STATIC_MUT`: inner lifetime slots stored behind the mutable reference
                    // live in `'static` storage, so writing a non-`'static` reference through `*r`
                    // must require `'static`. (Do NOT apply to promoted empty arrays `&mut []`!)
                    let ti = self.info(tp);
                    if ti.len > 1 {
                        let st = self.universal(Region::Static);
                        let Some(end) = ti.start.checked_add(ti.len) else { return self.refuse(Form::Bound, e) };
                        let Some(inner) = self.origs.get(crate::index32(ti.start + 1)..crate::index32(end)) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        for &o in inner {
                            self.b.subset(o, st);
                            self.b.subset(st, o);
                        }
                    }
                }
            }
            At::Place(p) => {
                let kind = if matches!(self.expr(e)?, Expr::OutRef { .. }) {
                    BorrowKind::Out
                } else if m == Mutbl::Mut {
                    BorrowKind::Mut
                } else {
                    BorrowKind::Shared
                };
                let view = self.take_arg_view(e);
                let _ = self.borrow_with_view(p, v.ty, kind, view, t, e)?;
                // Temporary lifetime extension: the operand of an extending borrow in a `let`
                // initializer lives to the end of the block holding the `let`.
                // The place's root local: "If a borrow, dereference, field, or tuple indexing
                // expression has an extended temporary scope then so does its operand" (`let x =
                // &mk().f;` extends `mk()`; an arm's `&mk().f` died at the arm's end otherwise).
                if let Expr::Ref { operand, .. } = self.expr(e)? {
                    if self.const_init && m == Mutbl::Not {
                        self.promote_const_init_temp(p, operand, e)?;
                    }
                    self.extend_root(p, operand)?;
                }
            }
        }
        self.push_place(tp, ty);
        Ok(())
    }

    /// Temporary lifetime extension (the Reference, "Temporary lifetime extension": "the
    /// temporary scope of the operand of an extending borrow expression is extended" to "the
    /// end of the enclosing block" of the `let`): the temporary `temps[at]` joins the variables
    /// of the block holding the `let`, `depth` the drop scopes open when that `let` was reached
    /// (`mark_extended`), after that block's variables declared so far and so before the
    /// `let`'s own bindings (bound after its initializer): it dies at that block's end, after
    /// them. If another scope is open, queue it alongside the `super let` extensions of
    /// the same scope, preserving their relative order. Before, it joined the
    /// INNERMOST scope: `let x = { &mk() };` and `let x = match v { _ => &mk() };` ended
    /// `mk()` at the block's or arm's end, a false finding at every use of `x`.
    /// The temporary at the root of place `p`, extended where expression `e`'s row says
    /// ([`Lower::extended`], `mark_extended`): `e` the operand of an extending borrow or a base
    /// it is projected from. A root that is no temporary (a variable) is left where it is.
    fn extend_root(&mut self, p: Place, e: ExprId) -> Result<(), Refusal> {
        let Some(&depth) = self.extended.get(&e) else { return Ok(()) };
        if depth == NOT_EXTENDED {
            return Ok(());
        }
        let pi = self.info(p);
        if let Some(at) = self.temps.index_of(pi.local) {
            self.extend_temp(at, depth, e)?;
        }
        Ok(())
    }

    fn extend_temp(&mut self, at: usize, depth: u32, e: ExprId) -> Result<(), Refusal> {
        let d = crate::index32(depth);
        if at >= self.temps.len() || (depth != STATIC_EXTENDED && d > self.scope_marks.len()) {
            return self.refuse(Form::Malformed, e);
        }
        let l = self.temps.remove_shift(at);
        self.temp_left(at);
        // A temporary scope opened since it was made (an arm's, a tail's) and a `break` or
        // `continue` target's count start one earlier.
        for m in self.temp_marks.iter_mut() {
            if crate::index32(*m) > at {
                *m -= 1;
            }
        }
        for (_, t) in self.targets.iter_mut() {
            if crate::index32(t.temps) > at {
                t.temps -= 1;
            }
        }
        // A constant initializer's: `'static`, in no scope, so never dropped or ended.
        if depth == STATIC_EXTENDED {
            return Ok(());
        }
        match self.var_tails.get_mut(d) {
            Some(tail) => {
                tail.push(l);
                self.var_tail_count += 1;
            }
            None => self.vars.push(l),
        }
        Ok(())
    }

    /// Follow explicit place projections to the named static, if any.
    fn static_mutability(&self, e: ExprId) -> Result<Option<Mutbl>, Refusal> {
        let mut cur = e;
        for _ in 0..=self.body.exprs.len() {
            let expr = self.expr(cur)?;
            if let Expr::Paren(base) | Expr::Field { base, .. } | Expr::TupleField { base, .. }
                | Expr::Index { base, .. } | Expr::Unary { op: UnOp::Deref, operand: base } = expr
            {
                cur = base;
            } else if matches!(expr, Expr::Path(_)) {
                if let Some(Def::Static(_, m)) = self.expr_def(cur) {
                    return Ok(Some(m));
                }
                return Ok(None);
            } else {
                return Ok(None);
            }
        }
        self.refuse(Form::Bound, e)
    }

    /// Implicit promotion in a `const` or `static` initializer (RFC 3027): promotes a shared
    /// borrow's temporary `p` to `'static` (`STATIC_EXTENDED`) when the temporary's type is
    /// `Freeze` with no drop glue and `operand` contains no free outer locals or disallowed
    /// runtime/mutable constructs. Because `operand` was already lowered, any invalid inner
    /// borrow (e.g. `&{ let y = 1; &y }`) is still caught.
    fn promote_const_init_temp(&mut self, p: Place, operand: ExprId, e: ExprId) -> Result<(), Refusal> {
        let pi = self.info(p);
        let Some(at) = self.temps.index_of(pi.local) else {
            return Ok(());
        };
        let Ok(local_ix) = usize::try_from(pi.local) else {
            return Ok(());
        };
        let Some(&root_ty) = self.local_ty.get(local_ix) else {
            return Ok(());
        };
        if !self.const_init_freeze_no_drop(root_ty, e)? {
            return Ok(());
        }
        if !self.no_free_locals(operand, e)? {
            return Ok(());
        }
        self.extend_temp(at, STATIC_EXTENDED, e)
    }

    /// Whether `root_ty` is `Copy` when every lifetime slot inside it is `'static` (used during
    /// constant promotion, where promoted temporaries live for `'static`). Preserves conditional
    /// `Copy` (`InstCopy::IfOutlives`) while requiring every generic type parameter in an `Arg`
    /// outlives obligation to outlive `'static` and every `SlotEqOwner` to equal `'static`.
    fn ty_is_copy_static(&mut self, root_ty: PTy, e: ExprId) -> Result<bool, Refusal> {
        self.copy_with_origins(root_ty, CopySource::Static, e)
    }

    /// Whether a value of `ty` has no drop glue and is guaranteed `Freeze` (no interior
    /// mutability). Conservative `false` for non-`Copy` ADTs and unresolved/opaque types.
    fn const_init_freeze_no_drop(&mut self, ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if self.needs_drop(ty, e)? {
            return Ok(false);
        }
        if let Some(m) = ty.wrap {
            return Ok(m == Mutbl::Not);
        }
        let mut stack = TypeWalk::new(ty.ty, self.alloc, range_of(self.body, e));
        while let Some(t) = stack.pop() {
            match self.node(t, e)? {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::FnDef(..)
                | PNode::FnPtr(..)
                | PNode::Ptr(..)
                | PNode::Ref(Mutbl::Not, _)
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_) => {}
                PNode::Tuple(l) | PNode::Record(_, l) => stack.extend(self.list(l, e)?)?,
                PNode::Array(elem, _) | PNode::Slice(elem) | PNode::Pat(elem, _) => stack.push(elem)?,
                // In Rust, `Copy` structurally requires every field to be `Copy` (E0204), and
                // `UnsafeCell<T>` is `!Copy`, so any `Copy` ADT at `'static` is guaranteed
                // `Freeze` + no-drop.
                PNode::Adt(..) => match self.ty_is_copy_static(t, e) {
                    Ok(true) => {}
                    // Declining RFC 3027 `'static` promotion on `InstCopy::Unknown` is strictly
                    // safer than refusing a body that never relies on promotion.
                    Ok(false) | Err(Refusal { form: Form::Bound, .. }) => return Ok(false),
                    Err(err) => return Err(err),
                },
                PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                | PNode::Error | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                | PNode::Foreign(..) => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether `root` contains no free local variables (locals bound outside `root`) and no
    /// mutable borrows / `static mut` / runtime-only constructs.
    fn no_free_locals(&self, root: ExprId, e: ExprId) -> Result<bool, Refusal> {
        let Some(bound) = self.body.exprs.len().checked_add(self.body.stmts.len())
            .and_then(|n| n.checked_add(self.body.pats.len()))
            .and_then(|n| n.checked_add(1)) else { return self.refuse(Form::Bound, e) };
        let mut exprs: ScratchVec<ExprId, A> = ScratchVec::new_in(self.alloc);
        let mut pats: ScratchVec<PatId, A> = ScratchVec::new_in(self.alloc);
        let mut bound_pats = blaze_own::BTreeSet::new_in(self.alloc);
        let mut used_locals: ScratchVec<PatId, A> = ScratchVec::new_in(self.alloc);
        exprs.push(root);
        let mut steps = 0usize;
        while let Some(cur) = exprs.pop() {
            steps += 1;
            if steps > bound {
                return self.refuse(Form::Bound, e);
            }
            let ex = self.expr(cur)?;
            match ex {
                Expr::Lit(_) | Expr::OffsetOf { .. } | Expr::ConstBlock { .. } => {}
                Expr::Local(p) => used_locals.push(p),
                Expr::Path(_) => {
                    if matches!(self.expr_def(cur), Some(Def::Static(_, Mutbl::Mut))) {
                        return Ok(false);
                    }
                }
                Expr::Paren(_) | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Cast { .. } | Expr::Loop { .. } | Expr::Ref { mutbl: Mutbl::Not, .. }
                | Expr::RawRef { mutbl: Mutbl::Not, .. } | Expr::Binary { .. } | Expr::Index { .. }
                | Expr::Repeat { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Struct { .. }
                | Expr::Record { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::FormatArgs { .. }
                | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Block { .. } => {
                    if !visit_children(self.body, ex, false, |x| exprs.push(x), |p| pats.push(p)) {
                        return self.refuse(Form::Malformed, cur);
                    }
                }
                Expr::Missing
                | Expr::Ref { mutbl: Mutbl::Mut, .. }
                | Expr::OutRef { .. }
                | Expr::RawRef { mutbl: Mutbl::Mut, .. }
                | Expr::Assign { .. }
                | Expr::AssignOp { .. }
                | Expr::Break { .. }
                | Expr::Continue { .. }
                | Expr::Return { .. }
                | Expr::Become { .. }
                | Expr::Closure { .. }
                | Expr::Await(_)
                | Expr::Do(_)
                | Expr::Defer(_)
                | Expr::AsyncBlock { .. }
                | Expr::Underscore
                | Expr::Asm { .. } => return Ok(false),
            }
        }
        let mut psteps = 0usize;
        while let Some(p) = pats.pop() {
            psteps += 1;
            if psteps > bound {
                return self.refuse(Form::Bound, e);
            }
            let Some(pat) = self.body.pats.get(p.ix()) else {
                return self.refuse_pat(Form::Malformed, p);
            };
            match *pat {
                Pat::Bind { sub, .. } => {
                    bound_pats.insert(p);
                    if let Some(s) = sub {
                        pats.push(s);
                    }
                }
                Pat::Ref { inner, .. } => pats.push(inner),
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems } => {
                    let Some(ps) = Self::indexed_slice(self.body.pat_lists, elems) else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    pats.extend_from_slice(ps);
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let Some(fs) = Self::indexed_slice(self.body.field_pats, fields) else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    for f in fs {
                        pats.push(f.pat);
                    }
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
        }
        Ok(used_locals.iter().all(|p| bound_pats.contains(p)))
    }

    fn field_done(&mut self, e: ExprId) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        let ty = TyD::of(self.expr_ty(e)?);
        // A field of an immutable `static` (e.g. `PROFILE.rings.get()`, `SAMPLER.entries.lock()`)
        // lives in `'static` storage directly: keep it `At::Const` rather than materializing a
        // stack temporary that would drop and invalidate `'static` borrows of the field.
        if matches!(v.at, At::Const)
            && matches!(self.expr(e)?, Expr::Field { base, .. } | Expr::TupleField { base, .. }
                if self.static_mutability(base)?.is_some())
        {
            if v.ty.wrap.is_some() {
                return self.refuse(Form::Malformed, e);
            }
            self.vals.push(Val { at: At::Const, ty });
            return Ok(());
        }
        let p = self.as_place(v, e)?;
        if v.ty.wrap.is_some() {
            return self.refuse(Form::Malformed, e);
        }
        let mut field_adt: Option<ItemKey> = None;
        let mut is_union = false;
        let (idx, drop_type) = match self.node(v.ty.ty, e)? {
            PNode::Tuple(_) => if let Expr::TupleField { index, .. } = self.expr(e)? {
                (index, false)
            } else {
                return self.refuse(Form::UnknownField, e)
            },
            PNode::Record(..) => match self.field_of(e) {
                Some(i) => (i, false),
                None => return self.refuse(Form::UnknownField, e),
            },
            PNode::Adt(k, _) => {
                let f = self.adt_facts(k, e)?;
                is_union = f.union;
                field_adt = Some(k);
                match self.field_of(e) {
                    Some(i) => (i, f.drop_impl),
                    None => return self.refuse(Form::UnknownField, e),
                }
            }
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return self.refuse(Form::UnknownField, e),
        };
        let proj = if is_union {
            Proj::Subslice { from: idx, to: idx, from_end: false }
        } else {
            Proj::Field(idx)
        };
        let fp = self.project(p, v.ty, proj, ty, drop_type, e)?;
        if let Some(k) = field_adt {
            let holds_fn = match self.node(ty.ty, e)? {
                PNode::FnPtr(..) => true,
                PNode::Ref(_, inner) => matches!(self.node(inner, e)?, PNode::FnPtr(..)),
                PNode::Adt(_, l) => self.list(l, e)?.first().map_or(false, |&a| matches!(self.node(a, e), Ok(PNode::FnPtr(..)))),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(..) | PNode::Foreign(..) => false,
            };
            if holds_fn {
                self.place_field_source.entry(fp.0).or_insert((k, 0, idx));
            }
        }
        self.push_place(fp, ty);
        Ok(())
    }

    /// The base of the struct update `e`, its value on the stack, replaced by one place per
    /// field the update takes (`Checked::fru_fields`, in field order): each is `base.f` as
    /// [`Self::field_done`] projects it, so the aggregate moves or copies each by its type and
    /// the borrow check sees a partial move. A base whose type implements `Drop` marks the
    /// projection, so a move out of it is refused as for `let x = base.f;` (E0509).
    /// The fields the base-less struct expression `e` takes from its defaults, after its
    /// written ones: each a constant of the field's type (`Checked::fru_fields`, which the
    /// checker fills for every defaulted field, in field order), as a constant item's value
    /// is: no place, no loan, no move.
    fn field_defaults(&mut self, e: ExprId) {
        let ck = self.ck;
        let (_, tys) = ck.fru_fields_of(e);
        for &t in tys {
            self.vals.push(Val { at: At::Const, ty: TyD::of(t) });
        }
    }

    /// When lowering inside a closure with projected captures, returns the `UsePath` of struct
    /// update base `b` if the closure holds only fields below `b` (`Cover::Above`).
    fn fru_base_from_env(&self, b: ExprId, e: ExprId) -> Result<Option<blaze_typeck::env_fields::UsePath>, Refusal> {
        if self.field_places.is_empty() {
            return Ok(None);
        }
        let path = match blaze_typeck::env_fields::use_path(self.body, self.ck, b, u32::MAX) {
            Ok(Some(p)) => p,
            Ok(None) => return Ok(None),
            Err(_) => return self.refuse(Form::Malformed, e),
        };
        if !self.captures_index.has_root(path.root) {
            return Ok(None);
        }
        if self.capture_cover(&path) == blaze_typeck::env_fields::Cover::Above {
            Ok(Some(path))
        } else {
            Ok(None)
        }
    }

    /// Pushes each field struct update `e` takes from a `Cover::Above` base `b` directly from the
    /// closure's projected environment (`self.field_places`), without evaluating `b` as a whole.
    fn struct_base_from_env(&mut self, e: ExprId, b: ExprId) -> Result<(), Refusal> {
        let Some(base_path) = self.fru_base_from_env(b, e)? else {
            return self.refuse(Form::CapturePlace, e);
        };
        let ck = self.ck;
        let (idx, tys) = ck.fru_fields_of(e);
        for (&i, &t) in idx.iter().zip(tys.iter()) {
            let Ok(field_path) = base_path.with_step(blaze_typeck::env_fields::Step::Field { variant: 0, field: i }) else {
                return self.refuse(Form::CapturePlace, e);
            };
            match self.capture_cover(&field_path) {
                blaze_typeck::env_fields::Cover::Exact(j) => match self.field_places.get(j).copied().flatten() {
                    Some((place, _, _)) => self.push_place(place, TyD::of(t)),
                    None => return self.refuse(Form::Malformed, e),
                },
                blaze_typeck::env_fields::Cover::RefOf(j) => match self.field_places.get(j).copied().flatten() {
                    Some((_, pty, Some(m))) => {
                        let Some(local) = u32::try_from(j).ok().and_then(|i| i.checked_add(1)) else {
                            return self.refuse(Form::Bound, e);
                        };
                        let at = self.place_of(Local(local));
                        self.push_place(at, TyD { wrap: Some(m), ty: pty.ty });
                    }
                    Some((_, _, None)) | None => return self.refuse(Form::CapturePlace, e),
                },
                blaze_typeck::env_fields::Cover::Under { .. } | blaze_typeck::env_fields::Cover::Above
                | blaze_typeck::env_fields::Cover::NotCaptured => return self.refuse(Form::CapturePlace, e),
            }
        }
        Ok(())
    }

    fn struct_base(&mut self, e: ExprId) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        let p = self.as_place(v, e)?;
        if v.ty.wrap.is_some() {
            return self.refuse(Form::Malformed, e);
        }
        let drop_type = match self.node(v.ty.ty, e)? {
            PNode::Adt(k, _) => {
                let f = self.adt_facts(k, e)?;
                if f.union {
                    return self.refuse(Form::Union, e);
                }
                f.drop_impl
            }
            PNode::Record(..) => false,
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
            | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(..) | PNode::Foreign(..) => return self.refuse(Form::Malformed, e),
        };
        let ck = self.ck;
        let (idx, tys) = ck.fru_fields_of(e);
        for (&i, &t) in idx.iter().zip(tys.iter()) {
            let ft = TyD::of(t);
            let fp = self.project(p, v.ty, Proj::Field(i), ft, drop_type, e)?;
            self.push_place(fp, ft);
        }
        Ok(())
    }

    /// For multi-spread record literal `e` (`.{ ..a, ..b, c: 3 }`), computes the winning
    /// `(spread_idx, target_field_idx, src_field_idx, field_ty)` for every target field not
    /// explicitly written in `fs`, using right-overrides-left spread precedence.
    fn multi_spread_winners(
        &self,
        e: ExprId,
        fs: &[blaze_typeck::FieldInit],
        spreads: &[ExprId],
    ) -> Result<ScratchVec<(u32, u32, u32, PTy), A>, Refusal> {
        let target_pty = self.expr_ty(e)?;
        let PNode::Record(target_schema, target_list) = self.node(target_pty, e)? else {
            return self.refuse(Form::Malformed, e);
        };
        let Some(target_names) = self.tys.record_names(target_schema) else {
            return self.refuse(Form::Malformed, e);
        };
        if blaze_typeck::RecordSchema::is_open_arity(target_names.len(), target_list.len) {
            return self.refuse(Form::Malformed, e);
        }
        let mut sources = blaze_own::BTreeMap::new_in(self.alloc);
        for (k, &s) in spreads.iter().enumerate() {
            let s_pty = self.adjusted_ty(s)?;
            let PNode::Record(s_schema, s_list) = self.node(s_pty, e)? else {
                return self.refuse(Form::Malformed, e);
            };
            let Some(s_names) = self.tys.record_names(s_schema) else {
                return self.refuse(Form::Malformed, e);
            };
            if blaze_typeck::RecordSchema::is_open_arity(s_names.len(), s_list.len) {
                return self.refuse(Form::Malformed, e);
            }
            let s_tys = self.list(s_list, e)?;
            // Later spreads replace earlier ones. Within a schema the first
            // occurrence wins, including when checking malformed input.
            for (pos, &name) in s_names.iter().enumerate().rev() {
                sources.insert(name, (k, pos, s_tys.get(pos).copied()));
            }
        }
        let mut explicit = blaze_own::BTreeSet::new_in(self.alloc);
        for f in fs {
            explicit.insert(f.name);
        }
        let mut out = ScratchVec::with_capacity_in(target_names.len(), self.alloc);
        for (target_pos, &name) in target_names.iter().enumerate() {
            if explicit.contains(&name) {
                continue;
            }
            let Ok(target_idx) = u32::try_from(target_pos) else { return self.refuse(Form::Malformed, e) };
            let Some(&(k, pos, ty)) = sources.get(&name) else { return self.refuse(Form::Malformed, e) };
            let (Ok(spread), Ok(src), Some(ty)) = (u32::try_from(k), u32::try_from(pos), ty) else {
                return self.refuse(Form::Malformed, e);
            };
            out.push((spread, target_idx, src, ty));
        }
        out.sort_unstable_by_key(|&(spread, target, _, _)| (spread, target));
        Ok(out)
    }

    /// Maps each operand index `j` pushed for `Expr::Record` (written fields in source order,
    /// then spread/FRU/default fields in evaluation order) to its canonical field index in
    /// `schema`'s sorted field list so `Lower::aggregate` relates each operand's lifetimes to
    /// the exact target field slot.
    fn record_operand_order(
        &self,
        e: ExprId,
        schema: blaze_typeck::RecordSchema,
        n: usize,
    ) -> Result<Option<ScratchVec<u32, A>>, Refusal> {
        let Expr::Record { fields, base } = self.expr(e)? else {
            return Ok(None);
        };
        let Some(target_names) = self.tys.record_names(schema) else {
            return self.refuse(Form::Malformed, e);
        };
        let Some(fs) = Self::indexed_slice(self.body.field_inits, fields) else {
            return self.refuse(Form::Malformed, e);
        };
        let mut out: ScratchVec<u32, A> = ScratchVec::with_capacity_in(n, self.alloc);
        let mut positions = blaze_own::BTreeMap::new_in(self.alloc);
        for (pos, &name) in target_names.iter().enumerate() {
            positions.entry(name).or_insert(pos);
        }
        for f in fs {
            let Some(&pos) = positions.get(&f.name) else { return self.refuse(Form::Malformed, e) };
            let Ok(idx) = u32::try_from(pos) else { return self.refuse(Form::Bound, e) };
            out.push(idx);
        }
        if blaze_typeck::zir::multi_spread_bases(self.body, e, base).is_some() {
            let Some(rows) = self.spread_fields.get(&e) else { return self.refuse(Form::Malformed, e) };
            out.extend(rows.iter().map(|row| row.1));
        } else {
            match base {
                blaze_typeck::StructBase::Expr(_) => {
                    out.extend_from_slice(self.ck.fru_fields_of(e).0);
                }
                blaze_typeck::StructBase::Defaults | blaze_typeck::StructBase::None => {
                    out.extend_from_slice(self.ck.default_fields_of(e).0);
                }
            }
        }
        // A partial or duplicate order cannot be read as positional tuple fields.
        if out.len() != n || positions.len() != n {
            return self.refuse(Form::Malformed, e);
        }
        let mut seen = ScratchVec::new_in(self.alloc);
        seen.resize(n, false);
        for &field in &out {
            let Some(mark) = seen.get_mut(crate::index32(field)) else { return self.refuse(Form::Malformed, e) };
            if core::mem::replace(mark, true) {
                return self.refuse(Form::Malformed, e);
            }
        }
        Ok(Some(out))
    }

    /// Pops one evaluated spread base of multi-spread record literal `e`, projecting only the
    /// fields won by `spread_idx` and settling them before any subsequent spread evaluates.
    fn record_spread_base(&mut self, e: ExprId, spread_idx: u32) -> Result<(), Refusal> {
        let v = self.pop(e)?;
        let p = self.as_place(v, e)?;
        if v.ty.wrap.is_some() {
            return self.refuse(Form::Malformed, e);
        }
        if !matches!(self.node(v.ty.ty, e)?, PNode::Record(..)) {
            return self.refuse(Form::Malformed, e);
        }
        let Expr::Record { base, .. } = self.expr(e)? else { return self.refuse(Form::Malformed, e) };
        let Some(spreads) = blaze_typeck::zir::multi_spread_bases(self.body, e, base) else {
            return self.refuse(Form::Malformed, e);
        };
        let Some(&spread_expr) = usize::try_from(spread_idx).ok().and_then(|i| spreads.get(i)) else {
            return self.refuse(Form::Malformed, e);
        };
        let has_later_spread = usize::try_from(spread_idx).map_or(false, |i| i.saturating_add(1) < spreads.len());
        let Some(rows) = self.spread_fields.get(&e) else { return self.refuse(Form::Malformed, e) };
        let first = rows.partition_point(|row| row.0 < spread_idx);
        let end = rows.partition_point(|row| row.0 <= spread_idx);
        for i in first..end {
            let Some(&(_, _, src_idx, t)) = self.spread_fields.get(&e).and_then(|rows| rows.get(i)) else {
                return self.refuse(Form::Malformed, e);
            };
            let ft = TyD::of(t);
            let fp = self.project(p, v.ty, Proj::Field(src_idx), ft, false, e)?;
            self.push_place(fp, ft);
            if has_later_spread {
                self.settle_operand(spread_expr)?;
            }
        }
        Ok(())
    }

    fn index_done(&mut self, e: ExprId, m: bool) -> Result<(), Refusal> {
        let idx = self.pop(e)?;
        let base = self.pop(e)?;
        let ty = TyD::of(self.expr_ty(e)?);
        // Match typeck's builtin_index: range and user-defined indices
        // on slices also go through Index. For overloaded places use the
        // selected method, including mutable receiver adjustments.
        let usize_index = |ty| matches!(ty, PNode::Uint(blaze_typeck::UintTy::Usize));
        let idx_node = self.node(idx.ty.ty, e)?;
        // Only the single u32 symbol encoding in decode_len_refined_idx
        // is builtin. A range or finite set over usize can select Index.
        let refined = matches!(idx_node, PNode::Pat(inner, list)
            if usize_index(self.node(inner, e)?)
                && matches!(self.list(list, e)?, &[symbol]
                    if matches!(self.node(symbol, e)?, PNode::ConstValue { ty, bits }
                        if matches!(self.node(ty, e)?, PNode::Uint(blaze_typeck::UintTy::U32))
                            && u32::try_from(bits).is_ok())));
        let builtin = base.ty.wrap.is_none() && matches!(self.node(base.ty.ty, e)?, PNode::Array(..) | PNode::Slice(_))
            && (usize_index(idx_node) || refined);
        let m = if builtin { m } else { self.ck.index_is_mut(e) };
        let static_base = if let Expr::Index { base: be, .. } = self.expr(e)? {
            self.ck.promoted.binary_search_by_key(&e.0, |x| x.0).is_ok()
                || (!m
                    && matches!(base.at, At::Const)
                    && (self.static_mutability(be)? == Some(Mutbl::Not)
                        || matches!(self.expr(be)?, Expr::Array { elems } if elems.len == 0)
                        || self.const_init_freeze_no_drop(base.ty, e)?))
        } else {
            false
        };
        if builtin {
            if let At::Place(ip) = idx.at {
                // The index is read before the place is used.
                let t = self.temp(idx.ty, e)?;
                let tp = self.place_of(t);
                self.b.assign(tp, Operand::Copy(ip), self.span(e));
            }
            // Indexing an immutable `static` (e.g. `&INFO[index]`) or a promotable
            // `Freeze` constant array borrows `'static` storage directly rather than a stack
            // temporary that would die with the fn.
            if static_base {
                self.vals.push(Val { at: At::Const, ty });
                return Ok(());
            }
            let bp = self.as_place(base, e)?;
            let p = self.project(bp, base.ty, Proj::Index, ty, false, e)?;
            self.push_place(p, ty);
            return Ok(());
        }
        // `Index::index(&base, i)` / `IndexMut::index_mut(&mut base, i)`, then `*` of the result,
        // whose lifetime is the receiver's (elision, `&self`). `ET[..]` of an extending borrow's
        // operand: the base temporary it borrows lives as the result does (`mark_extended`).
        let mutbl = if m { Mutbl::Mut } else { Mutbl::Not };
        let bt = self.temp(TyD { wrap: Some(mutbl), ty: base.ty.ty }, e)?;
        self.name_local(bt, Identity::Temp(e, Role::Borrow));
        if static_base {
            // Shared indexing of an immutable `static` or promotable constant (e.g. `&[][..]`)
            // borrows `'static` storage directly, as `deref_done` does for `Deref::deref(&S)`.
            self.b.assign(self.place_of(bt), Operand::Const, self.span(e));
        } else {
            let bp = self.as_place(base, e)?;
            if let Expr::Index { base: be, .. } = self.expr(e)? {
                self.extend_root(bp, be)?;
            }
            let kind = if m { BorrowKind::Mut } else { BorrowKind::Shared };
            self.borrow(bp, base.ty, kind, bt, e)?;
        }
        // A constant index with lifetime arguments needs one set of slots
        // shared by the header proof and the associated result's flow.
        let idx = if R::RELATES && matches!(idx.at, At::Const) && self.npos(idx.ty.ty, e)? != 0 {
            Val { at: At::Place(self.as_place(idx, e)?), ..idx }
        } else {
            idx
        };
        let iop = self.operand(idx, e)?;
        let result_ty = TyD { wrap: Some(mutbl), ty: ty.ty };
        let rt = self.temp(result_ty, e)?;
        self.name_local(rt, Identity::Temp(e, Role::Result));
        let (btp, rp) = (self.place_of(bt), self.place_of(rt));
        let bop = if m { Operand::Move(btp) } else { Operand::Copy(btp) };
        self.b.call(&[bop, iop], rp, self.span(e));
        let (bi, ri) = (self.info(btp), self.info(rp));
        if bi.len == 0 || ri.len == 0 {
            return self.refuse(Form::Malformed, e);
        }
        let (Some(&ob), Some(&or)) = (self.origs.get(crate::index32(bi.start)), self.origs.get(crate::index32(ri.start))) else {
            return self.refuse(Form::Malformed, e);
        };
        self.b.subset(ob, or);
        let idx_info = match idx.at {
            At::Place(ip) => Some(self.info(ip)),
            At::Const => None,
        };
        let idx_len = idx_info.map_or(0, |ii| ii.len);
        self.prove_place_operator(base.ty, bi, Some(idx), ty, m, e)?;
        if ri.len > 1 {
            let slots = self.map_index_output_slots(e, base.ty.ty, idx.ty.ty, idx_len > 0, bi.len - 1, ri.len - 1)?;
            self.target_flow(bi, idx_info, ri, result_ty, slots.as_deref(), e)?;
        }
        let p = self.project(rp, result_ty, Proj::Deref, ty, false, e)?;
        self.push_place(p, ty);
        Ok(())
    }

    /// Typeck removes method rows on builtin scalars at writeback. For
    /// other operands a selection row can belong to an adjustment and
    /// cannot replace the missing operator method.
    fn operator_is_call(&self, e: ExprId, operands: &[ExprId]) -> Result<bool, Refusal> {
        if self.callee_of(e).is_some() {
            return Ok(true);
        }
        for &arg in operands {
            if !matches!(self.node(self.adjusted_ty(arg)?, e)?,
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                | PNode::Ptr(..) | PNode::FnPtr(..))
            {
                return if R::RELATES { self.refuse(Form::CalleeUnknown, e) } else { Ok(true) };
            }
        }
        Ok(false)
    }

    fn schedule_operator(&mut self, e: ExprId, operands: &[ExprId]) -> Result<bool, Refusal> {
        let call = self.operator_is_call(e, operands)?;
        let Ok(n) = u32::try_from(operands.len()) else { return self.refuse(Form::Bound, e) };
        self.tasks.push(if call {
            let Ok(mark) = u32::try_from(self.two_phase.len()) else { return self.refuse(Form::Bound, e) };
            Task::CallDone(e, n, false, mark)
        } else {
            Task::AggDone(e, n)
        });
        Ok(call)
    }

    /// Lowers an `asm!` expression after its runtime operands have been evaluated onto `vals`:
    /// reads/moves input operands into a temporary (checking borrow conflicts and moves), writes
    /// output places (dropping if needed and checking mutable access), and diverges on `noreturn`.
    fn asm_done(&mut self, e: ExprId, operands: List, options: u16) -> Result<(), Refusal> {
        let Some(ops) = Self::indexed_slice(self.body.asm_operands, operands) else {
            return self.refuse(Form::Malformed, e);
        };
        let mut count = 0usize;
        for o in ops.iter() {
            match (o.kind, o.out_expr) {
                (blaze_typeck::AsmKind::In, _) => count += 1,
                (blaze_typeck::AsmKind::Out | blaze_typeck::AsmKind::LateOut, _) => {
                    if !matches!(self.expr(o.expr)?, Expr::Underscore) {
                        count += 1;
                    }
                }
                (blaze_typeck::AsmKind::InOut | blaze_typeck::AsmKind::InLateOut, Some(out)) => {
                    count += 1;
                    if !matches!(self.expr(out)?, Expr::Underscore) {
                        count += 1;
                    }
                }
                (blaze_typeck::AsmKind::InOut | blaze_typeck::AsmKind::InLateOut, None) => count += 1,
                (blaze_typeck::AsmKind::Sym | blaze_typeck::AsmKind::Const | blaze_typeck::AsmKind::Label, _) => {}
            }
        }
        let at = match self.vals.len().checked_sub(count) {
            Some(a) => a,
            None => return self.refuse(Form::Malformed, e),
        };
        let mut vs: ScratchVec<Val, A> = ScratchVec::new_in(self.alloc);
        vs.extend_from_slice(&self.vals[at..]);
        self.vals.truncate(at);
        let mut idx = 0usize;
        let span = self.span(e);
        let mut in_ops: ScratchVec<Operand, A> = ScratchVec::new_in(self.alloc);
        for o in ops.iter() {
            match (o.kind, o.out_expr) {
                (blaze_typeck::AsmKind::In, _) => {
                    let Some(&v) = vs.get(idx) else { return self.refuse(Form::Malformed, e) };
                    idx += 1;
                    in_ops.push(self.operand(v, o.expr)?);
                }
                (blaze_typeck::AsmKind::Out | blaze_typeck::AsmKind::LateOut, _) => {
                    if !matches!(self.expr(o.expr)?, Expr::Underscore) {
                        let Some(&v) = vs.get(idx) else { return self.refuse(Form::Malformed, e) };
                        idx += 1;
                        let p = self.as_place(v, o.expr)?;
                        if self.needs_drop(v.ty, o.expr)? {
                            self.b.stmt(StmtKind::Drop(p), span);
                        }
                        self.b.assign(p, Operand::Const, span);
                    }
                }
                (blaze_typeck::AsmKind::InOut | blaze_typeck::AsmKind::InLateOut, Some(out)) => {
                    let Some(&vin) = vs.get(idx) else { return self.refuse(Form::Malformed, e) };
                    idx += 1;
                    in_ops.push(self.operand(vin, o.expr)?);
                    if !matches!(self.expr(out)?, Expr::Underscore) {
                        let Some(&vout) = vs.get(idx) else { return self.refuse(Form::Malformed, e) };
                        idx += 1;
                        let p = self.as_place(vout, out)?;
                        if self.needs_drop(vout.ty, out)? {
                            self.b.stmt(StmtKind::Drop(p), span);
                        }
                        self.b.assign(p, Operand::Const, span);
                    }
                }
                (blaze_typeck::AsmKind::InOut | blaze_typeck::AsmKind::InLateOut, None) => {
                    let Some(&v) = vs.get(idx) else { return self.refuse(Form::Malformed, e) };
                    idx += 1;
                    let p = self.as_place(v, o.expr)?;
                    let op = self.operand(v, o.expr)?;
                    self.b.assign(p, op, span);
                }
                (blaze_typeck::AsmKind::Sym | blaze_typeck::AsmKind::Const | blaze_typeck::AsmKind::Label, _) => {}
            }
        }
        let ty = TyD::of(self.expr_ty(e)?);
        if !in_ops.is_empty() {
            let t = self.temp(ty, e)?;
            let tp = self.place_of(t);
            self.b.aggregate(tp, &in_ops, span);
        }
        if options & blaze_typeck::ASM_NORETURN != 0 {
            self.b.stmt(StmtKind::Unreachable, span);
            self.fresh();
        }
        self.vals.push(Val { at: At::Const, ty });
        Ok(())
    }

    /// An aggregate (a constructor, tuple, array, struct, cast, unary op or `format_args!`): its
    /// operands in order into a new temporary, every origin made equal.
    fn aggregate(&mut self, e: ExprId, n: u32, agg: Agg) -> Result<(), Refusal> {
        let fmt = agg == Agg::Fmt;
        let ty = TyD::of(self.expr_ty(e)?);
        let at = match self.vals.len().checked_sub(crate::index32(n)) {
            Some(a) => a,
            None => return self.refuse(Form::Malformed, e),
        };
        // A repeat evaluates one operand, but may duplicate its captured environment.
        if n == 1 && !self.callable_envs.is_empty() && matches!(self.expr(e)?, Expr::Repeat { .. })
            && matches!(self.vals.get(at).copied(), Some(Val { at: At::Place(p), .. }) if self.owns_non_copy_env(p))
            && !matches!(self.node(ty.ty, e)?, PNode::Array(_, len) if matches!(self.tys.value_u64(len), Some(0 | 1)))
        {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        let mut vs: ScratchVec<Val, A> = ScratchVec::new_in(self.alloc);
        vs.extend_from_slice(&self.vals[at..]);
        self.vals.truncate(at);
        if n == 0 && !fmt {
            self.vals.push(Val { at: At::Const, ty });
            return Ok(());
        }
        let mut ops: ScratchVec<Operand, A> = ScratchVec::new_in(self.alloc);
        let mut ps: ScratchVec<Place, A> = ScratchVec::new_in(self.alloc);
        // Typeck's fmt_uses_of already adjusted each format argument to a shared
        // reference. Borrowing it again ties Arguments to the autoref temporary.
        for v in vs.iter().copied() {
            ops.push(self.operand(v, e)?);
            if let At::Place(p) = v.at {
                ps.push(p);
            }
        }
        let t = self.temp(ty, e)?;
        let tp = self.place_of(t);
        let made = self.b.aggregate(tp, &ops, self.span(e));
        if ps.iter().any(|&p| self.callable_envs.contains_key(&self.info(p).local)) {
            let node = self.node(ty.ty, e)?;
            let order = if let PNode::Record(schema, _) = node {
                self.record_operand_order(e, schema, vs.len())?
            } else {
                self.literal_fields(e, ty, vs.len())?.map(|(_, fields)| fields)
            };
            for (i, part) in vs.iter().enumerate() {
                if let At::Place(p) = part.at {
                    let step = if let Some(&field) = order.as_ref().and_then(|fields| fields.get(i)) {
                        Some(Proj::Field(field))
                    } else if matches!(node, PNode::Tuple(..) | PNode::Record(..)) {
                        let Ok(field) = u32::try_from(i) else { return self.refuse(Form::Bound, e) };
                        Some(Proj::Field(field))
                    } else if matches!(node, PNode::Array(..)) {
                        Some(Proj::Index)
                    } else {
                        None
                    };
                    self.transfer_callable_env(p, tp, step.map_or(EnvTransfer::Value, EnvTransfer::Field));
                }
            }
        }
        if let Some(h) = self.lin.as_mut() {
            h.aggregate(made, e, fmt);
        }
        if let [v] = vs.as_slice() {
            if matches!(self.expr(e)?, Expr::Cast { .. }) && self.reify_fn_def_to_fn_ptr(*v, tp, ty, e)? {
                self.push_place(tp, ty);
                return Ok(());
            }
        }
        let d = self.info(tp);
        // A tuple's element goes into its own field: related as an assignment to
        // that field is (the type of `(a, b)` is `(A, B)`: nothing relates `A`'s lifetimes to
        // `B`'s). Every other aggregate (a struct or variant, whose field types the heads do not
        // give yet) is related as a call of unknown signature.
        let shape = (ty.wrap, self.node(ty.ty, e)?);
        let (elems, record_schema): (Option<&'c [PTy]>, Option<blaze_typeck::RecordSchema>) =
            if let (None, PNode::Tuple(l)) = shape {
                (Some(self.list(l, e)?), None)
            } else if let (None, PNode::Record(schema, l)) = shape {
                (Some(self.list(l, e)?), Some(schema))
            } else {
                (None, None)
            };
        // A tuple-like constructor whose every field holding positions is declared as a bare
        // type parameter (`Some(T)`, `Ok(T)`, `Err(E)`; `Facts::field_param`): that field's
        // value is a value of the type argument, so it goes into the argument's own positions
        // of the ADT's (the lifetimes first, then each argument's, `npos`), as a tuple's
        // element goes into its field. thiserror's `Some(source.as_dyn_error())` went through
        // one hub, which made the `&self` loan in `&'s (dyn Error + 'static)`'s first position
        // reach its `'static` (a false "outlives" in every derived `Error::source`).
        if agg == Agg::Ctor && elems.is_none() && !fmt && d.exact && self.plant != Plant::TupleUnified {
            if let Some(spots) = self.ctor_fields(e, ty, d.len, &vs)? {
                for (&(off, n, at), v) in spots.iter().zip(vs.iter()) {
                    if let At::Place(p) = v.at {
                        let Some(start) = d.start.checked_add(off) else { return self.refuse(Form::Bound, e) };
                        self.relate_at(p, start, n, TyD::of(at), e)?;
                    }
                }
                self.push_place(tp, ty);
                return Ok(());
            }
        }
        // A struct expression, or a constructor call, whose fields' declared types are known
        // (`Facts::field_regions`): each operand goes into its own field's positions only, as
        // a tuple's element goes into its own (the Reference, "Struct expressions": each
        // field's value is coerced to the field's type, the declared type at the struct's
        // arguments). Through `unify_call`'s one origin, `Checking { given: self, .. }` tied
        // `'g` of `self: &'c Granting<'g>` to `'c` and every other lifetime of the literal.
        let exact_fields = !fmt && elems.is_none() && d.exact && self.plant != Plant::TupleUnified;
        let literal = if exact_fields { self.literal_fields(e, ty, vs.len())? } else { None };
        if let Some((variant, fields)) = literal {
            let mut slots: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
            for (j, v) in vs.iter().enumerate() {
                let held = match v.at {
                    At::Place(p) => self.info(p).len > 0,
                    At::Const => false,
                };
                if !held {
                    slots.push((0, 0));
                    continue;
                }
                match self.field_slot(d, ty.ty, variant, fields[j], v.ty, e)? {
                    Some(s) => slots.push(s),
                    None => break,
                }
            }
            if slots.len() == vs.len() {
                for (j, v) in vs.iter().enumerate() {
                    if let At::Place(p) = v.at {
                        let (s, n) = slots[j];
                        self.relate_at(p, s, n, v.ty, e)?;
                    }
                }
                self.push_place(tp, ty);
                return Ok(());
            }
        }
        // An array expression `[a, b]`: each element is coerced to the element type (the
        // Reference, "Array and array index expressions"), so each goes one way into the
        // element's positions, the array's own, as a tuple's element into its field: exact, no
        // hub (`[&'a x, &'b y]` relates `'a` and `'b` to nothing but the array's `'c`).
        if let (true, (None, PNode::Array(et, _))) = (exact_fields, shape) {
            if self.npos(et, e)? == d.len {
                for v in vs.iter() {
                    if let At::Place(p) = v.at {
                        self.relate_at(p, d.start, d.len, TyD::of(et), e)?;
                    }
                }
                self.push_place(tp, ty);
                return Ok(());
            }
        }
        // An explicit cast `&T as &dyn Trait` (e.g. tracing's `&display(&x) as &dyn Value`):
        // unsizing to a trait object relates through `unsize_to_object`, never via `AggregateHub`.
        if !fmt
            && elems.is_none()
            && let [part] = vs.as_slice()
            && matches!(self.expr(e)?, Expr::Cast { .. })
            && R::RELATES
            && self.contains_dynamic(ty.ty, e)?
        {
            let p = self.as_place(*part, e)?;
            match self.unsize_to_object(p, part.ty, tp, ty, e)? {
                UnsizeDone::ClosureSigTied => {
                    self.push_place(tp, ty);
                    return Ok(());
                }
                UnsizeDone::Handled => {
                    self.closure_sig_kept(part.ty.ty, e)?;
                    self.push_place(tp, ty);
                    return Ok(());
                }
                UnsizeDone::Fallback => {}
            }
        }
        match elems {
            Some(tys) if !fmt && d.exact && tys.len() == vs.len() && self.plant != Plant::TupleUnified => {
                let order = match record_schema {
                    Some(schema) => self.record_operand_order(e, schema, vs.len())?,
                    None => None,
                };
                if let Some(order) = order {
                    let mut slots: ScratchVec<(u32, u32), A> = ScratchVec::with_capacity_in(tys.len(), self.alloc);
                    let mut off = d.start;
                    for &et in tys {
                        let n = self.npos(et, e)?;
                        slots.push((off, n));
                        let Some(next) = off.checked_add(n) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                    for (j, &target_idx) in order.iter().enumerate() {
                        let Some(ti) = usize::try_from(target_idx).ok() else {
                            return self.refuse(Form::Malformed, e);
                        };
                        let (Some(&(f_off, f_n)), Some(&et)) = (slots.get(ti), tys.get(ti)) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        if let At::Place(p) = vs[j].at {
                            self.relate_at(p, f_off, f_n, TyD::of(et), e)?;
                        }
                    }
                } else {
                    let mut off = d.start;
                    for (j, &et) in tys.iter().enumerate() {
                        let n = self.npos(et, e)?;
                        if let At::Place(p) = vs[j].at {
                            self.relate_at(p, off, n, TyD::of(et), e)?;
                        }
                        let Some(next) = off.checked_add(n) else { return self.refuse(Form::Bound, e) };
                        off = next;
                    }
                }
            }
            Some(_) | None if self.plant == Plant::TupleUnified => {
                ps.push(tp);
                self.unify(&ps);
            }
            // `Arguments<'a>` holds each argument as `&'a T`: each position flows into `'a`,
            // nothing flows back (generic_call.rs `fmt_args_flow`, piece BR4).
            Some(_) | None if fmt => self.fmt_args_flow(&vs, tp, e)?,
            Some(_) | None => {
                // Every operand's positions and the aggregate's made equal through one hub
                // where Rust relates each field's value into its own field by variance: noted
                // (the coarse rule), unless one operand's one top reference flows one way
                // into the aggregate's one position (`unify_call`'s one-way top reference).
                let mut held = d.len;
                let mut one_way = false;
                for v in vs.iter() {
                    if let At::Place(p) = v.at {
                        let pi = self.info(p);
                        held = held.saturating_add(pi.len);
                        one_way = pi.len == 1 && pi.exact && (v.ty.wrap.is_some() || matches!(self.node(v.ty.ty, e)?, PNode::Ref(..)));
                    }
                }
                if held > 2 || (held == 2 && d.len == 1 && !one_way) {
                    self.coarse_step(Form::Unified { why: Unified::AggregateHub }, e);
                }
                self.unify_call(&vs, tp, e)?
            }
        }
        self.push_place(tp, ty);
        Ok(())
    }

    /// The variant of `ty`'s ADT that the aggregate `e` makes, and the field each of its `n`
    /// operands fills: a constructor call's operands are its fields in order; a struct
    /// expression's are its written fields in source order, then those its base or its
    /// defaults give (`Checked::fru_fields`, `Checked::default_fields`), as `Expr::Struct`
    /// pushes them. `None`: not such an aggregate, or a field the facts do not name.
    fn literal_fields(&self, e: ExprId, ty: TyD, n: usize) -> Result<Option<(u32, ScratchVec<u32, A>)>, Refusal> {
        let (None, PNode::Adt(k, _)) = (ty.wrap, self.node(ty.ty, e)?) else { return Ok(None) };
        let mut out: ScratchVec<u32, A> = ScratchVec::new_in(self.alloc);
        let (adt, variant) = match self.expr(e)? {
            Expr::Call { callee, .. } => {
                let Some(Def::Ctor { adt, variant, .. }) = self.expr_def(callee) else { return Ok(None) };
                let Ok(count) = u32::try_from(n) else { return self.refuse(Form::Bound, e) };
                out.extend(0..count);
                (adt, variant)
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                let (adt, variant) = match self.expr_def(e) {
                    Some(Def::Ctor { adt, variant, .. }) => (adt, variant),
                    Some(Def::Adt(adt)) if !self.adt_facts(adt, e)?.is_enum => (adt, 0),
                    Some(Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Adt(_) | Def::Trait(_)
                        | Def::TyParam(_) | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) | None => return Ok(None),
                };
                let Some(fs) = Self::indexed_slice(self.body.field_inits, fields) else { return self.refuse(Form::Malformed, e) };
                for f in fs {
                    let Some(i) = self.facts.field(adt, variant, f.name) else { return Ok(None) };
                    out.push(i);
                }
                let ck = self.ck;
                match base {
                    blaze_typeck::StructBase::Expr(_) => out.extend_from_slice(ck.fru_fields_of(e).0),
                    blaze_typeck::StructBase::Defaults | blaze_typeck::StructBase::None => {
                        out.extend_from_slice(ck.default_fields_of(e).0);
                    }
                }
                (adt, variant)
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..) | Expr::Block { .. }
            | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
            | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::MethodCall { .. }
            | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. }
            | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
            | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Index { .. } | Expr::Closure { .. }
            | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. }
            | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
            | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(None),
        };
        if adt != k || out.len() != n {
            return Ok(None);
        }
        Ok(Some((variant, out)))
    }

    /// Where each operand of the constructor call `e` (of type `ty`) goes among the value's
    /// positions: `(offset, count, type)` per operand, when the callee is a variant or struct
    /// constructor of `ty`'s ADT, the operands are its fields in order, and every field an
    /// operand with positions fills is declared as a bare type parameter. `None` otherwise (the
    /// aggregate keeps `unify_call`'s one origin).
    fn ctor_fields(&self, e: ExprId, ty: TyD, len: u32, vs: &[Val]) -> Result<Option<ScratchVec<(u32, u32, PTy), A>>, Refusal> {
        let Expr::Call { callee, .. } = self.expr(e)? else { return Ok(None) };
        let Some(Def::Ctor { adt, variant, .. }) = self.expr_def(callee) else { return Ok(None) };
        let (None, PNode::Adt(k, l)) = (ty.wrap, self.node(ty.ty, e)?) else { return Ok(None) };
        let (Some(facts), Some(count)) = (self.facts.adt(k), self.facts.field_count(adt, variant)) else { return Ok(None) };
        if k != adt || crate::index32(count) != vs.len() {
            return Ok(None);
        }
        let args = self.list(l, e)?;
        // The value's positions are the ADT's lifetimes, then each argument's, in order.
        let mut total = facts.lifetimes;
        let mut layout = ScratchVec::with_capacity_in(args.len(), self.alloc);
        for &a in args {
            let n = self.npos(a, e)?;
            layout.push((total, n, a));
            let Some(end) = total.checked_add(n) else { return self.refuse(Form::Bound, e) };
            total = end;
        }
        if total != len {
            return Ok(None);
        }
        let mut spots: ScratchVec<(u32, u32, PTy), A> = ScratchVec::new_in(self.alloc);
        for (j, v) in vs.iter().enumerate() {
            let held = match v.at {
                At::Place(p) => self.info(p).len > 0,
                At::Const => false,
            };
            let Ok(field) = u32::try_from(j) else { return self.refuse(Form::Bound, e) };
            let Some(&spot) = self.facts.field_param(adt, variant, field).and_then(|p| layout.get(crate::index32(p))) else {
                if held {
                    return Ok(None);
                }
                spots.push((0, 0, v.ty.ty));
                continue;
            };
            spots.push(spot);
        }
        Ok(Some(spots))
    }

    /// `src` goes into the positions `start..start + n` of some place, whose type there is
    /// `dst_ty`: position by position when `src` is exact and as long, the first covariantly
    /// when it is a reference, every other both ways; else all made equal through one origin.
    fn relate_at(&mut self, src: Place, start: u32, n: u32, dst_ty: TyD, e: ExprId) -> Result<(), Refusal> {
        let s = self.info(src);
        if s.len == 0 || n == 0 || self.plant == Plant::NoRelate {
            return Ok(());
        }
        let (Some(src_end), Some(dst_end)) = (s.start.checked_add(s.len), start.checked_add(n)) else {
            return self.refuse(Form::Bound, e);
        };
        if crate::index32(src_end) > self.origs.len() || crate::index32(dst_end) > self.origs.len() {
            return self.refuse(Form::Malformed, e);
        }
        if s.exact && s.len == n {
            // Each position by its variance in the destination's type (variance.rs).
            return self.with_variances(dst_ty, e, |this, vs| {
                if vs.len() != crate::index32(n) {
                    return this.refuse(Form::Malformed, e);
                }
                this.relate_read_by(s.start, start, vs, e)
            });
        }
        if s.len.saturating_add(n) > 2 {
            self.coarse_step(Form::Unified { why: Unified::SlotInexact }, e);
        }
        let hub = self.b.origin(false);
        for k in (s.start..src_end).chain(start..dst_end) {
            let o = self.origs[crate::index32(k)];
            self.b.subset(o, hub);
            self.b.subset(hub, o);
        }
        Ok(())
    }

    /// The Reference, "Evaluation order of operands": a call's, a tuple's, an array's and a
    /// struct expression's operands are evaluated left to right, and an operand that is a place
    /// expression is read (copied or moved) WHERE it is evaluated, before the next operand runs
    /// (rustc's MIR builds each into a temporary, `as_operand`). Kept as a place until the call,
    /// `m.insert(p.n, Arc::new(p))` read `p.n` after `Arc::new(p)` had moved `p` (tempo
    /// zones/sequencer proofs.rs:486 and :540, a false E0382); `f(a, g(&a))` borrowed `a`
    /// before the move that comes first (a missed E0382).
    ///
    /// The top value, a place that is not a temporary of its own, is moved or copied into a
    /// new temporary whenever its type holds no origin or its place carries exact aligned
    /// origins (`pi.exact && pi.len == n`, related by variance through [`Self::relate`]): a
    /// `Copy` field read with a lifetime (`(compile.output, Ok(Some(compile)))`) is copied
    /// before a later operand moves `compile`, and a move of a non-`Copy` value with lifetimes
    /// (`f(a, g(&a))`) runs before the later borrow. An inexact place stays unsettled so we
    /// never inject a spurious `Unified::ValueInexact` coarse step.
    fn settle_operand(&mut self, e: ExprId) -> Result<(), Refusal> {
        let Some(&v) = self.vals.last() else { return self.refuse(Form::Malformed, e) };
        let settled = self.settle_value(v, e, false)?;
        let Some(last) = self.vals.last_mut() else { return self.refuse(Form::Malformed, e) };
        *last = settled;
        Ok(())
    }

    /// Before two-phase activation even an inexact argument must be read.
    /// Otherwise only settle values whose type and place have aligned origins.
    fn settle_value(&mut self, v: Val, e: ExprId, activating: bool) -> Result<Val, Refusal> {
        let At::Place(p) = v.at else { return Ok(v) };
        let pi = self.info(p);
        if pi.parent == u32::MAX && self.temps.index_of(pi.local).is_some() {
            return Ok(v);
        }
        let n = if activating { pi.len } else { self.npos_d(v.ty, e)? };
        if !activating && n > 0 && (!pi.exact || pi.len != n) {
            return Ok(v);
        }
        let op = self.operand(v, e)?;
        let t = self.temp(v.ty, e)?;
        let tp = self.place_of(t);
        self.b.assign(tp, op, self.span(e));
        self.relate(p, tp, v.ty, e)?;
        Ok(Val { at: At::Place(tp), ty: v.ty })
    }

    fn call_done(&mut self, e: ExprId, n: u32, value_callee: bool, mark: u32) -> Result<(), Refusal> {
        let ty = TyD::of(self.expr_ty(e)?);
        let Some(k) = crate::index32(n).checked_add(usize::from(value_callee)) else { return self.refuse(Form::Bound, e) };
        let at = match self.vals.len().checked_sub(k) {
            Some(a) => a,
            None => return self.refuse(Form::Malformed, e),
        };
        // A callee value whose type is a fn item's is a call of that item: its head answers.
        let mut by_type: Option<(ItemKey, List)> = None;
        if value_callee {
            let Some(&c) = self.vals.get(at) else { return self.refuse(Form::Malformed, e) };
            if c.ty.wrap.is_none() {
                let node = self.node(c.ty.ty, e)?;
                if let PNode::FnDef(k, l) = node {
                    by_type = Some((k, l));
                } else if let At::Place(p) = c.at {
                    let mode = if let PNode::Closure { ordinal, .. } = node {
                        let Some(&kind) = self.ck.closures.column::<1>().get(crate::index32(ordinal)) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        Some(kind)
                    } else if matches!(node, PNode::FnPtr(..)) {
                        self.value_envs(p).filter(|(_, rest)| rest.is_empty()).map(|(env, _)| env.invoke).max()
                    } else {
                        None
                    };
                    // A call of a closure is a use of the closure value: by shared reference when it is
                    // `Fn`, by mutable reference when `FnMut`, by value when `FnOnce` (the Reference,
                    // "Closure types", "Call traits and coercions").
                    let by = match mode {
                        Some(blaze_typeck::ClosureKind::Fn) => Some((Mutbl::Not, BorrowKind::Shared)),
                        Some(blaze_typeck::ClosureKind::FnMut) => Some((Mutbl::Mut, BorrowKind::Mut)),
                        Some(blaze_typeck::ClosureKind::FnOnce) | None => None,
                    };
                    if let Some((m, bk)) = by {
                        let rt = TyD { ty: c.ty.ty, wrap: Some(m) };
                        let t = self.temp(rt, e)?;
                        self.borrow(p, c.ty, bk, t, e)?;
                        self.vals[at] = Val { at: At::Place(self.place_of(t)), ty: rt };
                    }
                }
            }
        }
        let value_callee = value_callee && by_type.is_none();
        let mut sc = self.call_done_scratch.take().unwrap_or_else(|| CallDoneScratch::new_in(self.alloc));
        sc.clear();
        let res = (|| -> Result<(), Refusal> {
            let Some(values) = self.vals.get(at + usize::from(by_type.is_some())..) else {
                return self.refuse(Form::Malformed, e);
            };
            sc.vs.extend_from_slice(values);
            self.vals.truncate(at);
            // RFC 2025: all call arguments are evaluated BEFORE a pending two-phase borrow activates
            // at the call (`self.add_tag(entity, self.builtins.prefab)` reads `self.builtins.prefab`
            // while `self`'s two-phase borrow is still reserved, not after `Activate`). Settle any
            // non-temporary place operand into a fresh temporary before emitting `Activate`.
            let pending = self.two_phase.len();
            if crate::index32(mark) < pending {
                for v in sc.vs.iter_mut() {
                    *v = self.settle_value(*v, e, true)?;
                }
            }
            let ck: &'c Checked<'c> = self.ck;
            for &arg in ck.call_using_args_of(e) {
                sc.vs.push(self.using_arg(arg, e)?);
            }
            for v in sc.vs.iter().copied() {
                sc.ops.push(self.operand(v, e)?);
                if let At::Place(p) = v.at {
                    sc.ins.push(p);
                }
            }
            let t = self.temp(ty, e)?;
            let tp = self.place_of(t);
            // RFC 2025: a two-phase borrow is activated at its first use, the call.
            for i in crate::index32(mark)..pending {
                let l = self.two_phase[i];
                self.b.stmt(StmtKind::Activate(l), self.span(e));
            }
            self.two_phase.truncate(crate::index32(mark).min(pending));
            self.b.call(&sc.ops, tp, self.span(e));
            // Invoking the callable itself observes its invocation mode above.
            // Passing an erased environment as data has no such contract, even
            // through a reference or aggregate. No signature proves no escape.
            if !self.callable_envs.is_empty() && sc.vs.iter().skip(usize::from(value_callee)).any(|v| {
                matches!(v.at, At::Place(p) if self.value_envs(p).next().is_some())
            }) {
                if ty.wrap.is_some() || !matches!(self.node(ty.ty, e)?, PNode::FnPtr(..))
                    || !R::RELATES || self.lin.is_some()
                {
                    return self.refuse(Form::CalleeValueUnknown, e);
                }
                self.unproven_call.get_or_insert(Refusal { form: Form::CalleeValueUnknown, range: range_of(self.body, e) });
                for &p in sc.ins.iter() {
                    self.transfer_callable_env(p, tp, EnvTransfer::CallResult);
                }
            }
            let out = self.info(tp);
            let diverges = ty.wrap.is_none() && matches!(self.node(ty.ty, e)?, PNode::Never);
            if value_callee {
                // Outside the seam, so asked here: the witness lowering relates nothing.
                if R::RELATES {
                    self.call_through_value(e, &sc.vs, tp, ty)?;
                }
            } else {
                let callee = by_type.or_else(|| self.callee_of(e));
                // THE SEAM (rule 78, D156): the call's regions related by the rule `R`
                // (one_call.rs; production's is `one_call::Production`).
                let site = one_call::CallSite { e, vs: &sc.vs, ins: &sc.ins, tp, ty, out, callee };
                self.call_by_rule(&site)?;
                // The call an `.await` awaits: its awaited value's positions, made at the call where
                // the arguments are live (await_call.rs `awaited_shadow`).
                if self.awaiting.last().map_or(false, |&(op, _)| op == e) {
                    self.awaited_shadow(&site, t)?;
                }
            }
            if diverges {
                self.b.stmt(StmtKind::Unreachable, self.span(e));
                self.fresh();
                self.vals.push(Val { at: At::Const, ty });
            } else {
                self.push_place(tp, ty);
            }
            Ok(())
        })();
        self.call_done_scratch = Some(sc);
        res
    }

    fn using_arg(&mut self, arg: blaze_typeck::ResolvedUsingArg, e: ExprId) -> Result<Val, Refusal> {
        let target = TyD::of(arg.target_ty);
        let place = match arg.pass {
            UsingPassMode::CanonicalDefault { by_ref, .. } => {
                // A by-reference default borrows the synthesized ZST witness, never a user local.
                let mut witness = None;
                if by_ref {
                    if let PNode::Ref(_, pointee) = self.node(arg.target_ty, e)? {
                        if !matches!(self.node(pointee, e)?, PNode::Dynamic(_)) {
                            witness = Some(TyD::of(pointee));
                        }
                    }
                }
                let t = self.temp(witness.unwrap_or(target), e)?;
                self.name_local(t, Identity::Temp(e, Role::Result));
                let p = self.place_of(t);
                self.b.assign(p, Operand::Const, self.span(e));
                if let Some(ty) = witness {
                    self.using_borrow(p, ty, target, Mutbl::Not, e)?
                } else {
                    p
                }
            }
            UsingPassMode::CopyLocal => {
                let (p, ty) = self.binding_place(arg.binding, e)?;
                return Ok(Val { at: At::Place(p), ty });
            }
            UsingPassMode::Borrow { mutbl } | UsingPassMode::Reborrow { mutbl } => {
                let (mut p, mut ty) = self.binding_place(arg.binding, e)?;
                if matches!(arg.pass, UsingPassMode::Reborrow { .. }) {
                    let PNode::Ref(_, inner) = self.node(arg.target_ty, e)? else { return self.refuse(Form::Malformed, e) };
                    let v = Val { at: At::Place(p), ty };
                    ty = TyD::of(inner);
                    p = self.deref(v, ty, mutbl == Mutbl::Mut, None, false, e)?;
                }
                self.using_borrow(p, ty, target, mutbl, e)?
            }
            UsingPassMode::Convert { reborrow, .. } | UsingPassMode::Unsize { reborrow } => {
                let (mut p, mut ty) = self.binding_place(arg.binding, e)?;
                if reborrow {
                    let PNode::Ref(_, inner) = self.node(ty.ty, e)? else { return self.refuse(Form::Malformed, e) };
                    let v = Val { at: At::Place(p), ty };
                    ty = TyD::of(inner);
                    p = self.deref(v, ty, false, None, false, e)?;
                }
                let bt_ty = TyD { wrap: Some(Mutbl::Not), ty: ty.ty };
                let bp = self.using_borrow(p, ty, bt_ty, Mutbl::Not, e)?;
                let rt = self.temp(target, e)?;
                self.name_local(rt, Identity::Temp(e, Role::Result));
                let rp = self.place_of(rt);
                if matches!(arg.pass, UsingPassMode::Unsize { .. }) {
                    self.b.aggregate(rp, &[Operand::Copy(bp)], self.span(e));
                    if matches!(self.unsize_to_object(bp, bt_ty, rp, target, e)?, UnsizeDone::Fallback) {
                        self.unify(&[bp, rp]);
                    }
                } else {
                    self.b.call(&[Operand::Copy(bp)], rp, self.span(e));
                    let (bi, ri) = (self.info(bp), self.info(rp));
                    if bi.len > 0 && ri.len > 0 {
                        let Some(&ob) = self.origs.get(crate::index32(bi.start)) else { return self.refuse(Form::Malformed, e) };
                        let Some(end) = ri.start.checked_add(ri.len) else { return self.refuse(Form::Bound, e) };
                        let Some(results) = self.origs.get(crate::index32(ri.start)..crate::index32(end)) else {
                            return self.refuse(Form::Malformed, e);
                        };
                        for &result in results {
                            self.b.subset(ob, result);
                        }
                    }
                }
                rp
            }
        };
        Ok(Val { at: At::Place(place), ty: target })
    }

    fn using_borrow(&mut self, p: Place, ty: TyD, target: TyD, mutbl: Mutbl, e: ExprId) -> Result<Place, Refusal> {
        let tmp = self.temp(target, e)?;
        self.name_local(tmp, Identity::Temp(e, Role::Borrow));
        let kind = match mutbl {
            Mutbl::Not => BorrowKind::Shared,
            Mutbl::Mut => BorrowKind::Mut,
        };
        self.borrow(p, ty, kind, tmp, e)?;
        Ok(self.place_of(tmp))
    }

    /// A call through a value, `vs[0]`: a fn pointer, a `dyn Fn`, a generic `F: Fn(..)`. Its
    /// lifetimes are its own type's (the Reference, "Higher-ranked trait bounds": such "bounds
    /// specify a bound that is true for all lifetimes", and "Lifetime elision" holds in fn
    /// pointer and closure trait signatures: `fn(&u8)` is `for<'a> fn(&'a u8)`): every region
    /// but `'static` is instantiated afresh at each call, and `'static` is the body's, so
    /// `f(&local)` with `f: fn(&'static u8)` puts the loan where it is live for ever. The
    /// erased types do not hold them: they are the slots of the body's own signature column at
    /// the parameter the value is, a fn pointer (D148). Any other
    /// value, or a type not read, is refused by name unless nothing in the call carries a
    /// lifetime (then no signature could relate or demand anything).
    fn call_through_value(&mut self, e: ExprId, vs: &[Val], dest: Place, dest_ty: TyD) -> Result<(), Refusal> {
        let Some((&callee_val, args)) = vs.split_first() else { return self.refuse(Form::Malformed, e) };
        let mut any = self.info(dest).len > 0;
        for v in args {
            any |= self.npos_d(v.ty, e)? > 0;
        }
        if !any {
            self.stats.calls_unified = self.stats.calls_unified.saturating_add(1);
            return Ok(());
        }
        // A closure value of this body: its result may hold what the value holds (callee_value.rs).
        if self.call_of_closure_value(e, vs, dest)? {
            self.stats.calls_unified = self.stats.calls_unified.saturating_add(1);
            return Ok(());
        }
        if self.call_through_bound(callee_val, args, dest, dest_ty, e)? {
            self.stats.calls_by_signature = self.stats.calls_by_signature.saturating_add(1);
            return Ok(());
        }
        let Expr::Call { callee, .. } = self.expr(e)? else { return self.refuse(Form::Malformed, e) };
        let (c, _) = self.unparen(callee)?;
        // Try a field's declared regions, a traced source column, then an explicit annotation.
        if self.call_through_field_fn_ptr(c, callee_val, args, dest, dest_ty, e)?
            || self.call_through_source_callable(c, callee_val, args, dest, dest_ty, e)?
            || self.call_through_written_callable(c, callee_val, args, dest, dest_ty, e)?
        {
            self.stats.calls_by_signature = self.stats.calls_by_signature.saturating_add(1);
            return Ok(());
        }
        // A callable initialized from a bounded tree of `FnDef` and `Closure` leaves (including
        // direct `match`/`if`, `Box::new(..)`, tuples, and directly reassigned `mut` fn-pointer locals).
        if self.call_through_fndef_local(c, args, dest, dest_ty, e)? {
            return Ok(());
        }
        // A fn-pointer parameter of a closure (e.g. `|label: &str, edit: fn(&mut Tx)| { edit(&mut tx); }`)
        // whose output carries no lifetime slots and whose inputs are higher-ranked (`for<..>`).
        if self.call_through_closure_fn_ptr_param(c, args, dest, dest_ty, e)? {
            self.stats.calls_by_signature = self.stats.calls_by_signature.saturating_add(1);
            return Ok(());
        }
        let Expr::Local(p) = self.expr(c)? else { return self.refuse(Form::CalleeValueUnknown, e) };
        let param = self.owner_param(p);
        let facts: &'b F = self.facts;
        let Some(param) = param else {
            return self.refuse(Form::CalleeValueUnknown, e);
        };
        // The parameter's regions are the body's own signature column's input `param` (D148):
        // a fn whose own regions were not read is refused by name, as at the top of the body.
        let own_sig = match facts.sig(self.body.owner) {
            Ok(s) => s,
            Err(RegionsUnread { item, why }) => return self.refuse(Form::RegionsUnread { item, why }, e),
        };
        let Ok(param_id) = u32::try_from(param) else { return self.refuse(Form::Bound, e) };
        let (Some(slots), Ok(declared)) = (own_sig.input(param_id), self.sig_declared(own_sig, param_id, e)) else {
            return self.refuse(Form::CalleeValueUnknown, e);
        };
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        let arity = one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let Some((declared, slots, peel_skip)) = self.peel_callable_head(declared, slots, &heads, false, e)? else {
            return self.refuse(Form::CalleeValueUnknown, e);
        };
        if let PNode::Dynamic(list) = self.head_node(declared, e)? {
            if self.call_through_dyn_fn(list, slots, true, &[], args, dest, dest_ty, e)? {
                self.stats.calls_by_signature = self.stats.calls_by_signature.saturating_add(1);
                return Ok(());
            }
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        // A type parameter bounded by `Fn`/`FnMut`/`FnOnce` (`f: impl Fn(&u8) -> bool`) has its
        // signature in the enclosing fn's own clause columns (D148 L4/L5).
        if let PNode::Param(tp) = self.head_node(declared, e)? {
            let clauses = match facts.regions().clauses(self.body.owner) {
                Ok(c) => c,
                Err(RegionsUnread { item, why }) => return self.refuse(Form::RegionsUnread { item, why }, e),
            };
            let mut fn_args: Option<(PTy, &'b [Region])> = None;
            let mut fn_out: Option<(PTy, &'b [Region])> = None;
            let mut multi = false;
            for cv in clauses.iter() {
                let node = self.head_node(cv.col.ty(), e)?;
                let (list, output) = if let PNode::ExTrait(_, list) = node {
                    (list, None)
                } else if let PNode::ExProj { name, args, term, .. } = node {
                    if name != Name::of("Output") {
                        continue;
                    }
                    (args, Some(term))
                } else {
                    continue;
                };
                let [me, tuple] = self.head_list(list, e)? else { continue };
                if !matches!(self.head_node(*me, e)?, PNode::Param(q) if q == tp) {
                    continue;
                }
                let PNode::Tuple(in_list) = self.head_node(*tuple, e)? else { continue };
                if self.head_list(in_list, e)?.len() != args.len() {
                    continue;
                }
                let (target, ty, child) = match output {
                    Some(term) => (&mut fn_out, term, 2),
                    None => (&mut fn_args, *tuple, 1),
                };
                if let Some(slots) = cv.col.child(child) {
                    multi |= target.replace((ty, slots)).is_some();
                }
            }
            let (Some(input), false) = (fn_args, multi) else {
                return self.refuse(Form::CalleeValueUnknown, e);
            };
            let mut held: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
            let mut regions: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
            for (ty, slots) in [Some(input), fn_out].into_iter().flatten() {
                if !self.lay_positions(ty, slots, &mut held, e)? {
                    return self.refuse(Form::CalleeValueUnknown, e);
                }
                for &slot in &held {
                    let Some(region) = slot else { return self.refuse(Form::CalleeValueUnknown, e) };
                    if matches!(region, Region::Param(_)) {
                        return self.refuse(Form::CalleeValueUnknown, e);
                    }
                    regions.push(region);
                }
            }
            if fn_out.is_none() && self.npos_d(dest_ty, e)? != 0 {
                return self.refuse(Form::CalleeValueUnknown, e);
            }
            let (ends, at) = self.call_arg_ends(args, e)?;
            let Some(total) = at.checked_add(self.npos_d(dest_ty, e)?) else { return self.refuse(Form::Bound, e) };
            if usize::try_from(total).ok() != Some(regions.len()) {
                return self.refuse(Form::CalleeValueUnknown, e);
            }
            let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
            if !self.call_laid(laid, &[], args, dest, dest_ty, e)? {
                return self.refuse(Form::CalleeValueUnknown, e);
            }
            self.stats.calls_by_signature = self.stats.calls_by_signature.saturating_add(1);
            return Ok(());
        }
        // Fn pointer parameter (`fn(&u8) -> &u8`, or `&fn(..)`):
        let PNode::FnPtr(list, _) = self.head_node(declared, e)? else {
            return self.refuse(Form::CalleeValueUnknown, e);
        };
        let kids = self.head_list(list, e)?.len();
        if kids != args.len() + 1 {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        // The parameter's own place: its positions hold the regions of its column slots
        // (`signature` laid them from the same column), so a FREE lifetime of the callable (`f:
        // fn() -> &'a u8`: the fn's `'a`, a `Param`) is the origin at the position that holds it
        // (lane B15: the Reference, "Function pointer types" and "Subtyping and Variance", the
        // call relates the pointer's free regions; its bound ones, `Late`, are fresh per call).
        // The column indexes the enclosing fn's parameters. A nested flow indexes its
        // captures first and can reach the callable through a borrowed environment.
        let Some(&binding) = self.body.params.get(param) else { return self.refuse(Form::Malformed, e) };
        let (own, own_ty) = self.binding_place(binding, e)?;
        let mut held: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        if own_ty.wrap.is_some() || !self.lay_positions(declared, slots, &mut held, e)? || held.iter().any(Option::is_none) {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        let pi = self.info(own);
        if !pi.exact || pi.len < peel_skip || crate::index32(pi.len - peel_skip) != held.len() {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        // The pointer's positions are its inputs' then its output's (`npos`, a fn pointer has
        // none of its own): split by each argument's count, in the body's own table (the
        // declared kids are the columns' table's: never counted here); `call_laid` checks
        // each argument's and the destination's place against these ends.
        let mut regions: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        for r in held.iter().flatten() {
            regions.push(*r);
        }
        let (ends, at) = self.call_arg_ends(args, e)?;
        if crate::index32(at) > regions.len() {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        let Some(seed) = self.fn_ptr_seed(&regions, Some(pi), peel_skip, false) else {
            return self.refuse(Form::CalleeValueUnknown, e);
        };
        let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
        if !self.call_laid(laid, &seed, args, dest, dest_ty, e)? {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        self.stats.calls_by_signature = self.stats.calls_by_signature.saturating_add(1);
        Ok(())
    }

    fn call_arg_ends(&self, args: &[Val], e: ExprId) -> Result<(ScratchVec<u32, A>, u32), Refusal> {
        let mut ends = ScratchVec::with_capacity_in(args.len(), self.alloc);
        let mut at = 0u32;
        for arg in args {
            let Some(end) = at.checked_add(self.npos_d(arg.ty, e)?) else { return self.refuse(Form::Bound, e) };
            at = end;
            ends.push(at);
        }
        Ok((ends, at))
    }

    /// Verify every input and the output separately, even when total counts agree.
    fn fn_ptr_counts(heads: &crate::Columns<'_>, kids: &[PTy], ends: &[u32], dlen: u32) -> bool {
        let Some((&ret, inputs)) = kids.split_last() else { return false };
        if inputs.len() != ends.len() {
            return false;
        }
        let mut prev = 0;
        for (&kid, &end) in inputs.iter().zip(ends) {
            let Some(width) = end.checked_sub(prev) else { return false };
            if crate::RegionTypes::count(heads, kid).ok().map(|c| c.get()) != Some(width) {
                return false;
            }
            prev = end;
        }
        crate::RegionTypes::count(heads, ret).ok().map(|c| c.get()) == Some(dlen)
    }

    /// The first occurrence of each free region supplies its origin. Owner-numbered
    /// parameters come from the enclosing signature, all others from the value.
    fn fn_ptr_seed(
        &mut self,
        slots: &[Region],
        place: Option<PInfo>,
        skip: u32,
        owner_numbered: bool,
    ) -> Option<ScratchVec<(Region, Origin), A>> {
        let binders = self.facts.fn_binders();
        let mut seed = ScratchVec::new_in(self.alloc);
        let mut seen = blaze_own::BTreeSet::new_in(self.alloc);
        for (j, &r) in slots.iter().enumerate() {
            let free = matches!(r, Region::Param(_)) || (!binders && matches!(r, Region::Late { .. }));
            if !free || !seen.insert(r) {
                continue;
            }
            let origin = if owner_numbered && matches!(r, Region::Param(_)) {
                self.universal(r)
            } else {
                let pi = place?;
                if !pi.exact || skip.checked_add(u32::try_from(slots.len()).ok()?)? > pi.len {
                    return None;
                }
                let start = usize::try_from(pi.start).ok()?.checked_add(crate::index32(skip))?;
                *self.origs.get(start.checked_add(j)?)?
            };
            seed.push((r, origin));
        }
        Some(seed)
    }

    /// Relates a `ClosureFnPointer` coercion (`|..| ..` -> `fn(..) -> ..`) slot-by-slot using
    /// the closure's laid [`crate::lower::closure::SigSlot`]s instead of falling back to `ValueInexact`
    /// unification when the closure value holds only its owner signature slots while the `fn`
    /// pointer type carries all signature slots (including `Late` and `'static`).
    fn relate_closure_fn_ptr(&mut self, p: Place, closure_ty: PTy, tp: Place, e: ExprId) -> Result<bool, Refusal> {
        let PNode::Closure { owner, ordinal, .. } = self.node(closure_ty, e)? else { return Ok(false) };
        if owner != self.body.owner {
            return Ok(false);
        }
        let Ok(row) = usize::try_from(ordinal) else { return self.refuse(Form::Bound, e) };
        let Some(&ce) = self.ck.closures.column::<0>().get(row) else { return self.refuse(Form::Malformed, e) };
        let mut captures = grain::capture_fields(self.ck, ce).peekable();
        let (si, di) = (self.info(p), self.info(tp));
        // The closure aggregate already issued the loans and moved its owned
        // fields. Retain the capture prefix even for a zero-slot signature or
        // a value with owned fields but no lifetime positions.
        if captures.peek().is_some() {
            let non_copy = captures.any(|field| matches!(field.how,
                blaze_typeck::CaptureKind::ByMutRef | blaze_typeck::CaptureKind::ByValue));
            let Some(&invoke) = self.ck.closures.column::<1>().get(row) else {
                return self.refuse(Form::Malformed, e);
            };
            let count = if si.exact {
                let Some(n) = si.len.checked_sub(self.owner_sig_count(row, e)?) else {
                    return self.refuse(Form::Malformed, e);
                };
                n
            } else {
                si.len
            };
            let range = self.origin_range(si.start, crate::index32(count), e)?;
            let env = self.add_env(di.local, self.env_path(tp), invoke, non_copy);
            for &origin in &self.origs[range] {
                self.b.subset(origin, env);
            }
        }
        let mut sslots: ScratchVec<crate::lower::closure::SigSlot, A> = ScratchVec::new_in(self.alloc);
        self.sig_slots(row, e, &mut sslots)?;
        if !si.exact || !di.exact || u32::try_from(sslots.len()).ok() != Some(di.len) {
            return Ok(false);
        }
        let Ok(nsig) = u32::try_from(sslots.iter().filter(|s| matches!(s, crate::lower::closure::SigSlot::Owner(_))).count()) else {
            return Ok(false);
        };
        let Some(ncap) = si.len.checked_sub(nsig) else { return Ok(false) };
        for (k, &slot) in sslots.iter().enumerate() {
            let Some(&dst) = usize::try_from(di.start).ok().and_then(|s| s.checked_add(k)).and_then(|idx| self.origs.get(idx)) else {
                return Ok(false);
            };
            match slot {
                crate::lower::closure::SigSlot::Owner(j) => {
                    if j >= nsig {
                        return Ok(false);
                    }
                    let Some(idx) = si.start.checked_add(ncap).and_then(|start| start.checked_add(j)) else {
                        return self.refuse(Form::Bound, e);
                    };
                    let Some(&src) = self.origs.get(crate::index32(idx)) else { return self.refuse(Form::Malformed, e) };
                    self.b.subset(src, dst);
                    self.b.subset(dst, src);
                }
                crate::lower::closure::SigSlot::Static => {
                    let st = self.universal(Region::Static);
                    self.b.subset(st, dst);
                    self.b.subset(dst, st);
                }
                crate::lower::closure::SigSlot::Late(_) | crate::lower::closure::SigSlot::InnerBound(..) => {}
            }
        }
        Ok(true)
    }

    /// Read Fn* and Output on the same subject and argument arity. Generic bounds
    /// are owner-numbered. Opaque bounds take their free regions from the value.
    fn call_through_bound(&mut self, callee_val: Val, args: &[Val], dest: Place, dest_ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) {
            return Ok(false);
        }
        let facts: &'b F = self.facts;
        let Some((t, depth, peel_skip)) = self.peel_callable(callee_val.ty, e)? else { return Ok(false) };
        let subject = self.node(t, e)?;
        let opaque = if let PNode::Opaque(key, list) = subject {
            Some((key, list))
        } else if depth < 16 && matches!(subject, PNode::Param(_)) {
            None
        } else {
            return Ok(false);
        };
        let owner = opaque.map_or(self.body.owner, |(key, _)| key);
        let clauses = match facts.regions().clauses(owner) {
            Ok(rows) => rows,
            Err(_) if opaque.is_some() => return Ok(false),
            Err(RegionsUnread { item, why }) => return self.refuse(Form::RegionsUnread { item, why }, e),
        };
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let out_name = Name::of("Output");
        let mut args_match: Option<(PTy, &[Region])> = None;
        let mut out_match: Option<(PTy, &[Region])> = None;
        let mut signature = None;
        for c in clauses {
            let ct = c.col.ty();
            let Ok(node) = crate::RegionTypes::node(&heads, ct) else { continue };
            let (tr, output) = if let PNode::ExTrait(tr, _) = node {
                (tr, None)
            } else if let PNode::ExProj { trait_: tr, name, term, .. } = node {
                if name != out_name {
                    continue;
                }
                (tr, Some(term))
            } else {
                continue;
            };
            if !facts.is_fn_trait(tr) {
                continue;
            }
            let Ok(kids) = crate::RegionTypes::kids(&heads, ct) else { continue };
            let (Some(subj), Some(tup)) = (kids.get(0), kids.get(1)) else { continue };
            let Ok(bound) = crate::RegionTypes::node(&heads, subj) else { continue };
            if !matches!((subject, bound), (PNode::Param(a), PNode::Param(b)) if a == b)
                && !matches!((subject, bound), (PNode::Opaque(a, _), PNode::Opaque(b, _)) if a == b)
            {
                continue;
            }
            let Ok(PNode::Tuple(_)) = crate::RegionTypes::node(&heads, tup) else { continue };
            let Ok(tkids) = crate::RegionTypes::kids(&heads, tup) else { continue };
            if usize::try_from(tkids.len()).ok() != Some(args.len()) {
                continue;
            }
            // The clause producer reserves ordinal zero for the clause's
            // own variables. The projection must describe that same call.
            let Some(tuple_slots) = c.col.child(1) else { return self.refuse(Form::CalleeValueUnknown, e) };
            let key = (tup, tuple_slots, c.binders);
            if signature.replace(key).map_or(false, |previous| previous != key) {
                return self.refuse(Form::CalleeValueUnknown, e);
            }
            let (target, ty, child) = match output {
                Some(term) => (&mut out_match, term, 2),
                None => (&mut args_match, tup, 1),
            };
            let Some(slots) = c.col.child(child) else { continue };
            if target.replace((ty, slots)).map_or(false, |prev| prev != (ty, slots)) {
                return Ok(false);
            }
        }
        let Some((args_tup, args_slots)) = args_match else { return Ok(false) };
        let outer_binder = signature.and_then(|(_, _, n)| (n != 0).then_some(0));
        let Some((op_key, op_args_list)) = opaque else {
            return self.call_through_laid_fn(args_tup, args_slots, out_match, outer_binder, true, &[], &[], args, dest, dest_ty, e);
        };
        let op_lts_res = facts.regions().opaque_captures(op_key);
        // Seed any captured `Region::Param(i)` from the opaque place's own lifetime slots.
        let mut seed: ScratchVec<(Region, Origin), A> = ScratchVec::new_in(self.alloc);
        let needs_param = args_slots.iter().any(|r| matches!(r, Region::Param(_)))
            || out_match.map_or(false, |(_, os)| os.iter().any(|r| matches!(r, Region::Param(_))));
        if needs_param {
            let Ok(op_lts) = op_lts_res else { return Ok(false) };
            let At::Place(cp) = callee_val.at else { return Ok(false) };
            let pi = self.info(cp);
            if !pi.exact || peel_skip.checked_add(op_lts).map_or(true, |end| end > pi.len) {
                return Ok(false);
            }
            for i in 0..op_lts {
                let Some(idx) = usize::try_from(pi.start).ok().and_then(|s| usize::try_from(peel_skip + i).ok().and_then(|off| s.checked_add(off))) else {
                    return Ok(false);
                };
                let Some(&orig) = self.origs.get(idx) else { return Ok(false) };
                seed.push((Region::Param(i), orig));
            }
        }
        // Extract the opaque's caller type arguments (e.g. `I`, `O`, `F` in `impl Fn(I) -> IResult<I, O>`)
        // along with their exact origin slices inside `callee_val`'s place (if present).
        let mut type_args: ScratchVec<(PTy, Option<(u32, u32)>), A> = ScratchVec::new_in(self.alloc);
        let op_arg_tys = self.list(op_args_list, e)?;
        if !op_arg_tys.is_empty() {
            let place_cursor = match (op_lts_res, callee_val.at) {
                (Ok(op_lts), At::Place(cp)) => {
                    let pi = self.info(cp);
                    if pi.exact {
                        peel_skip.checked_add(op_lts).map(|off| (pi, off))
                    } else {
                        None
                    }
                }
                (Err(_), At::Place(_)) | (Ok(_) | Err(_), At::Const) => None,
            };
            let mut cursor = place_cursor.map_or(0, |(_, off)| off);
            for &arg_ty in op_arg_tys.iter() {
                let arg_n = self.npos(arg_ty, e)?;
                let span = if let Some((pi, _)) = place_cursor {
                    // A failed prefix invalidates every later argument's offset.
                    let Some(end) = cursor.checked_add(arg_n) else { return self.refuse(Form::Bound, e) };
                    let Some(start) = pi.start.checked_add(cursor) else { return self.refuse(Form::Bound, e) };
                    if end > pi.len {
                        return self.refuse(Form::Malformed, e);
                    }
                    cursor = end;
                    Some((start, arg_n))
                } else {
                    None
                };
                type_args.push((arg_ty, span));
            }
        }
        self.call_through_laid_fn(args_tup, args_slots, out_match, outer_binder, false, &seed, &type_args, args, dest, dest_ty, e)
    }

    /// Calls a value whose declared type (after peeling `&`/`&mut`/smart pointers) is `dyn Fn*`.
    /// When `owner_numbered` is true, `Region::Param(i)` refers to the enclosing fn's lifetime
    /// parameters; otherwise free `Region::Param(i)` in `slots[1..]` must be supplied in `seed`.
    #[expect(clippy::too_many_arguments, reason = "dyn predicates, region slots, numbering/seed, call operands, destination and site")]
    fn call_through_dyn_fn(
        &mut self,
        list: List,
        slots: &[Region],
        owner_numbered: bool,
        seed: &[(Region, Origin)],
        args: &[Val],
        dest: Place,
        dest_ty: TyD,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let facts: &'b F = self.facts;
        // `slots[0]` is the trait object's own lifetime; `slots[1..]` are its existential bounds.
        let Some(mut rest) = slots.get(1..) else { return Ok(false) };
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let out_name = Name::of("Output");
        let mut args_match: Option<(PTy, &[Region])> = None;
        let mut out_match: Option<(PTy, &[Region])> = None;
        let mut projection_input = None;
        for &bound in self.head_list(list, e)? {
            let Ok(bc) = crate::RegionTypes::count(&heads, bound) else { return Ok(false) };
            let bn = bc.len();
            if bn > rest.len() { return Ok(false); }
            let (bslots, after) = rest.split_at(bn);
            rest = after;
            let predicate = self.head_node(bound, e)?;
            if let PNode::ExTrait(tr, params) = predicate {
                if !facts.is_fn_trait(tr) { continue }
                // Existential Self is omitted. There is exactly one Args tuple.
                let &[tup] = self.head_list(params, e)? else { return self.refuse(Form::Malformed, e) };
                let PNode::Tuple(inputs) = self.head_node(tup, e)? else { return self.refuse(Form::Malformed, e) };
                let Ok(tc) = crate::RegionTypes::count(&heads, tup) else { return Ok(false) };
                if self.head_list(inputs, e)?.len() != args.len() || tc.len() != bslots.len()
                    || args_match.replace((tup, bslots)).map_or(false, |old| old != (tup, bslots))
                {
                    return self.refuse(Form::CalleeValueUnknown, e);
                }
            } else if let PNode::ExProj { trait_: tr, name, args: params, term } = predicate {
                if !facts.is_fn_trait(tr) || name != out_name { continue }
                let Ok(tc) = crate::RegionTypes::count(&heads, term) else { return Ok(false) };
                let Some(split) = bslots.len().checked_sub(tc.len()) else { return self.refuse(Form::Malformed, e) };
                let (input, output) = bslots.split_at(split);
                let params = self.head_list(params, e)?;
                if params.len() > 1 || (params.is_empty() && !input.is_empty()) {
                    return self.refuse(Form::Malformed, e);
                }
                if let Some(&tup) = params.first() {
                    if projection_input.replace((tup, input)).map_or(false, |old| old != (tup, input)) {
                        return self.refuse(Form::CalleeValueUnknown, e);
                    }
                }
                if out_match.replace((term, output)).map_or(false, |old| old != (term, output)) {
                    return self.refuse(Form::CalleeValueUnknown, e);
                }
            }
        }
        if !rest.is_empty() {
            return Ok(false);
        }
        let Some((args_tup, args_slots)) = args_match else {
            return Ok(false);
        };
        // Do not pair a principal Fn signature with another call's Output.
        if projection_input.map_or(false, |input| input != (args_tup, args_slots)) {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        // A projected object column has no ClauseView. Only a Late in
        // the callable's own scope can identify its binder. Skip entire
        // nested signatures, including the predicates of a nested object.
        let mut outer_binder = None;
        for (ty, mut col) in [args_match, out_match].into_iter().flatten() {
            let mut stack = TypeWalk::new(ty, self.alloc, range_of(self.body, e));
            while let Some(t) = stack.pop() {
                let Ok(own) = crate::RegionTypes::own(&heads, t) else { return self.refuse(Form::CalleeValueUnknown, e) };
                if own.len() > col.len() { return self.refuse(Form::Malformed, e); }
                let (here, rest) = col.split_at(own.len());
                for &r in here {
                    if let Region::Late { binder, .. } = r {
                        if outer_binder.replace(binder).map_or(false, |prev| prev != binder) {
                            return self.refuse(Form::CalleeValueUnknown, e);
                        }
                    }
                }
                if matches!(self.head_node(t, e)?, PNode::FnPtr(..) | PNode::Dynamic(_)) {
                    let Ok(total) = crate::RegionTypes::count(&heads, t) else { return self.refuse(Form::CalleeValueUnknown, e) };
                    let Some(after) = col.get(total.len()..) else { return self.refuse(Form::Malformed, e) };
                    col = after;
                } else {
                    col = rest;
                    let Ok(kids) = crate::RegionTypes::kids(&heads, t) else { return self.refuse(Form::CalleeValueUnknown, e) };
                    for i in (0..kids.len()).rev() {
                        let Some(child) = kids.get(i) else { return self.refuse(Form::Malformed, e) };
                        stack.push(child)?;
                    }
                }
            }
            if !col.is_empty() {
                return self.refuse(Form::Malformed, e);
            }
        }
        self.call_through_laid_fn(args_tup, args_slots, out_match, outer_binder, owner_numbered, seed, &[], args, dest, dest_ty, e)
    }

    /// Relates a call through an `Fn*` callable whose laid `ArgsTuple` and optional `Output`
    /// columns are known (either in the body owner's region numbering when `owner_numbered`, or
    /// with every free `Region::Param(_)` mapped in `seed` from the callee place's own origins).
    #[expect(clippy::too_many_arguments, reason = "laid callable signature, numbering/seed/type args, call operands, destination and site")]
    fn call_through_laid_fn(
        &mut self,
        args_tup: PTy,
        args_slots: &[Region],
        out_match: Option<(PTy, &[Region])>,
        outer_binder: Option<u32>,
        owner_numbered: bool,
        seed: &[(Region, Origin)],
        type_args: &[(PTy, Option<(u32, u32)>)],
        args: &[Val],
        dest: Place,
        dest_ty: TyD,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let output_slots: &[Region] = out_match.map_or(&[], |(_, s)| s);
        let mut slots = args_slots.iter().chain(output_slots.iter());
        if slots.clone().any(|r| matches!(r, Region::Late { binder: u32::MAX, .. })) {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        if R::ONE && self.call_value_one(args_tup, args_slots, out_match, outer_binder, owner_numbered, seed, type_args, args, dest, dest_ty, e)? {
            return Ok(true);
        }
        // The flat relation freshens every Late and cannot preserve an
        // inner binder if the structural relation failed.
        if slots.any(|&r| matches!(r, Region::Late { binder, .. } if Some(binder) != outer_binder)) {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        let (ends, at) = self.call_arg_ends(args, e)?;
        let dlen = self.info(dest).len;
        let mut held: ScratchVec<Option<Region>, A> = ScratchVec::new_in(self.alloc);
        let laid_ok = self.lay_positions(args_tup, args_slots, &mut held, e)?;
        let mut regions: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        let aligned = laid_ok && u32::try_from(held.len()) == Ok(at);
        if aligned && !held.iter().any(Option::is_none) {
            for r in held.iter().flatten() {
                regions.push(*r);
            }
        } else if dlen == 0 && !args_slots.contains(&Region::Static) {
            // The output carries no lifetimes and no input demands `'static`. Either an input
            // is an unnormalized alias of the same body (`on_done(id, out: C::Output)`), or a
            // 0-slot projection normalized to a compound in the body (`Zip::spec_fold` where
            // `Self::Item` normalized to `(A::Item, B::Item)`).
            if aligned {
                for (j, slot) in (0..at).zip(held.iter()) {
                    regions.push(slot.unwrap_or(Region::Late { binder: u32::MAX, var: j }));
                }
            } else if args_slots.is_empty() {
                for j in 0..at {
                    regions.push(Region::Late { binder: u32::MAX, var: j });
                }
            } else {
                return Ok(false);
            }
        } else {
            return Ok(false);
        }
        if dlen > 0 {
            let Some((out_ty, out_slots)) = out_match else {
                return Ok(false);
            };
            if !self.lay_positions(out_ty, out_slots, &mut held, e)? || held.iter().any(Option::is_none) {
                return Ok(false);
            }
            if u32::try_from(held.len()) != Ok(dlen) {
                return Ok(false);
            }
            for r in held.iter().flatten() {
                regions.push(*r);
            }
        }
        let mut eff_seed: ScratchVec<(Region, Origin), A> = ScratchVec::new_in(self.alloc);
        eff_seed.extend_from_slice(seed);
        let mut known = blaze_own::BTreeSet::new_in(self.alloc);
        for &(r, _) in seed {
            known.insert(r);
        }
        for &r in &regions {
            if matches!(r, Region::Param(_)) && known.insert(r) {
                if !owner_numbered {
                    return Ok(false);
                }
                eff_seed.push((r, self.universal(r)));
            }
        }
        let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
        self.call_laid(laid, &eff_seed, args, dest, dest_ty, e)
    }

    /// Resolves a callable expression `c` whose declared region column lives in a static/const,
    /// an indexed slice/array (`DECODE_SHIMS[idx](data, config)`), a struct/tuple field holding
    /// `dyn Fn*` or `fn(..)` (`(self.0)(parent)`, `(self.map)(&key)`), a container lookup
    /// (`let Some(program) = self.programs.get_mut(..) else { .. }; program(..)`), or a local
    /// initialized from a call returning a callable (`let prev = take_hook(); prev(info)`), and
    /// relates the call through its declared column.
    fn call_through_source_callable(&mut self, c: ExprId, callee_val: Val, args: &[Val], dest: Place, dest_ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) {
            return Ok(false);
        }
        let Some((t, depth, skip)) = self.peel_callable(callee_val.ty, e)? else { return Ok(false) };
        if depth >= 16 {
            return Ok(false);
        }
        let node = self.node(t, e)?;
        let want = if matches!(node, PNode::Dynamic(_)) {
            WantCallable::Dyn(t)
        } else if matches!(node, PNode::FnPtr(..)) {
            WantCallable::FnPtr(t, skip)
        } else {
            return Ok(false);
        };
        let facts: &'b F = self.facts;
        let arity = crate::lower::one_call::FactsArity { facts };
        let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let Some((declared, slots, owner_numbered)) = self.trace_container_callable_root(c, want, &heads, e)? else {
            return Ok(false);
        };
        let place_info = match callee_val.at {
            At::Place(p) => Some(self.info(p)),
            At::Const => None,
        };
        let head = self.head_node(declared, e)?;
        match want {
            WantCallable::Dyn(_) => {
                let PNode::Dynamic(list) = head else { return Ok(false) };
                if owner_numbered {
                    self.call_through_dyn_fn(list, slots, true, &[], args, dest, dest_ty, e)
                } else {
                    let mut seed: ScratchVec<(Region, Origin), A> = ScratchVec::new_in(self.alloc);
                    if !self.seed_dyn_params(callee_val, slots, &mut seed, e)? {
                        return Ok(false);
                    }
                    self.call_through_dyn_fn(list, slots, false, &seed, args, dest, dest_ty, e)
                }
            }
            WantCallable::FnPtr(_, peel_skip) => {
                let PNode::FnPtr(fn_list, _) = head else { return Ok(false) };
                let fn_kids = self.head_list(fn_list, e)?;
                if fn_kids.len().checked_sub(1) != Some(args.len()) {
                    return Ok(false);
                }
                let (ends, at) = self.call_arg_ends(args, e)?;
                let dlen = self.npos_d(dest_ty, e)?;
                let Some(total) = at.checked_add(dlen) else { return Ok(false) };
                if u32::try_from(slots.len()) != Ok(total) {
                    return Ok(false);
                }
                if !Self::fn_ptr_counts(&heads, fn_kids, &ends, dlen) {
                    return Ok(false);
                }
                let Some(seed) = self.fn_ptr_seed(slots, place_info, peel_skip, owner_numbered) else { return Ok(false) };
                let laid = Laid { regions: slots, ends: &ends, bounds: &[] };
                self.call_laid(laid, &seed, args, dest, dest_ty, e)
            }
        }
    }

    /// Extracts the caller origins for every free `Region::Param(_)` appearing in the predicate
    /// slots (`slots[1..]`) of a `dyn Fn*` callable from `callee_val`'s own place origins.
    /// `slots[0]` is the trait object's own lifetime bound (`+ 'a`) and is not part of the call
    /// signature. Returns `Ok(true)` when no `Param(_)` appears in `slots[1..]` or every one was
    /// cleanly seeded; `Ok(false)` when `callee_val` does not expose exact aligned `Dynamic` slots.
    fn seed_dyn_params(
        &mut self,
        callee_val: Val,
        slots: &[Region],
        seed: &mut ScratchVec<(Region, Origin), A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let Some(pred_slots) = slots.get(1..) else { return Ok(false) };
        if !pred_slots.iter().any(|r| matches!(r, Region::Param(_))) {
            return Ok(true);
        }
        let At::Place(cp) = callee_val.at else { return Ok(false) };
        let pi = self.info(cp);
        if !pi.exact {
            return Ok(false);
        }
        let Some((t, _, peel_skip)) = self.peel_callable(callee_val.ty, e)? else { return Ok(false) };
        if !matches!(self.node(t, e)?, PNode::Dynamic(_)) {
            return Ok(false);
        }
        let dyn_npos = self.npos(t, e)?;
        if u32::try_from(slots.len()) != Ok(dyn_npos) {
            return Ok(false);
        }
        let Some(end_off) = peel_skip.checked_add(dyn_npos) else { return Ok(false) };
        if end_off > pi.len {
            return Ok(false);
        }
        let mut first = blaze_own::BTreeMap::new_in(self.alloc);
        for (j, &r) in (0..dyn_npos).zip(slots.iter()).skip(1) {
            if !matches!(r, Region::Param(_)) {
                continue;
            }
            let Some(off) = peel_skip.checked_add(j) else { return Ok(false) };
            let (Ok(start), Ok(offset)) = (usize::try_from(pi.start), usize::try_from(off)) else { return Ok(false) };
            let Some(idx) = start.checked_add(offset) else { return Ok(false) };
            let Some(&orig) = self.origs.get(idx) else { return Ok(false) };
            if let Some(&prev) = first.get(&r) {
                if prev != orig {
                    self.b.subset(orig, prev);
                    self.b.subset(prev, orig);
                }
            } else {
                first.insert(r, orig);
                seed.push((r, orig));
            }
        }
        Ok(true)
    }

    /// Traces a callable expression `c` (including a closure parameter in `map`/`and_then`, a
    /// local bound via `let`/`let ... else`/`if let`/`while let`/`match`, a field/index/method
    /// projection, or a call returning a callable) back to a root static/const, field, owner
    /// parameter, or call whose declared head type+column supplies a unique matching `dyn Fn*`
    /// or `fn(..)` signature.
    fn trace_container_callable_root(
        &self,
        start: ExprId,
        want: WantCallable,
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region], bool)>, Refusal> {
        const MAX_DEPTH: u8 = 16;
        const MAX_STEPS: usize = 128;

        let roots_agree = |a: (PTy, &'b [Region], bool), b: (PTy, &'b [Region], bool)| -> bool {
            a.2 == b.2
                && match want {
                    WantCallable::Dyn(_) => a.1 == b.1,
                    WantCallable::FnPtr(..) => fn_ptr_slots_alpha_eq(a.1, b.1, self.alloc),
                }
        };

        let facts: &'b F = self.facts;
        // Only a readable signature supplies a candidate. Once identified, propagate
        // any refusal from tracing its projected type.
        let declared_callable = |item: ItemKey, input: Option<u32>, proj: HeadProj| {
            let Ok(sig) = facts.sig(item) else { return Ok(None) };
            let (k, slots) = match input {
                Some(k) => (k, sig.input(k)),
                None => (sig.inputs(), sig.output()),
            };
            let Some(slots) = slots else { return Ok(None) };
            let Ok(ty) = self.sig_declared(sig, k, e) else { return Ok(None) };
            self.extract_projected_callable(ty, slots, proj, heads, want, e)
        };
        let mut frames: ScratchVec<TraceCallableFrame<'b>, A> = ScratchVec::new_in(self.alloc);
        let alloc = self.alloc;
        let mut adt_members = blaze_own::BTreeMap::new_in(alloc);
        let mut active: Option<(ExprId, HeadProj, u8)> = Some((start, HeadProj::None, 0));
        let mut last_result: Option<(PTy, &'b [Region], bool)> = None;
        let mut steps = 0usize;

        loop {
            if let Some((mut cur, mut proj, depth)) = active.take() {
                if depth >= MAX_DEPTH || steps >= MAX_STEPS {
                    // An unvisited argument might disagree with an earlier hit.
                    return self.refuse(Form::Bound, e);
                } else {
                    let mut pushed_child = false;
                    let mut result: Option<(PTy, &'b [Region], bool)> = None;
                    loop {
                        steps += 1;
                        if steps > MAX_STEPS {
                            return self.refuse(Form::Bound, e);
                        }
                        match self.expr(cur)? {
                            Expr::Paren(i)
                            | Expr::Unary { op: UnOp::Deref, operand: i }
                            | Expr::Ref { operand: i, .. }
                            | Expr::OutRef { operand: i }
                            | Expr::Cast { operand: i, .. }
                            | Expr::Block { tail: Some(i), .. } => cur = i,
                            Expr::Tuple { elems } => {
                                let HeadProj::TupleElem(k) = proj else { break };
                                let Some(es) = Self::indexed_slice(self.body.expr_lists, elems) else { return self.refuse(Form::Malformed, e) };
                                let Ok(idx) = usize::try_from(k) else { return self.refuse(Form::Bound, e) };
                                let Some(&el) = es.get(idx) else { break };
                                proj = HeadProj::None;
                                cur = el;
                            }
                            Expr::Call { callee: call_callee, args: call_args } => {
                                if let Some((callee, _)) = self.callee_of(cur) {
                                    if let Some((ty, sl)) = declared_callable(callee, None, proj)? {
                                        result = Some((ty, sl, false));
                                        break;
                                    }
                                }
                                // Desugared `for pat in head`:
                                //   match IntoIterator::into_iter(head) { mut iter => loop { match Iterator::next(&mut iter) { ... } } }
                                // Trace `Iterator::next(&mut iter)` -> `IntoIterator::into_iter(head)` -> `head`
                                // when `iter` is never reassigned and only mutably borrowed at this `next` call.
                                let Some(actuals) = Self::indexed_slice(self.body.expr_lists, call_args) else { return self.refuse(Form::Malformed, e) };
                                if let &[only] = actuals {
                                    if let Some(head) = self.iterator_source(call_callee, only)? {
                                        cur = head;
                                        continue;
                                    }
                                }
                                break;
                            }
                            Expr::MethodCall { receiver, args: call_args, .. } => {
                                if let Some((callee, _)) = self.callee_of(cur) {
                                    if let Some((ty, sl)) = declared_callable(callee, None, proj)? {
                                        result = Some((ty, sl, false));
                                        break;
                                    }
                                }
                                // A callable can come from the receiver or an argument
                                // (e.g. `zip(entries)`). All candidate signatures must agree.
                                frames.push(TraceCallableFrame::AfterReceiver {
                                    args: call_args,
                                    proj,
                                    depth: depth.saturating_add(1),
                                });
                                active = Some((receiver, proj, depth.saturating_add(1)));
                                pushed_child = true;
                                break;
                            }
                            Expr::Index { base, .. } => cur = base,
                            Expr::Path(_) => {
                                if let Some(Def::Static(item, _) | Def::Const(item)) = self.expr_def(cur) {
                                    result = declared_callable(item, None, proj)?.map(|(ty, sl)| (ty, sl, false));
                                }
                                break;
                            }
                            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                                let field_idx = match self.expr(cur)? {
                                    Expr::Field { .. } => self.field_of(cur),
                                    Expr::TupleField { index, .. } => Some(index),
                                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                                    | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
                                    | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                                    | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                                    | Expr::MethodCall { .. } | Expr::Unary { .. } | Expr::Binary { .. }
                                    | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                                    | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. }
                                    | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                                    | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
                                    | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. }
                                    | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                                    | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => None,
                                };
                                if let Some(fi) = field_idx {
                                    if let Some(adt) = self.peel_field_adt(base, e)? {
                                        if let Ok(col) = facts.regions().field(adt, 0, fi) {
                                            if let Some((ty, sl)) = self.extract_projected_callable(col.ty(), col.as_slice(), proj, heads, want, e)? {
                                                result = Some((ty, sl, false));
                                                break;
                                            }
                                            // A field declared as a bare type parameter projects that
                                            // argument from the base's container head.
                                            if proj == HeadProj::None {
                                                if let Some(param) = self.head_bare_param(col.ty(), e) {
                                                    proj = HeadProj::AdtArg { adt, param };
                                                    cur = base;
                                                    continue;
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Expr::TupleField { index, .. } = self.expr(cur)? {
                                    if proj != HeadProj::None {
                                        break;
                                    }
                                    proj = HeadProj::TupleElem(index);
                                }
                                cur = base;
                            }
                            Expr::If { then, else_: Some(el), .. } => {
                                let then_live = !self.expr_ty(then).map_or(false, |t| matches!(self.node(t, e), Ok(PNode::Never)));
                                let else_live = !self.expr_ty(el).map_or(false, |t| matches!(self.node(t, e), Ok(PNode::Never)));
                                match (then_live, else_live) {
                                    (false, false) => break,
                                    (true, false) => cur = then,
                                    (false, true) => cur = el,
                                    (true, true) => {
                                        frames.push(TraceCallableFrame::AfterIfElse {
                                            else_expr: el,
                                            proj,
                                            depth: depth.saturating_add(1),
                                        });
                                        active = Some((then, proj, depth.saturating_add(1)));
                                        pushed_child = true;
                                        break;
                                    }
                                }
                            }
                            Expr::Match { scrutinee, arms } => {
                                let Some(arm_list) = Self::indexed_slice(self.body.arms, arms) else { return self.refuse(Form::Malformed, e) };
                                let mut first_live: Option<usize> = None;
                                let mut second_live: Option<usize> = None;
                                for (ai, arm) in arm_list.iter().enumerate() {
                                    if self.expr_ty(arm.body).map_or(false, |bt| matches!(self.node(bt, e), Ok(PNode::Never))) {
                                        continue;
                                    }
                                    if first_live.is_none() {
                                        first_live = Some(ai);
                                    } else {
                                        second_live = Some(ai);
                                        break;
                                    }
                                }
                                let Some(first_idx) = first_live else { break };
                                let Some(arm) = arm_list.get(first_idx) else { break };
                                if let Some(next_idx) = second_live {
                                    frames.push(TraceCallableFrame::AfterMatchArm {
                                        arms,
                                        proj,
                                        next_idx,
                                        depth: depth.saturating_add(1),
                                        found: None,
                                    });
                                    active = Some((arm.body, proj, depth.saturating_add(1)));
                                    pushed_child = true;
                                    break;
                                }
                                // `?` desugaring (`match Try::branch(x) { Continue(v) => v, Break(r) => return .. }`):
                                // unwrap directly to `x` when `scrutinee` is `Try::branch(x)` (its declared
                                // output carries no callable of its own and `x`'s ADT args contain `v`'s type).
                                let mut branch_arg = None;
                                if let (HeadProj::None, Expr::Local(v)) = (proj, self.expr(arm.body)?) {
                                    if self.pat_contains(arm.pat, v)? {
                                        if let Expr::Call { callee, args } = self.expr(scrutinee)? {
                                            let Some(actuals) = Self::indexed_slice(self.body.expr_lists, args) else {
                                                return self.refuse(Form::Malformed, e);
                                            };
                                            if let &[only] = actuals {
                                                branch_arg = Some((callee, only));
                                            }
                                        }
                                    }
                                }
                                if let Some((branch, only)) = branch_arg {
                                    if let Some((callee, _)) = self.callee_of(scrutinee) {
                                        if let Some((ty, sl)) = declared_callable(callee, None, HeadProj::None)? {
                                            result = Some((ty, sl, false));
                                            break;
                                        }
                                    }
                                    // A user function with the same input and output shape
                                    // can substitute a different callable.
                                    if self.expr_lang(branch) != Some(blaze_typeck::LangItem::TryTraitBranch) {
                                        cur = arm.body;
                                        continue;
                                    }
                                    let only_ty = self.adjusted_ty(only)?;
                                    let arm_ty = self.expr_ty(arm.body)?;
                                    if let PNode::Adt(_, adt_args) = self.node(only_ty, e)? {
                                        let args = self.list(adt_args, e)?;
                                        let members = adt_members.entry(only_ty).or_insert_with(|| {
                                            let mut set = blaze_own::BTreeSet::new_in(alloc);
                                            for &ty in args {
                                                set.insert(ty);
                                            }
                                            set
                                        });
                                        if members.get(&arm_ty).is_some() {
                                            cur = only;
                                            continue;
                                        }
                                    }
                                }
                                cur = arm.body;
                            }
                            Expr::Local(p) => {
                                if let Some((adt, variant, field)) = self.pat_field_source(p)? {
                                    if let Ok(col) = facts.regions().field(adt, variant, field) {
                                        if let Some((ty, sl)) = self.extract_projected_callable(col.ty(), col.as_slice(), proj, heads, want, e)? {
                                            result = Some((ty, sl, false));
                                            break;
                                        }
                                    }
                                }
                                if let Some(param) = self.owner_param(p) {
                                    let Ok(k) = u32::try_from(param) else { return self.refuse(Form::Bound, e) };
                                    if let Some((ty, sl)) = declared_callable(self.body.owner, Some(k), proj)? {
                                        result = Some((ty, sl, true));
                                        break;
                                    }
                                }
                                if let Some((i, pat_tidx)) = self.local_binding_init_with_tuple(p)? {
                                    if let Some(k) = pat_tidx {
                                        if proj != HeadProj::None {
                                            break;
                                        }
                                        proj = HeadProj::TupleElem(k);
                                    }
                                    cur = i;
                                    continue;
                                }
                                // Parameter of a closure passed to a fn/method call whose declared signature
                                // or `Fn*` clause gives the parameter's callable type (e.g.
                                // `written(|put| ours.write(id, &mut |s| put(s)))`).
                                if self.in_nested {
                                    if proj == HeadProj::None {
                                        if let Some((ty, sl)) = self.closure_param_callee_sig(p, want, heads, e)? {
                                            result = Some((ty, sl, false));
                                            break;
                                        }
                                    }
                                    // Parameter of a closure passed to a method call (e.g. `opt.and_then(|d| d(x))`).
                                    if let Some((next, pat_tidx)) = self.closure_param_call_receiver_for_leaves(p)? {
                                        if let Some(k) = pat_tidx {
                                            if proj != HeadProj::None {
                                                break;
                                            }
                                            proj = HeadProj::TupleElem(k);
                                        }
                                        cur = next;
                                        continue;
                                    }
                                }
                                break;
                            }
                            Expr::Missing | Expr::Lit(..) | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. }
                            | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                            | Expr::Become { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
                            | Expr::AssignOp { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
                            | Expr::Record { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..)
                            | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
                            | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => break,
                        }
                    }
                    if pushed_child {
                        continue;
                    }
                    last_result = result;
                }
            }

            let Some(frame) = frames.pop() else {
                return Ok(last_result);
            };
            match frame {
                TraceCallableFrame::AfterReceiver { args, proj, depth } => {
                    let Some(alist) = Self::indexed_slice(self.body.expr_lists, args) else { return self.refuse(Form::Malformed, e) };
                    if let Some(&first_arg) = alist.first() {
                        frames.push(TraceCallableFrame::AfterArg { args, proj, next_idx: 1, depth, found: last_result });
                        active = Some((first_arg, proj, depth));
                    }
                }
                TraceCallableFrame::AfterArg { args, proj, next_idx, depth, mut found } => {
                    if let Some(cand) = last_result {
                        match found {
                            None => found = Some(cand),
                            Some(prev) if roots_agree(prev, cand) => {}
                            // An enclosing method must not treat a conflict as an
                            // argument with no callable and select another source.
                            Some(_) => return self.refuse(Form::CalleeValueUnknown, e),
                        }
                    }
                    let Some(alist) = Self::indexed_slice(self.body.expr_lists, args) else { return self.refuse(Form::Malformed, e) };
                    if let Some(&next_arg) = alist.get(next_idx) {
                        frames.push(TraceCallableFrame::AfterArg { args, proj, next_idx: next_idx + 1, depth, found });
                        active = Some((next_arg, proj, depth));
                    } else {
                        last_result = found;
                    }
                }
                TraceCallableFrame::AfterMatchArm { arms, proj, next_idx, depth, mut found } => {
                    // Every live arm of a `match` MUST resolve and agree on its callable signature.
                    let Some(cand) = last_result else {
                        last_result = None;
                        continue;
                    };
                    match found {
                        None => found = Some(cand),
                        Some(prev) if roots_agree(prev, cand) => {}
                        Some(_) => return self.refuse(Form::CalleeValueUnknown, e),
                    }
                    let Some(arm_list) = Self::indexed_slice(self.body.arms, arms) else { return self.refuse(Form::Malformed, e) };
                    let mut scan = next_idx;
                    let mut next_live: Option<(usize, ExprId)> = None;
                    while let Some(arm) = arm_list.get(scan) {
                        if !self.expr_ty(arm.body).map_or(false, |t| matches!(self.node(t, e), Ok(PNode::Never))) {
                            next_live = Some((scan, arm.body));
                            break;
                        }
                        scan += 1;
                    }
                    if let Some((idx, body_e)) = next_live {
                        frames.push(TraceCallableFrame::AfterMatchArm { arms, proj, next_idx: idx + 1, depth, found });
                        active = Some((body_e, proj, depth));
                    } else {
                        last_result = found;
                    }
                }
                TraceCallableFrame::AfterIfElse { else_expr, proj, depth } => {
                    let Some(then_res) = last_result else {
                        last_result = None;
                        continue;
                    };
                    frames.push(TraceCallableFrame::JoinIfElse { then_res });
                    active = Some((else_expr, proj, depth));
                }
                TraceCallableFrame::JoinIfElse { then_res } => {
                    last_result = match last_result {
                        Some(else_res) if roots_agree(then_res, else_res) => Some(then_res),
                        Some(_) => return self.refuse(Form::CalleeValueUnknown, e),
                        None => None,
                    };
                }
            }
        }
    }

    // Eager indexing also visits unrelated malformed lists. List::range adds in u32.
    fn indexed_slice<T>(rows: &[T], list: List) -> Option<&[T]> {
        let end = list.start.checked_add(list.len)?;
        let (Ok(start), Ok(end)) = (usize::try_from(list.start), usize::try_from(end)) else { return None };
        rows.get(start..end)
    }

    fn walk_pat(&self, root: PatId, todo: &mut ScratchVec<PatId, A>, mut stop: impl FnMut(PatId) -> bool) -> Result<bool, Refusal> {
        todo.clear();
        todo.push(root);
        let mut remaining = self.body.pats.len().saturating_add(1);
        while let Some(q) = todo.pop() {
            let Some(next) = remaining.checked_sub(1) else { return self.refuse_pat(Form::Bound, root) };
            remaining = next;
            if stop(q) { return Ok(true) }
            self.sub_pats(self.pattern(q)?, todo)?;
        }
        Ok(false)
    }

    fn pat_contains(&self, root: PatId, target: PatId) -> Result<bool, Refusal> {
        self.walk_pat(root, &mut ScratchVec::new_in(self.alloc), |q| q == target)
    }

    fn callable_index(&self) -> &CallableIndex<A> {
        self.callable.get_or_init(|| {
            let mut index = CallableIndex {
                pats: ScratchVec::new_in(self.alloc), invalid: BTreeMap::new_in(self.alloc), roots: ScratchVec::new_in(self.alloc),
                bindings: Failures::default(), matches: Failures::default(), closures: Failures::default(),
                sites: ScratchVec::new_in(self.alloc), call_error: None,
            };
            index.pats.resize(self.body.pats.len(), PatSources::default());
            index.sites.resize(self.body.exprs.len(), ClosureSite::default());
            let mut todo = ScratchVec::new_in(self.alloc);
            let mut add = |idx: &mut CallableIndex<A>, pat, init, annotated, param: Option<usize>, group: Option<usize>| {
                let at = idx.roots.len();
                if let Some(pi) = param {
                    idx.row_mut(pat).written.get_or_insert((init, pi));
                }
                let result = self.walk_pat(pat, &mut todo, |q| {
                    let row = idx.row_mut(q);
                    if param.is_some() {
                        row.closure.get_or_insert(at);
                    } else {
                        row.binding.add(at);
                        if let Some(id) = group { row.matches.add(id) }
                    }
                    false
                });
                if let Err(err) = result {
                    if param.is_some() { idx.closures.add(at, err) } else { idx.bindings.add(at, err) }
                    if let Some(id) = group { idx.matches.add(id, err) }
                }
                let tuple_error = self.tuple_slots(pat, &mut todo, |p, k| {
                    let row = idx.row_mut(p);
                    if row.binding.first == Some(at) { row.binding_slot.get_or_insert(k); }
                    if row.closure == Some(at) { row.closure_slot.get_or_insert(k); }
                }).err();
                idx.roots.push(BindingRoot { init, annotated, param, tuple_error });
                result.is_ok()
            };
            for &stmt in self.body.stmts {
                let TStmt::Let { pat, init: Some(i), ty, .. } = stmt else { continue };
                let at = index.roots.len();
                for q in self.direct_pats(pat) {
                    index.row_mut(q).direct.add(at);
                }
                add(&mut index, pat, i, ty.is_some(), None, None);
            }
            for (i, &expr) in self.body.exprs.iter().enumerate() {
                let Ok(id) = u32::try_from(i).map(ExprId) else { break };
                if let Expr::Let { pat, init } = expr {
                    add(&mut index, pat, init, false, None, None);
                } else if let Expr::Match { scrutinee, arms } = expr {
                    let mut group = Some(i);
                    for arm in Self::indexed_slice(self.body.arms, arms).unwrap_or(&[]) {
                        // A failed arm blocks further iterator hits in this match. Bindings
                        // still search each arm independently, including duplicate patterns.
                        if !add(&mut index, arm.pat, scrutinee, false, None, group) { group = None }
                    }
                } else if let Expr::Closure { params, .. } = expr {
                    let Some(ps) = Self::indexed_slice(self.body.pat_lists, params) else { continue };
                    for (pi, &pat) in ps.iter().enumerate() {
                        add(&mut index, pat, id, false, Some(pi), None);
                    }
                } else if let Expr::Call { args, .. } | Expr::MethodCall { args, .. } = expr {
                    let receiver = if let Expr::MethodCall { receiver, .. } = expr { Some(receiver) } else { None };
                    let args = Self::indexed_slice(self.body.expr_lists, args).unwrap_or(&[]);
                    for (source, &arg) in args.iter().enumerate() {
                        let Some(slot) = self.call_explicit_slot(id, source)
                            .and_then(|s| s.checked_add(usize::from(receiver.is_some())))
                        else {
                            index.call_error.get_or_insert(Refusal { form: Form::Malformed, range: range_of(self.body, id) });
                            break;
                        };
                        let Ok(slot) = u32::try_from(slot) else {
                            index.call_error.get_or_insert(Refusal { form: Form::Bound, range: range_of(self.body, id) });
                            break;
                        };
                        let mut cur = arg;
                        let mut direct = receiver;
                        let mut remaining = self.body.exprs.len();
                        loop {
                            let Some(left) = remaining.checked_sub(1) else {
                                index.call_error.get_or_insert(Refusal { form: Form::Bound, range: range_of(self.body, arg) });
                                break;
                            };
                            remaining = left;
                            let node = match self.expr(cur) {
                                Ok(node) => node,
                                Err(err) => { index.call_error.get_or_insert(err); break }
                            };
                            if let Expr::Paren(next) = node {
                                cur = next;
                            } else if let Expr::Ref { operand, .. } = node {
                                // A borrowed closure inherits the call signature but is
                                // not a direct argument for receiver-based leaf tracing.
                                direct = None;
                                cur = operand;
                            } else {
                                if let Some(site) = index.sites.get_mut(cur.ix()) {
                                    if let Some(recv) = direct {
                                        site.receiver.get_or_insert(recv);
                                    }
                                    if index.call_error.is_none() {
                                        site.call.get_or_insert((id, slot));
                                    }
                                }
                                break;
                            }
                        }
                    }
                }
            }
            index
        })
    }

    /// Index parameters by their first occurrence in the owner's signature.
    fn owner_param(&self, p: PatId) -> Option<usize> {
        self.owner_params.get_or_init(|| {
            let mut map = blaze_own::BTreeMap::new_in(self.alloc);
            for (i, &pat) in self.body.params.iter().enumerate() {
                map.entry(pat).or_insert(i);
            }
            map
        }).get(&p).copied()
    }

    fn written_regions(&self, key: (ExprId, u32)) -> &[&'b blaze_typeck::ClosureParamRegion] {
        self.written.get_or_init(|| {
            let mut map = BTreeMap::new_in(self.alloc);
            for r in self.body.closure_param_regions {
                map.entry((r.closure, r.param)).or_insert_with(|| ScratchVec::new_in(self.alloc)).push(r);
            }
            map
        }).get(&key).map_or(&[], |rows| rows.as_slice())
    }

    fn written_closure_param(&self, p: PatId) -> Option<(ExprId, u32)> {
        // Select the first direct occurrence before checking its annotation.
        let (ce, pi) = self.callable_index().row(p).written?;
        let slot = u32::try_from(pi).ok()?;
        let Expr::Closure { param_tys, .. } = *self.body.exprs.get(ce.ix())? else { return None };
        Self::indexed_slice(self.body.opt_types, param_tys)?.get(pi)?.as_ref()?;
        Some((ce, slot))
    }

    /// Index writes once for callable tracing. Only a whole-local assignment
    /// supplies a replacement leaf. Projected writes invalidate that proof.
    fn local_writes(&self, p: PatId) -> Option<&LocalWrites<A>> {
        let writes = self.local_writes.get_or_init(|| {
            let mut map = blaze_own::BTreeMap::new_in(self.alloc);
            for &expr in self.body.exprs {
                let (Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. }
                    | Expr::Ref { mutbl: Mutbl::Mut, operand: lhs }
                    | Expr::RawRef { mutbl: Mutbl::Mut, operand: lhs }
                    | Expr::OutRef { operand: lhs }) = expr else { continue };
                let mut place = lhs;
                let mut projected = false;
                for _ in 0..self.body.exprs.len() {
                    let Some(&node) = self.body.exprs.get(place.ix()) else { break };
                    if let Expr::Paren(inner) = node {
                        place = inner;
                    } else if let Expr::Field { base, .. } | Expr::TupleField { base, .. }
                        | Expr::Index { base, .. } | Expr::Unary { op: UnOp::Deref, operand: base } = node
                    {
                        projected = true;
                        place = base;
                    } else {
                        break;
                    }
                }
                let Some(&Expr::Local(q)) = self.body.exprs.get(place.ix()) else { continue };
                let row = map.entry(q).or_insert_with(|| LocalWrites {
                    assigns: ScratchVec::new_in(self.alloc), compound: false, borrows: 0, raw_or_out: false, captured: false,
                });
                if projected {
                    row.compound = true;
                } else if let Expr::Assign { rhs, .. } = expr {
                    row.assigns.push(rhs);
                } else if matches!(expr, Expr::AssignOp { .. }) {
                    row.compound = true;
                } else if matches!(expr, Expr::Ref { .. }) {
                    row.borrows += 1;
                } else {
                    row.raw_or_out = true;
                }
            }
            for q in self.ck.captures.column::<1>().iter() {
                if let Some(row) = map.get_mut(q) {
                    row.captured = true;
                }
            }
            map
        });
        writes.get(&p)
    }

    fn local_is_immutable(&self, p: PatId) -> bool {
        self.local_writes(p).map_or(true, |w| w.assigns.is_empty() && !w.compound && !w.raw_or_out && w.borrows == 0)
    }

    /// The same eight candidate patterns are direct for written lets and ADT fields.
    fn direct_pats(&self, root: PatId) -> impl Iterator<Item = PatId> + '_ {
        core::iter::successors(Some(root), move |p| {
            let Pat::Ref { inner, .. } = *self.body.pats.get(p.ix())? else { return None };
            Some(inner)
        }).take(8)
    }

    /// Nested closures see the same declared field signature as the enclosing body.
    fn pat_field_source(&self, p: PatId) -> Result<Option<(ItemKey, u32, u32)>, Refusal> {
        if self.ck.pat_defs.column::<0>().is_empty()
            || !matches!(self.body.pats.get(p.ix()), Some(Pat::Bind { .. }))
            || !self.local_is_immutable(p)
        {
            return Ok(None);
        }
        let fields = self.pat_fields.get_or_init(|| {
            let mut rows = ScratchVec::new_in(self.alloc);
            rows.resize(self.body.pats.len(), FieldSource::None);
            let mut record = |sp, src| {
                let binding = self.direct_pats(sp).find(|q| matches!(self.body.pats.get(q.ix()), Some(Pat::Bind { .. })));
                if let Some(row) = binding.and_then(|q| rows.get_mut(q.ix())) {
                    *row = match *row {
                        FieldSource::None => FieldSource::One(src),
                        FieldSource::One(old) if old == src => FieldSource::One(src),
                        FieldSource::One(..) | FieldSource::Ambiguous => FieldSource::Ambiguous,
                    };
                }
            };
            // pat_defs is sorted by id. Use the first row just as pat_def does.
            let defs = &self.ck.pat_defs;
            let mut prev = None;
            for (&p, &def) in defs.column::<0>().iter().zip(defs.column::<1>().iter()) {
                if prev.replace(p) == Some(p) { continue }
                let Some(&pat) = self.body.pats.get(p.ix()) else { continue };
                let Ok((adt, variant)) = self.pattern_variant(p, Some(def)) else { continue };
                if let Pat::TupleStruct { elems, rest, .. } = pat {
                    let Some(n) = self.facts.field_count(adt, variant) else { continue };
                    let Ok(fields) = usize::try_from(n) else { continue };
                    let es = Self::indexed_slice(self.body.pat_lists, elems).unwrap_or(&[]);
                    for (j, &sp) in es.iter().enumerate() {
                        // An unrelated malformed suffix can have more fields than the variant.
                        if let Some(fi) = field_index(j, es.len(), fields, rest) {
                            record(sp, (adt, variant, fi));
                        }
                    }
                } else if let Pat::Struct { fields, .. } = pat {
                    for f in Self::indexed_slice(self.body.field_pats, fields).unwrap_or(&[]) {
                        if let Some(fi) = self.facts.field(adt, variant, f.name) {
                            record(f.pat, (adt, variant, fi));
                        }
                    }
                }
            }
            rows
        });
        Ok(if let Some(&FieldSource::One(src)) = fields.get(p.ix()) { Some(src) } else { None })
    }

    /// Whether local binding `p` is never mutably borrowed or compound-assigned anywhere in the
    /// body, so every value it can ever hold comes from its unique initializer and its direct
    /// `p = rhs` assignments.
    fn local_has_only_direct_assigns(&self, p: PatId) -> bool {
        if matches!(self.body.pats.get(p.ix()), Some(Pat::Bind { ann, .. }) if ann.by_ref == Some(Mutbl::Mut)) {
            return false;
        }
        self.local_writes(p).map_or(true, |w| !w.compound && !w.raw_or_out && w.borrows == 0 && (w.assigns.is_empty() || !w.captured))
    }

    /// Returns the unique initializer/scrutinee expression that introduces binding `p` (via
    /// `let`, `let ... else`, `if let`, `while let`, or `match`) along with its tuple index if
    /// bound inside a `Pat::Tuple`, refusing if `p` is ever reassigned, mutably borrowed via
    /// `&mut p`, or given an explicit `let` type annotation that could coerce its region signature.
    fn local_binding_init_with_tuple(&self, p: PatId) -> Result<Option<(ExprId, Option<u32>)>, Refusal> {
        if !self.local_is_immutable(p) {
            return Ok(None);
        }
        self.binding_tuple_init(p, false)
    }

    /// Leaf tracing validates every target independently, so annotations are allowed there.
    fn binding_tuple_init(&self, p: PatId, allow_annotation: bool) -> Result<Option<(ExprId, Option<u32>)>, Refusal> {
        let index = self.callable_index();
        let row = index.row(p);
        let Some(at) = row.binding.first(&index.bindings)? else { return Ok(None) };
        let Some(root) = index.roots.get(at) else { return Ok(None) };
        if (!allow_annotation && root.annotated) || !row.binding.unique(at, &index.bindings)? {
            return Ok(None);
        }
        Ok(Some((root.init, root.slot(row.binding_slot)?)))
    }

    fn expr_lang(&self, id: ExprId) -> Option<blaze_typeck::LangItem> {
        let Expr::Path(p) = *self.body.exprs.get(id.ix())? else { return None };
        self.body.paths.get(p.ix())?.lang
    }

    fn iterator_source(&self, callee: ExprId, arg: ExprId) -> Result<Option<ExprId>, Refusal> {
        let lang = self.expr_lang(callee);
        if lang == Some(blaze_typeck::LangItem::IntoIterIntoIter) {
            Ok(Some(arg))
        } else if lang == Some(blaze_typeck::LangItem::IteratorNext) {
            self.for_loop_iter_head(arg)
        } else {
            Ok(None)
        }
    }

    /// If `borrow` is `&mut iter` passed to a desugared `for`-loop's `Iterator::next(&mut iter)`
    /// where `iter` is bound uniquely by `match IntoIterator::into_iter(head) { iter => ... }`,
    /// never assigned anywhere, and mutably borrowed ONLY by `borrow`, returns `Some(head)`.
    fn for_loop_iter_head(&self, borrow: ExprId) -> Result<Option<ExprId>, Refusal> {
        let Expr::Ref { mutbl: Mutbl::Mut, operand } = self.expr(borrow)? else {
            return Ok(None);
        };
        let Expr::Local(iter_pat) = self.expr(operand)? else {
            return Ok(None);
        };
        let Some(w) = self.local_writes(iter_pat) else { return Ok(None) };
        if !w.assigns.is_empty() || w.compound || w.raw_or_out || w.borrows != 1 {
            return Ok(None);
        }
        let index = self.callable_index();
        let hits = index.row(iter_pat).matches;
        let Some(at) = hits.first(&index.matches)? else { return Ok(None) };
        let Some(&Expr::Match { scrutinee, .. }) = self.body.exprs.get(at) else { return Ok(None) };
        let Expr::Call { callee, args } = self.expr(scrutinee)? else { return Ok(None) };
        if self.expr_lang(callee) != Some(blaze_typeck::LangItem::IntoIterIntoIter) {
            return Ok(None);
        }
        let Some(&[head]) = Self::indexed_slice(self.body.expr_lists, args) else { return Ok(None) };
        Ok(hits.unique(at, &index.matches)?.then_some(head))
    }

    /// If `p` is bound in parameter `pi` of a closure expression `ce` passed as an argument to a
    /// known fn/method call `callee(..., ce, ...)` whose declared parameter type (or `Fn*` trait
    /// clause) directly gives parameter `pi`'s head type + regions, extracts the matching callable
    /// `(ty, slots)` from that parameter's head type.
    fn closure_param_callee_sig(
        &self,
        p: PatId,
        want: WantCallable,
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region])>, Refusal> {
        let index = self.callable_index();
        let Some((root, site)) = index.closure(p)? else { return Ok(None) };
        let Some(pi) = root.param else { return Ok(None) };
        let Expr::Closure { params, .. } = self.expr(root.init)? else { return Ok(None) };
        let Ok(arity) = usize::try_from(params.len) else { return self.refuse(Form::Bound, e) };
        let Some((call_expr, sig_idx)) = site.call else {
            if let Some(err) = index.call_error { return Err(err) }
            return Ok(None);
        };
        let Some((callee, _)) = self.callee_of(call_expr) else { return Ok(None) };
        let facts: &'b F = self.facts;
        let Ok(sig) = facts.sig(callee) else { return Ok(None) };
        let (Some(slots), Ok(declared)) = (sig.input(sig_idx), self.sig_declared(sig, sig_idx, e)) else { return Ok(None) };
        let Some((declared, slots, _)) = self.peel_callable_head(declared, slots, heads, true, e)? else { return Ok(None) };
        let extract_param = |kids: &[PTy], kids_slots: &'b [Region]| -> Result<Option<(PTy, &'b [Region])>, Refusal> {
            let mut rest = kids_slots;
            for (idx, &kid) in kids.iter().enumerate() {
                let Ok(kc) = crate::RegionTypes::count(heads, kid) else { return Ok(None) };
                if kc.len() > rest.len() { return Ok(None); }
                let (kslots, next) = rest.split_at(kc.len());
                rest = next;
                if idx == pi {
                    return self.extract_callable_from_head(kid, kslots, heads, want, e);
                }
            }
            Ok(None)
        };
        let mut found = None;
        match self.head_node(declared, e)? {
            PNode::Param(tp) => {
                let Ok(clauses) = facts.regions().clauses(callee) else { return Ok(None) };
                for cv in clauses.iter() {
                    let PNode::ExTrait(tr, list) = self.head_node(cv.col.ty(), e)? else { continue };
                    if !facts.is_fn_trait(tr) { continue }
                    let [me, tuple] = self.head_list(list, e)? else { continue };
                    if !matches!(self.head_node(*me, e)?, PNode::Param(q) if q == tp) { continue }
                    let PNode::Tuple(in_list) = self.head_node(*tuple, e)? else { continue };
                    if self.head_list(in_list, e)?.len() != arity { continue }
                    let Some(in_slots) = cv.col.child(1) else { continue };
                    if found.replace((in_list, in_slots)).is_some() { return Ok(None) }
                }
            }
            PNode::Dynamic(preds) => {
                let pred_list = self.head_list(preds, e)?;
                let Some(mut rest) = slots.get(1..) else { return Ok(None) };
                for &pred in pred_list {
                    let Ok(pc) = crate::RegionTypes::count(heads, pred) else { return Ok(None) };
                    if pc.len() > rest.len() { return Ok(None); }
                    let (pslots, next) = rest.split_at(pc.len());
                    rest = next;
                    let PNode::ExTrait(tr, al) = self.head_node(pred, e)? else { continue };
                    if !facts.is_fn_trait(tr) { continue }
                    let [tuple] = self.head_list(al, e)? else { continue };
                    let PNode::Tuple(in_list) = self.head_node(*tuple, e)? else { continue };
                    if self.head_list(in_list, e)?.len() != arity { continue }
                    let Ok(own) = crate::RegionTypes::own(heads, pred) else { return Ok(None) };
                    let Some(in_slots) = pslots.get(own.len()..) else { return Ok(None) };
                    if found.replace((in_list, in_slots)).is_some() { return Ok(None) }
                }
            }
            PNode::FnPtr(fn_list, _) => {
                let kids = self.head_list(fn_list, e)?;
                let Some((_, in_kids)) = kids.split_last() else { return Ok(None) };
                if in_kids.len() != arity { return Ok(None) }
                return extract_param(in_kids, slots);
            }
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::FnDef(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
            | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
            | PNode::Foreign(..) => return Ok(None),
        }
        let Some((in_list, in_slots)) = found else { return Ok(None) };
        extract_param(self.head_list(in_list, e)?, in_slots)
    }

    /// Follow the first type argument of a zero-lifetime wrapper, excluding
    /// allocator slots. Only references advance the origin offset. Parameters
    /// count the terminal inspection in their 16-step budget, fields do not.
    fn peel_callable_head<'s>(
        &self,
        mut ty: PTy,
        mut slots: &'s [Region],
        heads: &crate::Columns<'_>,
        accept_last: bool,
        e: ExprId,
    ) -> Result<Option<(PTy, &'s [Region], u32)>, Refusal> {
        let mut skip = 0;
        for _ in 0..16 {
            let node = self.head_node(ty, e)?;
            if let PNode::Ref(_, inner) = node {
                let Some(rest) = slots.get(1..) else { return Ok(None) };
                slots = rest;
                ty = inner;
                skip += 1;
            } else if let PNode::Adt(k, l) = node {
                if !self.facts.adt(k).map_or(false, |a| a.lifetimes == 0) {
                    return Ok(Some((ty, slots, skip)));
                }
                let list = self.head_list(l, e)?;
                let Some(&inner) = list.first() else { return Ok(None) };
                if list.len() > 2 {
                    return Ok(None);
                }
                let Ok(count) = crate::RegionTypes::count(heads, inner) else { return Ok(None) };
                let Some(inner_slots) = slots.get(..count.len()) else { return Ok(None) };
                slots = inner_slots;
                ty = inner;
            } else {
                return Ok(Some((ty, slots, skip)));
            }
        }
        Ok(accept_last.then_some((ty, slots, skip)))
    }

    /// Body-table callable, wrapper depth (structural path), and leading reference
    /// slots (origin offset). Zero-lifetime smart pointers add depth but no slots.
    fn peel_callable(&self, ty: TyD, e: ExprId) -> Result<Option<(PTy, u32, u32)>, Refusal> {
        let facts: &'b F = self.facts;
        let mut peel_skip = u32::from(ty.wrap.is_some());
        let mut t = ty.ty;
        for depth in 0..16 {
            let node = self.node(t, e)?;
            if let PNode::Ref(_, inner) = node {
                peel_skip += 1;
                t = inner;
            } else if let PNode::Adt(k, l) = node {
                if !facts.adt(k).map_or(false, |a| a.lifetimes == 0) {
                    return Ok(Some((t, depth, peel_skip)));
                }
                let list = self.list(l, e)?;
                let Some(&inner) = list.first() else { return Ok(None) };
                if list.len() > 2 {
                    return Ok(None);
                }
                t = inner;
            } else {
                return Ok(Some((t, depth, peel_skip)));
            }
        }
        // Opaque bounds also accept the type immediately after the last step.
        Ok(Some((t, 16, peel_skip)))
    }

    fn peel_body_dyn_depth(&self, t: PTy, e: ExprId) -> Result<Option<(PTy, u32)>, Refusal> {
        let Some((t, depth, _)) = self.peel_callable(TyD::of(t), e)? else { return Ok(None) };
        Ok((depth < 16 && matches!(self.node(t, e)?, PNode::Dynamic(_))).then_some((t, depth)))
    }

    fn peel_body_dyn(&self, t: PTy, e: ExprId) -> Result<Option<PTy>, Refusal> {
        Ok(self.peel_body_dyn_depth(t, e)?.map(|(d, _)| d))
    }

    fn peel_body_fn_ptr(&self, ty: TyD, e: ExprId) -> Result<Option<(PTy, u32)>, Refusal> {
        let Some((t, depth, skip)) = self.peel_callable(ty, e)? else { return Ok(None) };
        Ok((depth < 16 && matches!(self.node(t, e)?, PNode::FnPtr(..))).then_some((t, skip)))
    }

    /// If head-table type `ty` is a bare type parameter `Param(p)` (optionally under reference
    /// layers `&Param(p)`), returns `Some(p)`.
    fn head_bare_param(&self, mut ty: PTy, e: ExprId) -> Option<u32> {
        for _ in 0..8 {
            let node = self.head_node(ty, e).ok()?;
            if let PNode::Param(p) = node {
                return Some(p)
            } else if let PNode::Ref(_, inner) | PNode::OutRef(inner) = node {
                ty = inner
            } else {
                return None
            }
        }
        None
    }

    /// Normalizes a head-table associated type `<S as Tr>::Name` (`ty`, with `slots`) through
    /// its selected impl (or the body owner's enclosing trait impl) when the impl's self type
    /// matches `S` identically and every `Region::Param(p)` in the impl's associated type value
    /// maps to the same `Region::Param(p)` in `slots` (zero renumbering needed).
    fn normalize_head_alias_identity(
        &self,
        ty: PTy,
        slots: &'b [Region],
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Option<(PTy, &'b [Region])> {
        use crate::{Kids, RegionTypes};
        let PNode::Alias { trait_, name, .. } = self.head_node(ty, e).ok()? else { return None };
        let key_args = match heads.kids(ty) {
            Ok(Kids::List(args)) => Some(args),
            Ok(Kids::None | Kids::One(_) | Kids::ListThen(..)) | Err(_) => None,
        };
        let imp = self.sig_impl(heads, trait_, name, key_args).ok().flatten()?;
        let regions = self.facts.regions();
        let (self_col, trait_col) = regions.impl_header(imp).ok()?;
        let value = regions.impl_assoc(imp, name).ok()?;
        let params = regions.lifetime_params(imp).ok()?;
        let own = heads.own(ty).ok()?;
        let own_len = own.len();
        let trait_own: &[Region] = match trait_col {
            Some(tc) => tc.own(),
            None if own_len == 0 => &[],
            None => return None,
        };
        let tl = trait_own.len();
        if own_len != tl {
            return None;
        }
        let decl_trait_lts = slots.get(..tl)?;
        let after_own = slots.get(own_len..)?;
        let Kids::List(args) = heads.kids(ty).ok()? else { return None };
        let &self_ty = args.first()?;
        // Exact head-table `PTy` equality on `Self`: prevents `impl Tr for Wrap<u8>` from
        // matching `<Wrap<i32> as Tr>::VTable`.
        if self_col.ty() != self_ty {
            return None;
        }
        let self_n = heads.count(self_ty).ok()?;
        let decl_self = after_own.get(..self_n.len())?;
        if self_col.as_slice().len() != decl_self.len() {
            return None;
        }
        // Only parameters observed in the column need storage. The declared
        // count can be far larger than the number of occurrences.
        let mut map = blaze_own::BTreeMap::new_in(self.alloc);
        for (&r, &decl) in trait_own.iter().zip(decl_trait_lts.iter()).chain(self_col.as_slice().iter().zip(decl_self.iter())) {
            match r {
                Region::Static => {
                    if decl != Region::Static {
                        return None;
                    }
                }
                Region::Param(i) => {
                    if i >= params.count() || map.insert(i, decl).map_or(false, |prev| prev != decl) {
                        return None;
                    }
                }
                Region::Late { .. } => return None,
            }
        }
        for &r in value.as_slice() {
            if let Region::Param(i) = r {
                if map.get(&i).copied() != Some(Region::Param(i)) {
                    return None;
                }
            }
        }
        Some((value.ty(), value.as_slice()))
    }

    /// Applies pending `HeadProj` (tuple element or generic ADT type-parameter argument) to
    /// head-table container `(root, slots)`, peeling reference layers and identity-numbered
    /// enclosing-impl aliases along the way.
    fn narrow_head_by_proj(
        &self,
        mut ty: PTy,
        mut slots: &'b [Region],
        proj: HeadProj,
        heads: &crate::Columns<'_>,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region])>, Refusal> {
        use crate::RegionTypes;
        if proj == HeadProj::None {
            return Ok(Some((ty, slots)));
        }
        for _ in 0..8 {
            match self.head_node(ty, e)? {
                PNode::Ref(_, inner) | PNode::OutRef(inner) => {
                    let Some(rest) = slots.get(1..) else { return Ok(None) };
                    ty = inner;
                    slots = rest;
                }
                PNode::Ptr(_, inner) => {
                    ty = inner;
                }
                PNode::Alias { .. } => {
                    let Some((next_ty, next_slots)) = self.normalize_head_alias_identity(ty, slots, heads, e) else {
                        return Ok(None);
                    };
                    ty = next_ty;
                    slots = next_slots;
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Array(..)
                | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                | PNode::Foreign(..) => break,
            }
        }
        let node = self.head_node(ty, e)?;
        let target_idx = match proj {
            HeadProj::TupleElem(k) if matches!(node, PNode::Tuple(_)) => k,
            HeadProj::AdtArg { adt, param } if matches!(node, PNode::Adt(k, _) if k == adt) => param,
            HeadProj::None | HeadProj::TupleElem(_) | HeadProj::AdtArg { .. } => return Ok(None),
        };
        let Ok(own) = heads.own(ty) else { return Ok(None) };
        let Ok(kids) = heads.kids(ty) else { return Ok(None) };
        if target_idx >= kids.len() {
            return Ok(None);
        }
        let Some(mut rest) = slots.get(own.len()..) else { return Ok(None) };
        for k in 0..kids.len() {
            let Some(kid) = kids.get(k) else { return Ok(None) };
            let Ok(kc) = heads.count(kid) else { return Ok(None) };
            if kc.len() > rest.len() { return Ok(None); }
            let (kslots, next_rest) = rest.split_at(kc.len());
            if k == target_idx {
                return Ok(Some((kid, kslots)));
            }
            rest = next_rest;
        }
        Ok(None)
    }

    /// Narrows `(root, slots)` by `proj` (if any) and extracts the unique callable matching `want`.
    fn extract_projected_callable(
        &self,
        root: PTy,
        slots: &'b [Region],
        proj: HeadProj,
        heads: &crate::Columns<'_>,
        want: WantCallable,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region])>, Refusal> {
        let Some((ty, sl)) = self.narrow_head_by_proj(root, slots, proj, heads, e)? else {
            return Ok(None);
        };
        self.extract_callable_from_head(ty, sl, heads, want, e)
    }

    /// Extracts the unique head-table callable subtree matching `want` from `(root, slots)`.
    fn extract_callable_from_head(
        &self,
        root: PTy,
        slots: &'b [Region],
        heads: &crate::Columns<'_>,
        want: WantCallable,
        e: ExprId,
    ) -> Result<Option<(PTy, &'b [Region])>, Refusal> {
        let wanted = match want {
            WantCallable::Dyn(t) | WantCallable::FnPtr(t, _) => t,
        };
        let want_slots = self.npos(wanted, e)?;
        let node = self.node(wanted, e)?;
        let (want_kids, header) = match want {
            WantCallable::Dyn(_) => {
                let PNode::Dynamic(preds) = node else { return Ok(None) };
                (self.list(preds, e)?, None)
            }
            WantCallable::FnPtr(..) => {
                let PNode::FnPtr(list, hdr) = node else { return Ok(None) };
                (self.list(list, e)?, Some(hdr))
            }
        };
        let mut wanted_counts = ScratchVec::new_in(self.alloc);
        if header.is_some() {
            for &kid in want_kids {
                wanted_counts.push(self.npos(kid, e)?);
            }
        }
        // Walk the column in preorder. A container consumes only its own
        // slots. Count entire subtrees only when skipping a callable binder.
        let mut stack = TypeWalk::new(root, self.alloc, range_of(self.body, e));
        let mut rest = slots;
        let mut found: Option<(PTy, &'b [Region])> = None;
        while let Some(cur) = stack.pop() {
            let node = self.head_node(cur, e)?;
            if let PNode::FnPtr(list, hdr) = node {
                // Never descend into fn pointers: their binder can shift a nested duplicate.
                let Ok(count) = crate::RegionTypes::count(heads, cur) else { return Ok(None) };
                if count.len() > rest.len() { return self.refuse(Form::Malformed, e); }
                let (cur_slots, after) = rest.split_at(count.len());
                rest = after;
                if header != Some(hdr) || want_slots != count.get() {
                    continue;
                }
                let kids = self.head_list(list, e)?;
                if kids.len() != want_kids.len() {
                    continue;
                }
                let mut counts_ok = true;
                for (&hk, &expected) in kids.iter().zip(wanted_counts.iter()) {
                    let Ok(actual) = crate::RegionTypes::count(heads, hk) else { return Ok(None) };
                    if actual.get() != expected {
                        counts_ok = false;
                        break;
                    }
                }
                if counts_ok {
                    match found {
                        None => found = Some((cur, cur_slots)),
                        Some((_, prev)) if fn_ptr_slots_alpha_eq(prev, cur_slots, self.alloc) => {}
                        Some(_) => return self.refuse(Form::CalleeValueUnknown, e),
                    }
                }
                continue;
            }
            if let PNode::Dynamic(preds) = node {
                // A callable inside an object's predicates belongs to that
                // object's binder, even when the object itself does not match.
                let Ok(count) = crate::RegionTypes::count(heads, cur) else { return Ok(None) };
                if count.len() > rest.len() { return self.refuse(Form::Malformed, e); }
                let (cur_slots, after) = rest.split_at(count.len());
                rest = after;
                if header.is_none() && (!<R::Grain as grain::Grain>::SLOTS || count.get() == want_slots)
                    && self.dyn_preds_match(preds, want_kids, e)?
                {
                    match found {
                        None => found = Some((cur, cur_slots)),
                        Some((_, prev)) if prev == cur_slots => {}
                        Some(_) => return self.refuse(Form::CalleeValueUnknown, e),
                    }
                }
                continue;
            }
            let Ok(own) = crate::RegionTypes::own(heads, cur) else { return Ok(None) };
            let Ok(kids) = crate::RegionTypes::kids(heads, cur) else { return Ok(None) };
            let Some(after) = rest.get(own.len()..) else { return self.refuse(Form::Malformed, e) };
            rest = after;
            for k in (0..kids.len()).rev() {
                let Some(kid) = kids.get(k) else { return self.refuse(Form::Malformed, e) };
                stack.push(kid)?;
            }
        }
        if !rest.is_empty() {
            return self.refuse(Form::Malformed, e);
        }
        Ok(found)
    }

    /// Whether a head-table `Dynamic` predicate list `h_preds` has the same trait/projection/auto
    /// items (ignoring regions) as a body-table `Dynamic` predicate list `want_list`.
    fn dyn_preds_match(&self, h_preds: List, want_list: &[PTy], e: ExprId) -> Result<bool, Refusal> {
        let h_list = self.head_list(h_preds, e)?;
        if h_list.len() != want_list.len() {
            return Ok(false);
        }
        for (&hp, &wp) in h_list.iter().zip(want_list.iter()) {
            let pair = (self.head_node(hp, e)?, self.node(wp, e)?);
            let same = if let (PNode::ExAuto(ha), PNode::ExAuto(wa)) = pair {
                ha == wa
            } else if let (PNode::ExTrait(ht, ha), PNode::ExTrait(wt, wa)) = pair {
                ht == wt && self.head_list(ha, e)?.len() == self.list(wa, e)?.len()
            } else if let (PNode::ExProj { trait_: ht, name: hn, args: ha, .. }, PNode::ExProj { trait_: wt, name: wn, args: wa, .. }) = pair {
                ht == wt && hn == wn && self.head_list(ha, e)?.len() == self.list(wa, e)?.len()
            } else {
                false
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Peels `&`/`&mut`/`Box` off a field expression's base to find its `PNode::Adt` key.
    fn peel_field_adt(&self, base: ExprId, e: ExprId) -> Result<Option<ItemKey>, Refusal> {
        Ok(self.field_adt_args(base, e)?.map(|(adt, _)| adt))
    }

    fn field_adt_args(&self, base: ExprId, e: ExprId) -> Result<Option<(ItemKey, List)>, Refusal> {
        let facts: &'b F = self.facts;
        let mut bt = self.adjusted_ty(base)?;
        for _ in 0..16 {
            match self.node(bt, e)? {
                PNode::Ref(_, inner) => bt = inner,
                PNode::Adt(k, l) if facts.adt(k).map_or(false, |a| a.is_box) => {
                    let Some(&inner) = self.list(l, e)?.first() else { return Ok(None) };
                    bt = inner;
                }
                PNode::Adt(adt, args) => return Ok(Some((adt, args))),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(None),
            }
        }
        Ok(None)
    }

    /// Resolves a callable expression `c` whose whole region signature was recorded on a `let`
    /// type annotation (`let m: Box<dyn Fn(&mut Doc)> = ...; m(&mut doc)`) or single-type-arg
    /// method turbofish (`let cb = unsafe { &mut *arg.cast::<&mut dyn FnMut(&Frame) -> bool>() };
    /// cb(&cx)`) under `ClosureParamRegion::WRITTEN_CALLABLE`. Every input and output lifetime
    /// slot MUST be explicitly matched in the whole record (`Static` -> `Region::Static`,
    /// `Late(id)` -> shared `Region::Late`), refusing `Named`, `Elided`, `Inferred`, missing
    /// slots, unbound output slots, or stray unconsumed entries.
    fn call_through_written_callable(
        &mut self,
        c: ExprId,
        callee_val: Val,
        args: &[Val],
        dest: Place,
        dest_ty: TyD,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) {
            return Ok(false);
        }
        let param_slot = blaze_typeck::ClosureParamRegion::WRITTEN_CALLABLE;
        let has_record = |expr| !self.written_regions((expr, param_slot)).is_empty();
        let mut cur = c;
        let mut found_expr: Option<ExprId> = None;
        let mut visited_locals = blaze_own::BTreeSet::new_in(self.alloc);
        for _ in 0..24 {
            if has_record(cur) {
                found_expr = Some(cur);
                break;
            }
            match self.expr(cur)? {
                Expr::Paren(inner)
                | Expr::Unary { op: UnOp::Deref, operand: inner }
                | Expr::Ref { operand: inner, .. }
                | Expr::OutRef { operand: inner }
                | Expr::Cast { operand: inner, .. }
                | Expr::Block { tail: Some(inner), .. } => cur = inner,
                Expr::Local(p) => {
                    if !self.local_is_immutable(p) || !visited_locals.insert(p) {
                        break;
                    }
                    let index = self.callable_index();
                    let Hits { first: Some(at), second: None } = index.row(p).direct else { break };
                    let Some(root) = index.roots.get(at) else { break };
                    cur = root.init;
                }
                Expr::Missing | Expr::Lit(..) | Expr::Path(..) | Expr::Block { .. } | Expr::If { .. }
                | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Tuple { .. }
                | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..)
                | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. }
                | Expr::RawRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => break,
            }
        }
        let Some(we) = found_expr else { return Ok(false) };
        let facts: &'b F = self.facts;
        let mut kid_tys: ScratchVec<PTy, A> = ScratchVec::new_in(self.alloc);
        if let Some((fp_ty, _)) = self.peel_body_fn_ptr(callee_val.ty, e)? {
            let PNode::FnPtr(fn_list, _) = self.node(fp_ty, e)? else { return Ok(false) };
            let fn_kids = self.list(fn_list, e)?;
            if fn_kids.len() != args.len() + 1 {
                return Ok(false);
            }
            kid_tys.extend_from_slice(fn_kids);
        } else if let Some(dyn_ty) = self.peel_body_dyn(callee_val.ty.ty, e)? {
            let PNode::Dynamic(preds) = self.node(dyn_ty, e)? else { return Ok(false) };
            let mut in_kids: Option<&[PTy]> = None;
            let mut out_ty: Option<PTy> = None;
            let out_name = Name::of("Output");
            for &pred in self.list(preds, e)? {
                let node = self.node(pred, e)?;
                if let PNode::ExTrait(tr, al) = node {
                    if !facts.is_fn_trait(tr) { continue }
                    let [tup] = self.list(al, e)? else { return Ok(false) };
                    let PNode::Tuple(tk) = self.node(*tup, e)? else { return Ok(false) };
                    let ks = self.list(tk, e)?;
                    if ks.len() != args.len() || in_kids.is_some() {
                        return Ok(false);
                    }
                    in_kids = Some(ks);
                } else if let PNode::ExProj { trait_: tr, name, term, .. } = node {
                    if !facts.is_fn_trait(tr) || name != out_name { continue }
                    if out_ty.is_some() {
                        return Ok(false);
                    }
                    out_ty = Some(term);
                }
            }
            let Some(ks) = in_kids else { return Ok(false) };
            kid_tys.extend_from_slice(ks);
            if let Some(ot) = out_ty {
                kid_tys.push(ot);
            } else if self.npos_d(dest_ty, e)? != 0 {
                return Ok(false);
            }
        } else {
            return Ok(false);
        }
        self.call_written_slots((we, param_slot), &kid_tys, false, args, (dest, dest_ty), e)
    }

    /// Only a direct closure parameter may omit independent higher-ranked inputs.
    /// Both forms require every output lifetime to be static or bound by an input.
    fn call_written_slots(
        &mut self,
        record: (ExprId, u32),
        kid_tys: &[PTy],
        implicit_inputs: bool,
        args: &[Val],
        destination: (Place, TyD),
        e: ExprId,
    ) -> Result<bool, Refusal> {
        let (dest, dest_ty) = destination;
        let mut regions = ScratchVec::new_in(self.alloc);
        let mut ends = ScratchVec::new_in(self.alloc);
        if !self.written_callable_slots(record, kid_tys, args.len(), implicit_inputs, false, &mut regions, e)? {
            return Ok(false);
        }
        let mut end = 0u32;
        for (i, &kid) in kid_tys.iter().enumerate() {
            let n = self.npos(kid, e)?;
            let ty = if i == args.len() {
                dest_ty
            } else if let Some(arg) = args.get(i) {
                let Some(next) = end.checked_add(n) else { return Ok(false) };
                end = next;
                ends.push(end);
                arg.ty
            } else {
                return Ok(false);
            };
            if self.npos_d(ty, e)? != n {
                return Ok(false);
            }
        }
        let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
        self.call_laid(laid, &[], args, dest, dest_ty, e)
    }

    fn written_callable_slots(
        &self,
        record: (ExprId, u32),
        kid_tys: &[PTy],
        n_inputs: usize,
        implicit_inputs: bool,
        reifying: bool,
        regions: &mut ScratchVec<Region, A>,
        e: ExprId,
    ) -> Result<bool, Refusal> {
        use blaze_typeck::{ClosureParamRegion, WrittenRegion};

        let mut entries = blaze_own::BTreeMap::new_in(self.alloc);
        let rows = self.written_regions(record);
        let total_entries = rows.len();
        for r in rows {
            if !matches!(r.kind, WrittenRegion::Static | WrittenRegion::Late(_))
                && !(reifying && r.kind == WrittenRegion::Named)
            {
                return Ok(false);
            }
            // Refuse duplicate entries when their slot is visited, after earlier type checks.
            let key = (r.path, r.own);
            if entries.insert(key, Some(r.kind)).is_some() {
                entries.insert(key, None);
            }
        }
        let mut late_map = blaze_own::BTreeMap::new_in(self.alloc);
        let mut next_var = 0u32;
        let mut matched_entries = 0usize;
        let mut stack: ScratchVec<(PTy, u64), A> = ScratchVec::new_in(self.alloc);
        for (kid_idx, &kid_ty) in kid_tys.iter().enumerate() {
            let is_output = kid_idx == n_inputs;
            let Ok(kid_u32) = u32::try_from(kid_idx) else { return Ok(false) };
            let Some(kid_path) = ClosureParamRegion::push_step(ClosureParamRegion::ROOT, kid_u32) else {
                return Ok(false);
            };
            let start_len = regions.len();
            stack.clear();
            stack.push((kid_ty, kid_path));
            let mut steps = 0u32;
            while let Some((ty, path)) = stack.pop() {
                steps += 1;
                if steps > MOST_POSITIONS {
                    return Ok(false);
                }
                let mut emit_slot = |own: u32| -> bool {
                    // Each emitted slot can introduce at most one fresh variable.
                    if regions.len() - start_len >= crate::index32(MOST_POSITIONS) || next_var == u32::MAX {
                        return false;
                    }
                    let kind = match entries.get(&(path, own)) {
                        Some(Some(kind)) => Some(*kind),
                        Some(None) => return false,
                        None => None,
                    };
                    matched_entries += usize::from(kind.is_some());
                    let var = match kind {
                        Some(WrittenRegion::Static) => {
                            regions.push(Region::Static);
                            return true;
                        }
                        Some(WrittenRegion::Late(id)) => {
                            if let Some(&mapped) = late_map.get(&id) {
                                mapped
                            } else if is_output {
                                return false;
                            } else {
                                let mapped = next_var;
                                next_var += 1;
                                late_map.insert(id, mapped);
                                mapped
                            }
                        }
                        // The written record omits the enclosing lifetime's
                        // identity. At reification only, proving the stronger
                        // contract for an arbitrary input is sufficient.
                        Some(WrittenRegion::Named) if reifying && !is_output => {
                            let mapped = next_var;
                            next_var += 1;
                            mapped
                        }
                        None if implicit_inputs && !is_output => {
                            let mapped = next_var;
                            next_var += 1;
                            mapped
                        }
                        Some(WrittenRegion::Named | WrittenRegion::Elided(_) | WrittenRegion::Inferred) | None => return false,
                    };
                    regions.push(Region::Late { binder: 0, var });
                    true
                };
                let node = self.node(ty, e)?;
                match node {
                    PNode::Ref(_, inner) | PNode::Ptr(_, inner) | PNode::Slice(inner) | PNode::Array(inner, _) | PNode::Pat(inner, _) => {
                        if matches!(node, PNode::Ref(..)) && !emit_slot(0) {
                            return Ok(false);
                        }
                        let Some(next) = ClosureParamRegion::push_step(path, 0) else { return Ok(false) };
                        stack.push((inner, next));
                    }
                    PNode::Tuple(l) | PNode::Adt(_, l) => {
                        if let PNode::Adt(k, _) = node {
                            let Some(adt) = self.facts.adt(k) else { return Ok(false) };
                            for own in 0..adt.lifetimes {
                                if !emit_slot(own) {
                                    return Ok(false);
                                }
                            }
                        }
                        for (ci, &child) in self.list(l, e)?.iter().enumerate().rev() {
                            let Ok(ci_u32) = u32::try_from(ci) else { return Ok(false) };
                            let Some(next) = ClosureParamRegion::push_step(path, ci_u32) else { return Ok(false) };
                            stack.push((child, next));
                        }
                    }
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                    | PNode::Never | PNode::Param(_) | PNode::ConstValue { .. } | PNode::ConstParam(_)
                    | PNode::Infer | PNode::Error | PNode::FnDef(..) => {}
                    PNode::Record(..) | PNode::Union(_) | PNode::OutRef(_) | PNode::FnPtr(..)
                    | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(_) | PNode::ExTrait(..)
                    | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return Ok(false),
                }
            }
            let emitted = regions.len() - start_len;
            if usize::try_from(self.npos(kid_ty, e)?).ok() != Some(emitted) { return Ok(false) }
        }
        Ok(matched_entries == total_entries)
    }

    /// Resolves a callable expression `c` whose runtime target is a bounded tree of `FnDef` and
    /// `Closure` leaves (including direct `match`/`if`, `const { if ... }`, `Box::new(..)`,
    /// arrays/slices of tuples, `for`-loops, element-preserving iterator adapters, and directly
    /// reassigned `mut` fn-pointer locals): enforces the call contract of EVERY leaf, which is
    /// sound because the runtime target is one of them.
    fn call_through_fndef_local(&mut self, c: ExprId, args: &[Val], dest: Place, dest_ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) {
            return Ok(false);
        }
        let Ok(c_ty) = self.expr_ty(c) else { return Ok(false) };
        let c_fp = self.peel_body_fn_ptr(TyD::of(c_ty), c)?.map(|(fp, _)| fp);
        let is_dyn_fn = c_fp.is_none()
            && self.peel_body_dyn(c_ty, c)?.map_or(false, |d| {
                let Ok(PNode::Dynamic(l)) = self.node(d, c) else { return false };
                self.list(l, c)
                    .map_or(false, |ps| ps.iter().any(|&p| matches!(self.node(p, c), Ok(PNode::ExTrait(tr, _)) if self.facts.is_fn_trait(tr))))
            });
        if c_fp.is_none() && !is_dyn_fn {
            return Ok(false);
        }
        #[derive(Clone, Copy)]
        enum CallableLeaf {
            FnDef(ItemKey, List),
            Closure(u32),
        }
        let mut stack: ScratchVec<(ExprId, Option<u32>), A> = ScratchVec::new_in(self.alloc);
        let mut visited_locals = blaze_own::BTreeSet::new_in(self.alloc);
        let mut leaves: ScratchVec<CallableLeaf, A> = ScratchVec::new_in(self.alloc);
        stack.push((c, None));
        let mut steps = 0u32;
        while let Some((cur, tidx)) = stack.pop() {
            steps += 1;
            if steps > 256 {
                return Ok(false);
            }
            if let Ok(node) = self.expr_ty(cur).and_then(|ty| self.node(ty, cur)) {
                if matches!(node, PNode::Never) {
                    continue;
                }
                if tidx.is_none() {
                    if let PNode::FnDef(item, ty_args) = node {
                        leaves.push(CallableLeaf::FnDef(item, ty_args));
                        continue;
                    }
                    if let PNode::Closure { owner, ordinal, .. } = node {
                        if owner == self.body.owner {
                            leaves.push(CallableLeaf::Closure(ordinal));
                            continue;
                        }
                    }
                }
            }
            match self.expr(cur)? {
                Expr::Paren(inner)
                | Expr::Unary { op: UnOp::Deref, operand: inner }
                | Expr::Ref { operand: inner, .. }
                | Expr::Cast { operand: inner, .. }
                | Expr::Block { tail: Some(inner), .. }
                | Expr::ConstBlock { tail: Some(inner), .. } => stack.push((inner, tidx)),
                Expr::If { then, else_: Some(el), .. } => {
                    stack.push((el, tidx));
                    stack.push((then, tidx));
                }
                Expr::Match { arms, .. } => {
                    let Some(arm_list) = Self::indexed_slice(self.body.arms, arms) else { return self.refuse(Form::Malformed, e) };
                    if arm_list.is_empty() {
                        return Ok(false);
                    }
                    for arm in arm_list.iter().rev() {
                        stack.push((arm.body, tidx));
                    }
                }
                Expr::Array { elems } => {
                    let Some(es) = Self::indexed_slice(self.body.expr_lists, elems) else { return self.refuse(Form::Malformed, e) };
                    if es.is_empty() {
                        return Ok(false);
                    }
                    for &el in es.iter().rev() {
                        stack.push((el, tidx));
                    }
                }
                Expr::Tuple { elems } => {
                    let Some(es) = Self::indexed_slice(self.body.expr_lists, elems) else { return self.refuse(Form::Malformed, e) };
                    if let Some(k) = tidx {
                        let Some(&el) = usize::try_from(k).ok().and_then(|idx| es.get(idx)) else { return Ok(false) };
                        stack.push((el, None));
                    } else {
                        let Some(c_fp) = c_fp else { return Ok(false) };
                        let mut matched = false;
                        for &el in es.iter().rev() {
                            if matches!(self.adjusted_ty(el).and_then(|adj| self.peel_body_fn_ptr(TyD::of(adj), el)),
                                Ok(Some((el_fp, _))) if el_fp == c_fp)
                            {
                                stack.push((el, None));
                                matched = true;
                            }
                        }
                        if !matched {
                            return Ok(false);
                        }
                    }
                }
                Expr::TupleField { base, index } if tidx.is_none() => stack.push((base, Some(index))),
                Expr::Call { callee: call_callee, args: call_args } => {
                    let Some(actuals) = Self::indexed_slice(self.body.expr_lists, call_args) else { return self.refuse(Form::Malformed, e) };
                    if let &[only] = actuals {
                        if let Some(head) = self.iterator_source(call_callee, only)? {
                            stack.push((head, tidx));
                            continue;
                        }
                        // Unwrap zero-lifetime smart-pointer constructors (`Box::new(f)`,
                        // `Arc::new(f)`, `Rc::new(f)`) whose sole argument is a callable leaf.
                        if tidx.is_none() {
                            let Ok(PNode::Adt(k, l)) = self.expr_ty(cur).and_then(|ty| self.node(ty, cur)) else {
                                return Ok(false);
                            };
                            if self.facts.adt(k).map_or(false, |a| a.lifetimes == 0)
                                && self.list(l, cur).map_or(false, |al| !al.is_empty() && al.len() <= 2)
                                && matches!(
                                    self.expr_ty(only).and_then(|ty| self.node(ty, only)),
                                    Ok(PNode::FnDef(..) | PNode::Closure { .. } | PNode::FnPtr(..) | PNode::Dynamic(_))
                                )
                            {
                                stack.push((only, None));
                                continue;
                            }
                        }
                    }
                    return Ok(false);
                }
                Expr::MethodCall { receiver, name, .. } => {
                    let is_elem_preserving = name == Name::of("iter")
                        || name == Name::of("into_iter")
                        || name == Name::of("as_slice")
                        || name == Name::of("copied")
                        || name == Name::of("cloned")
                        || name == Name::of("rev")
                        || name == Name::of("skip")
                        || name == Name::of("take")
                        || name == Name::of("filter");
                    if !is_elem_preserving {
                        return Ok(false);
                    }
                    stack.push((receiver, tidx));
                }
                Expr::Local(q) => {
                    if !self.local_has_only_direct_assigns(q) || !visited_locals.insert(q) {
                        return Ok(false);
                    }
                    if let Some((init, pat_tidx)) = self.binding_tuple_init(q, true)? {
                        let next_tidx = match (tidx, pat_tidx) {
                            (Some(_), Some(_)) => return Ok(false),
                            (a, b) => a.or(b),
                        };
                        stack.push((init, next_tidx));
                        if let Some(w) = self.local_writes(q).filter(|w| !w.assigns.is_empty()) {
                            if next_tidx.is_some() {
                                return Ok(false);
                            }
                            for &rhs in w.assigns.iter() {
                                stack.push((rhs, None));
                            }
                        }
                    } else if self.in_nested {
                        let Some((recv, pat_tidx)) = self.closure_param_call_receiver_for_leaves(q)? else {
                            return Ok(false);
                        };
                        let next_tidx = match (tidx, pat_tidx) {
                            (Some(_), Some(_)) => return Ok(false),
                            (a, b) => a.or(b),
                        };
                        stack.push((recv, next_tidx));
                    } else {
                        return Ok(false);
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Path(..) | Expr::Block { .. } | Expr::If { .. }
                | Expr::Let { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::Field { .. } | Expr::TupleField { .. }
                | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
                | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. }
                | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(false),
            }
        }
        if leaves.is_empty() {
            return Ok(false);
        }
        // Validate every closure leaf before emitting any call constraints.
        let (ends, in_total) = self.call_arg_ends(args, e)?;
        let dlen = self.npos_d(dest_ty, e)?;
        let Some(total) = in_total.checked_add(dlen) else { return self.refuse(Form::Bound, e) };
        let Ok(total_slots) = usize::try_from(total) else { return Ok(false) };
        let Ok(in_n) = usize::try_from(in_total) else { return Ok(false) };
        let mut sslots: ScratchVec<crate::lower::closure::SigSlot, A> = ScratchVec::new_in(self.alloc);
        for &leaf in leaves.iter() {
            if let CallableLeaf::Closure(ordinal) = leaf {
                let Ok(row) = usize::try_from(ordinal) else { return Ok(false) };
                let Some(&ce) = self.ck.closures.column::<0>().get(row) else { return Ok(false) };
                let has_captures = self.ck.captures.column::<0>().binary_search(&ce).is_ok();
                if has_captures && !self.facts.closure_requirements(ce).is_empty() {
                    return Ok(false);
                }
                self.sig_slots(row, e, &mut sslots)?;
                if sslots.len() != total_slots {
                    return Ok(false);
                }
                if sslots.iter().any(|slot| matches!(slot, SigSlot::InnerBound(..))) {
                    return self.refuse(Form::CalleeValueUnknown, e);
                }
                // Refuse any closure leaf with owner-bound input slots (named enclosing lifetimes)
                // or unsatisfied owner-bound output requirements.
                for (i, slot) in sslots.iter().enumerate() {
                    if let SigSlot::Owner(_) = slot {
                        if i < in_n || has_captures || self.sig_needs(row, e)? {
                            return Ok(false);
                        }
                        break;
                    }
                }
            }
        }
        let out = self.info(dest);
        let mut regions: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        let mut late_map = blaze_own::BTreeMap::new_in(self.alloc);
        for &leaf in leaves.iter() {
            match leaf {
                CallableLeaf::FnDef(item, ty_args) => {
                    self.call_by_rule(&crate::lower::one_call::CallSite { e, vs: args, ins: &[], tp: dest, ty: dest_ty, out, callee: Some((item, ty_args)) })?;
                }
                CallableLeaf::Closure(ordinal) => {
                    let Ok(row) = usize::try_from(ordinal) else { return Ok(false) };
                    self.sig_slots(row, e, &mut sslots)?;
                    regions.clear();
                    late_map.clear();
                    let mut next_var = 0u32;
                    for &sl in sslots.iter() {
                        let r = match sl {
                            crate::lower::closure::SigSlot::Static => Region::Static,
                            crate::lower::closure::SigSlot::Late(Some(key)) => {
                                let var = *late_map.get_or_insert_with(&key, |k| {
                                    let v = next_var;
                                    next_var += 1;
                                    (*k, v)
                                });
                                Region::Late { binder: 0, var }
                            }
                            crate::lower::closure::SigSlot::InnerBound(..) => return self.refuse(Form::CalleeValueUnknown, e),
                            crate::lower::closure::SigSlot::Late(None)
                            | crate::lower::closure::SigSlot::Owner(_) => {
                                let var = next_var;
                                next_var += 1;
                                Region::Late { binder: 0, var }
                            }
                        };
                        regions.push(r);
                    }
                    let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
                    if !self.call_laid(laid, &[], args, dest, dest_ty, e)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// First method receiving the closure directly, with the tuple slot of `p` in its parameter.
    fn closure_param_call_receiver_for_leaves(&self, p: PatId) -> Result<Option<(ExprId, Option<u32>)>, Refusal> {
        let index = self.callable_index();
        let Some((root, site)) = index.closure(p)? else { return Ok(None) };
        let Some(receiver) = site.receiver else { return Ok(None) };
        Ok(Some((receiver, root.slot(index.row(p).closure_slot)?)))
    }

    /// Projection visits tuple children in source order, while membership visits
    /// them in reverse stack order. Keep their first errors independent.
    fn tuple_slots(&self, mut p: PatId, todo: &mut ScratchVec<PatId, A>, mut put: impl FnMut(PatId, u32)) -> Result<(), Refusal> {
        for _ in 0..16 {
            put(p, u32::MAX);
            if let Some(&Pat::Ref { inner, .. }) = self.body.pats.get(p.ix()) {
                p = inner;
            } else if let Some(&Pat::TupleStruct { elems, .. }) = self.body.pats.get(p.ix()) {
                let Some(&[only]) = Self::indexed_slice(self.body.pat_lists, elems) else { break };
                p = only;
            } else {
                if let Some(&Pat::Tuple { elems, rest }) = self.body.pats.get(p.ix()) {
                    let Some(ps) = Self::indexed_slice(self.body.pat_lists, elems) else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    // In `(.., f)` the written index is zero, but the callable
                    // comes from the last field of the matched tuple.
                    let arity = if let Some(at) = rest {
                        let Ok(PNode::Tuple(list)) = self.tys.node(self.pattern_type(p)?) else {
                            return self.refuse_pat(Form::Malformed, p);
                        };
                        if at > elems.len || elems.len > list.len {
                            return self.refuse_pat(Form::Malformed, p);
                        }
                        crate::index32(list.len)
                    } else {
                        ps.len()
                    };
                    for (k, &elem) in ps.iter().enumerate() {
                        let Some(index) = field_index(k, ps.len(), arity, rest) else {
                            return self.refuse_pat(Form::Malformed, p);
                        };
                        self.walk_pat(elem, todo, |q| { put(q, index); false })?;
                    }
                }
                break;
            }
        }
        Ok(())
    }

    /// Calls a fn-pointer or `dyn Fn*` parameter of an enclosing closure (e.g.
    /// `|edit: fn(&mut Tx)| edit(&mut tx)`, `|pick: fn(&Pair) -> &Item| pick(it)`,
    /// `|make: fn(&mut Builder<Alloc<'static>, Full>, Value) -> Value| make(b, v)`, or
    /// `|draw: &dyn Fn(&mut Pen<'_, '_>)| draw(pen)`).
    ///
    /// For a direct `fn(...)` parameter, walks each input and return type in DFS order aligned
    /// with `BodyView::closure_param_regions`, reconstructing `'static` (`Region::Static`),
    /// shared late-bound lifetimes (`WrittenRegion::Late(var)` -> shared `Region::Late`), and
    /// independent higher-ranked input lifetimes, while refusing `WrittenRegion::Named`, stray
    /// `WrittenRegion::Elided`, unvisited entries, and unbound output lifetime slots.
    fn call_through_closure_fn_ptr_param(&mut self, c: ExprId, args: &[Val], dest: Place, dest_ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        let Expr::Local(p) = self.expr(c)? else { return Ok(false) };
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) {
            return Ok(false);
        }
        let Ok(c_ty) = self.expr_ty(c) else { return Ok(false) };
        let facts: &'b F = self.facts;
        let Some((ce, pi)) = self.written_closure_param(p) else { return Ok(false) };

        // Direct `fn(...) -> ...` closure parameter: reconstruct exact `Region::Static`, shared
        // `Region::Late`, and independent higher-ranked input slots across both inputs and output.
        if let Ok(PNode::FnPtr(fn_list, _)) = self.node(c_ty, c) {
            let fn_kids = self.list(fn_list, e)?;
            if fn_kids.len() != args.len() + 1 {
                return Ok(false);
            }
            return self.call_written_slots((ce, pi), fn_kids, true, args, (dest, dest_ty), e);
        }

        // Wrapped `&fn(...)` or `&dyn Fn(...)` with zero output lifetime slots.
        if self.npos_d(dest_ty, e)? != 0 {
            return Ok(false);
        }
        let mut dyn_wrapper_depth: Option<u32> = None;
        let callable_arity_ok = if let Some((fp_ty, _)) = self.peel_body_fn_ptr(TyD::of(c_ty), e)? {
            let PNode::FnPtr(fn_list, _) = self.node(fp_ty, c)? else { return Ok(false) };
            self.list(fn_list, e)?.len() == args.len() + 1
        } else if let Some((dyn_ty, depth)) = self.peel_body_dyn_depth(c_ty, e)? {
            let PNode::Dynamic(preds) = self.node(dyn_ty, c)? else { return Ok(false) };
            let mut matched = false;
            for &pred in self.list(preds, e)? {
                let PNode::ExTrait(tr, al) = self.node(pred, e)? else { continue };
                if !facts.is_fn_trait(tr) { continue }
                let [tup] = self.list(al, e)? else { continue };
                let PNode::Tuple(tk) = self.node(*tup, e)? else { continue };
                if self.list(tk, e)?.len() == args.len() {
                    matched = true;
                    break;
                }
            }
            if matched {
                dyn_wrapper_depth = Some(depth);
            }
            matched
        } else {
            false
        };
        if !callable_arity_ok {
            return Ok(false);
        }
        // If any explicit `'static`, named lifetime, or non-wrapper shared elided lifetime was
        // written on this callable param, do not assume all input lifetimes are independent
        // higher-ranked binders.
        // Exception: `&dyn Fn(...)` (and nested `&`/`&mut`/smart-ptr wrappers around `dyn Fn(...)`)
        // ties the outer reference's elided lifetime to the `dyn` object's default `+ '_` bound
        // via `WrittenRegion::Elided(id)` at `own == 0` along the wrapper chain (`ROOT`..=`depth`).
        // Those entries constrain only the trait object's borrow/capture lifetime (checked by
        // evaluating `c`), never the `Fn` trait's higher-ranked input lifetimes.
        let is_dyn_wrapper_elided = |r: &blaze_typeck::ClosureParamRegion| -> bool {
            let Some(max_depth) = dyn_wrapper_depth else { return false };
            if !matches!(r.kind, blaze_typeck::WrittenRegion::Elided(_)) || r.own != 0 {
                return false;
            }
            let mut cur = blaze_typeck::ClosureParamRegion::ROOT;
            for d in 0..=max_depth {
                if r.path == cur {
                    return true;
                }
                if d < max_depth {
                    let Some(next) = blaze_typeck::ClosureParamRegion::push_step(cur, 0) else {
                        return false;
                    };
                    cur = next;
                }
            }
            false
        };
        if self.written_regions((ce, pi)).iter().any(|r| !is_dyn_wrapper_elided(r)) {
            return Ok(false);
        }
        let (ends, at) = self.call_arg_ends(args, e)?;
        let mut regions: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        for k in 0..at {
            regions.push(Region::Late { binder: 0, var: k });
        }
        let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
        self.call_laid(laid, &[], args, dest, dest_ty, e)
    }

    /// Calls a fn pointer loaded from a struct field (`(self.cb)(args)`, or extracted via a
    /// pattern like `let Some(dup) = self.duplicator; dup(x)`), reading the field's declared
    /// regions from `Facts::regions().field(...)` (or `Facts::field_regions(...)`).
    fn call_through_field_fn_ptr(&mut self, c: ExprId, callee_val: Val, args: &[Val], dest: Place, dest_ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if dest_ty.wrap.is_some() || args.iter().any(|v| v.ty.wrap.is_some()) || callee_val.ty.wrap.is_some() {
            return Ok(false);
        }
        let PNode::FnPtr(list, _) = self.node(callee_val.ty.ty, e)? else {
            return Ok(false);
        };
        if self.list(list, e)?.len() != args.len() + 1 {
            return Ok(false);
        }
        let facts: &'b F = self.facts;
        let expr = self.expr(c)?;
        let (adt, variant, field_idx, adt_args) = if let Expr::Local(p) = expr {
            let Some(&(adt, variant, field_idx)) = self.local_fn_field.get(&p) else {
                return Ok(false);
            };
            if !self.local_is_immutable(p) {
                return Ok(false);
            }
            (adt, variant, field_idx, None)
        } else {
            let (base, field_idx) = if let Expr::Field { base, .. } = expr {
                let Some(fi) = self.field_of(c) else { return Ok(false) };
                (base, fi)
            } else if let Expr::TupleField { base, index } = expr {
                (base, index)
            } else {
                return Ok(false);
            };
            let Some((adt, adt_args)) = self.field_adt_args(base, e)? else { return Ok(false) };
            (adt, 0u32, field_idx, Some(adt_args))
        };
        let place_info = match callee_val.at {
            At::Place(p) => Some(self.info(p)),
            At::Const => None,
        };
        let (ends, at) = self.call_arg_ends(args, e)?;
        let dlen = self.npos_d(dest_ty, e)?;
        // Preferred path: read the field's declared region column directly from `Facts::regions()`
        // (peeling `&`/`&mut` and zero-lifetime wrappers like `Option<fn(..)>` / `Box<fn(..)>`).
        if let Ok(col) = facts.regions().field(adt, variant, field_idx) {
            let arity = crate::lower::one_call::FactsArity { facts };
            let heads = crate::Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
            if let Some((declared, slots, _)) = self.peel_callable_head(col.ty(), col.as_slice(), &heads, true, e)?
            {
                if let PNode::FnPtr(fn_list, _) = self.head_node(declared, e)? {
                    let fn_kids = self.head_list(fn_list, e)?;
                    let exact = place_info.filter(|pi| crate::index32(pi.len) == slots.len());
                    let Some(total) = at.checked_add(dlen) else { return self.refuse(Form::Bound, e) };
                    if fn_kids.len() == args.len() + 1 && slots.len() == crate::index32(total)
                        && Self::fn_ptr_counts(&heads, fn_kids, &ends, dlen)
                    {
                        if let Some(seed) = self.fn_ptr_seed(slots, exact, 0, false) {
                            let laid = Laid { regions: slots, ends: &ends, bounds: &[] };
                            if self.call_laid(laid, &seed, args, dest, dest_ty, e)? {
                                return Ok(true);
                            }
                        }
                    }
                }
            }
        }
        let Some(fregs) = facts.field_regions(adt, variant, field_idx) else {
            return Ok(false);
        };
        let mut regions: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        let mut seed: ScratchVec<(Region, Origin), A> = ScratchVec::new_in(self.alloc);
        let mut seen = blaze_own::BTreeSet::new_in(self.alloc);
        for &fr in fregs.iter() {
            match fr {
                FieldRegion::Static => {
                    regions.push(Region::Static);
                }
                FieldRegion::Bound(k) => {
                    regions.push(Region::Late { binder: 0, var: k });
                }
                FieldRegion::Lifetime(i) => {
                    let Some(pi) = place_info else { return Ok(false) };
                    if !pi.exact || regions.len() >= crate::index32(pi.len) {
                        return Ok(false);
                    }
                    let Some(idx) = crate::index32(pi.start).checked_add(regions.len()) else { return self.refuse(Form::Bound, e) };
                    let Some(&orig) = self.origs.get(idx) else { return self.refuse(Form::Malformed, e) };
                    let r = Region::Param(i);
                    if seen.insert(r) {
                        seed.push((r, orig));
                    }
                    regions.push(r);
                }
                FieldRegion::Arg(arg_i) => {
                    let Some(al) = adt_args else { return Ok(false) };
                    let Some(&arg_ty) = self.list(al, e)?.get(crate::index32(arg_i)) else { return Ok(false) };
                    if self.npos(arg_ty, e)? != 0 {
                        return Ok(false);
                    }
                }
            }
        }
        if crate::index32(at) > regions.len() {
            return Ok(false);
        }
        let laid = Laid { regions: &regions, ends: &ends, bounds: &[] };
        self.call_laid(laid, &seed, args, dest, dest_ty, e)
    }

    fn break_done(&mut self, e: ExprId, has: bool) -> Result<(), Refusal> {
        let target = if let Expr::Break { target, .. } = self.expr(e)? {
            target
        } else {
            return self.refuse(Form::Malformed, e)
        };
        let tg = match self.targets.get(&target) {
            Some(t) => *t,
            None => return self.refuse(Form::BreakTarget, e),
        };
        if has {
            let v = self.pop(e)?;
            if let Some(d) = tg.dest {
                let Some(&dt) = self.local_ty.get(crate::index32(d.0)) else { return self.refuse(Form::Malformed, e) };
                let dp = self.place_of(d);
                self.assign_val(dp, dt, v, e)?;
            } else if !self.is_unit_or_never(v.ty.ty, e)? {
                let d = self.temp(v.ty, e)?;
                let dp = self.place_of(d);
                self.assign_val(dp, v.ty, v, e)?;
            }
        }
        self.exit_drops(tg.scopes, tg.temps, e)?;
        self.goto_with_envs(tg.exit, self.span(e));
        self.fresh();
        let ty = TyD::of(self.expr_ty(e)?);
        self.vals.push(Val { at: At::Const, ty });
        Ok(())
    }

    /// Whether the `if` condition `e` is pattern-matching: a `let`, or a `&&` chain holding one
    /// (through parentheses), as `branch` lowers it. Bounded by the chain's length (rule 18).
    fn cond_has_let(&self, e: ExprId) -> Result<bool, Refusal> {
        let mut stack: ScratchVec<ExprId, A> = ScratchVec::new_in(self.alloc);
        stack.push(e);
        let mut steps = 0u32;
        while let Some(x) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            match self.expr(x)? {
                Expr::Let { .. } => return Ok(true),
                Expr::Paren(i) => stack.push(i),
                Expr::Binary { op: BinOp::And, lhs, rhs } => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                | Expr::If { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. }
                | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
            }
        }
        Ok(false)
    }

    /// A condition as control flow: `&&`, `||` and `!` by their short circuit, `let` as a match
    /// of one pattern, anything else a switch on its value.
    fn branch(&mut self, e: ExprId, t: Block, f: Block) -> Result<(), Refusal> {
        match self.expr(e)? {
            Expr::Paren(i) => self.tasks.push(Task::Branch(i, t, f)),
            Expr::Binary { op: BinOp::And, lhs, rhs } => {
                let mid = self.b.block();
                self.tasks.push(Task::Branch(rhs, t, f));
                self.tasks.push(Task::Start(mid));
                self.tasks.push(Task::Branch(lhs, mid, f));
            }
            Expr::Binary { op: BinOp::Or, lhs, rhs } => {
                let mid = self.b.block();
                self.tasks.push(Task::Branch(rhs, t, f));
                self.tasks.push(Task::Start(mid));
                self.tasks.push(Task::Branch(lhs, t, mid));
            }
            Expr::Unary { op: UnOp::Not, operand } if self.adjust_rows(e).0 == self.adjust_rows(e).1 && self.callee_of(e).is_none() => {
                self.tasks.push(Task::Branch(operand, f, t));
            }
            Expr::Let { pat, init } => {
                self.tasks.push(Task::LetBranch(pat, init, t, f));
                self.tasks.push(Task::Eval(init, false));
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. } | Expr::If { .. }
            | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
            | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. }
            | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. }
            | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
            | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
            | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..)
            | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. }
            | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {
                // Every non-`let` boolean operand in an `if`/`while` condition, `match` guard, or
                // lazy `&&`/`||` is its own temporary scope (the Reference, "Temporary scopes"):
                // drop its temporaries in `Task::BranchOn` before entering either outgoing edge,
                // while `Expr::Let` scrutinee temporaries remain in the enclosing (`IfThenRescope`
                // or statement) scope.
                self.tasks.push(Task::BranchOn(e, t, f));
                self.tasks.push(Task::Eval(e, false));
                self.tasks.push(Task::OpenTemps);
            }
        }
        Ok(())
    }

    fn body_rows<'a, T>(&self, rows: &'a [T], list: List, e: ExprId) -> Result<&'a [T], Refusal> {
        match Self::indexed_slice(rows, list) {
            Some(slice) => Ok(slice),
            None => self.refuse(Form::Malformed, e),
        }
    }

    fn payload_evidence(&self, member: PTy, p: PatId, pattern: Pat, e: ExprId) -> Result<PayloadEvidence, Refusal> {
        use blaze_typeck::Lit;

        let mut node = self.node(member, e)?;
        let referenced = matches!(node, PNode::Ref(..));
        let mut fuel = MOST_POSITIONS;
        while let PNode::Ref(_, inner) = node {
            let Some(left) = fuel.checked_sub(1) else { return self.refuse_pat(Form::Bound, p) };
            fuel = left;
            node = self.node(inner, e)?;
        }
        if let (true, Pat::Lit(Lit::ByteStr(n))) = (referenced, pattern) {
            if let PNode::Array(_, len) = node {
                if n == 0 && matches!(self.node(len, e)?, PNode::ConstValue { bits: 0, .. }) {
                    return Ok(PayloadEvidence::Full);
                }
            }
            return Ok(PayloadEvidence::Empty);
        }
        if let (PNode::Bool, Pat::Lit(Lit::Bool(value))) = (node, pattern) {
            let rank = u128::from(value);
            return Ok(PayloadEvidence::Interval { lo: rank, hi: rank, last: 1 });
        }

        let (last, sign) = if matches!(node, PNode::Char) {
            (0x10ffff - 0x800, 0)
        } else {
            let (width, signed) = if let PNode::Int(kind) = node {
                (kind.bit_width(0), true)
            } else if let PNode::Uint(kind) = node {
                (kind.bit_width(0), false)
            } else if matches!(pattern, Pat::Lit(_) | Pat::NegLit(_))
                && (matches!(node, PNode::Str | PNode::Float(_))
                    || (referenced && matches!(pattern, Pat::Lit(Lit::Str | Lit::CStr))))
            {
                return Ok(PayloadEvidence::Empty);
            } else {
                return Ok(PayloadEvidence::Unknown);
            };
            // Without a target width, typeck counts only the wildcard range `..`
            // toward coverage of usize and isize.
            if width == 0 {
                return Ok(if matches!(pattern, Pat::Range { lo: None, hi: None, .. }) {
                    PayloadEvidence::Full
                } else {
                    PayloadEvidence::Empty
                });
            }
            if width > 128 {
                return self.refuse_pat(Form::Malformed, p);
            }
            (u128::MAX >> (128 - width), if signed { 1u128 << (width - 1) } else { 0 })
        };
        let rank = |id: PatId| -> Result<Option<u128>, Refusal> {
            let lit = self.pattern(id)?;
            if !matches!(lit, Pat::Lit(Lit::Char | Lit::Int(_)) | Pat::NegLit(Lit::Int(_))) {
                return Ok(None);
            }
            // Pattern magnitudes occupy the high half of BodyView's integer column.
            let Some(key) = (1u32 << 31).checked_add(id.0) else { return self.refuse_pat(Form::Bound, id) };
            let rows = self.body.call_arg_ints;
            let Ok(i) = rows.binary_search_by_key(&ExprId(key), |&(key, _)| key) else {
                if matches!(pattern, Pat::Range { .. }) {
                    return self.refuse_pat(Form::Malformed, id);
                }
                return Ok(None);
            };
            let Some(&(_, n)) = rows.get(i) else { return self.refuse_pat(Form::Malformed, id) };
            let value = if matches!(node, PNode::Char) {
                // Dense character ranks make U+E000 adjacent to U+D7FF.
                if !matches!(lit, Pat::Lit(Lit::Char)) {
                    return self.refuse_pat(Form::Malformed, id);
                }
                match n {
                    0..=0xd7ff => Some(n),
                    0xe000..=0x10ffff => Some(n - 0x800),
                    _ => None,
                }
            } else if matches!(lit, Pat::NegLit(_)) {
                sign.checked_sub(n).filter(|_| sign != 0)
            } else if matches!(lit, Pat::Lit(Lit::Int(_))) {
                sign.checked_add(n).filter(|&value| value <= last)
            } else {
                None
            };
            let Some(value) = value else { return self.refuse_pat(Form::Malformed, id) };
            Ok(Some(value))
        };

        if let Pat::Range { lo, hi, inclusive } = pattern {
            let start = match lo { Some(id) => rank(id)?, None => Some(0) };
            let end = match hi { Some(id) => rank(id)?, None => Some(last) };
            let (Some(lo), Some(end)) = (start, end) else { return Ok(PayloadEvidence::Unknown) };
            let exclusive = hi.is_some() && !inclusive;
            if end < lo || (exclusive && end == lo) {
                return Ok(PayloadEvidence::Empty);
            }
            Ok(PayloadEvidence::Interval { lo, hi: if exclusive { end - 1 } else { end }, last })
        } else if let Some(value) = rank(p)? {
            Ok(PayloadEvidence::Interval { lo: value, hi: value, last })
        } else {
            // A literal without a magnitude provides no evidence of exhaustion.
            Ok(PayloadEvidence::Empty)
        }
    }

    fn match_dispatch(&mut self, e: ExprId, dest: Option<Local>) -> Result<(), Refusal> {
        use blaze_typeck::UnionPat;

        let v = self.pop(e)?;
        let p = self.as_place(v, e)?;
        let arms = if let Expr::Match { arms, .. } = self.expr(e)? {
            arms
        } else {
            return self.refuse(Form::Malformed, e)
        };
        let arms = self.body_rows(self.body.arms, arms, e)?;
        let ty = TyD::of(self.expr_ty(e)?);
        if arms.is_empty() {
            self.b.stmt(StmtKind::Unreachable, self.span(e));
            self.fresh();
            self.vals.push(Val { at: At::Const, ty });
            return Ok(());
        }
        // Check original tags in source order before scheduling the arms in reverse.
        // Only the payload matrix can decide coverage for more complex patterns.
        if !self.ck.union_pats.is_empty()
            && arms.iter().any(|arm| matches!(self.ck.union_pat_of(arm.pat), Some(UnionPat::Residual)))
        {
            let mut source = v.ty;
            let mut fuel = MOST_POSITIONS;
            while let Some((_, inner)) = self.pattern_ref(source)? {
                let Some(left) = fuel.checked_sub(1) else { return self.refuse(Form::Bound, e) };
                fuel = left;
                source = inner;
            }
            let PNode::Union(original) = self.node(source.ty, e)? else { return self.refuse(Form::Malformed, e) };
            use blaze_own::{DropWith, Erased, LinearGuard, cap};
            #[derive(Clone, Copy)]
            enum Coverage {
                Union(PTy),
                Payload { tag: u32, member: PTy },
            }
            // Absent keys and partial scalar sets both require a residual member.
            let mut required_tags = crate::index32(original.len);
            let mut coverage = BTreeMap::<u32, PayloadCoverage<A>, A>::new_in(self.alloc);
            let erased = Erased::new(self.alloc);
            let cap = erased.handle();
            let mut pending = LinearGuard::new(cap::Vec::new(), move |rows: cap::Vec<(PatId, Coverage)>| {
                rows.drop_with(cap)
            });
            let push = |this: &Self, work: &mut cap::Vec<(PatId, Coverage)>, p, state| {
                let result = with alloc = cap { work.try_push((p, state)) };
                result.map_err(|err| Refusal::failure(
                    this.body.owner, this.pat_range(p), LowerCause::UnionTags { source: source.ty, cause: err.why },
                ))
            };
            for arm in arms {
                let pat = arm.pat;
                let kind = self.ck.union_pat_of(pat);
                if let Some(UnionPat::Residual) = kind {
                    let PNode::Union(rest) = self.node(self.pattern_type(pat)?, e)? else {
                        return self.refuse_pat(Form::Malformed, pat);
                    };
                    if rest.len < 2 || rest.len >= original.len {
                        return self.refuse_pat(Form::Malformed, pat);
                    }
                    // bind_walk checks strict tag order, so counting required tags
                    // proves their presence without rescanning the original union.
                    let mut required = Some(required_tags);
                    for &member in self.list(rest, e)? {
                        let tag = self.original_union_tag(source.ty, member, pat)?;
                        match coverage.get(&tag).map(|row| row.state) {
                            Some(TagCoverage::Consumed) => return self.refuse_pat(Form::Malformed, pat),
                            Some(TagCoverage::MaybeConsumed) => {}
                            None | Some(TagCoverage::Required) => required = required.and_then(|n| n.checked_sub(1)),
                        }
                    }
                    if required != Some(0) {
                        return self.refuse_pat(Form::Malformed, pat);
                    }
                }
                if arm.guard.is_none() {
                    // Carry the original tag through @ and | across unguarded arms.
                    let mut remaining = self.body.pats.len();
                    push(self, &mut pending, pat, Coverage::Union(source.ty))?;
                    while let Some((p, state)) = pending.pop() {
                        let Some(left) = remaining.checked_sub(1) else { return self.refuse_pat(Form::Bound, p) };
                        remaining = left;
                        let pattern = self.pattern(p)?;
                        let union = self.ck.union_pat_of(p);
                        if let (None, Pat::Or { alts }) = (union, pattern) {
                            let alternatives = self.body_rows(self.body.pat_lists, alts, e)?;
                            if alternatives.len() > remaining.saturating_sub(pending.len()) {
                                return self.refuse_pat(Form::Bound, p);
                            }
                            for &alt in alternatives {
                                push(self, &mut pending, alt, state)?;
                            }
                            continue;
                        }
                        let (state, sub, irrefutable) = if let (
                            Coverage::Union(_), Some(UnionPat::Residual), Pat::Bind { sub: Some(inner), .. },
                        ) = (state, union, pattern)
                        {
                            // A nested variant indexes this remainder, even through another @ or |.
                            (Coverage::Union(self.pattern_type(p)?), Some(inner), false)
                        } else if let (Coverage::Union(current), Some(UnionPat::Variant(v)), Pat::Bind { sub, .. }) =
                            (state, union, pattern)
                        {
                            let original = (current != source.ty).then_some(source.ty);
                            let (member, tag) = self.union_variant(TyD::of(current), original, v, p)?;
                            (Coverage::Payload { tag, member }, sub, sub.is_none())
                        } else if let (Coverage::Payload { tag, member }, None, Pat::Ref { inner, .. }) =
                            (state, union, pattern)
                        {
                            let PNode::Ref(_, referent) = self.node(member, e)? else {
                                return self.refuse_pat(Form::Malformed, p);
                            };
                            (Coverage::Payload { tag, member: referent }, Some(inner), false)
                        } else if let (None, Pat::Bind { ty, sub, .. }) = (union, pattern) {
                            // As in typeck's peel_payload, a typed binding can
                            // discriminate a union, but only aliases a scalar.
                            if ty.is_none() || matches!(state, Coverage::Payload { member, .. }
                                if !matches!(self.node(member, e)?, PNode::Union(_)))
                            {
                                (state, sub, sub.is_none())
                            } else {
                                (state, None, false)
                            }
                        } else {
                            (state, None, matches!((union, pattern), (None, Pat::Wild)))
                        };
                        if let Some(inner) = sub {
                            push(self, &mut pending, inner, state)?;
                        } else if let Coverage::Payload { tag, member } = state {
                            use blaze_own::btree::Entry;
                            let range = self.pat_range(p);
                            let failed = |cause| Refusal::failure(
                                self.body.owner, range, LowerCause::UnionTags { source: source.ty, cause },
                            );
                            let row = match coverage.entry(tag) {
                                Entry::Occupied(entry) => entry.into_mut(),
                                Entry::Vacant(entry) => entry.try_insert(PayloadCoverage {
                                    state: TagCoverage::Required,
                                    bits: [0; 4],
                                    intervals: Vec::new_in(self.alloc),
                                }).map_err(|err| failed(err.why))?,
                            };
                            if matches!(row.state, TagCoverage::Consumed) {
                                continue;
                            }
                            let evidence = if irrefutable {
                                PayloadEvidence::Full
                            } else if union.is_none() && matches!(pattern, Pat::Lit(_) | Pat::NegLit(_) | Pat::Range { .. }) {
                                self.payload_evidence(member, p, pattern, e)?
                            } else {
                                PayloadEvidence::Unknown
                            };
                            let required = matches!(row.state, TagCoverage::Required);
                            row.record(evidence, self.body.pats.len(), range, failed)?;
                            if required && !matches!(row.state, TagCoverage::Required) {
                                let Some(left) = required_tags.checked_sub(1) else {
                                    return self.refuse_pat(Form::Malformed, p);
                                };
                                required_tags = left;
                            }
                        }
                    }
                }
            }
        }
        let mut binds: ScratchVec<Block, A> = ScratchVec::new_in(self.alloc);
        for _ in arms {
            binds.push(self.b.block());
        }
        let join = self.b.block();
        let unreachable = self.b.block();
        let switch = self.switch_with_envs(p, &binds, self.span(e));
        if let Some(h) = self.lin.as_mut() {
            h.match_arms(switch, e);
        }
        let val = Val { at: At::Place(p), ty: v.ty };
        // Exec order per arm: start, scope, bindings, guard, body, arm end; then the join.
        let push = match dest {
            Some(d) => Val { at: At::Place(self.place_of(d)), ty },
            None => Val { at: At::Const, ty },
        };
        self.tasks.push(Task::PushVal(push));
        if let Some(d) = dest {
            self.tasks.push(Task::SettleDest(d, e));
        }
        self.tasks.push(Task::Start(join));
        self.tasks.push(Task::Unreachable(unreachable, e));
        let mut next = unreachable;
        for (arm, &bind) in arms.iter().zip(binds.iter()).rev() {
            self.tasks.push(Task::ArmEnd(arm.body, dest, join, true));
            self.tasks.push(Task::Eval(arm.body, false));
            // The arm's body is a temporary scope of its own (`close_arm_temps`).
            self.tasks.push(Task::OpenTemps);
            // A guard over a by-value binding of a non-`Copy` type (pattern_forms.rs, "Match
            // guards"): bound by shared reference for the guard, moved once it holds.
            let moves = match arm.guard {
                Some(_) => self.guard_moves(arm.pat, val, e)? && self.plant != Plant::GuardBindsByValue,
                None => false,
            };
            if let Some(g) = arm.guard {
                let body_b = self.b.block();
                if moves {
                    self.tasks.push(Task::GuardMoves(arm.pat, val));
                }
                self.tasks.push(Task::FakeUse(Local(0), g));
                self.tasks.push(Task::Start(body_b));
                self.tasks.push(Task::Branch(g, body_b, next));
                self.tasks.push(Task::FakeBorrow(e, val));
            }
            if let (true, Some(g)) = (moves, arm.guard) {
                self.tasks.push(Task::GuardRefs(arm.pat, val, g));
            } else {
                self.tasks.push(Task::BindPat(arm.pat, val));
            }
            self.tasks.push(Task::OpenScope);
            self.tasks.push(Task::Start(bind));
            next = bind;
        }
        Ok(())
    }

    /// Whether a pattern binds a non-`Copy` value by value (its guard would see it moved),
    /// tracking the scrutinee's live origins so conditional `Copy` (`InstCopy::IfOutlives`) is
    /// proved accurately when the body's bounds establish it.
    fn guard_moves(&mut self, p: PatId, scrut: Val, e: ExprId) -> Result<bool, Refusal> {
        // Stack entries are ranges into one append-only buffer. Peeling a reference,
        // selecting a tuple element, or branching to alternatives never copies origins.
        type State = (TyD, usize, usize);
        let mut origins: ScratchVec<Origin, A> = ScratchVec::new_in(self.alloc);
        let mut stack: ScratchVec<(PatId, Option<State>), A> = ScratchVec::new_in(self.alloc);
        let info = match scrut.at { At::Place(sp) => Some(self.info(sp)), At::Const => None };
        let init = if let Some(pi) = info.filter(|pi| pi.exact) {
            let Some(end) = pi.start.checked_add(pi.len) else { return self.refuse(Form::Bound, e) };
            let Some(sl) = self.origs.get(crate::index32(pi.start)..crate::index32(end)) else {
                return self.refuse(Form::Malformed, e);
            };
            origins.extend_from_slice(sl);
            Some((scrut.ty, 0, sl.len()))
        } else {
            None
        };
        stack.push((p, init));
        let peel = |s: &Self, state: Option<State>| -> Result<Option<(PNode, usize, usize)>, Refusal> {
            let Some((ty, mut start, end)) = state else { return Ok(None) };
            if ty.wrap.is_some() {
                if start == end {
                    return Ok(None);
                }
                start += 1;
            }
            let mut t = ty.ty;
            loop {
                let node = s.node(t, e)?;
                let PNode::Ref(_, inner) = node else { return Ok(Some((node, start, end))) };
                if start == end {
                    return Ok(None);
                }
                start += 1;
                t = inner;
            }
        };
        let mut steps = 0usize;
        while let Some((p, state)) = stack.pop() {
            steps += 1;
            if steps > self.body.pats.len() + 1 {
                return self.refuse_pat(Form::Bound, p);
            }
            let pat = self.pattern(p)?;
            match pat {
                Pat::Bind { ann, sub, .. } => {
                    let lt = self.binding_ty(p)?.ty;
                    // By value when no `ref` is written and the binding's type is the matched
                    // place's (`pat_ty`): one bound by reference under a default binding mode has
                    // `&pat_ty` (the Reference, "Binding modes"). The binding's type alone does not
                    // say it: `Some(count)` over `Option<&mut usize>` binds a `&mut usize` BY VALUE,
                    // and taken as by reference it was moved before the guard's fake borrow of the
                    // scrutinee, a false E0382 at the `match` (tempo zones-antithesis checks.rs:434,
                    // zones/node role.rs:767).
                    let pt = self.pattern_type(p)?;
                    let by_value = ann.by_ref.is_none() && pt == lt;
                    if by_value {
                        if let At::Place(sp) = scrut.at {
                            if self.owns_non_copy_env(sp) {
                                return Ok(true);
                            }
                        }
                        let is_copy = match state {
                            Some((ty, start, end)) if ty.wrap.is_none() && ty.ty == lt => {
                                let Some(slots) = origins.get(start..end) else { return self.refuse_pat(Form::Malformed, p) };
                                self.ty_origs_is_copy(lt, slots, e)?
                            }
                            Some(_) | None => self.is_copy(TyD::of(lt), e)?,
                        };
                        if !is_copy {
                            return Ok(true);
                        }
                    }
                    if let Some(s) = sub {
                        stack.push((s, state));
                    }
                }
                Pat::Ref { inner, .. } => {
                    let next = if let Some((ty, start, end)) = state {
                        let inner_ty = if ty.wrap.is_some() {
                            Some(ty.ty)
                        } else if let PNode::Ref(_, t) = self.node(ty.ty, e)? {
                            Some(t)
                        } else {
                            None
                        };
                        inner_ty.filter(|_| start < end).map(|t| (TyD::of(t), start + 1, end))
                    } else {
                        None
                    };
                    stack.push((inner, next));
                }
                Pat::Or { alts } => {
                    for &alt in self.body_rows(self.body.pat_lists, alts, e)? {
                        stack.push((alt, state));
                    }
                }
                Pat::Tuple { elems, rest } => {
                    let es = self.body_rows(self.body.pat_lists, elems, e)?;
                    let mark = stack.len();
                    if let Some((PNode::Tuple(tl), mut off, end)) = peel(self, state)? {
                        let tys = self.list(tl, e)?;
                        if es.len() > tys.len() || (rest.is_none() && es.len() != tys.len()) {
                            return self.refuse_pat(Form::Malformed, p);
                        }
                        // Validate skipped fields too. An unaligned field invalidates the
                        // entire tuple, including any children already queued.
                        let mut j = 0;
                        for (i, &t) in tys.iter().enumerate() {
                            let n = self.npos(t, e)?;
                            let Some(next) = usize::try_from(n).ok().and_then(|n| off.checked_add(n))
                                .filter(|&next| next <= end) else {
                                stack.truncate(mark);
                                break;
                            };
                            if let Some(&sp) = es.get(j) {
                                let Some(fi) = field_index(j, es.len(), tys.len(), rest) else {
                                    return self.refuse_pat(Form::Malformed, p);
                                };
                                if crate::index32(fi) == i {
                                    stack.push((sp, Some((TyD::of(t), off, next))));
                                    j += 1;
                                }
                            }
                            off = next;
                        }
                    }
                    if stack.len() - mark != es.len() {
                        stack.truncate(mark);
                        for &sp in es {
                            stack.push((sp, None));
                        }
                    }
                }
                Pat::TupleStruct { .. } | Pat::Struct { .. } => {
                    let base = if let Some((PNode::Adt(adt, args), start, end)) = peel(self, state)? {
                        let (v_adt, variant) = self.variant_of(p)?;
                        let count = if matches!(pat, Pat::TupleStruct { .. }) {
                            self.facts.field_count(adt, variant).and_then(|n| usize::try_from(n).ok())
                        } else {
                            Some(0)
                        };
                        count.filter(|_| adt == v_adt).map(|n| (adt, variant, args, start, end, n))
                    } else {
                        None
                    };
                    let Some((adt, variant, args, start, end, n)) = base else {
                        let mut subs = ScratchVec::new_in(self.alloc);
                        self.sub_pats(pat, &mut subs)?;
                        for &sp in &subs {
                            stack.push((sp, None));
                        }
                        continue;
                    };
                    let args = self.list(args, e)?;
                    // Build argument ranges once for the first field with a region row.
                    // Missing rows never require the ADT's lifetime facts.
                    let mut layout = None;
                    let mut at: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
                    let mut field = |s: &mut Self, fi: u32, ty: PTy| -> Result<Option<State>, Refusal> {
                        let facts = s.facts;
                        let Some(regions) = facts.field_regions(adt, variant, fi) else { return Ok(None) };
                        let (lifetimes, total) = if let Some(pair) = layout {
                            pair
                        } else {
                            let lifetimes = s.adt_facts(adt, e)?.lifetimes;
                            let mut total = lifetimes;
                            for &arg in args {
                                let len = s.npos(arg, e)?;
                                at.push((total, len));
                                let Some(next) = total.checked_add(len) else { return s.refuse_pat(Form::Bound, p) };
                                total = next;
                            }
                            layout = Some((lifetimes, total));
                            (lifetimes, total)
                        };
                        if end.checked_sub(start) != Some(crate::index32(total)) || end > origins.len() {
                            return Ok(None);
                        }
                        let mut bound: blaze_own::BTreeMap<u32, Origin, A> = blaze_own::BTreeMap::new_in(s.alloc);
                        let begin = origins.len();
                        let unaligned = Form::FieldRegionsUnaligned { adt };
                        for &r in regions {
                            match r {
                                FieldRegion::Lifetime(i) if i < lifetimes => {
                                    let Some(&o) = origins.get(start..end).and_then(|sl| sl.get(crate::index32(i))) else {
                                        return s.refuse_pat(unaligned, p);
                                    };
                                    origins.push(o);
                                }
                                FieldRegion::Lifetime(_) => return s.refuse_pat(unaligned, p),
                                FieldRegion::Static => origins.push(s.universal(Region::Static)),
                                FieldRegion::Arg(i) => {
                                    let Some(&(off, len)) = at.get(crate::index32(i)) else { return s.refuse_pat(unaligned, p) };
                                    let Some(limit) = off.checked_add(len) else { return s.refuse_pat(Form::Bound, p) };
                                    for j in off..limit {
                                        let Some(&o) = origins.get(start..end).and_then(|sl| sl.get(crate::index32(j))) else {
                                            return s.refuse_pat(unaligned, p);
                                        };
                                        origins.push(o);
                                    }
                                }
                                FieldRegion::Bound(v) => {
                                    let o = s.field_bound(&mut bound, v);
                                    origins.push(o);
                                }
                            }
                            if origins.len() - begin > crate::index32(MOST_POSITIONS) {
                                return s.refuse_pat(Form::Bound, p);
                            }
                        }
                        // A nested ergonomic pattern may already have peeled the field's
                        // leading references. Never prove Copy against shifted origins.
                        if origins.len() - begin != crate::index32(s.npos(ty, e)?) {
                            origins.truncate(begin);
                            return Ok(None);
                        }
                        Ok(Some((TyD::of(ty), begin, origins.len())))
                    };
                    if let Pat::TupleStruct { elems, rest, .. } = pat {
                        let es = self.body_rows(self.body.pat_lists, elems, e)?;
                        if es.len() > n {
                            return self.refuse_pat(Form::Malformed, p);
                        }
                        for (j, &sp) in es.iter().enumerate() {
                            let Some(fi) = field_index(j, es.len(), n, rest) else {
                                return self.refuse_pat(Form::Malformed, p);
                            };
                            let ty = self.pattern_type(sp)?;
                            stack.push((sp, field(self, fi, ty)?));
                        }
                    } else if let Pat::Struct { fields, .. } = pat {
                        for f in self.body_rows(self.body.field_pats, fields, e)? {
                            let next = if let Some(fi) = self.facts.field(adt, variant, f.name) {
                                let ty = self.pattern_type(f.pat)?;
                                field(self, fi, ty)?
                            } else {
                                None
                            };
                            stack.push((f.pat, next));
                        }
                    }
                }
                Pat::Slice { elems, .. } => {
                    let elem = if let Some((PNode::Array(el, _) | PNode::Slice(el), start, end)) = peel(self, state)? {
                        Some((TyD::of(el), start, end))
                    } else {
                        None
                    };
                    for &sp in self.body_rows(self.body.pat_lists, elems, e)? {
                        stack.push((sp, elem));
                    }
                }
                Pat::Record { fields, .. } => {
                    for f in self.body_rows(self.body.field_pats, fields, e)? {
                        stack.push((f.pat, None));
                    }
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
        }
        Ok(false)
    }

    fn pattern(&self, p: PatId) -> Result<Pat, Refusal> {
        match self.body.pats.get(p.ix()) {
            Some(&pat) => Ok(pat),
            None => self.refuse_pat(Form::Malformed, p),
        }
    }

    fn sub_pats(&self, pat: Pat, out: &mut ScratchVec<PatId, A>) -> Result<(), Refusal> {
        let b = self.body;
        let list = |l: List| self.body_rows(b.pat_lists, l, b.root);
        match pat {
            Pat::Bind { sub: Some(s), .. } => out.push(s),
            Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => out.extend_from_slice(list(elems)?),
            Pat::Or { alts } => out.extend_from_slice(list(alts)?),
            Pat::Ref { inner, .. } => out.push(inner),
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                for f in self.body_rows(b.field_pats, fields, b.root)? {
                    out.push(f.pat);
                }
            }
            Pat::Bind { sub: None, .. } | Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_)
            | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
        }
        Ok(())
    }

    fn binds(&self, p: PatId) -> Result<bool, Refusal> {
        self.walk_pat(p, &mut ScratchVec::new_in(self.alloc), |q| matches!(self.body.pats.get(q.ix()), Some(Pat::Bind { .. })))
    }

    fn binding_ty(&self, p: PatId) -> Result<TyD, Refusal> {
        match self.ck.local_ty.get(p.ix()) {
            Some(&t) => Ok(TyD::of(t)),
            None => self.refuse_pat(Form::Malformed, p),
        }
    }

    fn pattern_ref(&self, ty: TyD) -> Result<Option<(Mutbl, TyD)>, Refusal> {
        let node = self.node(ty.ty, self.body.root)?;
        if let Some(m) = ty.wrap {
            Ok(Some((m, TyD::of(ty.ty))))
        } else if let PNode::Ref(m, inner) = node {
            Ok(Some((m, TyD::of(inner))))
        } else {
            Ok(None)
        }
    }

    /// Binds `p` against the place in `v`: a work list of (pattern, place, its type, the default
    /// binding mode: 0 move, 1 `ref`, 2 `ref mut`), the checker's peeling rule repeated (a
    /// non-reference pattern derefs a reference place and makes the mode by-reference).
    fn bind_pattern(&mut self, p: PatId, v: Val) -> Result<(), Refusal> {
        self.bind_pattern_from(p, v, None)
    }

    /// [`Self::bind_pattern`], where `from` is the span of the expression the value came from
    /// (a `let`'s initializer). A by-value binding of the WHOLE pattern reads that place there,
    /// so its move or copy, and any finding about it, is at the initializer: `let c = a;` uses
    /// `a` at `a` (the Reference, "Moved and copied types"), not at `c`. A binding inside the
    /// pattern keeps its own span.
    fn bind_pattern_from(&mut self, p: PatId, v: Val, from: Option<Span>) -> Result<(), Refusal> {
        self.bind_walk(p, v, from, BindPass::Whole)
    }

    /// Resolve a local variant to its member and field in the original scrutinee.
    fn union_variant(&mut self, ty: TyD, source: Option<PTy>, tag: u32, p: PatId) -> Result<(PTy, u32), Refusal> {
        let root = self.body.root;
        let (None, PNode::Union(members)) = (ty.wrap, self.node(ty.ty, root)?) else {
            return self.refuse_pat(Form::Malformed, p);
        };
        let Ok(index) = usize::try_from(tag) else {
            return self.refuse_pat(Form::Malformed, p);
        };
        let Some(&member) = self.list(members, root)?.get(index) else {
            return self.refuse_pat(Form::Malformed, p);
        };
        let field = match source {
            Some(original) => self.original_union_tag(original, member, p)?,
            None => tag,
        };
        Ok((member, field))
    }

    /// Portable type IDs need not follow union order. Share the source field indices
    /// between residual validation and nested variant projection.
    fn original_union_tag(&mut self, source: PTy, member: PTy, p: PatId) -> Result<u32, Refusal> {
        if !self.union_tags.contains_key(&source) {
            let root = self.body.root;
            let PNode::Union(original) = self.node(source, root)? else {
                return self.refuse_pat(Form::Malformed, p);
            };
            let owner = self.body.owner;
            let range = self.pat_range(p);
            let failed = |cause| Refusal::failure(owner, range, LowerCause::UnionTags { source, cause });
            let mut tags = BTreeMap::new_in(self.alloc);
            for (index, &ty) in self.list(original, root)?.iter().enumerate() {
                let Ok(tag) = u32::try_from(index) else {
                    return self.refuse_pat(Form::Bound, p);
                };
                if tags.try_insert(ty, tag).map_err(|err| failed(err.why))?.is_some() {
                    return self.refuse_pat(Form::Malformed, p);
                }
            }
            let _ = self.union_tags.try_insert(source, tags).map_err(|err| failed(err.why))?;
        }
        match self.union_tags.get(&source).and_then(|tags| tags.get(&member)) {
            Some(&tag) => Ok(tag),
            None => self.refuse_pat(Form::Malformed, p),
        }
    }

    /// [`Self::bind_pattern_from`] for one pass (pattern_forms.rs [`BindPass`]): the whole
    /// pattern, or a guarded arm's bindings before and after its guard. Its work list also
    /// holds an or-pattern's blocks ([`BindItem`]): each alternative binds in a block of its
    /// own after a switch on the place, into the locals of its names' first bindings.
    fn bind_walk(&mut self, p: PatId, v: Val, from: Option<Span>, pass: BindPass) -> Result<(), Refusal> {
        let whole = p;
        let root = self.body.root;
        let place = self.as_place(v, root)?;
        // Each secondary binding inside a `Pat::Or` mapped to its name's first binding in that
        // or-pattern (bindings outside `Pat::Or`, e.g. destructuring assignments, are never aliased).
        use blaze_own::{DropWith, Erased, LinearGuard, cap};
        let erased = Erased::new(self.alloc);
        let cap = erased.handle();
        let mut alias = LinearGuard::new(cap::Vec::new(), move |rows: cap::Vec<(PatId, PatId, usize)>| {
            rows.drop_with(cap)
        });
        let (binds, no_peel) = with alloc = cap { self.first_binds(p, &mut alias) }?;
        // Traversal order breaks ties for malformed patterns that repeat an ID.
        alias.sort_unstable_by_key(|&(id, _, order)| (id, order));
        let first_binding = |p: PatId| {
            let i = alias.partition_point(|&(q, _, _)| q < p);
            alias.get(i).filter(|pair| pair.0 == p).map_or(p, |pair| pair.1)
        };
        let bind_value = |s: &mut Self, p: PatId, place: Place, ty: TyD, lt: TyD| -> Result<(), Refusal> {
            let l = s.binding_local(p, lt, first_binding(p))?;
            let lp = s.place_of(l);
            let span = s.pat_span(p);
            s.b.stmt(StmtKind::StorageLive(l), span);
            let op = s.operand(Val { at: At::Place(place), ty }, root)?;
            s.b.assign(lp, op, if p == whole { from.unwrap_or(span) } else { span });
            s.relate(place, lp, lt, root)
        };
        let mut stack: ScratchVec<BindItem, A> = ScratchVec::new_in(self.alloc);
        stack.push(BindItem::Pat(p, place, v.ty, 0, None));
        // Each pattern once, plus each or-pattern's join/start/goto and `@` post-subpattern bind.
        let mut remaining = self.body.pats.len().saturating_mul(5).saturating_add(1);
        while let Some(item) = stack.pop() {
            if remaining == 0 {
                return self.refuse_pat(Form::Bound, whole);
            }
            remaining -= 1;
            let (p, mut place, mut ty, mut mode, mut source_union) = match item {
                BindItem::Pat(p, pl, t, m, source) => (p, pl, t, m, source),
                BindItem::BindAfterSub { p, place, ty } => {
                    let lt = self.binding_ty(p)?;
                    bind_value(self, p, place, ty, lt)?;
                    continue;
                }
                BindItem::Start(b) => {
                    self.start_with_envs(b);
                    continue;
                }
                BindItem::Goto(b, at) => {
                    self.goto_with_envs(b, self.pat_span(at));
                    continue;
                }
            };
            let pat = self.pattern(p)?;
            let union_pat = self.ck.union_pat_of(p);
            let peel = union_pat.is_some()
                || matches!(pat, Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. } | Pat::Path(_) | Pat::Range { .. });
            if peel {
                for _ in 0..MOST_POSITIONS {
                    let Some((m, inner)) = self.pattern_ref(ty)? else { break };
                    place = self.project(place, ty, Proj::Deref, inner, false, root)?;
                    ty = inner;
                    mode = match (m, mode) {
                        (Mutbl::Not, _) => 1,
                        (Mutbl::Mut, 0) => 2,
                        (Mutbl::Mut, x) => x,
                    };
                }
            }
            match pat {
                Pat::Missing => return self.refuse_pat(Form::Missing, p),
                Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
                Pat::Bind { ann, sub, .. } => {
                    let lt = self.binding_ty(p)?;
                    if !self.place_field_source.is_empty() && matches!(self.node(lt.ty, root)?, PNode::FnPtr(..)) {
                        let mut cur = place.0;
                        for _ in 0..8 {
                            if let Some(&field) = self.place_field_source.get(&cur) {
                                self.local_fn_field.entry(p).or_insert(field);
                                break;
                            }
                            let Some(info) = self.pinfo.get(crate::index32(cur)) else { break };
                            if info.parent == u32::MAX {
                                break;
                            }
                            cur = info.parent;
                        }
                    }
                    if let Some(blaze_typeck::UnionPat::Variant(v)) = union_pat {
                        // Tags index the residual, but loans and lifetime slots belong to
                        // the original scrutinee. Project its field for the selected member.
                        let (mt, field) = self.union_variant(ty, source_union, v, p)?;
                        ty = source_union.take().map_or(ty, TyD::of);
                        let mty = TyD::of(mt);
                        place = self.project(place, ty, Proj::Field(field), mty, false, root)?;
                        ty = mty;
                    } else if let Some(blaze_typeck::UnionPat::Residual) = union_pat {
                        let residual = self.pattern_ref(lt)?.map_or(lt, |(_, inner)| inner);
                        let (None, PNode::Union(source), PNode::Union(members)) =
                            (ty.wrap, self.node(ty.ty, root)?, self.node(residual.ty, root)?)
                        else {
                            return self.refuse_pat(Form::Malformed, p);
                        };
                        // The pattern type records the exact remainder after typeck accounts
                        // for guards and combined payload coverage, before binding by reference.
                        if residual.ty != self.pattern_type(p)? || members.len < 2 || members.len >= source.len {
                            return self.refuse_pat(Form::Malformed, p);
                        }
                        // Each narrowing must preserve the current union's order. Nested
                        // projections still use the original scrutinee's lifetime slots.
                        let mut previous = None;
                        for &member in self.list(members, root)? {
                            let tag = self.original_union_tag(ty.ty, member, p)?;
                            if matches!(previous, Some(prev) if tag <= prev) {
                                return self.refuse_pat(Form::Malformed, p);
                            }
                            previous = Some(tag);
                        }
                        source_union = source_union.or(Some(ty.ty));
                        ty = residual;
                    }
                    let by_ref = match ann.by_ref {
                        Some(m) => Some(m),
                        None if ann.mutable => None,
                        None => match mode {
                            1 => Some(Mutbl::Not),
                            2 => Some(Mutbl::Mut),
                            0 | 3.. => None,
                        },
                    };
                    // A guarded arm (pattern_forms.rs): before the guard a by-value binding is
                    // a shared reference to its place; after it, the by-reference bindings are
                    // already made and only the by-value ones are bound.
                    match (pass, by_ref) {
                        (BindPass::GuardRefs(g), None) => self.guard_ref_binding(p, place, ty, lt, g, first_binding(p))?,
                        (BindPass::GuardMoves, Some(_)) => {}
                        (BindPass::GuardMoves | BindPass::Whole, None) => {
                            if ty.wrap.is_some() || !self.same_up_to_alias(ty.ty, lt.ty, root)? {
                                return self.refuse_pat(Form::BindingMode, p);
                            }
                            if pass == BindPass::GuardMoves {
                                let first = first_binding(p);
                                let _ = self.upvar_places.remove(&first);
                            }
                            // Copy obligations use the original place's lifetime offsets.
                            let ty = source_union.map_or(ty, TyD::of);
                            // A by-value `x @ sub` must read or borrow the fields in `sub`
                            // before moving the whole place.
                            if sub.is_some() {
                                stack.push(BindItem::BindAfterSub { p, place, ty });
                            } else {
                                bind_value(self, p, place, ty, lt)?;
                            }
                        }
                        (BindPass::GuardRefs(_) | BindPass::Whole, Some(m)) => {
                            let l = self.binding_local(p, lt, first_binding(p))?;
                            self.b.stmt(StmtKind::StorageLive(l), self.pat_span(p));
                            let PNode::Ref(rm, inner) = self.node(lt.ty, root)? else {
                                return self.refuse_pat(Form::BindingMode, p);
                            };
                            if rm != m || ty.wrap.is_some() || !self.same_up_to_alias(inner, ty.ty, root)? {
                                return self.refuse_pat(Form::BindingMode, p);
                            }
                            let kind = if m == Mutbl::Mut { BorrowKind::Mut } else { BorrowKind::Shared };
                            self.borrow(place, ty, kind, l, root)?;
                        }
                    }
                    if let Some(s) = sub {
                        stack.push(BindItem::Pat(s, place, ty, mode, source_union));
                    }
                }
                Pat::Ref { inner, .. } => {
                    let Some((_, it)) = self.pattern_ref(ty)? else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    let q = self.project(place, ty, Proj::Deref, it, false, root)?;
                    stack.push(BindItem::Pat(inner, q, it, 0, None));
                }
                Pat::Or { alts } => self.or_alternatives(p, alts, place, ty, mode, source_union, &mut stack, &binds)?,
                Pat::Slice { elems, rest } => self.slice_elements(p, elems, rest, place, ty, mode, &mut stack, &binds)?,
                Pat::Tuple { elems, rest } => {
                    let PNode::Tuple(l) = self.node(ty.ty, root)? else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    let tys = self.list(l, root)?;
                    let es = self.body_rows(self.body.pat_lists, elems, root)?;
                    if es.len() > tys.len() {
                        return self.refuse_pat(Form::Malformed, p);
                    }
                    for (j, &sp) in es.iter().enumerate() {
                        let Some(fi) = field_index(j, es.len(), tys.len(), rest) else {
                            return self.refuse_pat(Form::Malformed, p);
                        };
                        let Some(&ft) = tys.get(crate::index32(fi)) else {
                            return self.refuse_pat(Form::Malformed, sp);
                        };
                        if matches!(self.body.pats.get(sp.ix()), Some(Pat::Wild)) {
                            continue;
                        }
                        let q = self.project(place, ty, Proj::Field(fi), TyD::of(ft), false, root)?;
                        stack.push(BindItem::Pat(sp, q, TyD::of(ft), mode, None));
                    }
                }
                Pat::TupleStruct { elems, rest, .. } => {
                    let es = self.body_rows(self.body.pat_lists, elems, root)?;
                    let mut subs: ScratchVec<(u32, PatId), A> = ScratchVec::new_in(self.alloc);
                    let (adt, variant) = self.variant_of(p)?;
                    let n = match self.facts.field_count(adt, variant) {
                        Some(n) => crate::index32(n),
                        None => return self.refuse_pat(Form::UnknownVariant, p),
                    };
                    if es.len() > n {
                        return self.refuse_pat(Form::Malformed, p);
                    }
                    for (j, &sp) in es.iter().enumerate() {
                        let Some(fi) = field_index(j, es.len(), n, rest) else {
                            return self.refuse_pat(Form::Malformed, p);
                        };
                        subs.push((fi, sp));
                    }
                    self.bind_fields(p, place, ty, mode, adt, variant, &subs, &mut stack, &binds, &no_peel)?;
                }
                Pat::Struct { fields, .. } => {
                    let (adt, variant) = self.variant_of(p)?;
                    let mut subs: ScratchVec<(u32, PatId), A> = ScratchVec::new_in(self.alloc);
                    for f in self.body_rows(self.body.field_pats, fields, root)? {
                        match self.facts.field(adt, variant, f.name) {
                            Some(i) => subs.push((i, f.pat)),
                            None => return self.refuse_pat(Form::UnknownField, f.pat),
                        }
                    }
                    self.bind_fields(p, place, ty, mode, adt, variant, &subs, &mut stack, &binds, &no_peel)?;
                }
                Pat::Record { fields, .. } => {
                    let types = self.ck.types.view();
                    let Ok(PNode::Record(schema, flist)) = types.node(ty.ty) else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    let Ok(field_tys) = types.list(flist) else {
                        return self.refuse_pat(Form::Malformed, p);
                    };
                    let mut subs: ScratchVec<(u32, PTy, PatId), A> = ScratchVec::new_in(self.alloc);
                    for f in self.body_rows(self.body.field_pats, fields, root)? {
                        let Some(i) = types.record_field_index(schema, f.name) else {
                            return self.refuse_pat(Form::UnknownField, f.pat);
                        };
                        let Some(&ft) = usize::try_from(i).ok().and_then(|ix| field_tys.get(ix)) else {
                            return self.refuse_pat(Form::Malformed, f.pat);
                        };
                        subs.push((i, ft, f.pat));
                    }
                    for &(fi, ft, sp) in &subs {
                        if !binds.contains(&sp) {
                            continue;
                        }
                        let ft = TyD::of(ft);
                        let q = self.project(place, ty, Proj::Field(fi), ft, false, root)?;
                        stack.push(BindItem::Pat(sp, q, ft, mode, None));
                    }
                }
            }
        }
        Ok(())
    }

    fn pat_span(&self, p: PatId) -> Span {
        let r = self.pat_range(p);
        Span { lo: r.start, hi: r.end }
    }

    fn variant_of(&self, p: PatId) -> Result<(ItemKey, u32), Refusal> {
        self.pattern_variant(p, self.pat_def(p))
    }

    fn pattern_variant(&self, p: PatId, def: Option<Def>) -> Result<(ItemKey, u32), Refusal> {
        match def {
            Some(Def::Ctor { adt, variant, .. }) => Ok((adt, variant)),
            Some(Def::Adt(adt)) => Ok((adt, 0)),
            None | Some(Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Trait(_) | Def::TyParam(_)
                | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) => self.refuse_pat(Form::UnknownVariant, p),
        }
    }

    /// The fields of an ADT pattern: each binding subpattern's place is the variant's field; its
    /// type is the subpattern's recorded type when the subpattern does not peel (the field's own
    /// type), else the field's type rebuilt from its declaration ([`Self::peeled_field_ty`]),
    /// whose references the work list then peels as it peels a top-level pattern's.
    #[expect(clippy::too_many_arguments, reason = "one pattern's frame")]
    fn bind_fields(
        &mut self,
        p: PatId,
        place: Place,
        ty: TyD,
        mode: u8,
        adt: ItemKey,
        variant: u32,
        subs: &[(u32, PatId)],
        stack: &mut ScratchVec<BindItem, A>,
        binds: &blaze_own::BTreeSet<PatId, A>,
        no_peel: &blaze_own::BTreeSet<PatId, A>,
    ) -> Result<(), Refusal> {
        let root = self.body.root;
        let f = match self.facts.adt(adt) {
            Some(f) => f,
            None => return self.refuse_pat(Form::UnknownAdt, p),
        };
        let base = if f.is_enum { self.project(place, ty, Proj::Downcast(variant), ty, false, root)? } else { place };
        for &(fi, sp) in subs {
            if !binds.contains(&sp) {
                continue;
            }
            let spat = self.pattern(sp)?;
            let peels = matches!(spat, Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. });
            let own = self.pattern_type(sp)?;
            let ft = if peels {
                self.peeled_field_ty(ty, adt, variant, fi, sp, own, mode == 0 && no_peel.contains(&sp))?
            } else {
                TyD::of(own)
            };
            let proj = if f.union {
                Proj::Subslice { from: fi, to: fi, from_end: false }
            } else {
                Proj::Field(fi)
            };
            let q = self.project(base, ty, proj, ft, f.drop_impl, root)?;
            stack.push(BindItem::Pat(sp, q, ft, mode, None));
        }
        Ok(())
    }

    /// The type of field `fi` of `variant` of the ADT `ty` (its type arguments' ADT, peeled to
    /// it), under a subpattern `sp` that peels references and whose recorded type is `own`
    /// (the type after its peels: rules/pat.rs `step_pat`). The Reference, "Binding modes":
    /// each reference the subpattern meets is dereferenced and sets the default binding mode
    /// (`&` makes it `ref`; `&mut` makes a move mode `ref mut` and leaves `ref` as it is), and
    /// the field's type is its declared type at the ADT's type arguments: a parameter's
    /// argument ([`FieldLead::Param`], or [`Facts::field_param`] when no lead is given), one
    /// reference to it or to a type without references at its head ([`FieldLead::Ref`]), or
    /// the subpattern's own type when nothing is peeled ([`FieldLead::Plain`]). The work list
    /// then peels the result as it peels any pattern's place, each peel a deref of the field
    /// place, so each binding below is a reborrow `&(*field).sub` (or `&mut`) whose region the
    /// peeled reference's outlives (`borrow`'s supporting prefixes), and a by-value binding
    /// there (`mut x` before edition 2024) moves out of the deref: E0507 (blaze-flow
    /// `MoveOut::Deref`). Checked, not assumed: the peels must land on `own`, else the
    /// binding modes the check took are not the ones rebuilt here (`Form::BindingMode`).
    fn peeled_field_ty(&self, ty: TyD, adt: ItemKey, variant: u32, fi: u32, sp: PatId, own: PTy, no_peel: bool) -> Result<TyD, Refusal> {
        let root = self.body.root;
        let (None, PNode::Adt(k, l)) = (ty.wrap, self.node(ty.ty, root)?) else {
            return self.refuse_pat(Form::Malformed, sp);
        };
        if k != adt {
            return self.refuse_pat(Form::Malformed, sp);
        }
        let args = self.list(l, root)?;
        let arg = |p: u32| match args.get(crate::index32(p)) {
            Some(&t) => Ok(t),
            None => self.refuse_pat(Form::Malformed, sp),
        };
        let field = match self.facts.field_lead(adt, variant, fi) {
            Some(FieldLead::Param(p)) => TyD::of(arg(p)?),
            Some(FieldLead::Ref { mutbl, param: Some(p) }) => TyD { wrap: Some(mutbl), ty: arg(p)? },
            Some(FieldLead::Ref { mutbl, param: None }) => TyD { wrap: Some(mutbl), ty: own },
            Some(FieldLead::Plain) => TyD::of(own),
            Some(FieldLead::Unread) | None => match self.facts.field_param(adt, variant, fi) {
                Some(p) => TyD::of(arg(p)?),
                None if no_peel => TyD::of(own),
                None => return self.refuse_pat(Form::PeelUnderAdtField, sp),
            },
        };
        let mut t = field;
        let mut peels = 0u32;
        let mut first_mutbl = None;
        for _ in 0..MOST_POSITIONS {
            let Some((m, inner)) = self.pattern_ref(t)? else { break };
            if peels == 0 {
                first_mutbl = Some(m);
            }
            peels += 1;
            t = inner;
        }
        if t.wrap.is_some() {
            return self.refuse_pat(Form::BindingMode, sp);
        }
        if t.ty == own {
            return Ok(field);
        }
        // `field` and `own` may differ only because the type checker normalized an associated
        // projection inside a compound type (e.g. `(<Pin<&mut Fut> as Future>::Output, ..)` vs
        // `(<Fut as Future>::Output, ..)` in `Either::Right((output, mut panicked))`). Require
        // matching concrete non-ref outer heads so a hidden peel inside a top-level alias cannot
        // slip past.
        if self.same_concrete_head_up_to_alias(t.ty, own, root)? {
            return Ok(match (peels, first_mutbl) {
                (0, _) => TyD::of(own),
                (1, Some(m)) => TyD { wrap: Some(m), ty: own },
                (1, None) | (2.., _) => field,
            });
        }
        self.refuse_pat(Form::BindingMode, sp)
    }

    /// Returns `true` when `a` and `b` share the same concrete non-ref, non-alias outer head and
    /// all of their child subtrees match up to associated-type / opaque normalization.
    fn same_concrete_head_up_to_alias(&self, a: PTy, b: PTy, e: ExprId) -> Result<bool, Refusal> {
        if a == b {
            return Ok(true);
        }
        let (na, nb) = (self.node(a, e)?, self.node(b, e)?);
        if matches!(na, PNode::Alias { .. } | PNode::Opaque(..) | PNode::Ref(..) | PNode::OutRef(_))
            || matches!(nb, PNode::Alias { .. } | PNode::Opaque(..) | PNode::Ref(..) | PNode::OutRef(_))
        {
            return Ok(false);
        }
        self.same_up_to_alias(a, b, e)
    }

    /// Structural type equality on `self.tys` modulo associated-type / opaque normalization, while
    /// strictly preserving reference heads (`&` / `&mut` never matches a non-reference so a
    /// binding-mode mismatch is never masked).
    pub(crate) fn same_up_to_alias(&self, a: PTy, b: PTy, e: ExprId) -> Result<bool, Refusal> {
        if a == b {
            return Ok(true);
        }
        let mut stack: SmallStack<(PTy, PTy), 32, A> = SmallStack::new_in(self.alloc);
        stack.push((a, b));
        let mut remaining = MOST_POSITIONS;
        while let Some((xa, xb)) = stack.pop() {
            let (na, nb) = (self.node(xa, e)?, self.node(xb, e)?);
            // Both nodes belong to the same table. head_eq must compare the
            // actual const values or parameter indices, including pattern bounds.
            if matches!(na, PNode::Ref(..)) != matches!(nb, PNode::Ref(..))
                || matches!(na, PNode::OutRef(_)) != matches!(nb, PNode::OutRef(_))
            {
                return Ok(false);
            }
            if matches!(na, PNode::Alias { .. } | PNode::Opaque(..))
                || matches!(nb, PNode::Alias { .. } | PNode::Opaque(..))
            {
                continue;
            }
            if !crate::head_eq(na, nb) {
                return Ok(false);
            }
            let mut push_pair = |x: PTy, y: PTy| -> Result<(), Refusal> {
                if remaining == 0 {
                    return self.refuse(Form::Bound, e);
                }
                remaining -= 1;
                if x != y {
                    stack.push((x, y));
                }
                Ok(())
            };
            // Only these children participate in binding equality. For a closure,
            // coroutine or future, head_eq already compared the defining identity.
            if let (PNode::Ref(_, x), PNode::Ref(_, y))
                | (PNode::OutRef(x), PNode::OutRef(y))
                | (PNode::Ptr(_, x), PNode::Ptr(_, y))
                | (PNode::Slice(x), PNode::Slice(y)) = (na, nb)
            {
                push_pair(x, y)?;
            } else if let (PNode::Array(x, n), PNode::Array(y, m)) = (na, nb) {
                push_pair(x, y)?;
                push_pair(n, m)?;
            } else if let (PNode::Tuple(la), PNode::Tuple(lb))
                | (PNode::Union(la), PNode::Union(lb))
                | (PNode::Adt(_, la), PNode::Adt(_, lb))
                | (PNode::Record(_, la), PNode::Record(_, lb))
                | (PNode::FnDef(_, la), PNode::FnDef(_, lb))
                | (PNode::FnPtr(la, _), PNode::FnPtr(lb, _))
                | (PNode::Dynamic(la), PNode::Dynamic(lb))
                | (PNode::ExTrait(_, la), PNode::ExTrait(_, lb))
                | (PNode::ExProj { args: la, .. }, PNode::ExProj { args: lb, .. })
                | (PNode::Pat(_, la), PNode::Pat(_, lb)) = (na, nb)
            {
                let (sa, sb) = (self.list(la, e)?, self.list(lb, e)?);
                if sa.len() != sb.len() {
                    return Ok(false);
                }
                if let (PNode::Pat(x, _), PNode::Pat(y, _))
                    | (PNode::ExProj { term: x, .. }, PNode::ExProj { term: y, .. }) = (na, nb)
                {
                    push_pair(x, y)?;
                }
                for (&x, &y) in sa.iter().zip(sb.iter()) {
                    push_pair(x, y)?;
                }
            }
        }
        Ok(true)
    }

    fn stmt(&mut self, s: StmtId) -> Result<(), Refusal> {
        let st = match self.body.stmts.get(s.ix()) {
            Some(x) => *x,
            None => return self.refuse(Form::Malformed, self.body.root),
        };
        match st {
            TStmt::Item => {}
            TStmt::Expr { expr, .. } => {
                self.tasks.push(Task::CloseTemps(expr));
                self.tasks.push(Task::DiscardStmt(expr));
                self.tasks.push(Task::Eval(expr, false));
                self.tasks.push(Task::OpenTemps);
            }
            TStmt::Let { pat, init: None, .. } => {
                // Declared, not initialized: each binding's storage is live, its value not.
                let from = self.vars.len();
                let mut stack: ScratchVec<PatId, A> = ScratchVec::new_in(self.alloc);
                stack.push(pat);
                let mut steps = 0usize;
                while let Some(p) = stack.pop() {
                    steps += 1;
                    if steps > self.body.pats.len() + 1 {
                        return self.refuse_pat(Form::Bound, p);
                    }
                    let x = self.pattern(p)?;
                    if let Pat::Bind { .. } = x {
                        let lt = self.binding_ty(p)?;
                        let l = self.new_local_with(lt, false, None, self.body.root)?;
                        self.name_local(l, Identity::Binding(p));
                        self.set_pat_local(p, l.0);
                        self.b.stmt(StmtKind::StorageLive(l), self.pat_span(p));
                        self.vars.push(l);
                    }
                    self.sub_pats(x, &mut stack)?;
                }
                self.place_super_let(s, from, None)?;
            }
            TStmt::Let { pat, init: Some(init), else_, .. } => {
                // RFC 2229 (disjoint capture in closures): `let _ = path;` (wildcard/non-binding
                // pattern with a pure place expression without derefs rooted at an outer local)
                // reads, moves, and borrows nothing, so the closure does NOT capture `path`.
                // Skip lowering it in a nested closure so it does not fail with `UnknownLocal`
                // while keeping `let _ = *r;` (which DOES capture `r`) and in-flow `let _ = local;`
                // mentions intact.
                if self.in_nested
                    && else_.is_none()
                    && !self.binds(pat)?
                    && self.is_uncaptured_place_no_deref(init)?
                {
                    return Ok(());
                }
                let Ok(depth) = u32::try_from(self.scope_marks.len()) else { return self.refuse(Form::Bound, init) };
                if depth >= STATIC_EXTENDED {
                    return self.refuse(Form::Bound, init);
                }
                if self.pat_extends(pat)? {
                    self.mark_extended_place(init, depth)?;
                }
                self.mark_extended(init, depth)?;
                self.tasks.push(Task::CloseTemps(init));
                self.tasks.push(Task::LetInit(s));
                self.tasks.push(Task::Eval(init, false));
                self.tasks.push(Task::OpenTemps);
            }
        }
        Ok(())
    }

    /// Whether `e` is a side-effect-free place chain (`Local`, `Paren`, `Field`, `TupleField`, no
    /// derefs and no adjustments) rooted at an outer local not captured by the current nested flow.
    fn is_uncaptured_place_no_deref(&self, mut cur: ExprId) -> Result<bool, Refusal> {
        for _ in 0..self.body.exprs.len() {
            let (lo, hi) = self.adjust_rows(cur);
            if hi > lo {
                return Ok(false);
            }
            let expr = self.expr(cur)?;
            if let Expr::Local(p) = expr {
                return Ok(self.upvar_place(p).is_none() && self.get_pat_local(p).is_none());
            }
            let (Expr::Paren(i) | Expr::Field { base: i, .. } | Expr::TupleField { base: i, .. }) = expr else {
                return Ok(false);
            };
            cur = i;
        }
        self.refuse(Form::Bound, cur)
    }

    /// An extending pattern or borrow extends each base of its place, including
    /// receivers borrowed by overloaded dereference and indexing.
    fn mark_extended_place(&mut self, mut base: ExprId, depth: u32) -> Result<(), Refusal> {
        // An enclosing borrow already marked the entire suffix (e.g. `&&&&make()`).
        if self.extended.get(&base) == Some(&depth) {
            return Ok(());
        }
        for _ in 0..self.body.exprs.len() {
            let expr = self.expr(base)?;
            self.extended.insert(base, depth);
            let (Expr::Unary { op: UnOp::Deref, operand: b }
                | Expr::Ref { operand: b, .. }
                | Expr::Field { base: b, .. }
                | Expr::TupleField { base: b, .. }
                | Expr::Index { base: b, .. }
                | Expr::Paren(b)) = expr else { return Ok(()) };
            base = b;
        }
        self.refuse(Form::Bound, base)
    }

    /// The Reference, "Temporary lifetime extension": "the operand of an extending borrow
    /// expression" is extended; extending expressions are the initializer and "the operand(s) of
    /// an extending array, cast, braced struct, or tuple expression", "the final expression of
    /// any extending block expression". `depth`: the drop scopes open at the `let` (its block
    /// the innermost), where an extended temporary goes (`extend_temp`), or
    /// [`STATIC_EXTENDED`] for a constant initializer's.
    fn mark_extended(&mut self, init: ExprId, depth: u32) -> Result<(), Refusal> {
        let mut stack: SmallStack<ExprId, 16, A> = SmallStack::new_in(self.alloc);
        stack.push(init);
        let mut steps = 0usize;
        while let Some(e) = stack.pop() {
            steps += 1;
            if steps > self.body.exprs.len() + 1 {
                return self.refuse(Form::Bound, e);
            }
            match self.expr(e)? {
                Expr::Ref { operand, .. } => {
                    // The operand and, down `&ET | *ET | ET[..] | ET.f | (ET)`, each base it is
                    // projected from (rustc region.rs `record_subexpr_extended_temp_scopes`;
                    // the Reference: "If a borrow, dereference, field, or tuple indexing
                    // expression has an extended temporary scope then so does its operand"):
                    // `&mut *cell.borrow_mut()` extends the `RefMut`, borrowed by the
                    // overloaded deref (`Lower::deref`) and so not the borrowed place's root
                    // (tempo fuzz-harness invariants/views.rs:155).
                    self.mark_extended_place(operand, depth)?;
                    stack.push(operand);
                }
                // "the argument(s) to an extending tuple struct or tuple variant constructor
                // expression" (rustc region.rs: "Recurse into tuple constructors, such as
                // `Some(&temp())`"): `let c = Contracts(&[&cache.contracts]);`,
                // `PcrPolicy(Cow::Borrowed(&[..]))` (tempo fuzz-harness execute.rs:236,
                // precompiles zone_verifier/mod.rs:463).
                Expr::Call { callee, args } => {
                    if matches!(self.expr(callee)?, Expr::Path(_)) && matches!(self.expr_def(callee), Some(Def::Ctor { .. })) {
                        stack.extend_from_slice(self.body_rows(self.body.expr_lists, args, e)?);
                    }
                }
                Expr::Paren(i) | Expr::Cast { operand: i, .. } => stack.push(i),
                Expr::Tuple { elems } | Expr::Array { elems } => {
                    stack.extend_from_slice(self.body_rows(self.body.expr_lists, elems, e)?);
                }
                Expr::FormatArgs { args, .. } => {
                    // Each argument acts like an extending shared borrow, including
                    // projections from temporaries and nested explicit borrows.
                    let body = self.body;
                    for &arg in self.body_rows(body.expr_lists, args, e)? {
                        self.mark_extended_place(arg, depth)?;
                        stack.push(arg);
                    }
                }
                Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                    for f in self.body_rows(self.body.field_inits, fields, e)? {
                        stack.push(f.expr);
                    }
                }
                Expr::Block { tail: Some(t), .. } => {
                    self.note_extending_block(e);
                    stack.push(t);
                }
                // "the arm(s) of an extending match expression" and "the final expressions of
                // an extending if expression's consequent, else if, and else blocks" (Rust
                // 1.79): `let x = match v { _ => &mk() };`, `let x = if c { &a() } else {
                // &b() };`. Each arm's body is a temporary scope of its own (`ArmEnd`), so
                // without this its borrowed temporary died at the arm's end.
                Expr::If { then, else_, .. } => {
                    stack.push(then);
                    if let Some(x) = else_ {
                        stack.push(x);
                    }
                }
                Expr::Match { arms, .. } => {
                    let arms = self.body_rows(self.body.arms, arms, e)?;
                    for arm in arms {
                        stack.push(arm.body);
                    }
                }
                Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Block { tail: None, .. }
                | Expr::Let { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::MethodCall { .. } | Expr::Field { .. }
                | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
                | Expr::AssignOp { .. } | Expr::Repeat { .. } | Expr::Index { .. } | Expr::Closure { .. }
                | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. }
                | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
            }
        }
        Ok(())
    }

    fn let_init(&mut self, s: StmtId) -> Result<(), Refusal> {
        let Some(&TStmt::Let { pat, init: Some(init), else_, .. }) = self.body.stmts.get(s.ix()) else {
            return self.refuse(Form::Malformed, self.body.root);
        };
        let root = self.body.root;
        let v = self.pop(root)?;
        match else_ {
            Some(x) => {
                self.super_let_else(s, x)?;
                let p = self.as_place(v, x)?;
                self.extend_root(p, init)?;
                let (bind, eb) = (self.b.block(), self.b.block());
                let switch = self.switch_with_envs(p, &[bind, eb], self.span(x));
                if let Some(h) = self.lin.as_mut() {
                    h.let_branch(switch, pat);
                }
                self.start_with_envs(eb);
                // Exec: the else block (it diverges), then the bindings in `bind`.
                self.tasks.push(Task::BindPat(pat, Val { at: At::Place(p), ty: v.ty }));
                self.tasks.push(Task::Start(bind));
                self.tasks.push(Task::EndUnreachable(x));
                self.tasks.push(Task::Discard);
                self.tasks.push(Task::Eval(x, false));
            }
            None => {
                // `let _ = place;` (any pattern binding nothing) reads and moves nothing but
                // mentions the place: lowered as nothing, `let r; { let a = 1; r = &a; } let _ =
                // *r;` was accepted with a dangling borrow. A pattern that binds reads the place
                // through its bindings (each a copy, move or borrow of a part of it).
                if !self.binds(pat)? {
                    self.mention(v, init)?;
                }
                // Materialize even a constant before extension, then bind that same place.
                let p = self.as_place(v, root)?;
                self.extend_root(p, init)?;
                let vars_from = self.vars.len();
                self.bind_pattern_from(pat, Val { at: At::Place(p), ty: v.ty }, Some(self.span(init)))?;
                self.place_super_let(s, vars_from, Some(init))?;
            }
        }
        Ok(())
    }
}

/// The field a positional subpattern names: before `..` its position; after, counted from the end.
fn field_index(j: usize, written: usize, fields: usize, rest: Option<u32>) -> Option<u32> {
    if j >= written || written > fields || rest.map_or(false, |r| crate::index32(r) > written) {
        return None;
    }
    let index = match rest {
        Some(r) if j >= crate::index32(r) => fields.checked_sub(written.checked_sub(j)?)?,
        Some(_) | None => j,
    };
    u32::try_from(index).ok()
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod horde_h3_soundness_tests;
