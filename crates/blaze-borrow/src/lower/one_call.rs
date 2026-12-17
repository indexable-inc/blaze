//! Production lowers item calls through [`OneRule`]. It builds the callee
//! signature from filed region columns and clauses, supplies the selections
//! from type checking and relates the actual origin slots via [`crate::call_in`].
//! [`Erased`] is the separate coroutine witness rule. It needs operand moves
//! and control flow but never reads a region signature.

use core::alloc::Allocator;
use core::cell::OnceCell;

use crate::{
    Arg, Ask, Bad, Callee, ClauseIn, Columns, Constraints, Cx, FactRefused, GenericArgs, HeadNeed, ImplHead, ImplValue, Kind, NotSelected,
    Owner, Refused, RegionTypes, Selected, Selection, Sig, Slot, SlotCount, SlotRange, Typed, Variances, head_read,
};
use blaze_query::Answer;
use crate::relate::MOST_WALK_STEPS;
use crate::inst::{AskArgs, ImplWhere, Keyed, SelfHead, Unkeyed};
use blaze_flow::flow::{FlowBuilder, Origin, Place};
use blaze_flow::ScratchVec;
use blaze_own::{BTreeMap, BTreeSet};
use blaze_typeck::region_facts::{ClauseView, ColView, Outlives, RegionsUnread};
use blaze_typeck::regions::{Arity, Count, Region, RegionCol};
use blaze_typeck::{ExprId, ItemKey, List, Name, PNode, PTy, PTys, Projected};

use crate::lower::grain::{BodyTypes, Grain, Positions, RegionSlots};
use crate::lower::{At, Facts, Form, Lower, MOST_POSITIONS, PInfo, Refusal, TyD, Val, Variance};

/// One call as `call_done` hands it to the rule: a call of an item (known or not), never of a
/// value (`call_through_value` takes those, outside the seam, under both rules).
#[derive(Clone, Copy)]
pub(crate) struct CallSite<'s> {
    pub(crate) e: ExprId,
    /// The value arguments in source order, receiver first and implicit capabilities last.
    pub(crate) vs: &'s [Val],
    /// The arguments that are places.
    pub(crate) ins: &'s [Place],
    /// The destination and its type.
    pub(crate) tp: Place,
    pub(crate) ty: TyD,
    pub(crate) out: PInfo,
    /// The callee and the call's generic arguments, when known.
    pub(crate) callee: Option<(ItemKey, List)>,
}

/// THE SEAM: how a call's regions are related.
pub(crate) trait CallRule: Sized {
    /// Whether this lowering uses the production call rule.
    const ONE: bool;
    /// `false` for [`Erased`] alone: the lowering relates no region and reads no head's regions
    /// (`Facts::sig`, `RegionFacts::clauses`, a closure's signature slots). Every site that
    /// relates regions outside the seam asks it: await_call.rs `relate_into_future`,
    /// coroutine.rs `async_fn_root`, lib.rs `call_done` (`call_through_value`) and
    /// `closure_value` (the requirements), closure.rs `owner_sig_count`.
    const RELATES: bool;
    /// Place origins use region slots for checking and positions for witnesses.
    type Grain: Grain;
    fn call<F: Facts, A: Allocator + Copy>(l: &mut Lower<'_, '_, F, A, Self>, site: &CallSite<'_>) -> Result<(), Refusal>;
}

/// The WITNESS lowering's rule (typeck.md "Witness records", W1): a call's statements (operands
/// moved or copied, the destination written, the unwind edge) are made by `call_done` before
/// the seam, as under every rule; this relates NO region and reads no head. An async block's
/// witness (its captures, the locals saved at each suspension, its awaitees) is region-erased
/// (the Reference, "Async blocks"; rustc's `mir_coroutine_witnesses`), so it must not wait on a
/// region refusal. Never the borrow check's: its only public door is coroutine.rs
/// [`crate::lower::coroutine::lower_async_witness`], whose [`crate::lower::coroutine::AsyncWitness`] gives no
/// `Flow` out (rule 76).
pub(crate) struct Erased;

impl CallRule for Erased {
    const ONE: bool = false;
    const RELATES: bool = false;
    type Grain = Positions;
    fn call<F: Facts, A: Allocator + Copy>(_: &mut Lower<'_, '_, F, A, Self>, _: &CallSite<'_>) -> Result<(), Refusal> {
        Ok(())
    }
}

/// The one call rule (blaze-borrow `call::call`).
pub(crate) struct OneRule;

impl CallRule for OneRule {
    const ONE: bool = true;
    const RELATES: bool = true;
    type Grain = RegionSlots;
    fn call<F: Facts, A: Allocator + Copy>(l: &mut Lower<'_, '_, F, A, Self>, site: &CallSite<'_>) -> Result<(), Refusal> {
        l.call_one(site, None, false, true)?;
        l.stats.calls_by_signature = l.stats.calls_by_signature.saturating_add(1);
        Ok(())
    }
}

enum BodyMode {
    Untied,
    Captures,
    Signatures,
}

/// Parameter origins are allocated in first-visit order, including for
/// sparse parameter IDs. The index only controls admission to the column.
pub(super) struct Params<A: Allocator> {
    pub(super) order: ScratchVec<u32, A>,
    bits: u64,
    sparse: BTreeSet<u32, A>,
}

impl<A: Allocator + Copy> Params<A> {
    pub(super) fn new_in(alloc: A) -> Self {
        Self { order: ScratchVec::new_in(alloc), bits: 0, sparse: BTreeSet::new_in(alloc) }
    }

    fn clear(&mut self) {
        self.order.clear();
        self.bits = 0;
        self.sparse.clear();
    }

    pub(super) fn insert(&mut self, p: u32) {
        let fresh = if let Some(bit) = 1u64.checked_shl(p) {
            let old = self.bits;
            self.bits |= bit;
            old != self.bits
        } else {
            self.sparse.insert(p)
        };
        if fresh {
            self.order.push(p);
        }
    }
}

/// Reusable scratch buffers for `Lower::call_one` and `Lower::call_value_one`, retaining
/// capacities across calls in one body so repeated calls do not leak ~15 temporary `Vec`s per call
/// into the bump frame.
pub(crate) struct CallOneScratch<'b, A: Allocator> {
    // The owning Lower has one immutable Checked record. Retain this
    // trait index across calls, preserving row order within a trait.
    by_trait: OnceCell<RowIndex<A>>,
    bodies: ScratchVec<(PTy, SlotCount), A>,
    body_seen: BTreeSet<PTy, A>,
    col: ScratchVec<Origin, A>,
    seen: Params<A>,
    types: ScratchVec<Arg, A>,
    args: ScratchVec<Arg, A>,
    filtered_args: ScratchVec<Arg, A>,
    body_rows: ScratchVec<(PTy, u32, u32), A>,
    held: ScratchVec<u32, A>,
    closure_rows: ScratchVec<(u32, PTy, u32, u32, u32, u32), A>,
    closure_regs: ScratchVec<Region, A>,
    sslots: ScratchVec<crate::lower::closure::SigSlot, A>,
    one: Params<A>,
    laid: BTreeSet<u32, A>,
    inputs: ScratchVec<Typed<'b>, A>,
    supplied_inputs: ScratchVec<Typed<'b>, A>,
    clauses: ScratchVec<ClauseIn<'b>, A>,
    subjects: ScratchVec<u32, A>,
    clause_index: ScratchVec<(u32, usize), A>,
    declared: ScratchVec<(Region, Region), A>,
    borrow: crate::CallScratch<A>,
}

impl<'b, A: Allocator + Copy> CallOneScratch<'b, A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Self {
            by_trait: OnceCell::new(),
            bodies: ScratchVec::new_in(alloc),
            body_seen: BTreeSet::new_in(alloc),
            col: ScratchVec::new_in(alloc),
            seen: Params::new_in(alloc),
            types: ScratchVec::new_in(alloc),
            args: ScratchVec::new_in(alloc),
            filtered_args: ScratchVec::new_in(alloc),
            body_rows: ScratchVec::new_in(alloc),
            held: ScratchVec::new_in(alloc),
            closure_rows: ScratchVec::new_in(alloc),
            closure_regs: ScratchVec::new_in(alloc),
            sslots: ScratchVec::new_in(alloc),
            one: Params::new_in(alloc),
            laid: BTreeSet::new_in(alloc),
            inputs: ScratchVec::new_in(alloc),
            supplied_inputs: ScratchVec::new_in(alloc),
            clauses: ScratchVec::new_in(alloc),
            subjects: ScratchVec::new_in(alloc),
            clause_index: ScratchVec::new_in(alloc),
            declared: ScratchVec::new_in(alloc),
            borrow: crate::CallScratch::new_in(alloc),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.bodies.clear();
        self.body_seen.clear();
        self.col.clear();
        self.seen.clear();
        self.types.clear();
        self.args.clear();
        self.filtered_args.clear();
        self.body_rows.clear();
        self.held.clear();
        self.closure_rows.clear();
        self.closure_regs.clear();
        self.sslots.clear();
        self.one.clear();
        self.laid.clear();
        self.inputs.clear();
        self.supplied_inputs.clear();
        self.clauses.clear();
        self.subjects.clear();
        self.clause_index.clear();
        self.declared.clear();
        self.borrow.clear();
    }
}

/// The call rule for borrow checking.
pub(crate) type Production = OneRule;

/// Why the rule or its lowering adapter refused the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OneRuleWhy {
    /// A region count that is not known (an opaque's captures not filed, a trait's lifetimes
    /// not answered, a body's type): the node, why, and which count of the call it was.
    Count { node: PTy, why: crate::lower::Uncounted, at: CountAt },
    /// Two types that do not walk in step, and where they parted.
    Shape { a: PTy, b: PTy, why: crate::ShapeWhy },
    /// Higher-ranked subtyping: no placeholders yet.
    HigherRanked { node: PTy, binder: u32 },
    /// Normalization or a tie needed an impl the type checker did not select (or whose header
    /// was not read).
    Unselected { node: PTy, trait_: ItemKey, why: Unselected },
    /// An input that does not fit its own description (a bug, typed): the node, and which
    /// description it broke (rule 19).
    Malformed { node: PTy, why: MalformedWhy, cause: Option<Bad> },
    /// A value whose flow origins are not its type's slots (an opaque type, an alias, a trait
    /// object with predicate slots, a fn item with argument slots, a body's type) or not laid
    /// exactly: D156's C3, the flow laying slots, comes first.
    PositionsNotSlots { node: PTy },
    /// A value of a synthetic reference type (an overloaded deref's or index's temporary): the
    /// record names no type for it.
    Wrapped,
    /// A head clause `<X as Tr>::N == U` with regions: the contract has no projection-equality
    /// clause.
    ProjectionClause { clause: u32 },
    /// A `T: 'r` naming a clause the head did not lay.
    ClauseUnlaid { clause: u32 },
    /// The callee's head files a tie of its type parameter `param` to `trait_`'s lifetimes
    /// (`Facts::ties`, the old model) and lays no `Param(param): trait_<..>` clause column (the
    /// one model): the two records disagree, so what the trait's lifetimes are at the call is
    /// not known. Never read as "no clause" (that would leave the lifetimes free).
    TieUnlaid { param: u32, trait_: ItemKey },
    /// A clause fact the walk asked (a trait's, an associated type's or an opaque's clauses, an
    /// RPITIT's target) reads the head of `item`, which is not filed: the need, named
    /// (`crate::Refused::Unmade`, query-answers.md). Never read as "no clause".
    HeadUnmade { item: ItemKey },
    /// A clause fact or body-local input failed. Keep its original typed cause.
    FactRefused(crate::lower::LowerCause),
}

/// Which count of a call the one rule could not make ([`OneRuleWhy::Count`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CountAt {
    /// A generic argument of the call (`call_one`'s type-argument column).
    TypeArg,
    /// A value argument's or the destination's type, after its positions matched its slots.
    Value,
    /// A clause of the callee's head (a node of the heads' table).
    HeadClause,
    /// Inside the contract: blaze-borrow's walk met it (an instantiated type, an impl's value).
    Contract,
    /// A place of the body's own: its type's region slots (grain.rs `region_slots`, the one
    /// rule's grain) could not be counted. No call made it: the refusal's `callee` is the
    /// body's own item.
    Place,
}

impl CountAt {
    pub const ALL: [CountAt; 5] = [CountAt::TypeArg, CountAt::Value, CountAt::HeadClause, CountAt::Contract, CountAt::Place];

    pub const fn index(self) -> usize {
        match self {
            Self::TypeArg => 0,
            Self::Value => 1,
            Self::HeadClause => 2,
            Self::Contract => 3,
            Self::Place => 4,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            CountAt::TypeArg => "type argument",
            CountAt::Value => "value",
            CountAt::HeadClause => "head clause",
            CountAt::Contract => "in the contract",
            CountAt::Place => "a place",
        }
    }
}

/// Which description an input broke ([`OneRuleWhy::Malformed`]): blaze-borrow's [`Bad`]
/// (inside the contract), its payload dropped (the node is kept), then the adapter's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MalformedWhy {
    /// `Bad::ColumnLength`: a column or slot range not of its type's slot count.
    ColumnLength,
    /// `Bad::LifetimePast`: a lifetime past the item's parameters.
    LifetimePast,
    /// `Bad::LifetimeArgs`: the call's early-bound lifetime slots not the callee's count.
    LifetimeArgs,
    /// `Bad::TypeArg`: a type parameter the call gives no argument for.
    TypeArg,
    /// `Bad::ValueArgs`: the call's value arguments not the callee's count.
    ValueArgs,
    /// `Bad::LateUnmade`: a late-bound region the instantiation did not see.
    LateUnmade,
    /// `Bad::Unconstrained`: an impl parameter its header did not constrain.
    Unconstrained,
    /// `Bad::SlotPast`: a slot past the caller's origin column.
    SlotPast,
    /// `Bad::NoUniversal`: a caller's region with no origin.
    NoUniversal,
    /// `Bad::NoParamOrigin`: a caller's type parameter with no `ρ_T`.
    NoParamOrigin,
    /// `Bad::BodyParamsUnread`: a body type's captured parameters not given.
    BodyParamsUnread,
    /// `Bad::NoValue`: a selected impl with no `type` value.
    NoValue,
    /// `Bad::NotOfKind`: a node of another kind than the rule expected.
    NotOfKind,
    /// `Bad::HeaderKids`: an alias and its selected impl's header, children not one for one.
    HeaderKids,
    /// `Bad::StepBound`: the walk's step or depth bound (rule 18).
    StepBound,
    /// The adapter: a closure-holding call whose generic argument list and the rule's type
    /// arguments differ in length (`Lower::tie_closure_args`).
    ClosureArgCount,
    /// The adapter: a type argument whose positions are not its slot count
    /// (`Lower::tie_closure_args`).
    ClosureArgSlots,
    /// The adapter: an early-bound lifetime of the callee with no slot in the call's lifetime
    /// run (`Lower::tie_closure_args`).
    EarlyLifetimeSlot,
    /// The adapter: fresh slots past `u32` (`Lower::fresh_slots`).
    FreshSlots,
    /// The adapter: a value's slot range past `u32` (`Lower::value_slots`).
    ValueSlots,
    Narrowed,
    LifetimeRead,
}

impl MalformedWhy {
    pub const ALL: [MalformedWhy; 22] = [
        MalformedWhy::ColumnLength,
        MalformedWhy::LifetimePast,
        MalformedWhy::LifetimeArgs,
        MalformedWhy::TypeArg,
        MalformedWhy::ValueArgs,
        MalformedWhy::LateUnmade,
        MalformedWhy::Unconstrained,
        MalformedWhy::SlotPast,
        MalformedWhy::NoUniversal,
        MalformedWhy::NoParamOrigin,
        MalformedWhy::BodyParamsUnread,
        MalformedWhy::NoValue,
        MalformedWhy::NotOfKind,
        MalformedWhy::HeaderKids,
        MalformedWhy::StepBound,
        MalformedWhy::ClosureArgCount,
        MalformedWhy::ClosureArgSlots,
        MalformedWhy::EarlyLifetimeSlot,
        MalformedWhy::FreshSlots,
        MalformedWhy::ValueSlots,
        MalformedWhy::Narrowed,
        MalformedWhy::LifetimeRead,
    ];

    pub const fn index(self) -> usize {
        match self {
            Self::ColumnLength => 0,
            Self::LifetimePast => 1,
            Self::LifetimeArgs => 2,
            Self::TypeArg => 3,
            Self::ValueArgs => 4,
            Self::LateUnmade => 5,
            Self::Unconstrained => 6,
            Self::SlotPast => 7,
            Self::NoUniversal => 8,
            Self::NoParamOrigin => 9,
            Self::BodyParamsUnread => 10,
            Self::NoValue => 11,
            Self::NotOfKind => 12,
            Self::HeaderKids => 13,
            Self::StepBound => 14,
            Self::ClosureArgCount => 15,
            Self::ClosureArgSlots => 16,
            Self::EarlyLifetimeSlot => 17,
            Self::FreshSlots => 18,
            Self::ValueSlots => 19,
            Self::Narrowed => 20,
            Self::LifetimeRead => 21,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            MalformedWhy::ColumnLength => "a column not of its type's slot count",
            MalformedWhy::LifetimePast => "a lifetime past the item's parameters",
            MalformedWhy::LifetimeArgs => "early-bound lifetime slots not the callee's count",
            MalformedWhy::TypeArg => "a type parameter with no argument",
            MalformedWhy::ValueArgs => "value arguments not the callee's count",
            MalformedWhy::LateUnmade => "a late-bound region not instantiated",
            MalformedWhy::Unconstrained => "an impl parameter its header does not constrain",
            MalformedWhy::SlotPast => "a slot past the caller's column",
            MalformedWhy::NoUniversal => "a caller's region with no origin",
            MalformedWhy::NoParamOrigin => "a caller's type parameter with no origin",
            MalformedWhy::BodyParamsUnread => "a body type's captured parameters not given",
            MalformedWhy::NoValue => "a selected impl with no type value",
            MalformedWhy::NotOfKind => "a node of another kind than expected",
            MalformedWhy::HeaderKids => "an alias and its impl's header, children not one for one",
            MalformedWhy::StepBound => "the walk's step bound",
            MalformedWhy::ClosureArgCount => "adapter: generic arguments not the rule's type arguments",
            MalformedWhy::ClosureArgSlots => "adapter: a type argument's positions not its slots",
            MalformedWhy::EarlyLifetimeSlot => "adapter: an early-bound lifetime with no slot",
            MalformedWhy::FreshSlots => "adapter: fresh slots past u32",
            MalformedWhy::ValueSlots => "adapter: a value's slots past u32",
            MalformedWhy::Narrowed => "an index outside the target integer range",
            MalformedWhy::LifetimeRead => "a lifetime parameter read failed",
        }
    }

    fn of(b: Bad) -> MalformedWhy {
        match b {
            Bad::ColumnLength { .. } => MalformedWhy::ColumnLength,
            Bad::LifetimePast { .. } => MalformedWhy::LifetimePast,
            Bad::LifetimeArgs { .. } => MalformedWhy::LifetimeArgs,
            Bad::TypeArg { .. } => MalformedWhy::TypeArg,
            Bad::ValueArgs { .. } => MalformedWhy::ValueArgs,
            Bad::LateUnmade { .. } => MalformedWhy::LateUnmade,
            Bad::Unconstrained { .. } => MalformedWhy::Unconstrained,
            Bad::SlotPast { .. } => MalformedWhy::SlotPast,
            Bad::NoUniversal { .. } => MalformedWhy::NoUniversal,
            Bad::NoParamOrigin { .. } => MalformedWhy::NoParamOrigin,
            Bad::BodyParamsUnread => MalformedWhy::BodyParamsUnread,
            Bad::NoValue => MalformedWhy::NoValue,
            Bad::NotOfKind => MalformedWhy::NotOfKind,
            Bad::HeaderKids { .. } => MalformedWhy::HeaderKids,
            Bad::StepBound => MalformedWhy::StepBound,
            Bad::Narrowed(_) | Bad::Index { .. } => MalformedWhy::Narrowed,
            Bad::LifetimeRead { .. } => MalformedWhy::LifetimeRead,
        }
    }
}

/// [`NotSelected`], ordered.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Unselected {
    Generic,
    NotImpl,
    Unanswered,
    NoBound,
    HeadUnread,
    TwoSources,
    Builtin,
    GenericSelf(SelfHead),
    WhereProjection,
}

impl Unselected {
    fn of(n: NotSelected) -> Unselected {
        match n {
            NotSelected::Generic => Unselected::Generic,
            NotSelected::NotImpl => Unselected::NotImpl,
            NotSelected::Unanswered => Unselected::Unanswered,
            NotSelected::NoBound => Unselected::NoBound,
            NotSelected::HeadUnread => Unselected::HeadUnread,
            NotSelected::TwoSources => Unselected::TwoSources,
            NotSelected::Builtin => Unselected::Builtin,
            NotSelected::GenericSelf(h) => Unselected::GenericSelf(h),
            NotSelected::WhereProjection => Unselected::WhereProjection,
        }
    }
}

impl OneRuleWhy {
    /// A count not made, at `at`.
    pub(crate) fn counted(u: crate::Unknown, at: CountAt) -> OneRuleWhy {
        OneRuleWhy::Count { node: u.node, why: crate::lower::Uncounted::of(u), at }
    }

    fn of(r: Refused) -> OneRuleWhy {
        match r {
            Refused::Count { unknown, .. } => OneRuleWhy::counted(unknown, CountAt::Contract),
            Refused::Shape { a, b, why, .. } => OneRuleWhy::Shape { a, b, why },
            Refused::HigherRanked { node, binder, .. } => OneRuleWhy::HigherRanked { node, binder },
            Refused::Unselected { node, trait_, why, .. } => OneRuleWhy::Unselected { node, trait_, why: Unselected::of(why) },
            Refused::Malformed { node, what, .. } => OneRuleWhy::Malformed { node, why: MalformedWhy::of(what), cause: Some(what) },
            Refused::Unmade(need) => OneRuleWhy::HeadUnmade { item: need.item },
            Refused::Fact(why) => OneRuleWhy::FactRefused(crate::lower::LowerCause::Fact(why)),
        }
    }
}

/// The counts the one region counter reads, answered from the lowering's facts.
pub(crate) struct FactsArity<'f, F: Facts> {
    pub(crate) facts: &'f F,
}

impl<F: Facts> Arity for FactsArity<'_, F> {
    fn adt_lifetimes(&self, adt: ItemKey) -> Count {
        self.facts.adt(adt).map_or(Count::NotKnown, |a| Count::Known(a.lifetimes))
    }
    fn opaque_captures(&self, opaque: ItemKey) -> Count {
        self.facts.regions().opaque_captures(opaque).map_or(Count::NotKnown, Count::Known)
    }
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> Count {
        self.facts.alias_lifetimes(trait_, name).map_or(Count::NotKnown, Count::Known)
    }
    fn trait_lifetimes(&self, trait_: ItemKey) -> Count {
        self.facts.trait_lifetimes(trait_).map_or(Count::NotKnown, Count::Known)
    }
}

impl<F: Facts> Variances for FactsArity<'_, F> {
    /// The front end's computed variances; for `Box<T, A>` with none filed, covariant in both
    /// (the Reference's table, "Subtyping and Variance": `Box<T>` covariant; its head's fields
    /// hold a `Unique<T>` the front end does not compute through, as variance.rs
    /// `variances_by_positions` says). Read by the one rule alone (the old paths read
    /// `Facts::adt_variances` and `is_box` themselves).
    fn of(&self, adt: ItemKey) -> Option<&[Variance]> {
        const BOX: &[Variance] = &[Variance::Co, Variance::Co];
        match self.facts.adt_variances(adt) {
            Some(v) => Some(v),
            None => self.facts.adt(adt).filter(|a| a.is_box && a.lifetimes == 0).map(|_| BOX),
        }
    }
}

/// The impls the type checker selected at the call (`Checked::call_selections`), their regions
/// from the head records.
///
/// THE KEY. A row answers an ask when its trait and name match (a bound with no projection,
/// `ask.name` None, is answered by any row of the trait: a projection's row names the impl that
/// proves its trait, and the type checker files a bound-only row only where no projection row
/// has the same arguments, blaze-typeck rules/call.rs) AND its arguments `[Self, trait args..]`
/// are not proven different from the ask's, every region erased ([`AskArgs`]). Rows the key
/// does not tell apart must give one answer (the same `Selected`, impl arguments included):
/// two are [`NotSelected::TwoSources`], never a pick.
struct CallSel<'s, F: Facts, A: Allocator> {
    rows: &'s [Projected],
    /// All selections recorded across the body (`Checked::selected`): consulted only on exact
    /// structural `Keyed::Same` match when `rows` (the call's own expression) has no entry
    /// (e.g. `Expr::Await`, where `blaze-typeck::rules::await_impl` selects `IntoFuture` without
    /// duplicating its operand call's `projected` rows at the `.await` expression).
    body_rows: &'s [Projected],
    local: OnceCell<RowIndex<A>>,
    by_trait: &'s OnceCell<RowIndex<A>>,
    alloc: A,
    facts: &'s F,
    /// The checked record's table: a row's arguments and impl arguments are its types, and the
    /// caller's values' types are its types too (the walk's `Cx::types`).
    tys: PTys<'s>,
    /// Synthetic augmented clause slices for associated items whose declared trait bounds
    /// transitively imply `'static` via supertraits (`(assoc_item, lifetimes, views)`).
    extra_assoc: &'s [(ItemKey, u32, &'s [ClauseView<'s>])],
    /// `core::convert::From`, when known (coherent reflexive `impl<T> From<T> for T`).
    from_trait: Option<ItemKey>,
}

/// Encodes a closure's laid [`crate::lower::closure::SigSlot`]s into `out` as [`Region`]s for
/// `Owner::closure_sig`, returning `(nsig, rstart, rlen)`.
///
/// All closure-level late-bound lifetimes (`SigSlot::Late`) are canonicalized into binder `0`
/// (preserving equality between slots sharing `(binder, var)`), and inner higher-ranked binders
/// (`SigSlot::InnerBound`) are mapped to `1..u32::MAX` so no slot ever collides with `blaze-borrow`'s
/// `Region::Late { binder: u32::MAX, .. }` GAT-lifetime sentinel.
fn push_closure_sig_regs<A: Allocator + Copy>(
    sslots: &[crate::lower::closure::SigSlot],
    out: &mut ScratchVec<Region, A>,
    alloc: A,
) -> Option<(u32, u32, u32)> {
    let rstart = u32::try_from(out.len()).ok()?;
    let rlen = u32::try_from(sslots.len()).ok()?;
    rstart.checked_add(rlen)?;
    // Binder zero is outer, MAX is reserved. At most rlen distinct
    // inner binders and rlen fresh late variables can be allocated.
    if rlen == u32::MAX {
        return None;
    }
    let mut nsig = 0u32;
    for &s in sslots.iter() {
        if let crate::lower::closure::SigSlot::Owner(j) = s {
            nsig = nsig.max(j.checked_add(1)?);
        }
    }
    let mut late_map = BTreeMap::new_in(alloc);
    let mut inner_map = BTreeMap::new_in(alloc);
    let mut next_late = 0u32;
    for &s in sslots.iter() {
        out.push(match s {
            crate::lower::closure::SigSlot::Owner(j) => Region::Param(j),
            crate::lower::closure::SigSlot::Static => Region::Static,
            crate::lower::closure::SigSlot::Late(Some(key)) => {
                let var = *late_map.entry(key).or_insert_with(|| {
                    let v = next_late;
                    next_late += 1;
                    v
                });
                Region::Late { binder: 0, var }
            }
            crate::lower::closure::SigSlot::Late(None) => {
                let var = next_late;
                next_late += 1;
                Region::Late { binder: 0, var }
            }
            crate::lower::closure::SigSlot::InnerBound(b, var) => {
                let next = u32::try_from(inner_map.len()).ok()?.checked_add(1)?;
                let binder = *inner_map.entry(b).or_insert(next);
                Region::Late { binder, var }
            }
        });
    }
    Some((nsig, rstart, rlen))
}

/// Whether two recorded row selections name the same source: two `Selected::Impl` rows for the
/// same `imp` (e.g. filed before and after alias normalization with different `List` IDs) select
/// the exact same impl and are not conflicting sources.
fn same_selected(a: blaze_typeck::Selected, b: blaze_typeck::Selected) -> bool {
    a == b || matches!((a, b), (blaze_typeck::Selected::Impl { imp: i1, .. }, blaze_typeck::Selected::Impl { imp: i2, .. }) if i1 == i2)
}

/// A named projection can use another associated item's impl at a matching
/// prefix. Index every prefix incrementally, including the empty prefix.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum RowKey {
    All,
    Unread,
    Loose(u32),
    Exact(u32, u64),
}

type RowEntry = (ItemKey, RowKey, usize);
type RowIndex<A> = ScratchVec<RowEntry, A>;

/// Merge by original ordinal. In particular an unread or loose row may
/// precede the first exact row and participate in ambiguity diagnostics.
struct Candidates<'a> {
    rows: &'a [Projected],
    direct: core::ops::Range<usize>,
    buckets: [&'a [RowEntry]; 3],
    deferred: &'a [RowEntry],
}

impl<'a> Iterator for Candidates<'a> {
    type Item = (usize, &'a Projected);

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(i) = self.direct.next() {
            return Some((i, &self.rows[i]));
        }
        let i = self.buckets.iter().filter_map(|b| b.first().map(|row| row.2)).min()?;
        for bucket in self.buckets.iter_mut() {
            if bucket.first().map_or(false, |row| row.2 == i) {
                *bucket = &bucket[1..];
            }
        }
        Some((i, &self.rows[i]))
    }
}

/// Within an exact bucket, different associated names and GAT suffixes
/// often share the same interned argument prefix. Keep the last checked
/// slice per comparison mode for this ask only. A hash alone is never proof.
#[derive(Default)]
struct LastMatch<'a> {
    full: Option<(&'a [PTy], Keyed)>,
    prefix: Option<(&'a [PTy], bool)>,
}

impl<'a> LastMatch<'a> {
    fn compare(&mut self, list: &'a [PTy], args: &dyn AskArgs) -> Keyed {
        if let Some((prev, answer)) = self.full {
            if prev == list {
                return answer;
            }
        }
        // Exact buckets can run before earlier deferred rows. Neither may
        // turn a mismatch in the other into Unknown by exhausting its fuel.
        args.begin_row();
        let mut answer = Keyed::Same;
        for (k, &ty) in (0..u32::MAX).zip(list) {
            match args.compare(k, ty) {
                Keyed::Differ => {
                    answer = Keyed::Differ;
                    break;
                }
                Keyed::Unknown => answer = Keyed::Unknown,
                Keyed::Same => {}
            }
        }
        self.full = Some((list, answer));
        answer
    }

    fn same(&mut self, list: &'a [PTy], args: &dyn AskArgs) -> bool {
        if let Some((prev, answer)) = self.prefix {
            if prev == list {
                return answer;
            }
        }
        args.begin_row();
        let answer = (0..u32::MAX).zip(list).all(|(k, &ty)| args.compare(k, ty) == Keyed::Same);
        self.prefix = Some((list, answer));
        answer
    }
}

impl<'s, F: Facts, A: Allocator + Copy> CallSel<'s, F, A> {
    fn row_index(&self, rows: &[Projected], body: bool) -> RowIndex<A> {
        let mut index = ScratchVec::new_in(self.alloc);
        let arity = FactsArity { facts: self.facts };
        let types = Columns::new(self.tys, &arity, &arity);
        let mut seen = BTreeMap::new_in(self.alloc);
        for (i, row) in rows.iter().enumerate() {
            if body && matches!(row.selected, blaze_typeck::Selected::Unanswered) {
                continue;
            }
            let tr = row.trait_;
            let Ok(list) = self.tys.list(row.args) else {
                index.push((tr, RowKey::All, i));
                index.push((tr, RowKey::Unread, i));
                continue;
            };
            // One checked table interns types. Identical slices
            // compare together. Retain the first answer and first conflict,
            // separately for impl-only and unrestricted queries.
            let imp = matches!(row.selected, blaze_typeck::Selected::Impl { .. });
            let group = (tr, row.name, imp, list);
            if let Some((first, conflict)) = seen.get_mut(&group) {
                if *conflict || same_selected(*first, row.selected) {
                    continue;
                }
                *conflict = true;
            } else {
                seen.insert(group, (row.selected, false));
            }
            index.push((tr, RowKey::All, i));
            let mut key = crate::relate::SelectionKey::new();
            index.push((tr, RowKey::Exact(0, key.prefix().0), i));
            for (n, &ty) in (1..=u32::MAX).zip(list) {
                if key.push_row(ty, &types).is_none() {
                    index.push((tr, RowKey::Unread, i));
                    break;
                }
                let (hash, open) = key.prefix();
                index.push((tr, RowKey::Exact(n, hash), i));
                if open && !body {
                    index.push((tr, RowKey::Loose(n), i));
                }
            }
        }
        index.sort_unstable();
        index
    }

    fn candidates(&self, tr: ItemKey, args: &dyn AskArgs, prefix: Option<u32>, body: bool) -> Candidates<'_> {
        let (rows, cache) = if body { (self.body_rows, self.by_trait) } else { (self.rows, &self.local) };
        let mut result = Candidates { rows, direct: 0..0, buckets: [&[]; 3], deferred: &[] };
        // A small call-local scan is bounded and needs no arena storage.
        if !body && rows.len() <= 4 {
            result.direct = 0..rows.len();
            return result;
        }
        let index = cache.get_or_init(|| self.row_index(rows, body));
        let get = |key| {
            let lo = index.partition_point(|&(t, k, _)| (t, k) < (tr, key));
            let hi = index.partition_point(|&(t, k, _)| (t, k) <= (tr, key));
            &index[lo..hi]
        };
        if get(RowKey::All).is_empty() {
            return result;
        }
        // Short RPITIT rows use match_row at the ask's full arity.
        let count = args.count();
        let n = prefix.or(count);
        let keyed = n.filter(|&n| count.map_or(false, |c| c >= n)).and_then(|n| args.prefix_key(n).map(|key| (n, key)));
        if let Some((n, (hash, open))) = keyed {
            result.buckets[0] = get(RowKey::Exact(n, hash));
            result.buckets[1] = get(RowKey::Unread);
            if prefix.is_some() {
                // RPITIT reports loose conflicts even alongside an exact answer.
                result.buckets[2] = if open { get(RowKey::All) } else { get(RowKey::Loose(n)) };
            } else if !body {
                // Ordinary asks only consult loose answers after an exact miss.
                result.deferred = if open { get(RowKey::All) } else { get(RowKey::Loose(n)) };
            }
        } else {
            result.buckets[0] = get(RowKey::All);
        }
        result
    }

    /// How row `r`'s arguments compare against the ask's: `Differ` if any differs, `Same` if
    /// every argument matches structurally, `Unknown` otherwise.
    fn match_row(&self, r: &Projected, args: &dyn AskArgs, last: &mut LastMatch<'s>) -> Keyed {
        let (Ok(list), Some(n)) = (self.tys.list(r.args), args.count()) else { return Keyed::Unknown };
        if u32::try_from(list.len()).ok() != Some(n) {
            return Keyed::Differ;
        }
        last.compare(list, args)
    }

    fn match_prefix_exact(&self, r: &Projected, args: &dyn AskArgs, last: &mut LastMatch<'s>) -> bool {
        let (Ok(list), Some(n)) = (self.tys.list(r.args), args.count()) else { return false };
        let Ok(n) = usize::try_from(n) else { return false };
        n != 0 && list.get(..n).map_or(false, |prefix| last.same(prefix, args))
    }

    /// The head of row `r`'s `Self` argument (its first).
    fn self_head(&self, r: &Projected) -> SelfHead {
        let Some(&s) = self.tys.list(r.args).ok().and_then(|l| l.first()) else { return SelfHead::Unread };
        match self.tys.node(s) {
            Ok(PNode::Param(_)) => SelfHead::Param,
            Ok(PNode::Opaque(..)) => SelfHead::Opaque,
            Ok(PNode::Dynamic(_)) => SelfHead::Object,
            Ok(PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }) => SelfHead::Closure,
            Ok(PNode::Alias { .. }) => SelfHead::Alias,
            Ok(PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
               | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
               | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..)
               | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
               | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
               | PNode::Foreign(..)) => SelfHead::Other,
            Err(_) => SelfHead::Unread,
        }
    }

    /// The selected impl `imp` with `ntypes` type parameters, its header and asked value read.
    fn impl_at_count(&self, ask: Ask, imp: ItemKey, ntypes: u32) -> Selection<'_> {
        let regions = self.facts.regions();
        let (Ok((_, Some(trait_col))), Ok(params)) = (regions.impl_header(imp), regions.lifetime_params(imp)) else {
            return Selection::Not(NotSelected::HeadUnread);
        };
        // The header's trait column is subject-first (blaze-ladder heads_regions.rs
        // `header_trait`: `ExTrait(Tr, [SelfTy, A..])`), the form `ImplHead::trait_ref` takes.
        let head = ImplHead {
            imp,
            lifetimes: params.count(),
            types: ntypes,
            trait_ref: Typed { ty: trait_col.ty(), col: trait_col.as_slice() },
        };
        let value = match ask.name {
            None => None,
            Some(name) => {
                let Ok(v) = regions.impl_assoc(imp, name) else { return Selection::Not(NotSelected::HeadUnread) };
                let (Some(alias), Some(tr)) = (self.facts.alias_lifetimes(ask.trait_, name), self.facts.trait_lifetimes(ask.trait_)) else {
                    return Selection::Not(NotSelected::HeadUnread);
                };
                let Some(gat_lifetimes) = alias.checked_sub(tr) else { return Selection::Not(NotSelected::HeadUnread) };
                Some(ImplValue { value: Typed { ty: v.ty(), col: v.as_slice() }, gat_lifetimes })
            }
        };
        Selection::Impl { head, value }
    }

    /// The selected impl `imp` at its arguments `args`, its header and the asked value read.
    fn impl_at(&self, ask: Ask, imp: ItemKey, args: List) -> Selection<'_> {
        let Ok(types) = self.tys.list(args) else { return Selection::Not(NotSelected::HeadUnread) };
        let Ok(n) = u32::try_from(types.len()) else { return Selection::Not(NotSelected::HeadUnread) };
        self.impl_at_count(ask, imp, n)
    }

    /// An item's declared clauses and lifetime count from its head: both, or the head as the
    /// need, or the refused read as the error ([`head_read`]).
    fn item_clauses(&self, item: ItemKey) -> crate::Clauses<'_> {
        let regions = self.facts.regions();
        let views = head_read(regions.clauses(item))?;
        let both = and_head(views, regions.lifetime_params(item))?;
        Ok(both.map(|(views, params)| (params.count(), views)))
    }
}

/// `answer` zipped with the next head read of one question ([`head_read`]): the answers
/// [`Answer::zip`]ped (the first need kept), or a refused `next` that outranks `answer` and its
/// need ([`Answer::outranked_by`]). In order, as `?` on each read was, but the answer already
/// read is not dropped on the refusal's exit (it may hold a linear `Needed`).
fn and_head<T, U>(answer: Answer<T, HeadNeed>, next: Result<U, RegionsUnread>) -> Result<Answer<(T, U), HeadNeed>, FactRefused> {
    match head_read(next) {
        Ok(next) => Ok(answer.zip(next)),
        Err(refused) => Err(answer.outranked_by(refused)),
    }
}

impl<F: Facts, A: Allocator + Copy> Selected for CallSel<'_, F, A> {
    /// Unkeyed: every row of the trait and name, which must agree.
    fn select(&self, ask: Ask) -> Selection<'_> {
        self.select_keyed(ask, &Unkeyed)
    }

    /// The lowering's facts' answer (`Facts::trait_relates_nothing`: `Sized` and its kin,
    /// `Destruct`): typeck files no row for these (no lifetime, no projection), and none is
    /// needed.
    fn relates_nothing(&self, trait_: ItemKey) -> bool {
        self.facts.trait_relates_nothing(trait_)
    }
    fn is_auto_trait(&self, trait_: ItemKey) -> bool {
        self.facts.is_auto_trait(trait_)
    }
    fn is_zero_slot_builtin_assoc(&self, trait_: ItemKey, name: Name) -> bool {
        self.facts.is_zero_slot_builtin_assoc(trait_, name)
    }
    fn is_fn_trait(&self, trait_: ItemKey) -> bool {
        self.facts.is_fn_trait(trait_)
    }
    fn is_future_trait(&self, trait_: ItemKey) -> bool {
        self.facts.is_future_trait(trait_)
    }
    fn is_try_as_dyn_trait(&self, trait_: ItemKey) -> bool {
        self.facts.is_try_as_dyn_trait(trait_)
    }
    fn is_into_future_trait(&self, trait_: ItemKey) -> bool {
        self.facts.is_into_future_trait(trait_)
    }
    fn is_from_trait(&self, trait_: ItemKey) -> bool {
        self.from_trait == Some(trait_)
    }
    fn fn_def_sig(&self, item: ItemKey) -> Result<(blaze_typeck::region_facts::ParamsView<'_>, blaze_typeck::region_facts::ColView<'_>, ImplWhere<'_>), NotSelected> {
        // Not read: `HeadUnread`, passed up by blaze-borrow (relate.rs `builtin_fn_trait`).
        // Never an empty where-clause list: its outlives bounds are enforced at the proof, and
        // dropping them would accept a call that breaks one.
        let regions = self.facts.regions();
        let Ok(sig) = regions.sig(item) else { return Err(NotSelected::HeadUnread) };
        let (Ok(views), Ok(outlives)) = (regions.clauses(item), regions.outlives(item)) else {
            return Err(NotSelected::HeadUnread);
        };
        Ok((sig.params, sig.col, ImplWhere { params: sig.params.outlives(), outlives, views }))
    }
    /// The trait's head: its clauses and its lifetime count, both from the regions (the old
    /// `Facts::trait_lifetimes` second source is gone: one head answers both, or it is the need).
    fn trait_clauses(&self, trait_: ItemKey) -> crate::Clauses<'_> {
        self.item_clauses(trait_)
    }
    /// Absent where the lowering's facts name no such associated item: `Facts::assoc_item`'s
    /// `None` is "no such item" and "not known" at once until `Facts` is ported
    /// (tools/switches.txt), so this one absence is as good as that answer.
    fn assoc_clauses(&self, trait_: ItemKey, name: Name) -> crate::Clauses<'_> {
        let Some(assoc_item) = self.facts.assoc_item(trait_, name) else { return Ok(Answer::absent()) };
        if let Ok(i) = self.extra_assoc.binary_search_by_key(&assoc_item, |row| row.0) {
            let (_, lts, views) = self.extra_assoc[i];
            return Ok(Answer::have((lts, views)));
        }
        self.item_clauses(assoc_item)
    }
    fn opaque_clauses(&self, opaque: ItemKey) -> crate::Clauses<'_> {
        self.item_clauses(opaque)
    }
    /// Absent: no RPITIT opaque (`Facts::rpitit_opaque`, unported as `assoc_item` above), no
    /// impl selected for its trait here, or no impl fn and no default body twin. Two rows that
    /// disagree are an error (`TwoSources`), never a pick; a head not filed is the need.
    fn rpitit_target(&self, opaque: ItemKey, args: &dyn AskArgs) -> crate::Rpitit<'_> {
        let Some(info) = self.facts.rpitit_opaque(opaque) else { return Ok(Answer::absent()) };
        let answers = |r: &&Projected| {
            r.trait_ == info.trait_
                && (r.name == Some(info.name) || (r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::Impl { .. })))
        };
        let mut exact: Option<&Projected> = None;
        let mut loose: Option<&Projected> = None;
        let mut last = LastMatch::default();
        let prefix = usize::try_from(info.trait_types);
        for (_, r) in self.candidates(info.trait_, args, Some(info.trait_types), false).filter(|(_, r)| answers(r)) {
            let keyed = match self.tys.list(r.args) {
                Ok(list) => match prefix.ok().and_then(|n| list.get(..n)) {
                    Some(short) => last.compare(short, args),
                    None if r.name.is_some() => self.match_row(r, args, &mut last),
                    None => Keyed::Differ,
                },
                Err(_) => Keyed::Unknown,
            };
            match keyed {
                Keyed::Differ => continue,
                Keyed::Same => match exact {
                    None => exact = Some(r),
                    Some(f) if same_selected(f.selected, r.selected) => {}
                    Some(_) => return Err(FactRefused::TwoSources { opaque }),
                },
                Keyed::Unknown => match loose {
                    None => loose = Some(r),
                    Some(f) if same_selected(f.selected, r.selected) => {}
                    Some(_) => return Err(FactRefused::TwoSources { opaque }),
                },
            }
        }
        let Some(r) = exact.or(loose) else { return Ok(Answer::absent()) };
        let blaze_typeck::Selected::Impl { imp, args: imp_args } = r.selected else {
            return Ok(Answer::absent());
        };
        let Some(impl_fn) = self.facts.impl_fn(imp, info.fn_name) else {
            return Ok(match info.default_twin {
                Some(twin) => Answer::have(crate::RpititTarget::Twin { twin }),
                None => Answer::absent(),
            });
        };
        let Ok(types) = self.tys.list(imp_args) else { return Err(FactRefused::Malformed { item: imp }) };
        let Ok(ntypes) = u32::try_from(types.len()) else { return Err(FactRefused::Malformed { item: imp }) };
        let regions = self.facts.regions();
        // Every head read first, each an error or an answer; the first not filed is the need.
        // Each read zipped into the one answer as it is read (`and_head`): a later refusal
        // outranks the answer so far, never drops it.
        let header = head_read(regions.impl_header(imp))?;
        let header = and_head(header, regions.lifetime_params(imp))?;
        let header = and_head(header, regions.sig(impl_fn))?;
        let header = and_head(header, regions.sig(info.trait_fn))?;
        header
            .map(|((((_, trait_col), params), impl_sig), trait_sig)| {
                // A selected TRAIT impl whose header has no trait reference: malformed.
                let Some(trait_col) = trait_col else { return Err(FactRefused::Malformed { item: imp }) };
                let head = ImplHead {
                    imp,
                    lifetimes: params.count(),
                    types: ntypes,
                    trait_ref: Typed { ty: trait_col.ty(), col: trait_col.as_slice() },
                };
                Ok(crate::RpititTarget::ImplFn {
                    trait_: info.trait_,
                    head,
                    trait_types: info.trait_types,
                    impl_fn,
                    impl_params: impl_sig.params,
                    impl_col: impl_sig.col,
                    trait_col: trait_sig.col,
                })
            })
            .transpose()
    }

    fn is_rpitit_alias(&self, opaque: ItemKey, trait_: ItemKey, name: Name) -> bool {
        self.facts.rpitit_opaque(opaque).map_or(false, |info| info.trait_ == trait_ && info.name == name)
    }

    fn select_keyed(&self, ask: Ask, args: &dyn AskArgs) -> Selection<'_> {
        let answers = |r: &&Projected| {
            r.trait_ == ask.trait_
                && (ask.name.is_none()
                    || r.name == ask.name
                    || (r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::Impl { .. })))
        };
        // By Rust coherence, a `Selected::Impl` row for another associated item of the same trait
        // (e.g. a trait method's RPITIT row on `Bytes::from_request(req, state).await`) names the
        // same unique impl for every associated type of `ask.trait_` at identical `[Self, TraitArgs..]`.
        // Only accepted on an exact `Keyed::Same` prefix match so loose alias rows never collide.
        let other_assoc_impl = |r: &Projected| {
            r.trait_ == ask.trait_
                && ask.name.is_some()
                && r.name.is_some()
                && r.name != ask.name
                && matches!(r.selected, blaze_typeck::Selected::Impl { .. })
        };
        let mut last = LastMatch::default();
        let mut exact: Option<&Projected> = None;
        let mut exact_conflict = false;
        let mut loose: Option<&Projected> = None;
        let mut loose_conflict = false;
        let candidates = self.candidates(ask.trait_, args, None, false);
        let checked = candidates.buckets;
        let deferred = candidates.deferred;
        let mut first_loose = usize::MAX;
        for (i, r) in candidates {
            if answers(&r) {
                match self.match_row(r, args, &mut last) {
                    Keyed::Differ => continue,
                    Keyed::Same => match exact {
                        None => exact = Some(r),
                        Some(f) if same_selected(f.selected, r.selected) => {}
                        Some(_) => exact_conflict = true,
                    },
                    Keyed::Unknown => match loose {
                        None => {
                            loose = Some(r);
                            first_loose = i;
                        }
                        Some(f) if same_selected(f.selected, r.selected) => {}
                        Some(_) => loose_conflict = true,
                    },
                }
            } else if other_assoc_impl(r) && self.match_prefix_exact(r, args, &mut last) {
                match exact {
                    None => exact = Some(r),
                    Some(f) if same_selected(f.selected, r.selected) => {}
                    Some(_) => exact_conflict = true,
                }
            }
        }
        if exact.is_none() {
            for &(_, _, i) in deferred {
                let r = &self.rows[i];
                if !answers(&r) || checked.iter().any(|bucket| bucket.binary_search_by_key(&i, |row| row.2).is_ok()) {
                    continue;
                }
                // Hash mismatch forbids Same, but an alias or hole can still
                // compare Unknown. The earliest such row controls precedence.
                if self.match_row(r, args, &mut last) == Keyed::Unknown {
                    if loose.map_or(false, |f| !same_selected(f.selected, r.selected)) {
                        loose_conflict = true;
                    }
                    if i < first_loose {
                        loose = Some(r);
                        first_loose = i;
                    }
                }
            }
        }
        let loose_is_impl = loose.map_or(false, |r| matches!(r.selected, blaze_typeck::Selected::Impl { .. }));
        let found = if exact_conflict {
            return Selection::Not(NotSelected::TwoSources);
        } else if exact.is_some() {
            exact
        } else if loose_conflict && loose_is_impl {
            return Selection::Not(NotSelected::TwoSources);
        } else if loose_is_impl {
            loose
        } else if args.count().is_some() {
            // Fall back to exact `Keyed::Same` rows recorded elsewhere in the same body
            // (sound by Rust trait coherence: `(trait_, erased_args)` has one unique impl),
            // before letting a `Keyed::Unknown` non-impl row (e.g. a rigid alias from another
            // operand in the same call) shadow an exact body match or the owner's own impl.
            let mut body_exact: Option<&Projected> = None;
            let mut body_conflict = false;
            for (_, r) in self.candidates(ask.trait_, args, None, true) {
                let matched = (answers(&r) && self.match_row(r, args, &mut last) == Keyed::Same)
                    || (other_assoc_impl(r) && self.match_prefix_exact(r, args, &mut last));
                if matched {
                    match body_exact {
                        None => body_exact = Some(r),
                        Some(f) if same_selected(f.selected, r.selected) => {}
                        Some(_) => body_conflict = true,
                    }
                }
            }
            if body_conflict {
                return Selection::Not(NotSelected::TwoSources);
            }
            if body_exact.is_some() {
                body_exact
            } else if let Some(oti) = self.facts.owner_trait_impl(ask.trait_).filter(|oti| args.self_shape() == Some(oti.self_shape)) {
                return self.impl_at_count(ask, oti.imp, oti.generics);
            } else if loose_conflict {
                return Selection::Not(NotSelected::TwoSources);
            } else {
                loose
            }
        } else if loose_conflict {
            return Selection::Not(NotSelected::TwoSources);
        } else {
            loose
        };
        let Some(r) = found else {
            // If no call row answers, check the body owner's own enclosing trait impl (and its
            // supertrait impls for the same `SelfTy`, e.g. `Cloned<I>: Iterator` inside
            // `impl DoubleEndedIterator for Cloned<I>`).
            if let Some(oti) = self.facts.owner_trait_impl(ask.trait_).filter(|oti| args.self_shape() == Some(oti.self_shape)) {
                return self.impl_at_count(ask, oti.imp, oti.generics);
            }
            return Selection::Not(NotSelected::Unanswered);
        };
        match r.selected {
            blaze_typeck::Selected::Impl { imp, args } => self.impl_at(ask, imp, args),
            blaze_typeck::Selected::Generic => Selection::Not(NotSelected::GenericSelf(self.self_head(r))),
            // Ground, no impl, no where-clause past `Sized` in the caller: a builtin rule.
            blaze_typeck::Selected::NotImpl if r.global_env => Selection::Not(NotSelected::Builtin),
            blaze_typeck::Selected::NotImpl => Selection::Not(NotSelected::NotImpl),
            blaze_typeck::Selected::Unanswered => Selection::Not(NotSelected::Unanswered),
            // The source is named; the rule does not relate through it yet (the caller's own
            // `P: Tr<..>` subject is tied through `Owner::bound` before any row is asked).
            blaze_typeck::Selected::ParamEnv { .. } => Selection::Not(NotSelected::GenericSelf(SelfHead::Param)),
            blaze_typeck::Selected::OpaqueBound => Selection::Not(NotSelected::GenericSelf(SelfHead::Opaque)),
            blaze_typeck::Selected::ObjectBound => Selection::Not(NotSelected::GenericSelf(SelfHead::Object)),
            blaze_typeck::Selected::Builtin => Selection::Not(NotSelected::Builtin),
        }
    }

    /// The impl's where-clauses from its head record (blaze-ladder heads.rs `impl_` files them
    /// through heads_regions.rs `fill_clauses` after `impl_header_regions`, in the impl's
    /// numbering).
    fn impl_where(&self, imp: ItemKey) -> Result<ImplWhere<'_>, NotSelected> {
        let regions = self.facts.regions();
        let (Ok(views), Ok(outlives), Ok(params)) = (regions.clauses(imp), regions.outlives(imp), regions.lifetime_params(imp)) else {
            return Err(NotSelected::HeadUnread);
        };
        Ok(ImplWhere { params: params.outlives(), outlives, views })
    }
}

/// Pre-laid closure signatures of the caller body for `Owner::closure_sig`.
struct ClosureSigs<'s> {
    rows: &'s [(u32, PTy, u32, u32, u32, u32)],
    regs: &'s [Region],
}

impl<'s> ClosureSigs<'s> {
    fn of(&self, ordinal: u32) -> Option<crate::ClosureSig<'s>> {
        let i = self.rows.binary_search_by_key(&ordinal, |r| r.0).ok()?;
        let (_, sig_ty, ncap, nsig, start, len) = self.rows[i];
        let col = self.regs.get(usize::try_from(start).ok()?..usize::try_from(start.checked_add(len)?).ok()?)?;
        Some(crate::ClosureSig { sig_ty, ncap, nsig, col })
    }
}

/// The caller: its universal origins, its type parameters' `ρ_P`, its own `P: Tr<..>` bounds
/// (subject-first clause columns, `ExTrait(Tr, [P, ..])`).
struct CallOwner<'s, A: Allocator> {
    item: ItemKey,
    uni: &'s BTreeMap<Region, Origin, A>,
    params: &'s BTreeMap<u32, Origin, A>,
    bounds: &'s [ClauseView<'s>],
    sig: Option<Typed<'s>>,
    heads: &'s dyn RegionTypes,
    bodies: BodyParams<'s>,
    closures: ClosureSigs<'s>,
}

impl<A: Allocator + Copy> Owner for CallOwner<'_, A> {
    fn item(&self) -> ItemKey {
        self.item
    }
    fn universal(&self, r: Region) -> Option<Origin> {
        self.uni.get(&r).copied()
    }
    fn param(&self, p: u32) -> Option<Origin> {
        self.params.get(&p).copied()
    }
    fn bound(&self, p: u32, trait_: ItemKey) -> Option<Typed<'_>> {
        clause_of(self.heads, self.bounds, p, trait_).map(|cv| Typed { ty: cv.col.ty(), col: cv.col.as_slice() })
    }
    fn proj_bound(&self, p: u32, trait_: ItemKey, name: Name) -> Option<Typed<'_>> {
        proj_clause_of(self.heads, self.bounds, p, trait_, name).map(|cv| Typed { ty: cv.col.ty(), col: cv.col.as_slice() })
    }
    fn clauses(&self) -> &[ClauseView<'_>] {
        self.bounds
    }
    fn sig(&self) -> Option<Typed<'_>> {
        self.sig
    }
    fn closure_sig(&self, ordinal: u32) -> Option<crate::ClosureSig<'_>> {
        self.closures.of(ordinal)
    }
    fn body_params(&self, body: PTy) -> Option<&[u32]> {
        self.bodies.of(body)
    }
}

/// The clause `Param(p): trait_<..>` among `views` (subject-first, `ExTrait(trait_, [Param(p),
/// ..])`, read in the heads' table `heads`).
fn clause_of<'v>(heads: &dyn RegionTypes, views: &'v [ClauseView<'v>], p: u32, trait_: ItemKey) -> Option<&'v ClauseView<'v>> {
    views.iter().find(|cv| {
        let t = cv.col.ty();
        let Ok(PNode::ExTrait(k, _)) = heads.node(t) else { return false };
        let Some(subject) = heads.kids(t).ok().and_then(|kids| kids.get(0)) else { return false };
        k == trait_ && matches!(heads.node(subject), Ok(PNode::Param(q)) if q == p)
    })
}

/// The projection clause `Param(p): trait_<.., name = U>` among `views` (`ExProj`, subject-first).
fn proj_clause_of<'v>(heads: &dyn RegionTypes, views: &'v [ClauseView<'v>], p: u32, trait_: ItemKey, name: Name) -> Option<&'v ClauseView<'v>> {
    views.iter().find(|cv| {
        let t = cv.col.ty();
        let Ok(PNode::ExProj { trait_: k, name: n, .. }) = heads.node(t) else { return false };
        if k != trait_ || n != name {
            return false;
        }
        let Some(subject) = heads.kids(t).ok().and_then(|kids| kids.get(0)) else { return false };
        matches!(heads.node(subject), Ok(PNode::Param(q)) if q == p)
    })
}


/// Synthetic subject-first projection node built from an existential `dyn` `ExProj` predicate
/// (`args` holds `[subject, orig_args...]`) so `blaze-borrow`'s `Clause::ProjOf` proves it through
/// the exact same impl-header, impl-where, and associated-type normalization engine as calls.
struct UnsizeProj<'t> {
    synth: PTy,
    orig: PTy,
    args: &'t [PTy],
    term: PTy,
}

/// Extra nodes local to a single proof. Typeck files operator operands before
/// autoref, so the actual reference passed to a method may have no table row.
struct ExtendedTypes<'t> {
    inner: BodyTypes<'t>,
    projs: &'t [UnsizeProj<'t>],
    operands: &'t [Val],
}

impl ExtendedTypes<'_> {
    // Unsize projections are allocated downwards from MAX in table order.
    fn projection(&self, ty: PTy) -> Option<&UnsizeProj<'_>> {
        self.projs.get(usize::try_from(u32::MAX - ty.0).ok()?).filter(|p| p.synth == ty)
    }

    fn autoref(&self, ty: PTy) -> Option<(blaze_typeck::Mutbl, PTy)> {
        let Ok(i) = usize::try_from(u32::MAX - ty.0) else { return None };
        let v = self.operands.get(i)?;
        Some((v.ty.wrap?, v.ty.ty))
    }
}

impl RegionTypes for ExtendedTypes<'_> {
    fn node(&self, ty: PTy) -> Result<PNode, crate::Unknown> {
        if let Some((m, t)) = self.autoref(ty) {
            return Ok(PNode::Ref(m, t));
        }
        if let Some(p) = self.projection(ty) {
            return self.inner.node(p.orig);
        }
        self.inner.node(ty)
    }
    fn own(&self, ty: PTy) -> Result<SlotCount, crate::Unknown> {
        if self.autoref(ty).is_some() {
            return Ok(SlotCount::new(1));
        }
        if let Some(p) = self.projection(ty) {
            return self.inner.own(p.orig);
        }
        self.inner.own(ty)
    }
    fn kids(&self, ty: PTy) -> Result<crate::Kids<'_>, crate::Unknown> {
        if let Some((_, t)) = self.autoref(ty) {
            return Ok(crate::Kids::One(t));
        }
        if let Some(p) = self.projection(ty) {
            return Ok(crate::Kids::ListThen(p.args, p.term));
        }
        self.inner.kids(ty)
    }
    fn adt_variances(&self, adt: ItemKey) -> Option<&[Variance]> {
        self.inner.adt_variances(adt)
    }
}

/// Calls emit immediately. Predicate and field probes buffer edges until
/// the entire proof succeeds, but allocate origins in the same builder.
struct Sink<'s, A: Allocator + Copy> {
    b: &'s mut FlowBuilder<A>,
    static_: Origin,
    dyn_ph: &'s mut BTreeMap<u32, Origin, A>,
    subsets: Option<&'s mut ScratchVec<(Origin, Origin), A>>,
    created_existentials: Option<&'s mut ScratchVec<Origin, A>>,
    /// The planted control: drop the next subset.
    drop_next: bool,
}

impl<A: Allocator + Copy> Constraints for Sink<'_, A> {
    fn subset(&mut self, a: Origin, b: Origin) {
        if self.drop_next {
            self.drop_next = false;
            return;
        }
        if let Some(edges) = self.subsets.as_deref_mut() {
            edges.push((a, b));
        } else {
            self.b.subset(a, b);
        }
    }
    fn outlives_static(&mut self, a: Origin) {
        self.subset(a, self.static_);
    }
    fn fresh(&mut self, kind: Kind) -> Origin {
        let o = self.b.origin(kind == Kind::Placeholder);
        if kind == Kind::Placeholder {
            self.b.known(self.static_, o);
        } else if let Some(created) = self.created_existentials.as_deref_mut() {
            created.push(o);
        }
        o
    }
    fn dyn_placeholder(&mut self, ordinal: u32) -> Origin {
        super::dyn_placeholder_origin(self.dyn_ph, self.b, self.static_, ordinal)
    }
}

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: CallRule> Lower<'b, 'c, F, A, R> {
    fn nested_body_slots(&self, bodies: &mut ScratchVec<(PTy, SlotCount), A>, seen: &mut BTreeSet<PTy, A>, e: ExprId) -> Result<(), Refusal> {
        let mut next = 0;
        while let Some(&(ty, _)) = bodies.get(next) {
            let node = self.node(ty, e)?;
            next += 1;
            if let PNode::Closure { owner, ordinal, .. } = node {
                if owner == self.body.owner {
                    let Ok(row) = usize::try_from(ordinal) else { return self.refuse(Form::Bound, e) };
                    let Some(&sig) = self.ck.closures.column::<2>().get(row) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    self.body_slots_indexed(sig, bodies, seen, e)?;
                }
            } else if let PNode::Future(_, out, _) = node {
                self.body_slots_indexed(out, bodies, seen, e)?;
            }
        }
        bodies.sort_unstable_by_key(|row| row.0);
        Ok(())
    }

    /// The caller's parameters held by each body and, for a direct call or
    /// unsizing, the exact signatures available to the builtin Fn rules.
    /// None signals an unrepresentable row. Each caller keeps its own refusal.
    fn call_body_rows(
        &self,
        sc: &mut CallOneScratch<'b, A>,
        mode: BodyMode,
        e: ExprId,
    ) -> Result<Option<bool>, Refusal> {
        let arity = FactsArity { facts: self.facts };
        let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
        let mut all_laid = true;
        for &(t, total) in sc.bodies.iter() {
            sc.one.clear();
            if !matches!(mode, BodyMode::Untied) {
                self.walk_params(self.tys, t, e, &mut sc.one, true)?;
            }
            let (Ok(start), Ok(len)) = (u32::try_from(sc.held.len()), u32::try_from(sc.one.order.len())) else {
                return Ok(None);
            };
            if start.checked_add(len).is_none() {
                return Ok(None);
            }
            for &p in sc.one.order.iter() {
                sc.seen.insert(p);
                sc.held.push(p);
            }
            sc.body_rows.push((t, start, len));
            if !matches!(mode, BodyMode::Signatures) {
                continue;
            }
            let PNode::Closure { owner, ordinal, .. } = self.node(t, e)? else { continue };
            if owner != self.body.owner || sc.laid.get(&ordinal).is_some() {
                continue;
            }
            let Ok(row) = usize::try_from(ordinal) else { return self.refuse(Form::Bound, e) };
            let Some(&sig) = self.ck.closures.column::<2>().get(row) else {
                return self.refuse(Form::Malformed, e);
            };
            self.sig_slots(row, e, &mut sc.sslots)?;
            if !matches!(caller.count(sig), Ok(n) if n.len() == sc.sslots.len()) {
                all_laid = false;
                continue;
            }
            let Some((nsig, start, len)) = push_closure_sig_regs(&sc.sslots, &mut sc.closure_regs, self.alloc) else {
                return Ok(None);
            };
            let Some(ncap) = total.get().checked_sub(nsig) else { return self.refuse(Form::Malformed, e) };
            sc.closure_rows.push((ordinal, sig, ncap, nsig, start, len));
            sc.laid.insert(ordinal);
        }
        sc.closure_rows.sort_unstable_by_key(|row| row.0);
        Ok(Some(all_laid))
    }

    /// A missing owner signature or bound is a refusal, never an empty environment.
    fn owner_regions(
        &mut self,
        rows: &[(u32, PTy, u32, u32, u32, u32)],
        seen: &mut Params<A>,
        e: ExprId,
    ) -> Result<(Origin, crate::lower::SigLife<'b>, &'b [ClauseView<'b>]), Refusal> {
        let facts: &'b F = self.facts;
        let static_ = self.universal(Region::Static);
        let owner = self.body.owner;
        let own = match facts.sig(owner) {
            Ok(own) => own,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        let count = own.params().count();
        if count > MOST_WALK_STEPS {
            return self.refuse(Form::Bound, e);
        }
        for i in 0..count {
            self.universal(Region::Param(i));
        }
        let heads = facts.region_tys().unwrap_or(self.tys);
        let bounds = match facts.regions().clauses(owner) {
            Ok(b) => b,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        self.seed_owner_params(heads, Some(own.regions().col.ty()), bounds, rows, seen, e)?;
        Ok((static_, own, bounds))
    }

    /// Typeck selects a place operator by impl, without a method callee.
    /// Supply its actual Self and remaining trait arguments in caller-slot order.
    pub(super) fn prove_operator_impl(&mut self, imp: ItemKey, operands: &[(TyD, Option<PInfo>)], e: ExprId) -> Result<(), Refusal> {
        if !R::RELATES {
            return Ok(());
        }
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let tc = match regions.impl_header(imp) {
            Ok((_, Some(tc))) => tc,
            Ok((_, None)) => return self.refuse(Form::Malformed, e),
            Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
        };
        let lifetimes = match regions.lifetime_params(imp) {
            Ok(params) => params.count(),
            Err(u) => return self.refuse(Form::RegionsUnread { item: u.item, why: u.why }, e),
        };
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        sc.clear();
        let res = (|| {
            let arity = FactsArity { facts };
            let head_tys = facts.region_tys().unwrap_or(self.tys);
            let heads = Columns::new(head_tys, &arity, &arity);
            // Deref's unique impl lookup supplies no substitution list. Size
            // the environment by the declared parameter indices, including
            // parameters nested under a constructor or a zero-slot type.
            self.walk_params(head_tys, tc.ty(), e, &mut sc.one, false)?;
            let types = match sc.one.order.iter().max() {
                Some(&p) if p < MOST_POSITIONS => p + 1,
                Some(_) => return self.refuse(Form::Bound, e),
                None => 0,
            };
            let head = ImplHead { imp, lifetimes, types, trait_ref: Typed { ty: tc.ty(), col: tc.as_slice() } };
            for &(ty, _) in operands {
                self.body_slots_indexed(ty.ty, &mut sc.bodies, &mut sc.body_seen, e)?;
            }
            self.nested_body_slots(&mut sc.bodies, &mut sc.body_seen, e)?;
            if self.call_body_rows(&mut sc, BodyMode::Signatures, e)? != Some(true) {
                return self.one_refuse(imp, OneRuleWhy::Malformed { node: tc.ty(), why: MalformedWhy::BodyParamsUnread, cause: None }, e);
            }
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            for &(ty, at) in operands {
                sc.args.push(self.value_slots(ty, at, &caller, &mut sc.col, &mut sc.seen, imp, e)?);
            }
            let (static_, own, bounds) = self.owner_regions(&sc.closure_rows, &mut sc.seen, e)?;
            let sel = CallSel {
                rows: self.ck.call_selections(e),
                body_rows: &self.ck.selected,
                local: OnceCell::new(),
                by_trait: &sc.by_trait,
                alloc: self.alloc,
                facts,
                tys: self.tys,
                extra_assoc: &[],
                from_trait: self.from_trait,
            };
            let who = CallOwner {
                item: self.body.owner,
                uni: &self.uni_index,
                params: &self.param_index,
                bounds,
                sig: (!self.in_nested).then(|| {
                    let c = own.regions().col;
                    Typed { ty: c.ty(), col: c.as_slice() }
                }),
                heads: &heads,
                bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                closures: ClosureSigs { rows: &sc.closure_rows, regs: &sc.closure_regs },
            };
            let mut sink = Sink { b: &mut self.b, static_, dyn_ph: &mut self.dyn_bound_placeholders, subsets: None, created_existentials: None, drop_next: false };
            let mut cx = Cx { types: &caller, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
            match crate::relate::prove_operator_impl(&mut cx, head, &sc.args, self.alloc) {
                Ok(()) => Ok(()),
                Err(r) => self.one_refuse(imp, OneRuleWhy::of(r), e),
            }
        })();
        self.call_scratch = Some(sc);
        res
    }

    /// The call `site` related by the rule `R`.
    pub(crate) fn call_by_rule(&mut self, site: &CallSite<'_>) -> Result<(), Refusal> {
        R::call(self, site)
    }

    fn one_refuse<T>(&self, callee: ItemKey, why: OneRuleWhy, e: ExprId) -> Result<T, Refusal> {
        self.refuse(Form::OneRule { callee, why }, e)
    }

    /// THE ADAPTER: the call's contract inputs built from the lowering's (the callee's head,
    /// the call's generic arguments' and values' slots in one origin column, the selected
    /// impls), `crate::call` run, its constraints into the same flow.
    ///
    /// `output_override`: when `Some`, relates `site.tp` against this declared return type and
    /// slots instead of the fn signature's own output (used by `await_call::relate_awaited` for
    /// an `async fn`'s written output or an opaque `impl Future<Output = T>`'s `Output` term).
    ///
    /// `closures_related`: `false` only under the census's control ([`OneRuleUntied`]): no
    /// closure-argument tie, and every body type taken to hold no type parameter.
    pub(crate) fn call_one(&mut self, site: &CallSite<'_>, output_override: Option<Typed<'b>>, drop_first: bool, closures_related: bool) -> Result<(), Refusal> {
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        sc.clear();
        let res = self.call_one_in(site, output_override, drop_first, closures_related, None, &mut sc);
        self.call_scratch = Some(sc);
        res
    }

    /// Prove that *every* call through this pointer satisfies the item's contract.
    /// The aggregate statement already exists. Only the relation runs here, with
    /// the pointer's inputs as arguments and its output as the destination.
    pub(super) fn reify_fn_def_to_fn_ptr(&mut self, v: Val, tp: Place, ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if v.ty.wrap.is_some() || ty.wrap.is_some() {
            return Ok(false);
        }
        let PNode::FnDef(item, g) = self.node(v.ty.ty, e)? else { return Ok(false) };
        let PNode::FnPtr(..) = self.node(ty.ty, e)? else { return Ok(false) };
        if R::RELATES {
            let site = CallSite { e, vs: &[], ins: &[], tp, ty, out: self.info(tp), callee: Some((item, g)) };
            let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
            sc.clear();
            let res = self.call_one_in(&site, None, false, true, Some(v), &mut sc);
            self.call_scratch = Some(sc);
            res?;
        }
        Ok(true)
    }

    /// The rigid instance is local to this proof. Keeping the pointer's ordinary
    /// place column separate lets a subsequent read instantiate its binder anew.
    fn reification_origins(
        &mut self,
        kids: &[PTy],
        target: SlotRange,
        origins: &[Origin],
        e: ExprId,
    ) -> Result<ScratchVec<Origin, A>, Refusal> {
        let mut rigid = ScratchVec::new_in(self.alloc);
        rigid.extend_from_slice(origins);
        let record = (e, blaze_typeck::ClosureParamRegion::WRITTEN_CALLABLE);
        let mut regions = ScratchVec::new_in(self.alloc);
        let Some(n_inputs) = kids.len().checked_sub(1) else { return self.refuse(Form::Malformed, e) };
        if !self.written_regions(record).is_empty()
            && (!self.written_callable_slots(record, kids, n_inputs, false, true, &mut regions, e)?
                || regions.len() != target.count().len())
        {
            return self.refuse(Form::Malformed, e);
        }
        let mut bound = BTreeMap::new_in(self.alloc);
        let static_ = self.universal(Region::Static);
        for (i, slot) in target.slots().enumerate() {
            let Some(o) = rigid.get_mut(slot.index()) else { return self.refuse(Form::Malformed, e) };
            // A bare portable FnPtr carries no lifetime identities. Without a
            // written column, prove the stronger contract for independent slots.
            let key = match regions.get(i).copied() {
                Some(Region::Static) => {
                    self.b.subset(*o, static_);
                    self.b.subset(static_, *o);
                    *o = static_;
                    continue;
                }
                Some(r @ Region::Late { .. }) => r,
                Some(Region::Param(_)) => return self.refuse(Form::Malformed, e),
                None => {
                    let Ok(var) = u32::try_from(i) else { return self.refuse(Form::Bound, e) };
                    Region::Late { binder: 0, var }
                }
            };
            *o = *bound.entry(key).or_insert_with(|| {
                let ph = self.b.origin(true);
                self.b.known(static_, ph);
                ph
            });
        }
        Ok(rigid)
    }

    /// A missing signature is immaterial only for closed, region-free types.
    /// In particular a parameter or projection may have no slots here and
    /// still carry an obligation such as `T: 'static` in the missing head.
    pub(super) fn closed_call_type(&self, ty: TyD, e: ExprId) -> Result<bool, Refusal> {
        if ty.wrap.is_some() {
            return Ok(false);
        }
        let mut stack = crate::lower::TyStack::new(ty.ty, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let list = match self.node(t, e)? {
                PNode::Adt(k, l) => {
                    if self.adt_facts(k, e)?.lifetimes != 0 {
                        return Ok(false);
                    }
                    l
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) => l,
                PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                    stack.push(c);
                    continue;
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                | PNode::Str | PNode::Never | PNode::ConstValue { .. } | PNode::Foreign(_) => continue,
                PNode::Ref(..) | PNode::OutRef(_) | PNode::Param(_) | PNode::ConstParam(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(_) | PNode::FnDef(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Infer | PNode::Error => return Ok(false),
            };
            stack.extend_from_slice(self.list(list, e)?);
        }
        Ok(true)
    }

    fn call_one_in(
        &mut self,
        site: &CallSite<'_>,
        output_override: Option<Typed<'b>>,
        drop_first: bool,
        closures_related: bool,
        reify: Option<Val>,
        sc: &mut CallOneScratch<'b, A>,
    ) -> Result<(), Refusal> {
        let e = site.e;
        let facts: &'b F = self.facts;
        let missing = |form| {
            if reify.is_some() || output_override.is_some() || site.out.len != 0 || !self.closed_call_type(site.ty, e)? {
                return self.refuse(form, e);
            }
            for v in site.vs {
                if !self.closed_call_type(v.ty, e)? || matches!(v.at, At::Place(p) if self.info(p).len != 0) {
                    return self.refuse(form, e);
                }
            }
            if let Some((_, g)) = site.callee {
                for &t in self.list(g, e)? {
                    if !self.closed_call_type(TyD::of(t), e)? {
                        return self.refuse(form, e);
                    }
                }
            }
            Ok(())
        };
        let Some((item, g)) = site.callee else { return missing(Form::CalleeUnknown) };
        let life = match facts.sig(item) {
            Ok(l) => l,
            Err(unread) => return missing(Form::RegionsUnread { item: unread.item, why: unread.why }),
        };
        let arity = FactsArity { facts };
        // The caller's types counted in the rule's grain: under the slot grain each body type
        // of this body (a closure, an async block) its own slots (grain.rs `BodyTypes`), as its
        // value was laid; under the positions none, so the table is `Columns` alone.
        if <R::Grain as Grain>::SLOTS {
            for &t in self.list(g, e)? {
                self.body_slots_indexed(t, &mut sc.bodies, &mut sc.body_seen, e)?;
            }
            for v in site.vs.iter() {
                self.body_slots_indexed(v.ty.ty, &mut sc.bodies, &mut sc.body_seen, e)?;
            }
            self.body_slots_indexed(site.ty.ty, &mut sc.bodies, &mut sc.body_seen, e)?;
            self.nested_body_slots(&mut sc.bodies, &mut sc.body_seen, e)?;
        }
        let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
        let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let regions = facts.regions();
        let params = life.params();

        // The origin column: the early-bound lifetimes', each type argument's, each value's,
        // the destination's.
        let mut early = 0u32;
        let count = params.count();
        if count > MOST_WALK_STEPS {
            return self.refuse(Form::Bound, e);
        }
        for i in 0..count {
            match params.is_late(i) {
                Ok(false) => early += 1,
                Ok(true) => {}
                Err(_) => return self.refuse(Form::Malformed, e),
            }
        }
        // region_arity(FnDef) is zero. Only the type arguments have place
        // slots. Solve the erased early arguments once for the entire proof.
        let lifetimes = self.fresh_slots(&mut sc.col, early, item, e)?;
        let mut placed = if let Some(Val { at: At::Place(p), .. }) = reify {
            let pi = self.info(p);
            let Ok(width) = usize::try_from(pi.len) else { return self.refuse(Form::Bound, e) };
            let origins = &self.origs[self.origin_range(pi.start, width, e)?];
            if !pi.exact {
                return self.refuse(Form::Malformed, e);
            }
            sc.col.extend_from_slice(origins);
            let Some(range) = SlotRange::new(Slot::new(early), SlotCount::new(pi.len)) else {
                return self.refuse(Form::Bound, e);
            };
            Some(range)
        } else {
            None
        };
        let mut generic_slots = |this: &mut Self, col: &mut ScratchVec<Origin, A>, n| {
            if let Some(rest) = placed {
                let Some((at, tail)) = rest.split(SlotCount::new(n)) else { return this.refuse(Form::Malformed, e) };
                placed = Some(tail);
                Ok(at)
            } else {
                this.fresh_slots(col, n, item, e)
            }
        };
        for &t in self.list(g, e)? {
            let n = match caller.count(t) {
                Ok(n) => n.get(),
                Err(u) => return self.one_refuse(item, OneRuleWhy::counted(u, CountAt::TypeArg), e),
            };
            self.note_params(t, e, &mut sc.seen)?;
            let at = generic_slots(self, &mut sc.col, n)?;
            sc.types.push(Arg { ty: t, at });
        }
        if placed.map_or(false, |rest| rest.count() != SlotCount::ZERO) {
            return self.refuse(Form::Malformed, e);
        }
        let mut has_autoref = false;
        for (i, v) in site.vs.iter().enumerate() {
            let at = match v.at {
                At::Place(p) => Some(self.info(p)),
                At::Const => None,
            };
            let a = if v.ty.wrap.is_some() {
                has_autoref = true;
                let Ok(index) = u32::try_from(i) else { return self.refuse(Form::Bound, e) };
                let synthetic = PTy(u32::MAX - index);
                if self.tys.get(synthetic).is_some() {
                    return self.refuse(Form::Bound, e);
                }
                self.note_params(v.ty.ty, e, &mut sc.seen)?;
                let n = match caller.count(v.ty.ty) {
                    Ok(n) if n.get() < u32::MAX => n.get() + 1,
                    Ok(_) => return self.refuse(Form::Bound, e),
                    Err(u) => return self.one_refuse(item, OneRuleWhy::counted(u, CountAt::Value), e),
                };
                let Some(pi) = at else { return self.refuse(Form::Malformed, e) };
                self.place_slots(synthetic, n, pi, &mut sc.col, item, e)?
            } else {
                self.value_slots(v.ty, at, &caller, &mut sc.col, &mut sc.seen, item, e)?
            };
            sc.args.push(a);
        }
        let dest = self.value_slots(site.ty, Some(site.out), &caller, &mut sc.col, &mut sc.seen, item, e)?;
        let (dest, rigid) = if reify.is_some() {
            let PNode::FnPtr(list, _) = self.node(dest.ty, e)? else { return self.refuse(Form::Malformed, e) };
            let kids = self.list(list, e)?;
            let Some((&output, inputs)) = kids.split_last() else { return self.refuse(Form::Malformed, e) };
            let mut rest = dest.at;
            for &ty in inputs {
                let count = match caller.count(ty) {
                    Ok(n) => n,
                    Err(u) => return self.one_refuse(item, OneRuleWhy::counted(u, CountAt::Value), e),
                };
                let Some((at, tail)) = rest.split(count) else { return self.refuse(Form::Malformed, e) };
                sc.args.push(Arg { ty, at });
                rest = tail;
            }
            let rigid = if dest.at.count() == SlotCount::ZERO {
                None
            } else {
                let first = self.reification_origins(kids, dest.at, &sc.col, e)?;
                // A fixed generic argument cannot depend on the pointer's
                // binder. Two independent instantiations expose any path
                // through that argument from one placeholder to another,
                // even when the input and output share a bound variable.
                let second = if early != 0 || sc.types.iter().any(|a| a.at.count() != SlotCount::ZERO) {
                    Some(self.reification_origins(kids, dest.at, &sc.col, e)?)
                } else {
                    None
                };
                Some((first, second))
            };
            (Arg { ty: output, at: rest }, rigid)
        } else {
            (dest, None)
        };
        let mode = if closures_related { BodyMode::Signatures } else { BodyMode::Untied };
        if self.call_body_rows(sc, mode, e)?.is_none() {
            return self.refuse(Form::Bound, e);
        }
        let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);

        // The callee's signature and clauses, in the heads' table.
        let sig_output = match crate::inst::split_fn_col_into(&heads, item, life.regions().col, &mut sc.inputs) {
            Ok(out) => out,
            Err(r) => return self.one_refuse(item, OneRuleWhy::of(r), e),
        };
        let output = output_override.unwrap_or(sig_output);
        let views: &[ClauseView<'_>] = match regions.clauses(item) {
            Ok(v) => v,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        let outs: &[Outlives] = match regions.outlives(item) {
            Ok(o) => o,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        if !outs.is_empty() {
            for (i, cv) in views.iter().enumerate() {
                sc.clause_index.push((cv.nth, i));
            }
            sc.clause_index.sort_unstable_by_key(|&row| row);
            sc.declared.extend_from_slice(params.outlives());
            sc.declared.sort_unstable_by_key(|&pair| pair);
        }
        for o in outs.iter() {
            match *o {
                Outlives::Type { clause, region } => {
                    let lo = sc.clause_index.partition_point(|&(nth, _)| nth < clause);
                    let Some(&(_, i)) = sc.clause_index.get(lo).filter(|row| row.0 == clause) else {
                        return self.one_refuse(item, OneRuleWhy::ClauseUnlaid { clause }, e);
                    };
                    let Some(cv) = views.get(i) else { return self.one_refuse(item, OneRuleWhy::ClauseUnlaid { clause }, e) };
                    sc.subjects.push(clause);
                    sc.clauses.push(ClauseIn::TypeOutlives { subject: Typed { ty: cv.col.ty(), col: cv.col.as_slice() }, region });
                }
                Outlives::Region { long, short } => {
                    if sc.declared.binary_search(&(long, short)).is_err() {
                        sc.clauses.push(ClauseIn::RegionOutlives { long, short });
                    }
                }
            }
        }
        // When a closure argument of this body has its exact signature laid in `closure_rows`,
        // `blaze-borrow`'s builtin `Fn*` rule proves its `Fn*` and `Output` clauses directly
        // without coarse `tie_closure_args`. Skip signature clauses only for
        // closures whose exact signature was unavailable.
        let mut need_coarse_closure_tie = false;
        for &t in self.list(g, e)? {
            let PNode::Closure { owner, ordinal, .. } = self.node(t, e)? else { continue };
            if owner != self.body.owner {
                continue;
            }
            if sc.laid.get(&ordinal).is_some() {
                continue;
            }
            if reify.is_some() {
                // No closure argument expression exists at a reification site.
                // A coarse argument tie cannot replace the item's Fn* clauses.
                return self.refuse(Form::Malformed, e);
            }
            need_coarse_closure_tie = true;
            let Ok(row) = usize::try_from(ordinal) else { return self.refuse(Form::Bound, e) };
            if let Some(&blaze_typeck::SigFrom::Clause { nth, output, output_trait, .. }) = self.ck.closures.column::<4>().get(row)
            {
                if !self.sig_from_call(row, e)? {
                    continue;
                }
                sc.subjects.push(nth);
                if let (None, Some(o)) = (output_trait, output) {
                    sc.subjects.push(o);
                }
            }
        }
        // Every other trait and projection clause, ITS COLUMN EMPTY OR NOT. An empty column
        // says the clause writes no region (`T: Marker`, `I: Iterator<Item = T>`), not that its
        // instance holds none: skipping it was LOOSER than Rust (`need::<&'x u8>` under `T:
        // Marker` with `impl Marker for &'static u8` asks `'x: 'static`, E0597 in rustc).
        // blaze-borrow relates it: nothing where the instance names no region of the call
        // (relate.rs `inert`), else tied through the selected impl or the caller's bound, or
        // refused by name. A projection clause that writes a region stays refused here.
        sc.subjects.sort_unstable_by_key(|&nth| nth);
        for cv in views.iter() {
            if sc.subjects.binary_search(&cv.nth).is_ok() {
                continue;
            }
            let clause = Typed { ty: cv.col.ty(), col: cv.col.as_slice() };
            match heads.node(cv.col.ty()) {
                Ok(PNode::ExTrait(..)) => sc.clauses.push(ClauseIn::TraitOf { trait_ref: clause, binders: cv.binders }),
                Ok(PNode::ExProj { .. }) => sc.clauses.push(ClauseIn::ProjOf { proj: clause, binders: cv.binders }),
                Ok(PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                   | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                   | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                   | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                   | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                   | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                   | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExAuto(..) | PNode::Foreign(..)) => {}
                Err(u) => return self.one_refuse(item, OneRuleWhy::counted(u, CountAt::HeadClause), e),
            }
        }
        // Every tie the head files (the old model) is a clause it lays (the one model). Where
        // one is missing, the trait's lifetimes at the call are not known: a typed refusal,
        // never a call related as if the clause were not there.
        if let Some(ties) = facts.ties(item) {
            for row in ties.rows.iter().filter(|r| r.hi > r.lo) {
                if clause_of(&heads, views, row.param, row.trait_).is_none() {
                    return self.one_refuse(item, OneRuleWhy::TieUnlaid { param: row.param, trait_: row.trait_ }, e);
                }
            }
        }
        // The caller's regions the rule may name: `'static`, its own lifetimes, the `ρ_P` of
        // each type parameter its values hold. Made now, as the old paths make them when met.
        let owner = self.body.owner;
        let (static_, own, bounds) = self.owner_regions(&sc.closure_rows, &mut sc.seen, e)?;
        let head_tys = facts.region_tys().unwrap_or(self.tys);
        let c_variadic = facts.callee(item).map_or(false, |c| c.c_variadic);
        let use_filtered = reify.is_none() && !c_variadic
            && sc.args.len() > sc.inputs.len()
            && self.strip_legacy_const_args(e, g, &heads, &sc.args, &sc.inputs, &mut sc.filtered_args)?;
        // Keep operands and their synthetic autoref IDs in evaluation order. Select the
        // corresponding formal columns *after* splitting the full signature, so a default
        // contributes no caller place and cannot shift a later input or the result.
        let supplied = sc.args.len();
        let formal = sc.inputs.len();
        let inputs = if reify.is_none() && !c_variadic && supplied <= formal
            && matches!(self.expr(e)?, blaze_typeck::Expr::Call { .. } | blaze_typeck::Expr::MethodCall { .. })
            && self.validate_call_slots(e, supplied, formal)?
        {
            for source in 0..supplied {
                let slot = self.call_param_slot(e, source, supplied, formal)?;
                let Some(&input) = sc.inputs.get(slot) else { return self.refuse(Form::Malformed, e) };
                sc.supplied_inputs.push(input);
            }
            &sc.supplied_inputs[..]
        } else {
            &sc.inputs[..]
        };
        let sig = Sig { item, params, inputs, output, clauses: &sc.clauses };
        if !self.in_nested && self.sig_alias_outlives.is_none() {
            let collected = self.collect_sig_alias_outlives(head_tys, own.regions().col, own.params().outlives(), e)?;
            self.sig_alias_outlives = Some(collected);
        }
        let mut all_bounds: ScratchVec<ClauseView<'_>, A> = ScratchVec::new_in(self.alloc);
        let override_bounds = self.sig_alias_outlives.as_ref().filter(|extra| !self.in_nested && !extra.is_empty());
        let has_sig_alias_override = override_bounds.is_some();
        let effective_bounds: &[ClauseView<'_>] = if let Some(extra) = override_bounds {
            all_bounds.extend_from_slice(bounds);
            for (rc, rhs) in extra.iter() {
                all_bounds.push(ClauseView { nth: u32::MAX, binders: 0, col: ColView::of(rc), outlives: Some(*rhs) });
            }
            &all_bounds[..]
        } else {
            bounds
        };
        let mut extra_assoc_cols: ScratchVec<RegionCol<A>, A> = ScratchVec::new_in(self.alloc);
        let mut extra_assoc_meta: ScratchVec<(ItemKey, u32, &[ClauseView<'_>], usize), A> = ScratchVec::new_in(self.alloc);
        self.collect_assoc_supertrait_static(g, head_tys, &mut extra_assoc_cols, &mut extra_assoc_meta, e)?;
        let mut extra_assoc_views: ScratchVec<ClauseView<'_>, A> = ScratchVec::new_in(self.alloc);
        let mut extra_assoc_ranges: ScratchVec<(ItemKey, u32, usize, usize), A> = ScratchVec::new_in(self.alloc);
        for &(assoc_item, lts, orig_views, col_idx) in extra_assoc_meta.iter() {
            let Some(rc) = extra_assoc_cols.get(col_idx) else { return self.refuse(Form::Malformed, e) };
            let lo = extra_assoc_views.len();
            extra_assoc_views.extend_from_slice(orig_views);
            extra_assoc_views.push(ClauseView { nth: u32::MAX, binders: 0, col: ColView::of(rc), outlives: Some(Region::Static) });
            let hi = extra_assoc_views.len();
            extra_assoc_ranges.push((assoc_item, lts, lo, hi));
        }
        let mut extra_assoc_slices: ScratchVec<(ItemKey, u32, &[ClauseView<'_>]), A> = ScratchVec::new_in(self.alloc);
        for &(assoc_item, lts, lo, hi) in extra_assoc_ranges.iter() {
            let Some(slice) = extra_assoc_views.get(lo..hi) else { return self.refuse(Form::Malformed, e) };
            extra_assoc_slices.push((assoc_item, lts, slice));
        }
        extra_assoc_slices.sort_unstable_by_key(|row| row.0);
        let sel = CallSel {
            rows: self.ck.call_selections(e),
            body_rows: &self.ck.selected,
            local: OnceCell::new(),
            by_trait: &sc.by_trait,
            alloc: self.alloc,
            facts,
            tys: self.tys,
            extra_assoc: &extra_assoc_slices[..],
            from_trait: self.from_trait,
        };
        let res = {
            let who = CallOwner {
                item: owner,
                uni: &self.uni_index,
                params: &self.param_index,
                bounds: effective_bounds,
                sig: (!self.in_nested && !has_sig_alias_override).then(|| {
                    let c = own.regions().col;
                    Typed { ty: c.ty(), col: c.as_slice() }
                }),
                heads: &heads,
                bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                closures: ClosureSigs { rows: &sc.closure_rows, regs: &sc.closure_regs },
            };
            let mut sink = Sink { b: &mut self.b, static_, dyn_ph: &mut self.dyn_bound_placeholders, subsets: None, created_existentials: None, drop_next: drop_first };
            let types = ExtendedTypes { inner: caller, projs: &[], operands: site.vs };
            let types: &dyn RegionTypes = if has_autoref { &types } else { &types.inner };
            let mut cx = Cx { types, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
            let call_args = if use_filtered {
                &sc.filtered_args[..]
            } else {
                match sc.args.get(..sc.inputs.len()) {
                    // C-variadic trailing arguments (`...`, e.g. `libc::syscall(SYS_futex, &FD, op, max)`):
                    // `extern "C" fn(..., ...)` cannot bind any lifetime from `...` into its fixed
                    // parameters, return type, or where-clauses, and each trailing operand's borrow
                    // is already lowered and live at the call site before `call_in` runs.
                    Some(fixed) if reify.is_none() && c_variadic => fixed,
                    Some(_) | None => &sc.args[..],
                }
            };
            let generics = GenericArgs { lifetimes, types: &sc.types };
            let mut result = crate::call_in(&mut cx, Callee::Fn(sig), generics, call_args, dest, &mut sc.borrow);
            if let Some((first, second)) = &rigid {
                for instance in core::iter::once(first).chain(second.iter()) {
                    cx.origins = instance;
                    result = result.and_then(|()| crate::call_in(&mut cx, Callee::Fn(sig), generics, call_args, dest, &mut sc.borrow));
                }
            }
            result
        };
        if let Err(r) = res {
            return self.one_refuse(item, OneRuleWhy::of(r), e);
        }
        if !closures_related || !need_coarse_closure_tie {
            return Ok(());
        }
        self.tie_closure_args(item, g, params, lifetimes, &sc.types, &sc.col, e)
    }

    /// Strips `#[rustc_legacy_const_generics]` arguments (e.g. `core::arch::aarch64::vget_lane_u64(v, 0)`,
    /// `vshrn_n_u16(v, 4)`) from `args` so `blaze_borrow::call_in` sees only the fn's value inputs.
    ///
    /// Type-checking keeps legacy const arguments in `Expr::Call { args }` so every expression is
    /// typed, while binding their constant values into the callee's generic argument list `g`
    /// (`blaze-typeck/src/rules/legacy_const.rs`). This strips `extra = args.len() - inputs.len()`
    /// arguments ONLY when:
    /// 1. `e` is a plain-path call with no written generic arguments (`!last.has_args`, no
    ///    anchor/lang — the exact rule of `rustc_ast_lowering::lower_legacy_const_generics`),
    /// 2. `g` carries at least `extra` const generic arguments (`ConstValue`/`ConstParam`),
    /// 3. every stripped argument has `0` region slots, a primitive scalar const type
    ///    (`Int`/`Uint`/`Bool`/`Char`) matching its const generic's type, and a constant-form AST
    ///    expression (literal, negated int literal, non-local path, or `BodyView::legacy_args`),
    /// 4. the remaining `inputs.len()` arguments align slot-count- and head-compatibly with `inputs`.
    fn strip_legacy_const_args(
        &self,
        e: ExprId,
        g: List,
        heads: &dyn RegionTypes,
        args: &[Arg],
        inputs: &[Typed<'_>],
        out: &mut ScratchVec<Arg, A>,
    ) -> Result<bool, Refusal> {
        const MAX_ARGS: usize = 64;
        const MAX_EXTRA: usize = 16;
        out.clear();
        let n = args.len();
        let m = inputs.len();
        let Some(extra) = n.checked_sub(m) else {
            return Ok(false);
        };
        if extra == 0 || n > MAX_ARGS || extra > MAX_EXTRA {
            return Ok(false);
        }
        let blaze_typeck::Expr::Call { callee, args: ast_args_list } = self.expr(e)? else {
            return Ok(false);
        };
        let blaze_typeck::Expr::Path(path_idx) = self.expr(callee)? else {
            return Ok(false);
        };
        let Ok(path_ix) = usize::try_from(path_idx.0) else {
            return Ok(false);
        };
        let Some(path) = self.body.paths.get(path_ix) else {
            return Ok(false);
        };
        if path.anchor.is_some() || path.lang.is_some() {
            return Ok(false);
        }
        let Ok(seg_start) = usize::try_from(path.segments.start) else {
            return Ok(false);
        };
        let Ok(seg_len) = usize::try_from(path.segments.len) else {
            return Ok(false);
        };
        let Some(segs) = seg_start.checked_add(seg_len).and_then(|end| self.body.segments.get(seg_start..end)) else {
            return Ok(false);
        };
        if !segs.last().map_or(false, |last| !last.has_args) {
            return Ok(false);
        }
        let Ok(arg_start) = usize::try_from(ast_args_list.start) else {
            return Ok(false);
        };
        let Ok(arg_len) = usize::try_from(ast_args_list.len) else {
            return Ok(false);
        };
        let Some(ast_args) = arg_start.checked_add(arg_len).and_then(|end| self.body.expr_lists.get(arg_start..end)) else {
            return Ok(false);
        };
        if ast_args.len() != n {
            return Ok(false);
        }
        // Collect the callee's const generic arguments (`ConstValue` carries its scalar type).
        let mut const_tys: [Option<PTy>; MAX_EXTRA] = [None; MAX_EXTRA];
        let mut n_const = 0usize;
        for &ga in self.list(g, e)? {
            let node = self.node(ga, e)?;
            if let PNode::ConstValue { ty, .. } = node {
                if let Some(slot) = const_tys.get_mut(n_const) {
                    *slot = Some(ty);
                }
                n_const += 1;
            } else if let PNode::ConstParam(_) = node {
                n_const += 1;
            }
        }
        if n_const < extra {
            return Ok(false);
        }
        let Some(const_tys_extra) = const_tys.get(..extra) else {
            return Ok(false);
        };
        let is_const_form = |arg_expr: ExprId| -> Result<bool, Refusal> {
            use blaze_typeck::{Def, Expr, Lit, UnOp};
            if self.body.legacy_args.binary_search_by_key(&arg_expr, |&(id, _)| id).is_ok() {
                return Ok(true);
            }
            let (id, expr) = self.unparen(arg_expr)?;
            if let Expr::Unary { op: UnOp::Neg, operand } = expr {
                return Ok(matches!(self.unparen(operand)?.1, Expr::Lit(Lit::Int(_))));
            }
            Ok(matches!(expr, Expr::Lit(Lit::Int(_) | Lit::Bool(_) | Lit::Char))
                || (matches!(expr, Expr::Path(_)) && matches!(self.expr_def(id), Some(Def::Const(_) | Def::TyParam(_)))))
        };
        let mut can_drop_mask: [u32; MAX_ARGS] = [0; MAX_ARGS];
        for ((arg, &ast_arg), mask_slot) in args.iter().zip(ast_args.iter()).zip(can_drop_mask.iter_mut()) {
            if arg.at.count().get() != 0 {
                continue;
            }
            let anode = self.node(arg.ty, e)?;
            if !matches!(anode, PNode::Int(_) | PNode::Uint(_) | PNode::Bool | PNode::Char) {
                continue;
            }
            if !is_const_form(ast_arg)? {
                continue;
            }
            let mut mask = 0u32;
            for (k, &cty_opt) in const_tys_extra.iter().enumerate() {
                let ty_ok = match cty_opt {
                    Some(cty) => self.node(cty, e)? == anode,
                    None => true,
                };
                if ty_ok {
                    mask |= 1u32 << k;
                }
            }
            *mask_slot = mask;
        }
        let matches_input = |arg: &Arg, input: Typed<'_>| -> Result<bool, Refusal> {
            let Ok(in_count) = heads.count(input.ty) else {
                return Ok(false);
            };
            let Ok(inode) = heads.node(input.ty) else {
                return Ok(false);
            };
            if matches!(inode, PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer) {
                return Ok(true);
            }
            if arg.at.count().get() < in_count.get() {
                return Ok(false);
            }
            let anode = self.node(arg.ty, e)?;
            Ok(match inode {
                PNode::Bool | PNode::Char | PNode::Str | PNode::Never | PNode::Int(_) | PNode::Uint(_)
                | PNode::Float(_) | PNode::Foreign(_) => anode == inode,
                PNode::OutRef(_) => matches!(anode, PNode::OutRef(_)),
                PNode::Slice(_) => matches!(anode, PNode::Slice(_)),
                PNode::Array(..) => matches!(anode, PNode::Array(..)),
                PNode::Tuple(_) => matches!(anode, PNode::Tuple(_)),
                PNode::Record(..) => matches!(anode, PNode::Record(..)),
                PNode::Union(_) => matches!(anode, PNode::Union(_)),
                PNode::FnPtr(..) => matches!(anode, PNode::FnPtr(..)),
                PNode::Dynamic(_) => matches!(anode, PNode::Dynamic(_)),
                PNode::Pat(..) => matches!(anode, PNode::Pat(..)),
                PNode::Ref(m, _) => matches!(anode, PNode::Ref(other, _) if other == m),
                PNode::Ptr(m, _) => matches!(anode, PNode::Ptr(other, _) if other == m),
                PNode::Adt(k, _) => matches!(anode, PNode::Adt(other, _) if other == k),
                PNode::FnDef(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(..) => false,
            })
        };
        // DP over `(i, k)` where `i` is argument index (`0..=n`) and `k` is number of dropped
        // legacy const arguments so far (`0..=extra`), so matched value input index is `j = i - k`.
        // Bit k records whether suffix i can finish with k drops already made.
        // MAX_EXTRA is 16, so a row fits in a register.
        let mut can = [0u32; MAX_ARGS + 1];
        can[n] = 1 << extra;
        for i in (0..n).rev() {
            let next = can[i + 1];
            let mut row = (next >> 1) & can_drop_mask[i];
            for k in i.saturating_sub(m)..=i.min(extra) {
                let bit = 1 << k;
                if next & bit == 0 {
                    continue;
                }
                let Some(&input) = inputs.get(i - k) else { continue };
                if matches_input(&args[i], input)? {
                    row |= bit;
                }
            }
            can[i] = row;
        }
        if can[0] & 1 == 0 {
            return Ok(false);
        }
        // A reachable suffix admits at least one transition. Prefer dropping
        // a const argument when both transitions fit the same scalar input.
        let mut k = 0usize;
        for (i, &arg) in args.iter().enumerate() {
            if (can[i + 1] >> 1) & can_drop_mask[i] & (1 << k) != 0 {
                k += 1;
            } else {
                out.push(arg);
            }
        }
        if out.len() != m || k != extra {
            out.clear();
            return Ok(false);
        }
        Ok(true)
    }

    /// Walks the body owner's head signature column (`head_tys`, `sig_col`) once per body and
    /// extracts RFC 1214 ADT-implied outlives bounds on `PNode::Alias` type arguments (e.g.
    /// `&mut MutexGuard<'g, C::RawMutex, T>` where `MutexGuard` holds `&'a Mutex<R, T>` implies
    /// `C::RawMutex: 'g`). When at least one ADT-implied alias bound is present, also captures
    /// `&'r <Alias>` bounds from the signature and keeps one bound per maximal class of
    /// mutually outliving regions, so `blaze-borrow`'s
    /// `alias_assumed_outlives` sees the maximal unique bound `C::RawMutex: 'g` directly.
    pub(super) fn collect_sig_alias_outlives(
        &self,
        head_tys: PTys<'_>,
        sig_col: ColView<'_>,
        own_outlives: &[(Region, Region)],
        e: ExprId,
    ) -> Result<ScratchVec<(RegionCol<A>, Region), A>, Refusal> {
        let mut raw: ScratchVec<(RegionCol<A>, Region), A> = ScratchVec::new_in(self.alloc);
        let facts: &'b F = self.facts;
        let arity = FactsArity { facts };
        let slots = sig_col.as_slice();
        let mut stack: ScratchVec<(PTy, Option<Region>), A> = ScratchVec::new_in(self.alloc);
        stack.push((sig_col.ty(), None));
        let mut cursor = 0usize;
        let mut steps = 0u32;
        let mut has_adt_alias = false;
        let mut extracted: ScratchVec<(u32, Region), A> = ScratchVec::new_in(self.alloc);
        let mut successors = BTreeMap::new_in(self.alloc);
        let mut arg_spans: ScratchVec<(usize, usize), A> = ScratchVec::new_in(self.alloc);
        let implied = facts.implied_bounds().map_or(&[][..], |(_, rs)| rs);
        for &(from, to) in own_outlives.iter().chain(implied.iter()) {
            successors.entry(from).or_insert_with(|| ScratchVec::new_in(self.alloc)).push(to);
        }
        while let Some((t, under)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            let Ok(node) = head_tys.node(t) else { return self.refuse(Form::SigColumnType, e) };
            let Ok(own_u32) = blaze_typeck::regions::region_arity(t, node, &arity) else { return self.refuse(Form::SigColumnType, e) };
            let Ok(own_len) = usize::try_from(own_u32) else { return self.refuse(Form::SigColumnType, e) };
            let Some(end) = cursor.checked_add(own_len) else { return self.refuse(Form::SigColumnType, e) };
            let Some(own_slots) = slots.get(cursor..end) else { return self.refuse(Form::SigColumnType, e) };
            let node_start = cursor;
            cursor = end;
            // Only structural outlives components contribute an edge. In
            // particular an alias bound says nothing about its GAT arguments.
            if let Some(u) = under.filter(|_| matches!(node, PNode::Ref(..) | PNode::OutRef(_) | PNode::Adt(..) | PNode::Dynamic(_))) {
                for &r in own_slots {
                    if matches!(r, Region::Param(_) | Region::Static) && r != u {
                        successors.entry(r).or_insert_with(|| ScratchVec::new_in(self.alloc)).push(u);
                    }
                }
            }
            match node {
                PNode::Alias { args: l, .. } => {
                    if let Some(u) = under {
                        let Ok(count) = blaze_typeck::regions::slots(head_tys, t, &arity, self.alloc) else { return self.refuse(Form::SigColumnType, e) };
                        let Ok(width) = usize::try_from(count) else { return self.refuse(Form::Bound, e) };
                        let Some(end) = node_start.checked_add(width) else { return self.refuse(Form::Bound, e) };
                        let Some(slice) = slots.get(node_start..end) else { return self.refuse(Form::SigUnaligned, e) };
                        let Ok(rc) = RegionCol::lay(&head_tys, t, &arity, slice, self.alloc) else { return self.refuse(Form::SigColumnType, e) };
                        raw.push((rc, u));
                    }
                    let Ok(xs) = head_tys.list(l) else { return self.refuse(Form::SigColumnType, e) };
                    for &c in xs.iter().rev() {
                        stack.push((c, None));
                    }
                }
                PNode::Adt(adt_key, args_list) => {
                    let Ok(args) = head_tys.list(args_list) else { return self.refuse(Form::SigColumnType, e) };
                    // A zero-lifetime ADT can still require T: 'static.
                    let adt = facts.adt(adt_key);
                    let mut has_alias = false;
                    if adt.is_some() {
                        for &arg in args {
                            if matches!(head_tys.node(arg), Ok(PNode::Alias { .. })) {
                                has_alias = true;
                                break;
                            }
                        }
                    }
                    if let Some(af) = adt.filter(|_| has_alias) {
                        extracted.clear();
                        super::param_outlives::extract_adt_param_outlives(facts, head_tys, adt_key, af.is_enum, &mut extracted, self.alloc);
                        if !extracted.is_empty() {
                            // Compute each type argument's slot slice inside `slots[cursor..]`.
                            arg_spans.clear();
                            let mut cur_off = cursor;
                            for &a in args.iter() {
                                let Ok(ac) = blaze_typeck::regions::slots(head_tys, a, &arity, self.alloc) else {
                                    return self.refuse(Form::SigUnaligned, e);
                                };
                                let Ok(ac_usize) = usize::try_from(ac) else {
                                    return self.refuse(Form::SigUnaligned, e);
                                };
                                let Some(next_off) = cur_off.checked_add(ac_usize) else {
                                    return self.refuse(Form::SigUnaligned, e);
                                };
                                if next_off > slots.len() {
                                    return self.refuse(Form::SigUnaligned, e);
                                }
                                arg_spans.push((cur_off, next_off));
                                cur_off = next_off;
                            }
                            for &(p, r) in extracted.iter() {
                                let Ok(p_ix) = usize::try_from(p) else { continue };
                                let (Some(&arg_ty), Some(&(alo, ahi))) = (args.get(p_ix), arg_spans.get(p_ix)) else { continue };
                                if !matches!(head_tys.node(arg_ty), Ok(PNode::Alias { .. })) {
                                    continue;
                                }
                                let rhs = match r {
                                    Region::Static => Region::Static,
                                    Region::Param(li) => {
                                        let Ok(ix) = usize::try_from(li) else { continue };
                                        let Some(&mapped) = own_slots.get(ix) else { continue };
                                        if !matches!(mapped, Region::Param(_) | Region::Static) {
                                            continue;
                                        }
                                        mapped
                                    }
                                    Region::Late { .. } => continue,
                                };
                                let Some(arg_slots) = slots.get(alo..ahi) else { continue };
                                let Ok(rc) = RegionCol::lay(&head_tys, arg_ty, &arity, arg_slots, self.alloc) else {
                                    continue;
                                };
                                has_adt_alias = true;
                                raw.push((rc, rhs));
                            }
                        }
                    }
                    for &c in args.iter().rev() {
                        stack.push((c, under));
                    }
                }
                PNode::Ref(_, c) | PNode::OutRef(c) => {
                    let next_under = own_slots.first().copied().filter(|r| matches!(r, Region::Param(_) | Region::Static));
                    stack.push((c, next_under));
                }
                PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                    stack.push((c, under));
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                    let Ok(xs) = head_tys.list(l) else { return self.refuse(Form::SigColumnType, e) };
                    for &c in xs.iter().rev() {
                        stack.push((c, under));
                    }
                }
                PNode::FnDef(_, l)
                | PNode::FnPtr(l, _)
                | PNode::Opaque(_, l)
                | PNode::Dynamic(l)
                | PNode::ExTrait(_, l) => {
                    let Ok(xs) = head_tys.list(l) else { return self.refuse(Form::SigColumnType, e) };
                    for &c in xs.iter().rev() {
                        stack.push((c, None));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    stack.push((term, None));
                    let Ok(xs) = head_tys.list(args) else { return self.refuse(Form::SigColumnType, e) };
                    for &c in xs.iter().rev() {
                        stack.push((c, None));
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::ExAuto(..) | PNode::Foreign(..) => {}
            }
        }
        if cursor != slots.len() {
            return self.refuse(Form::SigUnaligned, e);
        }
        if !has_adt_alias {
            return Ok(ScratchVec::new_in(self.alloc));
        }
        // Group equivalent aliases and keep one representative of each
        // maximal outlives class. No transitive closure or depth cutoff.
        let mut keep = ScratchVec::from_elem_in(false, raw.len(), self.alloc);
        {
            let mut groups = BTreeMap::new_in(self.alloc);
            for (i, (rc, rhs)) in raw.iter().enumerate() {
                let bounds = groups.entry((rc.ty(), rc.as_slice())).or_insert_with(|| BTreeMap::new_in(self.alloc));
                bounds.entry(*rhs).or_insert(i);
            }
            let mut roots = ScratchVec::new_in(self.alloc);
            let mut stack = ScratchVec::new_in(self.alloc);
            let mut seen = BTreeMap::new_in(self.alloc);
            for (group, bounds) in groups.values().enumerate() {
                if let Some(&i) = bounds.get(&Region::Static) {
                    keep[i] = true;
                    continue;
                }
                if bounds.len() == 1 {
                    for &i in bounds.values() {
                        keep[i] = true;
                    }
                    continue;
                }
                // Each new root is unreachable from all previous roots.
                // Thus among roots only a later one can dominate an earlier
                // one. Sweep them backwards to discard those weaker bounds.
                // Each pass scans each reachable edge once for this alias.
                let mut visit = |root: Region, reverse: bool| {
                    let mark = (group, reverse);
                    if seen.insert(root, mark) == Some(mark) {
                        return false;
                    }
                    stack.push(root);
                    while let Some(from) = stack.pop() {
                        let Some(next) = successors.get(&from) else { continue };
                        for &to in next.iter() {
                            if seen.insert(to, mark) != Some(mark) {
                                stack.push(to);
                            }
                        }
                    }
                    true
                };
                roots.clear();
                for (&r, &i) in bounds.iter() {
                    if visit(r, false) {
                        roots.push((r, i));
                    }
                }
                for &(r, i) in roots.iter().rev() {
                    keep[i] = visit(r, true);
                }
            }
        }
        let mut i = 0;
        raw.retain(|_| {
            let retain = keep[i];
            i += 1;
            retain
        });
        Ok(raw)
    }

    /// Scans the call's generic arguments `g` for associated-type projections `PNode::Alias`
    /// whose declared item bounds transitively imply `'static` via supertraits (e.g.
    /// `type OutputSize: ArraySize` where `ArraySize: Unsigned` and `Unsigned: 'static`).
    /// When the associated item's head clauses lack a direct `outlives: Some(..)` entry, builds
    /// a synthetic `RegionCol` for `Self::Assoc` so `CallSel::assoc_clauses` surfaces the
    /// transitive `Self::Assoc: 'static` bound to `blaze-borrow`'s `alias_assumed_outlives`.
    fn collect_assoc_supertrait_static<'h>(
        &self,
        g: List,
        head_tys: PTys<'h>,
        cols_out: &mut ScratchVec<RegionCol<A>, A>,
        meta_out: &mut ScratchVec<(ItemKey, u32, &'b [ClauseView<'b>], usize), A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = FactsArity { facts };
        let mut seen_items = BTreeSet::new_in(self.alloc);
        let mut seen_types = BTreeSet::new_in(self.alloc);
        let mut work: ScratchVec<PTy, A> = ScratchVec::new_in(self.alloc);
        work.extend_from_slice(self.list(g, e)?);
        let mut super_regs: ScratchVec<Region, A> = ScratchVec::new_in(self.alloc);
        'items: while let Some(t) = work.pop() {
            // This walk collects declarations, not slot occurrences. A shared
            // type can be reached along exponentially many argument paths.
            if !seen_types.insert(t) {
                continue;
            }
            if seen_types.len() > crate::index32(MOST_POSITIONS) {
                return self.refuse(Form::Bound, e);
            }
            match self.node(t, e)? {
                PNode::Alias { trait_, name, args } => {
                    work.extend_from_slice(self.list(args, e)?);
                    let Some(assoc_item) = facts.assoc_item(trait_, name) else { continue };
                    if !seen_items.insert(assoc_item) {
                        continue;
                    }
                    let Ok(views) = regions.clauses(assoc_item) else { continue };
                    let Ok(lp) = regions.lifetime_params(assoc_item) else { continue };
                    for cv in views {
                        if cv.outlives.is_some() && cv.binders == 0 {
                            continue 'items;
                        }
                    }
                    for cv in views.iter() {
                        if cv.binders != 0 || cv.outlives.is_some() {
                            continue;
                        }
                        let Ok(PNode::ExTrait(bound_tr, tr_args_list)) = head_tys.node(cv.col.ty()) else { continue };
                        let Ok(tr_args) = head_tys.list(tr_args_list) else { continue };
                        let Some(&self_ty) = tr_args.first() else { continue };
                        let Ok(PNode::Alias { trait_: st_tr, name: st_name, .. }) = head_tys.node(self_ty) else { continue };
                        if st_tr != trait_ || st_name != name {
                            continue;
                        }
                        super_regs.clear();
                        super::param_outlives::collect_supertrait_self_outlives(
                            regions,
                            head_tys,
                            bound_tr,
                            cv.col.own(),
                            &mut super_regs,
                            self.alloc,
                        );
                        // At most MAX_TRAIT_LTS distinct inputs plus 'static.
                        if !super_regs.contains(&Region::Static) {
                            continue;
                        }
                        let Some(self_slots) = cv.col.child(0) else { continue };
                        let Ok(rc) = RegionCol::lay(&head_tys, self_ty, &arity, self_slots, self.alloc) else {
                            continue;
                        };
                        let col_idx = cols_out.len();
                        cols_out.push(rc);
                        meta_out.push((assoc_item, lp.count(), views, col_idx));
                        break;
                    }
                }
                PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                    work.push(c);
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) | PNode::Opaque(_, l) => {
                    work.extend_from_slice(self.list(l, e)?);
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {}
            }
        }
        Ok(())
    }

    /// Relates a call through an `Fn*` callable (`F: Fn*(..)` or `dyn Fn*(..)`) using
    /// `crate::Callee::Value` so associated types like `Self::Item<'_>` normalize through
    /// the same one-rule engine as direct calls. When `owner_numbered` is true, `Region::Param(i)`
    /// refers to the enclosing fn's lifetime parameters (`self.universal`, exported as
    /// `External::OwnerParam(i)` inside nested flows); otherwise `Region::Param(i)` comes from a
    /// foreign declaration (e.g. a struct field) and must be supplied in `seed` from the callee
    /// place's own origins. Returns `Ok(true)` when handled cleanly, `Ok(false)` to let the caller
    /// fall back or refuse.
    #[expect(clippy::too_many_arguments, reason = "laid callable signature, call operands, destination and site")]
    pub(crate) fn call_value_one(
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
        if out_match.is_none() && self.info(dest).len != 0 {
            return Ok(false);
        }
        let facts: &'b F = self.facts;
        let arity = FactsArity { facts };
        let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let Ok(tkids) = heads.kids(args_tup) else { return self.refuse(Form::CalleeValueUnknown, e) };
        if usize::try_from(tkids.len()).ok() != Some(args.len()) {
            return self.refuse(Form::CalleeValueUnknown, e);
        }
        let mut inputs: ScratchVec<Typed<'_>, A> = ScratchVec::with_capacity_in(args.len(), self.alloc);
        let mut rest = args_slots;
        for i in 0..tkids.len() {
            let Some(ty) = tkids.get(i) else { return self.refuse(Form::Malformed, e) };
            let Ok(c) = heads.count(ty) else { return self.refuse(Form::CalleeValueUnknown, e) };
            if c.len() > rest.len() {
                return self.refuse(Form::SigUnaligned, e);
            }
            let (col, after) = rest.split_at(c.len());
            inputs.push(Typed { ty, col });
            rest = after;
        }
        if !rest.is_empty() {
            return self.refuse(Form::SigUnaligned, e);
        }
        // Mode::Owner instantiates exactly one ordinal by equality. Reserve
        // MAX for "none" and reject a colliding GAT variable at the caller.
        let binder = outer_binder.unwrap_or(u32::MAX);
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        sc.clear();
        let res = (|| -> Result<bool, Refusal> {
            if <R::Grain as Grain>::SLOTS {
                for &(ty, _) in type_args.iter() {
                    self.body_slots_indexed(ty, &mut sc.bodies, &mut sc.body_seen, e)?;
                }
                for v in args.iter() {
                    self.body_slots_indexed(v.ty.ty, &mut sc.bodies, &mut sc.body_seen, e)?;
                }
                self.body_slots_indexed(dest_ty.ty, &mut sc.bodies, &mut sc.body_seen, e)?;
                sc.bodies.sort_unstable_by_key(|row| row.0);
            }
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let owner = self.body.owner;
            for &(ty, span_opt) in type_args.iter() {
                let at = span_opt.map(|(start, len)| PInfo {
                    start,
                    len,
                    exact: true,
                    deref: 0,
                    union_field: 0,
                    parent: u32::MAX,
                    local: u32::MAX,
                });
                let Ok(a) = self.value_slots(TyD::of(ty), at, &caller, &mut sc.col, &mut sc.seen, owner, e) else {
                    return Ok(false);
                };
                sc.types.push(a);
            }
            for v in args.iter() {
                let at = match v.at {
                    At::Place(p) => Some(self.info(p)),
                    At::Const => None,
                };
                let Ok(a) = self.value_slots(v.ty, at, &caller, &mut sc.col, &mut sc.seen, owner, e) else {
                    return Ok(false);
                };
                sc.args.push(a);
            }
            let dest_info = self.info(dest);
            let Ok(dest_arg) = self.value_slots(dest_ty, Some(dest_info), &caller, &mut sc.col, &mut sc.seen, owner, e) else {
                return Ok(false);
            };
            if self.call_body_rows(&mut sc, BodyMode::Captures, e)?.is_none() {
                return self.refuse(Form::Bound, e);
            }
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let lifetimes = self.fresh_slots(&mut sc.col, 0, owner, e)?;
            let static_ = self.universal(Region::Static);
            let regions = facts.regions();
            let mut seeded_uni = BTreeMap::new_in(self.alloc);
            let (own_opt, bounds): (Option<_>, &[ClauseView<'_>]) = if owner_numbered {
                let Ok(own) = facts.sig(owner) else { return Ok(false) };
                let count = own.params().count();
                if count > MOST_WALK_STEPS {
                    return self.refuse(Form::Bound, e);
                }
                for i in 0..count {
                    self.universal(Region::Param(i));
                }
                let Ok(b) = regions.clauses(owner) else { return Ok(false) };
                (Some(own), b)
            } else {
                seeded_uni.insert(Region::Static, static_);
                for &(r, o) in seed {
                    seeded_uni.entry(r).or_insert(o);
                }
                (None, &[])
            };
            let head_tys = facts.region_tys().unwrap_or(self.tys);
            self.seed_owner_params(head_tys, own_opt.map(|own| own.regions().col.ty()), bounds, &[], &mut sc.seen, e)?;
            let sel = CallSel {
                rows: self.ck.call_selections(e),
                body_rows: &self.ck.selected,
                local: OnceCell::new(),
                by_trait: &sc.by_trait,
                alloc: self.alloc,
                facts,
                tys: self.tys,
                extra_assoc: &[],
                from_trait: self.from_trait,
            };
            let output = match out_match {
                Some((ty, col)) => Typed { ty, col },
                // When the callable has no `Output = ..` clause (so returns `()`, 0 slots), pass
                // `args_tup` so `well_formed` stays valid and skip relating `output` to `dest`.
                None => Typed { ty: args_tup, col: args_slots },
            };
            let callee = Callee::Value { kind: crate::ValueKind::Bound, owner, binder, inputs: &inputs, output };
            let uni = if owner_numbered { &self.uni_index } else { &seeded_uni };
            let who = CallOwner {
                item: owner,
                uni,
                params: &self.param_index,
                bounds,
                sig: own_opt.filter(|_| !self.in_nested).map(|own| {
                    let c = own.regions().col;
                    Typed { ty: c.ty(), col: c.as_slice() }
                }),
                heads: &heads,
                bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                closures: ClosureSigs { rows: &[], regs: &[] },
            };
            let mut sink = Sink { b: &mut self.b, static_, dyn_ph: &mut self.dyn_bound_placeholders, subsets: None, created_existentials: None, drop_next: false };
            let mut cx = Cx { types: &caller, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
            let generics = GenericArgs { lifetimes, types: &sc.types };
            let call_res = if out_match.is_some() {
                crate::call_in(&mut cx, callee, generics, &sc.args, dest_arg, &mut sc.borrow)
            } else {
                let mut inst = match crate::instantiate(callee, generics, &mut |_| cx.out.fresh(Kind::Existential), self.alloc) {
                    Ok(i) => i,
                    Err(r) => return self.one_refuse(owner, OneRuleWhy::of(r), e),
                };
                let mut ok = Ok(());
                for (a, &input) in sc.args.iter().zip(inst.inputs.iter()) {
                    if let Err(err) = crate::relate_sides(&mut cx, &mut inst.envs, owner, crate::Side::caller(*a), input, Variance::Co) {
                        ok = Err(err);
                        break;
                    }
                }
                if ok.is_ok() {
                    ok = crate::well_formed(&mut cx, &mut inst);
                }
                ok
            };
            // A structural proof may already have emitted constraints. A flat retry
            // cannot discharge a failed normalization or well-formedness obligation.
            match call_res {
                Ok(()) => Ok(true),
                Err(r) => self.one_refuse(owner, OneRuleWhy::of(r), e),
            }
        })();
        self.call_scratch = Some(sc);
        res
    }

    /// Proves unsizing `from_inner -> dyn <preds> + 'q` over just the inner slots:
    ///
    /// 1. `from_inner: 'q` (`Clause::TypeOutlives`, full RFC 1214 outlives components including
    ///    caller type parameters and closure/future captures);
    /// 2. every `ExTrait(k, args)` predicate (`Clause::Trait`, walking the selected impl's header
    ///    and its `impl_where` clauses, or the caller's own bounds / supertraits / builtin `Fn*`);
    /// 3. every `ExProj { trait_, name, args, term }` predicate (`Clause::ProjOf` via
    ///    [`ExtendedTypes`], relating `<from_inner as trait_<args>>::name == term` invariantly and
    ///    checking `impl_where`).
    ///
    /// The caller has peeled the wrappers. Only a successful proof may relate them.
    pub(super) fn unsize_via_borrow(
        &mut self,
        s: PInfo,
        from_inner: PTy,
        d: PInfo,
        obj: PTy,
        preds: List,
        structural_auto: bool,
        e: ExprId,
    ) -> Result<super::UnsizeDone, Refusal> {
        let unlaid = |lower: &Self| lower.one_refuse(lower.body.owner, OneRuleWhy::PositionsNotSlots { node: obj }, e);
        if !<R::Grain as Grain>::SLOTS || !s.exact || !d.exact || d.len == 0 {
            return unlaid(self);
        }
        let from_start = s.start;
        let from_len = s.len;
        let Some(&q_origin) = usize::try_from(d.start).ok().and_then(|i| self.origs.get(i)) else {
            return unlaid(self);
        };
        let mut pred_spans: ScratchVec<(PTy, u32, u32), A> = ScratchVec::new_in(self.alloc);
        let Some(dest_end) = d.start.checked_add(d.len) else { return unlaid(self) };
        let Some(mut pred_at) = d.start.checked_add(1) else { return unlaid(self) };
        for &pred in self.list(preds, e)? {
            let pn = self.npos(pred, e)?;
            let Some(end) = pred_at.checked_add(pn).filter(|&end| end <= dest_end) else { return unlaid(self) };
            pred_spans.push((pred, pred_at, pn));
            pred_at = end;
        }
        if pred_at != dest_end {
            return unlaid(self);
        }
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        sc.clear();
        let res = (|| -> Result<super::UnsizeDone, Refusal> {
            let facts: &'b F = self.facts;
            let arity = FactsArity { facts };
            self.body_slots_indexed(from_inner, &mut sc.bodies, &mut sc.body_seen, e)?;
            self.body_slots_indexed(obj, &mut sc.bodies, &mut sc.body_seen, e)?;
            self.nested_body_slots(&mut sc.bodies, &mut sc.body_seen, e)?;
            let caller_base = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            if caller_base.count(from_inner) != Ok(SlotCount::new(from_len)) {
                return unlaid(self);
            }
            self.note_params(from_inner, e, &mut sc.seen)?;
            self.note_params(obj, e, &mut sc.seen)?;
            let Some(all_closures_laid) = self.call_body_rows(&mut sc, BodyMode::Signatures, e)? else {
                return unlaid(self);
            };
            let caller_base = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let push_origs = |origs: &[Origin], col: &mut ScratchVec<Origin, A>, start: u32, len: u32| -> Option<SlotRange> {
                let lo = usize::try_from(start).ok()?;
                let hi = lo.checked_add(usize::try_from(len).ok()?)?;
                let slice = origs.get(lo..hi)?;
                let col_start = u32::try_from(col.len()).ok()?;
                col.extend_from_slice(slice);
                SlotRange::new(Slot::new(col_start), SlotCount::new(len))
            };
            let Some(from_range) = push_origs(&self.origs, &mut sc.col, from_start, from_len) else {
                return unlaid(self);
            };
            let from_arg = Arg { ty: from_inner, at: from_range };
            let Some(q_idx) = u32::try_from(sc.col.len()).ok() else {
                return unlaid(self);
            };
            sc.col.push(q_origin);
            let q_slot = Slot::new(q_idx);

            let mut ex_trait_slots = BTreeMap::new_in(self.alloc);
            for &(pred, pred_start, pred_len) in pred_spans.iter() {
                if let PNode::ExTrait(k, _) = self.node(pred, e)? {
                    let Some(tl) = facts.trait_lifetimes(k) else { return unlaid(self) };
                    if tl > pred_len {
                        return unlaid(self);
                    }
                    ex_trait_slots.entry(k).or_insert((pred_start, tl));
                }
            }

            let mut clauses = ScratchVec::new_in(self.alloc);
            clauses.push(crate::Clause::TypeOutlives {
                subject: crate::Side::caller(from_arg),
                region: crate::Reg::Slot(q_slot),
            });
            let mut ex_proj_args_buf: ScratchVec<PTy, A> = ScratchVec::new_in(self.alloc);
            let mut ex_proj_meta: ScratchVec<(PTy, PTy, usize, usize, PTy), A> = ScratchVec::new_in(self.alloc);
            let mut extra_eqs: ScratchVec<(Origin, Origin), A> = ScratchVec::new_in(self.alloc);

            for &(pred, pred_start, pred_len) in pred_spans.iter() {
                match self.node(pred, e)? {
                    PNode::ExAuto(_) if structural_auto => {}
                    PNode::ExTrait(_, _) | PNode::ExAuto(_) => {
                        if caller_base.count(pred) != Ok(SlotCount::new(pred_len)) {
                            return unlaid(self);
                        }
                        let Some(pred_range) = push_origs(&self.origs, &mut sc.col, pred_start, pred_len) else {
                            return unlaid(self);
                        };
                        let pred_arg = Arg { ty: pred, at: pred_range };
                        clauses.push(crate::Clause::Trait {
                            subject: crate::Side::caller(from_arg),
                            trait_ref: crate::Side::caller(pred_arg),
                        });
                    }
                    PNode::ExProj { trait_: k, name, args, term } => {
                        let Some(own) = facts.alias_lifetimes(k, name) else {
                            return unlaid(self);
                        };
                        if own > pred_len || caller_base.count(pred) != Ok(SlotCount::new(pred_len)) {
                            return unlaid(self);
                        }
                        let Some(meta_idx) = u32::try_from(ex_proj_meta.len()).ok() else {
                            return unlaid(self);
                        };
                        let synth = PTy(u32::MAX - meta_idx);
                        if self.tys.node(synth).is_ok() {
                            return unlaid(self);
                        }
                        let args_lo = ex_proj_args_buf.len();
                        ex_proj_args_buf.push(from_inner);
                        ex_proj_args_buf.extend_from_slice(self.list(args, e)?);
                        let args_hi = ex_proj_args_buf.len();
                        ex_proj_meta.push((synth, pred, args_lo, args_hi, term));

                        let Some(col_start) = u32::try_from(sc.col.len()).ok() else {
                            return unlaid(self);
                        };
                        if push_origs(&self.origs, &mut sc.col, pred_start, own).is_none()
                            || push_origs(&self.origs, &mut sc.col, from_start, from_len).is_none()
                            || push_origs(&self.origs, &mut sc.col, pred_start + own, pred_len - own).is_none()
                        {
                            return unlaid(self);
                        }
                        let Some(total_proj_len) = from_len.checked_add(pred_len) else {
                            return unlaid(self);
                        };
                        let Some(synth_range) = SlotRange::new(Slot::new(col_start), SlotCount::new(total_proj_len)) else {
                            return unlaid(self);
                        };
                        clauses.push(crate::Clause::ProjOf {
                            proj: crate::Side::caller(Arg { ty: synth, at: synth_range }),
                            binders: 0,
                        });
                        // `proj_of_in` returns early when `term` is inert (e.g. `Out = u8`), so
                        // explicitly equate `ExProj`'s leading trait lifetime slots with the
                        // principal `ExTrait`'s trait lifetime slots.
                        if let Some(&(tr_start, tl)) = ex_trait_slots.get(&k) {
                            if tl > own {
                                return unlaid(self);
                            }
                            for i in 0..tl {
                                let (Some(&a), Some(&b)) = (
                                    usize::try_from(tr_start + i).ok().and_then(|ix| self.origs.get(ix)),
                                    usize::try_from(pred_start + i).ok().and_then(|ix| self.origs.get(ix)),
                                ) else {
                                    return unlaid(self);
                                };
                                extra_eqs.push((a, b));
                                extra_eqs.push((b, a));
                            }
                        }
                    }
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                    | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                    | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                    | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                    | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                    | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                    | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::Foreign(..) => return unlaid(self),
                }
            }

            let mut unsize_projs: ScratchVec<UnsizeProj<'_>, A> = ScratchVec::with_capacity_in(ex_proj_meta.len(), self.alloc);
            for &(synth, orig, lo, hi, term) in ex_proj_meta.iter() {
                let Some(args) = ex_proj_args_buf.get(lo..hi) else { return unlaid(self) };
                unsize_projs.push(UnsizeProj { synth, orig, args, term });
            }
            let unsize_types = ExtendedTypes { inner: caller_base, projs: &unsize_projs, operands: &[] };
            let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
            let owner = self.body.owner;
            let (static_, own, bounds) = self.owner_regions(&sc.closure_rows, &mut sc.seen, e)?;
            let own_opt = Some(own);
            let sel = CallSel {
                rows: self.ck.call_selections(e),
                body_rows: &self.ck.selected,
                local: OnceCell::new(),
                by_trait: &sc.by_trait,
                alloc: self.alloc,
                facts,
                tys: self.tys,
                extra_assoc: &[],
                from_trait: self.from_trait,
            };
            let mut buffered_subsets: ScratchVec<(Origin, Origin), A> = ScratchVec::new_in(self.alloc);
            let proof = {
                let who = CallOwner {
                    item: owner,
                    uni: &self.uni_index,
                    params: &self.param_index,
                    bounds,
                    sig: own_opt.filter(|_| !self.in_nested).map(|own| {
                        let c = own.regions().col;
                        Typed { ty: c.ty(), col: c.as_slice() }
                    }),
                    heads: &heads,
                    bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                    closures: ClosureSigs { rows: &sc.closure_rows, regs: &sc.closure_regs },
                };
                let mut sink = Sink {
                    drop_next: false,
                    b: &mut self.b,
                    static_,
                    dyn_ph: &mut self.dyn_bound_placeholders,
                    subsets: Some(&mut buffered_subsets),
                    created_existentials: None,
                };
                let mut cx = Cx { types: &unsize_types, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
                let mut inst = crate::Inst {
                    item: owner,
                    inputs: ScratchVec::new_in(self.alloc),
                    output: crate::Side::caller(from_arg),
                    clauses,
                    envs: crate::Envs::new_in(self.alloc),
                };
                crate::clauses(&mut cx, &mut inst)
            };
            if let Err(why) = proof {
                return self.one_refuse(owner, OneRuleWhy::of(why), e);
            }
            for &(a, b) in buffered_subsets.iter() {
                self.b.subset(a, b);
            }
            for &(a, b) in extra_eqs.iter() {
                self.b.subset(a, b);
            }
            Ok(if all_closures_laid { super::UnsizeDone::ClosureSigTied } else { super::UnsizeDone::Handled })
        })();
        self.call_scratch = Some(sc);
        res
    }

    /// Computes exact field origins when [`Facts::field_regions`] has no static row (typically
    /// because the field's declared type contains a `PNode::Alias` / GAT such as
    /// `TxRequest<'a, 'host, T, Tx>::host: &'a mut T::Host<'host>` or
    /// `BlockAssemblerInput<'a, 'b, F, H>::execution_ctx: F::ExecutionCtx<'a>`).
    ///
    /// Instantiates the field's declared region column from `Facts::regions().field(adt, variant,
    /// field)` with the ADT's exact lifetime and type arguments from `of`, allocates `want` fresh
    /// origins for `field_ty`, and relates `declared == actual` invariantly via
    /// `crate::relate_sides` (buffering all subset constraints so a failed normalization
    /// leaves `self.b` and `self.origs` untouched and falls back to `Ok(None)`).

    pub(crate) fn field_slot_via_borrow(
        &mut self,
        of: PInfo,
        adt: ItemKey,
        args_list: List,
        variant: u32,
        field: u32,
        field_ty: TyD,
        e: ExprId,
    ) -> Result<Option<(u32, u32)>, Refusal> {
        if field_ty.wrap.is_some() {
            return Ok(None);
        }
        let facts: &'b F = self.facts;
        let Ok(col) = facts.regions().field(adt, variant, field) else {
            return Ok(None);
        };
        let lifetimes = self.adt_facts(adt, e)?.lifetimes;
        let args = self.list(args_list, e)?;
        let mut at: ScratchVec<(u32, u32), A> = ScratchVec::new_in(self.alloc);
        let mut total = lifetimes;
        for &a in args {
            let n = self.npos(a, e)?;
            at.push((total, n));
            let Some(end) = total.checked_add(n) else { return self.refuse(Form::Bound, e) };
            total = end;
        }
        if total != of.len {
            return Ok(None);
        }
        let want = self.npos_d(field_ty, e)?;
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        let res = (|| -> Result<Option<(u32, u32)>, Refusal> {
            sc.clear();
            let arity = FactsArity { facts };
            for &a in args {
                self.body_slots_indexed(a, &mut sc.bodies, &mut sc.body_seen, e)?;
            }
            self.body_slots_indexed(field_ty.ty, &mut sc.bodies, &mut sc.body_seen, e)?;
            sc.bodies.sort_unstable_by_key(|row| row.0);
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
            if caller.count(field_ty.ty) != Ok(SlotCount::new(want)) {
                return Ok(None);
            }
            let Some(of_lo) = usize::try_from(of.start).ok() else { return Ok(None) };
            let Ok(width) = usize::try_from(of.len) else { return Ok(None) };
            let Some(of_hi) = of_lo.checked_add(width) else { return Ok(None) };
            let Some(of_origs) = self.origs.get(of_lo..of_hi) else { return Ok(None) };
            sc.col.extend_from_slice(of_origs);
            for (&a, &(off, n)) in args.iter().zip(at.iter()) {
                if caller.count(a) != Ok(SlotCount::new(n)) {
                    return Ok(None);
                }
                let Some(range) = SlotRange::new(Slot::new(off), SlotCount::new(n)) else {
                    return Ok(None);
                };
                sc.types.push(Arg { ty: a, at: range });
                self.note_params(a, e, &mut sc.seen)?;
            }
            self.note_params(field_ty.ty, e, &mut sc.seen)?;
            if self.call_body_rows(&mut sc, BodyMode::Captures, e)?.is_none() {
                return Ok(None);
            }
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let start = self.origin_start(want, e)?;
            let Ok(field_col_start) = u32::try_from(sc.col.len()) else { return Ok(None) };
            let Some(actual_range) = SlotRange::new(Slot::new(field_col_start), SlotCount::new(want)) else {
                return Ok(None);
            };
            let Ok(probe_count) = usize::try_from(want) else { return Ok(None) };
            let mut created_existentials: ScratchVec<Origin, A> = ScratchVec::with_capacity_in(probe_count, self.alloc);
            for _ in 0..want {
                let o = self.b.origin(false);
                created_existentials.push(o);
                sc.col.push(o);
            }
            let Some(lt_range) = SlotRange::new(Slot::new(0), SlotCount::new(lifetimes)) else {
                return Ok(None);
            };
            let actual_arg = Arg { ty: field_ty.ty, at: actual_range };
            let owner = self.body.owner;
            let (static_, own, bounds) = self.owner_regions(&sc.closure_rows, &mut sc.seen, e)?;
            let own_opt = Some(own);
            let sel = CallSel {
                rows: self.ck.call_selections(e),
                body_rows: &self.ck.selected,
                local: OnceCell::new(),
                by_trait: &sc.by_trait,
                alloc: self.alloc,
                facts,
                tys: self.tys,
                extra_assoc: &[],
                from_trait: self.from_trait,
            };
            let field_typed = Typed { ty: col.ty(), col: col.as_slice() };
            let fields = [field_typed];
            let callee = Callee::Ctor { adt, variant, lifetimes, fields: &fields, output: field_typed };
            let generics = GenericArgs { lifetimes: lt_range, types: &sc.types };
            let mut buffered_subsets: ScratchVec<(Origin, Origin), A> = ScratchVec::new_in(self.alloc);
            let ok = {
                let who = CallOwner {
                    item: owner,
                    uni: &self.uni_index,
                    params: &self.param_index,
                    bounds,
                    sig: own_opt.filter(|_| !self.in_nested).map(|own| {
                        let c = own.regions().col;
                        Typed { ty: c.ty(), col: c.as_slice() }
                    }),
                    heads: &heads,
                    bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                    closures: ClosureSigs { rows: &[], regs: &[] },
                };
                let mut sink = Sink {
                    drop_next: false,
                    b: &mut self.b,
                    static_,
                    dyn_ph: &mut self.dyn_bound_placeholders,
                    subsets: Some(&mut buffered_subsets),
                    created_existentials: Some(&mut created_existentials),
                };
                let mut cx = Cx { types: &caller, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
                match crate::instantiate(callee, generics, &mut |_| cx.out.fresh(Kind::Existential), self.alloc) {
                    Ok(mut inst) => match inst.inputs.first().copied() {
                        Some(declared) => crate::relate_sides(
                            &mut cx,
                            &mut inst.envs,
                            adt,
                            declared,
                            crate::Side::caller(actual_arg),
                            Variance::In,
                        )
                        .is_ok(),
                        None => false,
                    },
                    Err(_) => false,
                }
            };
            if !ok {
                return Ok(None);
            }
            // Resolve every freshly allocated existential origin through bidirectional (`a <=> b`)
            // equivalences in `buffered_subsets` back to its pre-existing origin (an origin of
            // `of`, `'static`, or a universal/param origin). Field projection origins must alias
            // the ADT's origins directly — leaving an unmentioned fresh origin with a point-scoped
            // subset at projection time would let Polonius drop the flow across later statements.
            //
            // Because `'static` is the top of the lifetime lattice (`'static: x` holds for every
            // origin `x` and `blaze-borrow::relate` omits tautological `('static, x)` edges), a
            // one-way `(x, static_)` edge from `outlives_static(x)` IS bidirectional equivalence
            // `x <=> 'static` (e.g. `<&'static C0 as WorldQuery>::Fetch<'w>`). Conversely, a bare
            // `(static_, x)` edge does NOT satisfy `bidir(x, static_)` and never falsely equates
            // an unconstrained origin to `'static`.
            // Keep incident edges in source order. BFS through fresh origins
            // must pick the same first non-static external as the column walk.
            let mut edges = BTreeSet::new_in(self.alloc);
            for &edge in buffered_subsets.iter() {
                edges.insert(edge);
            }
            let mut adjacent = ScratchVec::new_in(self.alloc);
            for (i, &(a, b)) in buffered_subsets.iter().enumerate() {
                if b == static_ || edges.get(&(b, a)).is_some() {
                    adjacent.push((a, i, b));
                    adjacent.push((b, i, a));
                }
            }
            adjacent.sort_unstable_by_key(|&(a, i, _)| (a, i));
            let mut resolved = BTreeMap::new_in(self.alloc);
            for &o in created_existentials.iter() {
                let _ = resolved.insert(o, None);
            }
            let mut queue = ScratchVec::new_in(self.alloc);
            for &root in created_existentials.iter() {
                let Some(slot) = resolved.get_mut(&root) else { return Ok(None) };
                if slot.is_some() {
                    continue;
                }
                *slot = Some(root);
                queue.clear();
                queue.push(root);
                let mut head = 0;
                let mut external = None;
                while let Some(&cur) = queue.get(head) {
                    head += 1;
                    let lo = adjacent.partition_point(|row| row.0 < cur);
                    for &(from, _, next) in &adjacent[lo..] {
                        if from != cur {
                            break;
                        }
                        if let Some(mark) = resolved.get_mut(&next) {
                            if mark.is_none() {
                                *mark = Some(root);
                                queue.push(next);
                            }
                        } else if external.is_none() || external == Some(static_) {
                            // Never expand through external origins. Distinct
                            // classes may share the same external boundary.
                            external = Some(next);
                        }
                    }
                }
                // Probes precede all internal existentials in creation order,
                // so root is the first probe if the class has one.
                if let Some(target) = external {
                    for &member in queue.iter() {
                        let _ = resolved.insert(member, Some(target));
                    }
                }
            }
            let map_orig = |o: Origin| resolved.get(&o).copied().flatten().unwrap_or(o);
            // Isolated classes may survive only without any outgoing or
            // incoming constraint. Validate before committing any edge.
            let mut final_subsets = ScratchVec::new_in(self.alloc);
            edges.clear();
            for &(a, b) in buffered_subsets.iter() {
                let pair = (map_orig(a), map_orig(b));
                if pair.0 == pair.1 {
                    continue;
                }
                if resolved.get(&pair.0).is_some() || resolved.get(&pair.1).is_some() {
                    return Ok(None);
                }
                if edges.insert(pair) {
                    final_subsets.push(pair);
                }
            }
            let Some(probes) = created_existentials.get(..probe_count) else { return Ok(None) };
            for &probe in probes {
                self.origs.push(map_orig(probe));
            }
            for &(a, b) in final_subsets.iter() {
                self.b.subset(a, b);
            }
            Ok(Some((start, want)))
        })();
        self.call_scratch = Some(sc);
        res
    }

    /// A closure of this body among the call's type arguments (`Option::map`'s `F`,
    /// `spawn_blocking`'s `F`): its owner signature positions tied, both ways, to every
    /// position of every other type argument and to the call's instance of every lifetime
    /// parameter the callee's clauses write (closure.rs `tie_closure_sigs`, the old paths'
    /// rule, noted coarse where it unifies two or more).
    ///
    /// WHY (census wave-1119 (b) = 191: `Option::map`/`and_then` lacked `(Arg 0, Dest 0)`):
    /// the closure's signature is the clause's (`SigFrom::Clause`: `F: FnOnce(T) -> U` laid
    /// `T` and `U` into it, the Reference, "Closure types"), and Rust's builtin candidate for
    /// `F: FnOnce<(T,)>` EQUATES the closure's signature with `(T,)` and its `Output` with `U`
    /// (rustc `confirm_closure_candidate`). The rule above skips exactly those clauses (`sig_
    /// clauses`: the clause and its `Output` binding, their columns empty: `T` and `U` are
    /// parameters, no region written), since no selection answers a closure's builtin
    /// candidate; unrelated, a value of `T` flowing through the closure into `U` was lost
    /// (LOOSER than Rust). Tied here: never looser; more demanded than the equation where two
    /// or more positions meet (noted, `Unified::ClosureSigTies`).

    fn tie_closure_args(&mut self, item: ItemKey, g: List, params: blaze_typeck::region_facts::ParamsView<'_>, lifetimes: SlotRange, types: &[Arg], col: &[Origin], e: ExprId) -> Result<(), Refusal> {
        let gl = self.list(g, e)?;
        let mut any = false;
        for &t in gl {
            any |= matches!(self.node(t, e)?, PNode::Closure { owner, .. } if owner == self.body.owner);
        }
        if !any {
            return Ok(());
        }
        if gl.len() != types.len() {
            return self.one_refuse(item, OneRuleWhy::Malformed { node: PTy(0), why: MalformedWhy::ClosureArgCount, cause: None }, e);
        }
        // Each type argument's slots are its positions in this grain (`npos` and the count the
        // rule laid agree), so `origin(p, k)` below is position `k` of argument `p`.
        for (&node, a) in gl.iter().zip(types) {
            if self.npos(node, e)? != a.at.count().get() {
                return self.one_refuse(item, OneRuleWhy::Malformed { node, why: MalformedWhy::ClosureArgSlots, cause: None }, e);
            }
        }
        // The callee's early-bound lifetimes as the rule instanced them (the `lifetimes` run of
        // the column, in parameter order). A lifetime written in a where-clause is early-bound
        // (the Reference, "Generic parameters": late-bound only when it appears in no bound);
        // a `Late` one asked is the old paths' fresh origin (`Lower::instance`).
        let mut inst = BTreeMap::new_in(self.alloc);
        let mut j = 0u32;
        let count = params.count();
        if count > MOST_WALK_STEPS {
            return self.refuse(Form::Bound, e);
        }
        for i in 0..count {
            if params.is_late(i) != Ok(false) {
                continue;
            }
            let Some(o) = lifetimes.nth(j).and_then(|s| col.get(s.index())) else {
                return self.one_refuse(item, OneRuleWhy::Malformed { node: PTy(0), why: MalformedWhy::EarlyLifetimeSlot, cause: None }, e);
            };
            let _ = inst.insert(Region::Param(i), Some(*o));
            j += 1;
        }
        self.tie_closure_sigs(item, gl, &mut inst, |_, p, k| {
            let arg = types.get(usize::try_from(p).ok()?)?;
            col.get(arg.at.nth(k)?.index()).copied()
        }, e)
    }

    /// `n` fresh origins appended to `col`: their slot range.
    fn fresh_slots(&mut self, col: &mut ScratchVec<Origin, A>, n: u32, item: ItemKey, e: ExprId) -> Result<SlotRange, Refusal> {
        let Ok(start) = u32::try_from(col.len()) else { return self.refuse(Form::Bound, e) };
        let Some(range) = SlotRange::new(Slot::new(start), SlotCount::new(n)) else {
            return self.one_refuse(item, OneRuleWhy::Malformed { node: PTy(0), why: MalformedWhy::FreshSlots, cause: None }, e);
        };
        // A short generic argument list can repeat a type with a large scalar arity.
        // Bound the expanded column before issuing any origins for this argument.
        if n > MOST_WALK_STEPS.saturating_sub(start) {
            return self.refuse(Form::Bound, e);
        }
        for _ in 0..n {
            col.push(self.b.origin(false));
        }
        Ok(range)
    }

    /// A value's slots in `col`: a place's own origins when they are its type's slots, laid
    /// exactly; a constant's fresh. Refused by name where the flow's origins are not the slots.

    fn value_slots(&mut self, ty: TyD, at: Option<PInfo>, caller: &BodyTypes<'_>, col: &mut ScratchVec<Origin, A>, seen: &mut Params<A>, item: ItemKey, e: ExprId) -> Result<Arg, Refusal> {
        if ty.wrap.is_some() {
            return self.one_refuse(item, OneRuleWhy::Wrapped, e);
        }
        // Under the slot grain a place's origins ARE its type's slots (grain.rs): nothing to
        // part. Under the positions, the first node where they part is refused by name.
        if !<R::Grain as Grain>::SLOTS {
            if let Some(node) = self.positions_differ(ty.ty, caller, e)? {
                return self.one_refuse(item, OneRuleWhy::PositionsNotSlots { node }, e);
            }
        }
        self.note_params(ty.ty, e, seen)?;
        let n = match caller.count(ty.ty) {
            Ok(n) => n.get(),
            Err(u) => return self.one_refuse(item, OneRuleWhy::counted(u, CountAt::Value), e),
        };
        let Some(pi) = at else {
            let at = self.fresh_slots(col, n, item, e)?;
            return Ok(Arg { ty: ty.ty, at });
        };
        self.place_slots(ty.ty, n, pi, col, item, e)
    }

    fn place_slots(&self, ty: PTy, n: u32, pi: PInfo, col: &mut ScratchVec<Origin, A>, item: ItemKey, e: ExprId) -> Result<Arg, Refusal> {
        if !pi.exact || pi.len != n {
            return self.one_refuse(item, OneRuleWhy::PositionsNotSlots { node: ty }, e);
        }
        let Ok(start) = u32::try_from(col.len()) else { return self.refuse(Form::Bound, e) };
        let Some(at) = SlotRange::new(Slot::new(start), SlotCount::new(n)) else {
            return self.one_refuse(item, OneRuleWhy::Malformed { node: ty, why: MalformedWhy::ValueSlots, cause: None }, e);
        };
        let Ok(width) = usize::try_from(n) else { return self.refuse(Form::Bound, e) };
        let origins = &self.origs[self.origin_range(pi.start, width, e)?];
        col.extend_from_slice(origins);
        Ok(Arg { ty, at })
    }

    /// The first node of `t` where the flow's positions (`npos`) and the type's slots
    /// (`Columns`) part: an opaque type, an alias, a fn item with argument slots, a trait
    /// object with predicate slots, a body's type, an inference leftover.
    fn positions_differ(&self, t: PTy, caller: &BodyTypes<'_>, e: ExprId) -> Result<Option<PTy>, Refusal> {
        let mut stack = crate::lower::TyStack::new(t, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Malformed, e);
            }
            let list = match self.node(t, e)? {
                PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                    stack.push(c);
                    None
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) | PNode::FnPtr(l, _) => Some(l),
                PNode::Dynamic(_) => match caller.count(t) {
                    Ok(c) if c.get() == 1 => None,
                    Ok(_) | Err(_) => return Ok(Some(t)),
                },
                PNode::FnDef(..) => match caller.count(t) {
                    Ok(c) if c.get() == 0 => None,
                    Ok(_) | Err(_) => return Ok(Some(t)),
                },
                PNode::Opaque(..)
                | PNode::Alias { .. }
                | PNode::Closure { .. }
                | PNode::Future(..)
                | PNode::Coroutine { .. }
                | PNode::ExTrait(..)
                | PNode::ExProj { .. }
                | PNode::Infer
                | PNode::Error => return Ok(Some(t)),
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Param(..) | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExAuto(..)
                | PNode::Foreign(..) => None,
            };
            if let Some(l) = list {
                for &c in self.list(l, e)? {
                    stack.push(c);
                }
            }
        }
        Ok(None)
    }

    /// Ensures every caller type parameter reachable by `blaze-borrow` through `CallOwner` —
    /// from the call's own values/generics (`seen`), laid closure signatures (`closure_rows`),
    /// the owner's `where` bounds (`bounds`, e.g. `F: ScopeFacts<Name = N>`), or the owner's
    /// signature (`own_sig`) — has a `ρ_P` in `self.param_origs` before `CallOwner` borrows it.
    fn seed_owner_params(
        &mut self,
        head_tys: blaze_typeck::PTys<'_>,
        own_sig: Option<PTy>,
        bounds: &[ClauseView<'_>],
        closure_rows: &[(u32, PTy, u32, u32, u32, u32)],
        seen: &mut Params<A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        for &(_, sig_ty, _, _, _, _) in closure_rows {
            self.note_params(sig_ty, e, seen)?;
        }
        for cv in bounds {
            self.walk_params(head_tys, cv.col.ty(), e, seen, false)?;
        }
        if let Some(sig_ty) = own_sig {
            self.walk_params(head_tys, sig_ty, e, seen, false)?;
        }
        for &p in seen.order.iter() {
            self.param_origin(p);
        }
        Ok(())
    }

    /// Each type parameter of the caller `t` holds, into `seen` (their `ρ_P` are made before
    /// the call: `Owner::param` only reads).
    fn note_params(&self, t: PTy, e: ExprId, seen: &mut Params<A>) -> Result<(), Refusal> {
        self.walk_params(self.tys, t, e, seen, false)
    }

    /// A closure holds the parameters of its captured values. When
    /// collecting captures, follow nested environments as well.
    fn walk_params(&self, tys: PTys<'_>, t: PTy, e: ExprId, seen: &mut Params<A>, captures: bool) -> Result<(), Refusal> {
        let mut stack = crate::lower::TyStack::new(t, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(if captures { Form::Bound } else { Form::Malformed }, e);
            }
            let Ok(node) = tys.node(t) else { return self.refuse(Form::Malformed, e) };
            if captures {
                let expr = if let PNode::Closure { owner, ordinal, .. } = node {
                    if owner != self.body.owner {
                        continue;
                    }
                    let Ok(row) = usize::try_from(ordinal) else { return self.refuse(Form::Bound, e) };
                    let Some(&ce) = self.ck.closures.column::<0>().get(row) else {
                        return self.refuse(Form::Malformed, e);
                    };
                    Some(ce)
                } else if let PNode::Future(fe, _, _) = node {
                    Some(fe)
                } else {
                    None
                };
                if let Some(expr) = expr {
                    for field in crate::lower::grain::capture_fields(self.ck, expr) {
                        let Some(ty) = field.place_ty(self.ck) else { return self.refuse(Form::Malformed, e) };
                        stack.push(ty);
                    }
                    continue;
                }
            }
            let list = match node {
                PNode::Param(p) => {
                    seen.insert(p);
                    None
                }
                PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::Array(c, _) | PNode::Pat(c, _) => {
                    stack.push(c);
                    None
                }
                PNode::Tuple(l)
                | PNode::Record(_, l)
                | PNode::Union(l)
                | PNode::Adt(_, l)
                | PNode::FnPtr(l, _)
                | PNode::FnDef(_, l)
                | PNode::Opaque(_, l)
                | PNode::Dynamic(l)
                | PNode::ExTrait(_, l)
                | PNode::Alias { args: l, .. } => Some(l),
                PNode::ExProj { args, term, .. } => {
                    stack.push(term);
                    Some(args)
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
                | PNode::ExAuto(_) | PNode::Foreign(_) => None,
            };
            if let Some(l) = list {
                let Ok(items) = tys.list(l) else { return self.refuse(Form::Malformed, e) };
                for &c in items {
                    stack.push(c);
                }
            }
        }
        Ok(())
    }
}

/// The caller's type parameters each body type among a call's types holds by its captures
/// ([`Lower::walk_params`]): `(body type, start, len)` into `held`.
struct BodyParams<'s> {
    rows: &'s [(PTy, u32, u32)],
    held: &'s [u32],
}

impl<'s> BodyParams<'s> {
    fn of(&self, t: PTy) -> Option<&'s [u32]> {
        // call_body_rows appends in the sorted BodyTypes table's order.
        let i = self.rows.binary_search_by_key(&t, |r| r.0).ok()?;
        let (_, start, len) = self.rows[i];
        self.held.get(usize::try_from(start).ok()?..usize::try_from(start.checked_add(len)?).ok()?)
    }
}

#[cfg(test)]
mod wave26c_select_keyed_tests {
    use blaze_typeck::region_facts::{ClauseView, ColView, HeadRegions, Outlives, ParamsView, RegionFacts, RegionsUnread, SigRegions, UnreadWhy};
    use blaze_typeck::regions::{Arity, Count, LifetimeParams, RegionCol};
    use blaze_typeck::{ExprId, ItemKey, Name, PNode, PTy, PortableTys, Projected, Selected as TcSelected};

    use super::{
        Ask, AskArgs, CallSel, Facts, Keyed, LastMatch, List, NotSelected, OnceCell, Region, Selected, Selection, Unkeyed, Variance,
    };

    const TEST_TR: ItemKey = ItemKey(0x26c3_01);

    struct TestArity(ItemKey);
    impl Arity for TestArity {
        fn adt_lifetimes(&self, _: ItemKey) -> Count { Count::Known(0) }
        fn opaque_captures(&self, _: ItemKey) -> Count { Count::Known(0) }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Count { Count::Known(0) }
        fn trait_lifetimes(&self, tr: ItemKey) -> Count {
            if tr == self.0 { Count::Known(0) } else { Count::NotKnown }
        }
    }

    struct TestRegions<'a> {
        imp: ItemKey,
        rej: Name,
        head: &'a HeadRegions<blaze_own::Alloc<'static>>,
        assoc: &'a RegionCol<blaze_own::Alloc<'static>>,
    }
    impl RegionFacts for TestRegions<'_> {
        fn sig(&self, item: ItemKey) -> Result<SigRegions<'_>, RegionsUnread> {
            Err(RegionsUnread { item, why: UnreadWhy::NoHead })
        }
        fn clauses(&self, item: ItemKey) -> Result<&[ClauseView<'_>], RegionsUnread> {
            Err(RegionsUnread { item, why: UnreadWhy::NoHead })
        }
        fn outlives(&self, item: ItemKey) -> Result<&[Outlives], RegionsUnread> {
            Err(RegionsUnread { item, why: UnreadWhy::NoHead })
        }
        fn field(&self, adt: ItemKey, _: u32, _: u32) -> Result<ColView<'_>, RegionsUnread> {
            Err(RegionsUnread { item: adt, why: UnreadWhy::NoHead })
        }
        fn impl_header(&self, item: ItemKey) -> Result<(ColView<'_>, Option<ColView<'_>>), RegionsUnread> {
            if let Some((s, t)) = self.head.impl_header.as_ref().filter(|_| item == self.imp) {
                Ok((ColView::of(s), t.as_ref().map(ColView::of)))
            } else {
                Err(RegionsUnread { item, why: UnreadWhy::NoHead })
            }
        }
        fn opaque_captures(&self, opaque: ItemKey) -> Result<u32, RegionsUnread> {
            Err(RegionsUnread { item: opaque, why: UnreadWhy::NoHead })
        }
        fn lifetime_params(&self, item: ItemKey) -> Result<ParamsView<'_>, RegionsUnread> {
            if item == self.imp {
                Ok(ParamsView::of(&self.head.params))
            } else {
                Err(RegionsUnread { item, why: UnreadWhy::NoHead })
            }
        }
        fn impl_assoc(&self, imp: ItemKey, name: Name) -> Result<ColView<'_>, RegionsUnread> {
            if imp == self.imp && name == self.rej {
                Ok(ColView::of(self.assoc))
            } else {
                Err(RegionsUnread { item: imp, why: UnreadWhy::NoHead })
            }
        }
    }

    struct TestFacts<'a>(&'a TestRegions<'a>);
    impl Facts for TestFacts<'_> {
        fn regions(&self) -> &dyn RegionFacts { self.0 }
        fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
        fn adt_variances(&self, _: ItemKey) -> Option<&[Variance]> { None }
        fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])> { None }
        fn constant_initializer(&self) -> bool { false }
        fn fn_binders(&self) -> bool { true }
        fn closure_bodies_checked(&self) -> bool { false }
        fn closure_requirements(&self, _: ExprId) -> &[blaze_typeck::borrow_air::Requirement] { &[] }
        fn async_bodies_checked(&self) -> bool { false }
        fn is_future(&self, _: PTy) -> Option<bool> { None }
        fn shape(&self, _: ItemKey) -> Option<blaze_typeck::borrow_air::Shape<'_>> { None }
        fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { None }
        fn call_bounds(&self, _: ItemKey) -> Option<blaze_typeck::borrow_air::CallBounds<'_>> { None }
        fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { Some(0) }
        fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> { Some(0) }
        fn ties(&self, _: ItemKey) -> Option<blaze_typeck::borrow_air::Ties<'_>> { None }
        fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
        fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<blaze_typeck::borrow_air::FieldLead> { None }
        fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[blaze_typeck::borrow_air::FieldRegion]> { None }
        fn adt(&self, _: ItemKey) -> Option<blaze_typeck::borrow_air::AdtFacts> { None }
        fn callee(&self, _: ItemKey) -> Option<blaze_typeck::borrow_air::CalleeFacts> { None }
    }

    #[test]
    fn structural_fuel_is_shared_within_each_row_only() {
        struct OneStep(core::cell::Cell<bool>);
        impl AskArgs for OneStep {
            fn count(&self) -> Option<u32> { Some(2) }
            fn begin_row(&self) { self.0.set(true); }
            fn compare(&self, _: u32, ty: PTy) -> Keyed {
                if !self.0.replace(false) {
                    Keyed::Unknown
                } else if ty == PTy(0) {
                    Keyed::Same
                } else {
                    Keyed::Differ
                }
            }
        }

        let args = OneStep(core::cell::Cell::new(true));
        let mut last = LastMatch::default();
        assert_eq!(last.compare(&[PTy(0), PTy(1)], &args), Keyed::Unknown);
        assert_eq!(last.compare(&[PTy(1), PTy(0)], &args), Keyed::Differ);
        assert!(last.same(&[PTy(0)], &args));
    }

    struct ExactArgs<'a>(&'a [PTy]);
    impl AskArgs for ExactArgs<'_> {
        fn count(&self) -> Option<u32> { Some(crate::must_ok(u32::try_from(self.0.len()), "argument count fits u32")) }
        fn compare(&self, k: u32, row_arg: PTy) -> Keyed {
            match self.0.get(crate::index32(k)) {
                Some(&want) if want == row_arg => Keyed::Same,
                Some(_) => Keyed::Differ,
                None => Keyed::Differ,
            }
        }
    }

    /// Wave 26C (Fix F3, `axum-core@0.5.6`): exact `Selected::Impl` row for another assoc item
    /// of the same trait (e.g. RPITIT method row on `Bytes::from_request(req, state).await`)
    /// supplies the unique coherent impl for `FromRequest::Rejection`, while differing args,
    /// `Unkeyed`, and non-`Impl` (`Selected::Generic`) rows are NOT reused.
    #[test]
    fn wave26c_select_keyed_reuses_exact_other_assoc_impl_and_rejects_mismatches() {
        const TR: ItemKey = TEST_TR;
        const IMP: ItemKey = ItemKey(0x26c3_02);
        const BYTES: ItemKey = ItemKey(0x26c3_03);
        const OTHER: ItemKey = ItemKey(0x26c3_04);
        const REJ: Name = Name::of("Rejection");
        const RPITIT: Name = Name::of("$rpitit_from_request");

        let a = blaze_own::testing::heap().alloc();
        let mut tys = PortableTys::new_in(a);
        let bytes_ty = crate::must_ok(tys.intern(PNode::Adt(BYTES, List::EMPTY)), "intern");
        let other_ty = crate::must_ok(tys.intern(PNode::Adt(OTHER, List::EMPTY)), "intern");
        let state_ty = crate::must_ok(tys.intern(PNode::Param(0)), "intern");
        let marker_ty = crate::must_ok(tys.intern(PNode::Bool), "intern");
        let extra_ty = crate::must_ok(tys.intern(PNode::Char), "intern");
        let rej_ty = crate::must_ok(tys.intern(PNode::Tuple(List::EMPTY)), "intern");
        let impl_tr_list = crate::must_ok(tys.intern_list(&[bytes_ty, state_ty, marker_ty]), "intern_list");
        let impl_tr_ty = crate::must_ok(tys.intern(PNode::ExTrait(TR, impl_tr_list)), "intern");
        let rpitit_args = crate::must_ok(tys.intern_list(&[bytes_ty, state_ty, marker_ty, extra_ty]), "intern_list");
        let impl_args = crate::must_ok(tys.intern_list(&[state_ty]), "intern_list");

        let arity = TestArity(TR);
        let mut head = HeadRegions::new_in(LifetimeParams::new_in(0, a), a);
        let self_col = crate::must_ok(RegionCol::lay(&tys.view(), bytes_ty, &arity, &[], a), "lay self_col");
        let trait_col = crate::must_ok(RegionCol::lay(&tys.view(), impl_tr_ty, &arity, &[], a), "lay trait_col");
        head.impl_header = Some((self_col, Some(trait_col)));
        let assoc = crate::must_ok(RegionCol::lay(&tys.view(), rej_ty, &arity, &[], a), "lay assoc");
        let regions = TestRegions { imp: IMP, rej: REJ, head: &head, assoc: &assoc };
        let facts = TestFacts(&regions);

        let rpitit_row = Projected {
            expr: ExprId(0),
            at: 0,
            trait_: TR,
            name: Some(RPITIT),
            args: rpitit_args,
            selected: TcSelected::Impl { imp: IMP, args: impl_args },
            global_env: false,
        };
        let sel = CallSel {
            rows: &[rpitit_row],
            body_rows: &[],
            local: OnceCell::new(),
            by_trait: &OnceCell::new(),
            alloc: a,
            facts: &facts,
            tys: tys.view(),
            extra_assoc: &[],
            from_trait: None,
        };
        let ask_rej = Ask { trait_: TR, name: Some(REJ), written: impl_tr_ty };

        // POSITIVE: exact prefix match `[Bytes, S, M]` on RPITIT row selects `IMP` + `Rejection`.
        let got = sel.select_keyed(ask_rej, &ExactArgs(&[bytes_ty, state_ty, marker_ty]));
        assert!(
            matches!(got, Selection::Impl { head, value: Some(_) } if head.imp == IMP),
            "POSITIVE (axum-core): exact prefix match on other assoc Selected::Impl must answer Rejection, got {got:?}"
        );

        // NEGATIVE 1: differing Self arg `[Other, S, M]` MUST NOT reuse `IMP`.
        let diff = sel.select_keyed(ask_rej, &ExactArgs(&[other_ty, state_ty, marker_ty]));
        assert!(
            matches!(diff, Selection::Not(NotSelected::Unanswered)),
            "NEGATIVE 1: differing Self arg must return Unanswered, got {diff:?}"
        );

        // NEGATIVE 2: `Unkeyed` (`count() == None`) MUST NOT reuse other assoc row.
        let unkeyed = sel.select_keyed(ask_rej, &Unkeyed);
        assert!(
            matches!(unkeyed, Selection::Not(NotSelected::Unanswered)),
            "NEGATIVE 2: Unkeyed ask must NOT reuse other assoc row, got {unkeyed:?}"
        );

        // NEGATIVE 3: `Selected::Generic` on another assoc item MUST NOT be reused.
        let generic_row = Projected { selected: TcSelected::Generic, ..rpitit_row };
        let sel_gen = CallSel { rows: &[generic_row], local: OnceCell::new(), ..sel };
        let got_gen = sel_gen.select_keyed(ask_rej, &ExactArgs(&[bytes_ty, state_ty, marker_ty]));
        assert!(
            matches!(got_gen, Selection::Not(NotSelected::Unanswered)),
            "NEGATIVE 3: Selected::Generic on another assoc item must NOT be reused, got {got_gen:?}"
        );
    }
}
