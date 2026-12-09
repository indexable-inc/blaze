//! The call rule as a type parameter at ONE seam (decision D156, rule 78): [`CallRule`], with
//! two instantiations, [`OldPaths`] (today's nine paths, lib.rs `call_old`) and [`OneRule`]
//! (blaze-borrow's `call::call`, through the adapter here), and the lowering generic over it
//! (lib.rs `Lower<.., R>`). The oracle (oracle.rs) lowers every fixture body under both and
//! compares them per call site.
//!
//! THE FLIP is one line: [`Production`]. Today it is [`OldPaths`]. When the oracle is clean
//! over every fixture and the real projects, it becomes [`OneRule`], and the nine paths and the
//! position model are deleted in the same piece (end-state.md D156; rule 30).
//!
//! THE NINE PATHS (what [`OldPaths`] is; each row: what it reads, what it emits, what it refuses).
//!
//! | path | reads | emits | refuses |
//! |---|---|---|---|
//! | 1 `call_by_signature` (lib.rs, `call_laid`, `sig_laid`) | `Facts::sig`'s column laid as positions (`LaidSig`) | per position, the argument's origin into a fresh instance (`instance`: `'static` universal, every other region fresh) by variance (`relate_one`), the instance into the destination; `&'r T` well-formedness over instances (`ref_ranges`); the declared `'a: 'b` among instances | `CallOutputUntied { slot }` (an output region no input names); declines (another path) on a hidden position or generic origins |
//! | 2 hidden_call.rs `call_through_hidden` | a head whose laid column has a `None` position (`T::Out`, an opaque) and `Checked::selected` | the hidden input's or output's regions through the selected impl's value, per call | `CallHiddenInput { input, why }` (not laid, not selected, not known at the call) |
//! | 3 impl_call.rs (under 2 and 4) | `Checked::selected`, `RegionFacts::impl_header`, `impl_assoc` | the impl's `type Out = U;` value's regions bound by walking its header against the call's type arguments | `CallHiddenInput` with the impl's reason; the header's parameter not constrained |
//! | 4 generic_call.rs `call_by_generic_signature` | `Facts::sig`, `shape`, `call_bounds`; the call's generic argument list | the signature instantiated with the call's type arguments' positions, the declared `T: 'a` (via 6) | `CallWritesLifetimes { lacks }` (a row missing, or `Misfit`: the counts do not line up) |
//! | 5 trait_ties.rs (under 1 and 4) | `Facts::ties`: the callee's `T: Tr<'x>` bounds, the caller's own | the trait's lifetimes tied to the caller's bound or to the call's argument | `CallTieUnplaced` (a tie with no place to land) |
//! | 6 param_outlives.rs `owes_type_outlives`, `sig_param_bounds` | `CallBounds::outlives`, the body's own bounds | `ρ_U: 'r` for the caller's type parameter `U` under a callee's `T: 'r` | `CallOutlivesUnread { callee, param }` |
//! | 7 elision (lib.rs, the `Some(s) if !generic_origins` arm) | `CalleeFacts::self_ref`, the input origin count, `positions_all_opaque` | the receiver's (or the single input's) origins into every output position; every input into an all-opaque output | `ElisionAmbiguous`; `CallWritesLifetimes` for a head that writes lifetimes and was not related |
//! | 8 `unify_call` (lib.rs) | nothing about the callee | one hub origin: each operand's top reference into it, the hub into every other position of every operand and the destination | `CalleeUnknown` (no head, and a lifetime is carried); `RegionsUnread` before any path |
//! | 9 the position model (`npos`, `lay_positions`, `LaidSig`) | the flow's positions: an opaque, an alias and a trait object ONE position each; no descent into them or a fn item | the layout every path above relates over | `SigPositionsUnaligned`, `SigColumnRoot`, `SigColumnType`; a hidden subtree (`None`) |
//!
//! WHAT [`OneRule`] READS INSTEAD: the callee's head (`Facts::sig`: its lifetime parameters, its
//! column split into inputs and output by `blaze_borrow::split_fn_col`), its clauses
//! (`RegionFacts::outlives` and `clauses`: `T: 'r`, `'a: 'b`, `T: Tr<..>` subject-first), the
//! impls the type checker selected at the call (`Checked::call_selections`, their headers and
//! values from `RegionFacts`), the call's generic argument list, and each value's origins laid
//! as its type's SLOTS. The one model: a value's origins are its type's slots
//! (`blaze_borrow::Columns`), never positions; where the flow's positions are not the slots (an
//! opaque type, an alias, a trait object with predicate slots, a fn item with argument slots,
//! a body's type) the call is refused by name ([`OneRuleWhy::PositionsNotSlots`]) until the
//! flow lays slots (D156's C3), never relayed through a second model.

use core::alloc::Allocator;

use blaze_borrow::{
    Arg, Ask, Bad, Callee, ClauseIn, Columns, Constraints, Cx, FactRefused, GenericArgs, HeadNeed, ImplHead, ImplValue, Kind, NotSelected,
    Owner, Refused, RegionTypes, Selected, Selection, Sig, Slot, SlotCount, SlotRange, Typed, Variances, head_read,
};
use blaze_query::Answer;
use blaze_borrow::inst::{AskArgs, ImplWhere, Keyed, SelfHead, Unkeyed};
use blaze_flow::{Origin, Place};
use blaze_own::Vec;
use blaze_typeck::region_facts::{ClauseView, ColView, Outlives, RegionsUnread};
use blaze_typeck::regions::{Arity, Count, Region, RegionCol};
use blaze_typeck::{ExprId, ItemKey, List, Name, PNode, PTy, PTys, Projected};

use crate::builder::{Builder, Label, Site};
use crate::grain::{BodyTypes, Grain, Positions, RegionSlots};
use crate::param_outlives::ParamOrigin;
use crate::{At, Facts, Form, Lower, MOST_POSITIONS, PInfo, Refusal, TyD, Val, Variance};

/// One call as `call_done` hands it to the rule: a call of an item (known or not), never of a
/// value (`call_through_value` takes those, outside the seam, under both rules).
#[derive(Clone, Copy)]
pub(crate) struct CallSite<'s> {
    pub(crate) e: ExprId,
    /// The value arguments, in input order (a method's receiver first).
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
    /// `true` for the one rule: which of the oracle's two lowerings production's is.
    const ONE: bool;
    /// `false` for [`Erased`] alone: the lowering relates no region and reads no head's regions
    /// (`Facts::sig`, `RegionFacts::clauses`, a closure's signature slots). Every site that
    /// relates regions outside the seam asks it: await_call.rs `relate_into_future`,
    /// coroutine.rs `async_fn_root`, lib.rs `call_done` (`call_through_value`) and
    /// `closure_value` (the requirements), closure.rs `owner_sig_count`.
    const RELATES: bool;
    /// THE GRAIN of a place's origins (grain.rs): the flow's positions under the old paths
    /// (and the witness), the type's region slots under the one rule (D156, D190 step 3).
    type Grain: Grain;
    fn call<F: Facts, A: Allocator + Copy>(l: &mut Lower<'_, '_, F, A, Self>, site: &CallSite<'_>) -> Result<(), Refusal>;
}

/// The WITNESS lowering's rule (typeck.md "Witness records", W1): a call's statements (operands
/// moved or copied, the destination written, the unwind edge) are made by `call_done` before
/// the seam, as under every rule; this relates NO region and reads no head. An async block's
/// witness (its captures, the locals saved at each suspension, its awaitees) is region-erased
/// (the Reference, "Async blocks"; rustc's `mir_coroutine_witnesses`), so it must not wait on a
/// region refusal. Never the borrow check's: its only public door is coroutine.rs
/// [`crate::coroutine::lower_async_witness`], whose [`crate::coroutine::AsyncWitness`] gives no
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
        l.stats.calls_by_signature += 1;
        Ok(())
    }
}

/// Reusable scratch buffers for `Lower::call_one` and `Lower::call_value_one`, retaining
/// capacities across calls in one body so repeated calls do not leak ~15 temporary `Vec`s per call
/// into the bump frame.
pub(crate) struct CallOneScratch<'b, A: Allocator> {
    bodies: Vec<(PTy, SlotCount), A>,
    col: Vec<Origin, A>,
    seen: Vec<u32, A>,
    types: Vec<Arg, A>,
    args: Vec<Arg, A>,
    filtered_args: Vec<Arg, A>,
    body_rows: Vec<(PTy, u32, u32), A>,
    held: Vec<u32, A>,
    closure_rows: Vec<(u32, PTy, u32, u32, u32, u32), A>,
    closure_regs: Vec<Region, A>,
    sslots: Vec<crate::closure::SigSlot, A>,
    one: Vec<u32, A>,
    inputs: Vec<Typed<'b>, A>,
    clauses: Vec<ClauseIn<'b>, A>,
    subjects: Vec<u32, A>,
    sig_clauses: Vec<u32, A>,
    borrow: blaze_borrow::CallScratch<A>,
}

impl<'b, A: Allocator + Copy> CallOneScratch<'b, A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Self {
            bodies: Vec::new_in(alloc),
            col: Vec::new_in(alloc),
            seen: Vec::new_in(alloc),
            types: Vec::new_in(alloc),
            args: Vec::new_in(alloc),
            filtered_args: Vec::new_in(alloc),
            body_rows: Vec::new_in(alloc),
            held: Vec::new_in(alloc),
            closure_rows: Vec::new_in(alloc),
            closure_regs: Vec::new_in(alloc),
            sslots: Vec::new_in(alloc),
            one: Vec::new_in(alloc),
            inputs: Vec::new_in(alloc),
            clauses: Vec::new_in(alloc),
            subjects: Vec::new_in(alloc),
            sig_clauses: Vec::new_in(alloc),
            borrow: blaze_borrow::CallScratch::new_in(alloc),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.bodies.clear();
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
        self.inputs.clear();
        self.clauses.clear();
        self.subjects.clear();
        self.sig_clauses.clear();
        self.borrow.clear();
    }
}

/// THE FLIP LINE: the call rule production lowers with.
pub(crate) type Production = OneRule;

/// Why the one rule did not relate a call (`Form::OneRule`): blaze-borrow's [`Refused`], kept
/// to what a refusal record orders and hashes by, and the adapter's own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OneRuleWhy {
    /// A region count that is not known (an opaque's captures not filed, a trait's lifetimes
    /// not answered, a body's type): the node, why, and which count of the call it was.
    Count { node: PTy, why: crate::Uncounted, at: CountAt },
    /// Two types that do not walk in step, and where they parted.
    Shape { a: PTy, b: PTy, why: blaze_borrow::ShapeWhy },
    /// Higher-ranked subtyping: no placeholders yet.
    HigherRanked { node: PTy, binder: u32 },
    /// Normalization or a tie needed an impl the type checker did not select (or whose header
    /// was not read).
    Unselected { node: PTy, trait_: ItemKey, why: Unselected },
    /// An input that does not fit its own description (a bug, typed): the node, and which
    /// description it broke (rule 19).
    Malformed { node: PTy, why: MalformedWhy },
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
    /// (`blaze_borrow::Refused::Unmade`, query-answers.md). Never read as "no clause".
    HeadUnmade { item: ItemKey },
    /// A clause fact the walk asked has no answer: a refused head, a malformed input, two
    /// answers (`blaze_borrow::Refused::Fact`).
    FactRefused(blaze_borrow::FactRefused),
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
        self as usize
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
}

impl MalformedWhy {
    pub const ALL: [MalformedWhy; 20] = [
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
    ];

    pub const fn index(self) -> usize {
        self as usize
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
    pub(crate) fn counted(u: blaze_borrow::Unknown, at: CountAt) -> OneRuleWhy {
        OneRuleWhy::Count { node: u.node, why: crate::Uncounted::of(u), at }
    }

    fn of(r: Refused) -> OneRuleWhy {
        match r {
            Refused::Count { unknown, .. } => OneRuleWhy::counted(unknown, CountAt::Contract),
            Refused::Shape { a, b, why, .. } => OneRuleWhy::Shape { a, b, why },
            Refused::HigherRanked { node, binder, .. } => OneRuleWhy::HigherRanked { node, binder },
            Refused::Unselected { node, trait_, why, .. } => OneRuleWhy::Unselected { node, trait_, why: Unselected::of(why) },
            Refused::Malformed { node, what, .. } => OneRuleWhy::Malformed { node, why: MalformedWhy::of(what) },
            Refused::Unmade(need) => OneRuleWhy::HeadUnmade { item: need.item },
            Refused::Fact(why) => OneRuleWhy::FactRefused(why),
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
struct CallSel<'s, F: Facts> {
    rows: &'s [Projected],
    /// All selections recorded across the body (`Checked::selected`): consulted only on exact
    /// structural `Keyed::Same` match when `rows` (the call's own expression) has no entry
    /// (e.g. `Expr::Await`, where `blaze-typeck::rules::await_impl` selects `IntoFuture` without
    /// duplicating its operand call's `projected` rows at the `.await` expression).
    body_rows: &'s [Projected],
    facts: &'s F,
    /// The checked record's table: a row's arguments and impl arguments are its types, and the
    /// caller's values' types are its types too (the walk's `Cx::types`).
    tys: PTys<'s>,
    /// Synthetic augmented clause slices for associated items whose declared trait bounds
    /// transitively imply `'static` via supertraits (`(assoc_item, lifetimes, views)`).
    extra_assoc: &'s [(ItemKey, u32, &'s [ClauseView<'s>])],
}

/// Encodes a closure's laid [`crate::closure::SigSlot`]s into `out` as [`Region`]s for
/// `Owner::closure_sig`, returning `(nsig, rstart, rlen)`.
///
/// All closure-level late-bound lifetimes (`SigSlot::Late`) are canonicalized into binder `0`
/// (preserving equality between slots sharing `(binder, var)`), and inner higher-ranked binders
/// (`SigSlot::InnerBound`) are mapped to `1..u32::MAX` so no slot ever collides with `blaze-borrow`'s
/// `Region::Late { binder: u32::MAX, .. }` GAT-lifetime sentinel.
fn push_closure_sig_regs<A: Allocator + Copy>(
    sslots: &[crate::closure::SigSlot],
    out: &mut Vec<Region, A>,
    alloc: A,
) -> (u32, u32, u32) {
    let mut nsig = 0u32;
    for &s in sslots.iter() {
        if let crate::closure::SigSlot::Owner(j) = s {
            nsig = nsig.max(j + 1);
        }
    }
    let rstart = u32::try_from(out.len()).unwrap_or(u32::MAX);
    let mut late_map: Vec<((u32, u32), u32), A> = Vec::new_in(alloc);
    let mut inner_map: Vec<u32, A> = Vec::new_in(alloc);
    let mut next_late = 0u32;
    for &s in sslots.iter() {
        out.push(match s {
            crate::closure::SigSlot::Owner(j) => Region::Param(j),
            crate::closure::SigSlot::Static => Region::Static,
            crate::closure::SigSlot::Late(Some(key)) => {
                let var = match late_map.iter().find(|&&(k, _)| k == key) {
                    Some(&(_, v)) => v,
                    None => {
                        let v = next_late;
                        next_late += 1;
                        late_map.push((key, v));
                        v
                    }
                };
                Region::Late { binder: 0, var }
            }
            crate::closure::SigSlot::Late(None) => {
                let var = next_late;
                next_late += 1;
                Region::Late { binder: 0, var }
            }
            crate::closure::SigSlot::InnerBound(b, var) => {
                let binder = match inner_map.iter().position(|&x| x == b) {
                    Some(pos) => u32::try_from(pos).unwrap_or(u32::MAX - 2).saturating_add(1),
                    None => {
                        inner_map.push(b);
                        u32::try_from(inner_map.len()).unwrap_or(u32::MAX - 1)
                    }
                };
                Region::Late { binder, var }
            }
        });
    }
    let rlen = u32::try_from(sslots.len()).unwrap_or(u32::MAX);
    (nsig, rstart, rlen)
}

/// Whether two recorded row selections name the same source: two `Selected::Impl` rows for the
/// same `imp` (e.g. filed before and after alias normalization with different `List` IDs) select
/// the exact same impl and are not conflicting sources.
fn same_selected(a: blaze_typeck::Selected, b: blaze_typeck::Selected) -> bool {
    a == b || matches!((a, b), (blaze_typeck::Selected::Impl { imp: i1, .. }, blaze_typeck::Selected::Impl { imp: i2, .. }) if i1 == i2)
}

impl<F: Facts> CallSel<'_, F> {
    /// How row `r`'s arguments compare against the ask's: `Differ` if any differs, `Same` if
    /// every argument matches structurally, `Unknown` otherwise.
    fn match_row(&self, r: &Projected, args: &dyn AskArgs) -> Keyed {
        let (Ok(list), Some(n)) = (self.tys.list(r.args), args.count()) else { return Keyed::Unknown };
        if u32::try_from(list.len()).ok() != Some(n) {
            return Keyed::Differ;
        }
        let mut exact = true;
        for (k, &t) in (0..n).zip(list.iter()) {
            match args.compare(k, t) {
                Keyed::Differ => return Keyed::Differ,
                Keyed::Unknown => exact = false,
                Keyed::Same => {}
            }
        }
        if exact { Keyed::Same } else { Keyed::Unknown }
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
            Ok(_) => SelfHead::Other,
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
        let Ok(types) = self.tys.list(args) else { return Selection::Not(NotSelected::Unanswered) };
        self.impl_at_count(ask, imp, u32::try_from(types.len()).unwrap_or(u32::MAX))
    }

    /// An item's declared clauses and lifetime count from its head: both, or the head as the
    /// need, or the refused read as the error ([`head_read`]).
    fn item_clauses(&self, item: ItemKey) -> blaze_borrow::Clauses<'_> {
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

impl<F: Facts> Selected for CallSel<'_, F> {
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
    fn trait_clauses(&self, trait_: ItemKey) -> blaze_borrow::Clauses<'_> {
        self.item_clauses(trait_)
    }
    /// Absent where the lowering's facts name no such associated item: `Facts::assoc_item`'s
    /// `None` is "no such item" and "not known" at once until `Facts` is ported
    /// (tools/switches.txt), so this one absence is as good as that answer.
    fn assoc_clauses(&self, trait_: ItemKey, name: Name) -> blaze_borrow::Clauses<'_> {
        let Some(assoc_item) = self.facts.assoc_item(trait_, name) else { return Ok(Answer::absent()) };
        if let Some(&(_, lts, views)) = self.extra_assoc.iter().find(|&&(k, _, _)| k == assoc_item) {
            return Ok(Answer::have((lts, views)));
        }
        self.item_clauses(assoc_item)
    }
    fn opaque_clauses(&self, opaque: ItemKey) -> blaze_borrow::Clauses<'_> {
        self.item_clauses(opaque)
    }
    /// Absent: no RPITIT opaque (`Facts::rpitit_opaque`, unported as `assoc_item` above), no
    /// impl selected for its trait here, or no impl fn and no default body twin. Two rows that
    /// disagree are an error (`TwoSources`), never a pick; a head not filed is the need.
    fn rpitit_target(&self, opaque: ItemKey, args: &dyn AskArgs) -> blaze_borrow::Rpitit<'_> {
        let Some(info) = self.facts.rpitit_opaque(opaque) else { return Ok(Answer::absent()) };
        let answers = |r: &&Projected| {
            r.trait_ == info.trait_
                && (r.name == Some(info.name) || (r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::Impl { .. })))
        };
        let mut exact: Option<&Projected> = None;
        let mut loose: Option<&Projected> = None;
        for r in self.rows.iter().filter(answers) {
            let keyed = match self.tys.list(r.args) {
                Ok(list) if usize::try_from(info.trait_types).is_ok_and(|tt| list.len() >= tt) => {
                    let mut all_exact = true;
                    let mut differ = false;
                    for (k, &t) in (0..info.trait_types).zip(list.iter()) {
                        match args.compare(k, t) {
                            Keyed::Differ => {
                                differ = true;
                                break;
                            }
                            Keyed::Unknown => all_exact = false,
                            Keyed::Same => {}
                        }
                    }
                    if differ {
                        Keyed::Differ
                    } else if all_exact {
                        Keyed::Same
                    } else {
                        Keyed::Unknown
                    }
                }
                _ if r.name.is_some() => self.match_row(r, args),
                Ok(_) => Keyed::Differ,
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
                Some(twin) => Answer::have(blaze_borrow::RpititTarget::Twin { twin }),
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
                Ok(blaze_borrow::RpititTarget::ImplFn {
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
        self.facts.rpitit_opaque(opaque).is_some_and(|info| info.trait_ == trait_ && info.name == name)
    }

    fn select_keyed(&self, ask: Ask, args: &dyn AskArgs) -> Selection<'_> {
        let answers = |r: &&Projected| {
            r.trait_ == ask.trait_
                && (ask.name.is_none()
                    || r.name == ask.name
                    || (r.name.is_none() && matches!(r.selected, blaze_typeck::Selected::Impl { .. })))
        };
        let mut exact: Option<&Projected> = None;
        let mut exact_conflict = false;
        let mut loose: Option<&Projected> = None;
        let mut loose_conflict = false;
        for r in self.rows.iter().filter(answers) {
            match self.match_row(r, args) {
                Keyed::Differ => continue,
                Keyed::Same => match exact {
                    None => exact = Some(r),
                    Some(f) if same_selected(f.selected, r.selected) => {}
                    Some(_) => exact_conflict = true,
                },
                Keyed::Unknown => match loose {
                    None => loose = Some(r),
                    Some(f) if same_selected(f.selected, r.selected) => {}
                    Some(_) => loose_conflict = true,
                },
            }
        }
        let loose_is_impl = loose.is_some_and(|r| matches!(r.selected, blaze_typeck::Selected::Impl { .. }));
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
            for r in self.body_rows.iter().filter(answers) {
                if matches!(r.selected, blaze_typeck::Selected::Unanswered) {
                    continue;
                }
                if self.match_row(r, args) == Keyed::Same {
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
            } else if let Some(oti) = self.facts.owner_trait_impl(ask.trait_)
                && args.self_shape() == Some(oti.self_shape)
            {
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
            if let Some(oti) = self.facts.owner_trait_impl(ask.trait_)
                && args.self_shape() == Some(oti.self_shape)
            {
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
    fn of(&self, ordinal: u32) -> Option<blaze_borrow::ClosureSig<'s>> {
        let &(_, sig_ty, ncap, nsig, start, len) = self.rows.iter().find(|r| r.0 == ordinal)?;
        let col = self.regs.get(start as usize..start.checked_add(len)? as usize)?;
        Some(blaze_borrow::ClosureSig { sig_ty, ncap, nsig, col })
    }
}

/// The caller: its universal origins, its type parameters' `ρ_P`, its own `P: Tr<..>` bounds
/// (subject-first clause columns, `ExTrait(Tr, [P, ..])`).
struct CallOwner<'s> {
    item: ItemKey,
    uni: &'s [(Region, Origin)],
    params: &'s [ParamOrigin],
    bounds: &'s [ClauseView<'s>],
    sig: Option<Typed<'s>>,
    heads: &'s dyn RegionTypes,
    bodies: BodyParams<'s>,
    closures: ClosureSigs<'s>,
}

impl Owner for CallOwner<'_> {
    fn item(&self) -> ItemKey {
        self.item
    }
    fn universal(&self, r: Region) -> Option<Origin> {
        self.uni.iter().find(|(x, _)| *x == r).map(|&(_, o)| o)
    }
    fn param(&self, p: u32) -> Option<Origin> {
        self.params.iter().find(|x| x.param == p).map(|x| x.origin)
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
    fn closure_sig(&self, ordinal: u32) -> Option<blaze_borrow::ClosureSig<'_>> {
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

/// Outcome of [`Lower::unsize_via_borrow`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnsizeBorrow {
    /// `T: 'q` and every trait/projection predicate of `dyn ...` were proven through `blaze-borrow`
    /// and all resulting constraints were emitted to `self.b`. `closures_tied` is `true` when
    /// every closure of this body inside `from_inner` had its signature laid for `blaze-borrow`.
    Proven { closures_tied: bool },
    /// At least one predicate could not be resolved (for example, no impl selection row was filed
    /// yet); no constraint was emitted to `self.b`.
    Unresolved,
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

/// Caller `RegionTypes` extended with synthetic subject-first `ExProj` nodes for one unsizing.
struct UnsizeTypes<'t> {
    inner: BodyTypes<'t>,
    projs: &'t [UnsizeProj<'t>],
}

impl RegionTypes for UnsizeTypes<'_> {
    fn node(&self, ty: PTy) -> Result<PNode, blaze_borrow::Unknown> {
        if let Some(p) = self.projs.iter().find(|p| p.synth == ty) {
            return self.inner.node(p.orig);
        }
        self.inner.node(ty)
    }
    fn own(&self, ty: PTy) -> Result<SlotCount, blaze_borrow::Unknown> {
        if let Some(p) = self.projs.iter().find(|p| p.synth == ty) {
            return self.inner.own(p.orig);
        }
        self.inner.own(ty)
    }
    fn kids(&self, ty: PTy) -> Result<blaze_borrow::Kids<'_>, blaze_borrow::Unknown> {
        if let Some(p) = self.projs.iter().find(|p| p.synth == ty) {
            return Ok(blaze_borrow::Kids::ListThen(p.args, p.term));
        }
        self.inner.kids(ty)
    }
    fn adt_variances(&self, adt: ItemKey) -> Option<&[Variance]> {
        self.inner.adt_variances(adt)
    }
}

/// Buffering constraint sink for [`Lower::unsize_via_borrow`]: collects `subset` pairs and only
/// flushes them into `Builder` if every predicate of the trait object succeeds.
struct BufferedSink<'s, A: Allocator + Copy> {
    b: &'s mut Builder<A>,
    static_: Origin,
    dyn_ph: &'s mut Vec<Origin, A>,
    subsets: &'s mut Vec<(Origin, Origin), A>,
    created_existentials: Option<&'s mut Vec<Origin, A>>,
}

impl<A: Allocator + Copy> Constraints for BufferedSink<'_, A> {
    fn subset(&mut self, a: Origin, b: Origin) {
        self.subsets.push((a, b));
    }
    fn outlives_static(&mut self, a: Origin) {
        self.subsets.push((a, self.static_));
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
        let Ok(idx) = usize::try_from(ordinal) else { return self.fresh(Kind::Placeholder) };
        if let Some(&o) = self.dyn_ph.get(idx) {
            return o;
        }
        let mut last = self.static_;
        while self.dyn_ph.len() <= idx {
            let o = self.b.origin(true);
            self.b.known(self.static_, o);
            self.dyn_ph.push(o);
            last = o;
        }
        last
    }
}

/// The one rule's constraints into the lowering's builder, at the call statement it pushed.
struct Sink<'s, A: Allocator + Copy> {
    b: &'s mut Builder<A>,
    static_: Origin,
    dyn_ph: &'s mut Vec<Origin, A>,
    /// The planted control: drop the next subset.
    drop_next: bool,
}

impl<A: Allocator + Copy> Constraints for Sink<'_, A> {
    fn subset(&mut self, a: Origin, b: Origin) {
        if self.drop_next {
            self.drop_next = false;
            return;
        }
        self.b.subset(a, b);
    }
    fn outlives_static(&mut self, a: Origin) {
        let s = self.static_;
        self.subset(a, s);
    }
    fn fresh(&mut self, kind: Kind) -> Origin {
        let o = self.b.origin(kind == Kind::Placeholder);
        if kind == Kind::Placeholder {
            self.b.known(self.static_, o);
        }
        o
    }
    fn dyn_placeholder(&mut self, ordinal: u32) -> Origin {
        let Ok(idx) = usize::try_from(ordinal) else { return self.fresh(Kind::Placeholder) };
        if let Some(&o) = self.dyn_ph.get(idx) {
            return o;
        }
        let mut last = self.static_;
        while self.dyn_ph.len() <= idx {
            let o = self.b.origin(true);
            self.b.known(self.static_, o);
            self.dyn_ph.push(o);
            last = o;
        }
        last
    }
}

impl<'b, 'c, F: Facts, A: Allocator + Copy, R: CallRule> Lower<'b, 'c, F, A, R> {
    /// The call `site` related by the rule `R`; with a log kept (oracle.rs), the call's record:
    /// its subsets' extent, its endpoints' labels and the rule's answer.
    pub(crate) fn call_by_rule(&mut self, site: &CallSite<'_>) -> Result<(), Refusal> {
        let first = self.b.logged();
        self.b.clear_hub();
        let outcome = R::call(self, site);
        if let Some(first) = first {
            let end = self.b.logged().unwrap_or(first);
            let (labels, parted) = self.site_labels(site);
            self.b.log_site(Site { e: site.e, callee: site.callee.map(|c| c.0), first, end, labels, outcome, hub: false, parted });
        }
        match outcome {
            // The oracle's comparing lowering: the refusal is this call's; the walk goes on to
            // the body's later calls, the call related by nothing, the first refusal held.
            Err(r) if self.per_call => {
                if self.held.is_none() {
                    self.held = Some(r);
                }
                Ok(())
            }
            other => other,
        }
    }

    /// The walk's answer: the first held per-call refusal (it came before anything the walk
    /// met after it), else the walk's own.
    pub(crate) fn finish_held(&mut self, ran: Result<(), Refusal>) -> Result<(), Refusal> {
        match self.held.take() {
            Some(r) => Err(r),
            None => ran,
        }
    }

    /// What each origin of the call stands for, the same under both rules: each argument
    /// place's origins, the destination's, the caller's universal origins, its `ρ_P`s; and how
    /// many values were left out.
    ///
    /// A value whose type's positions are not its slots ([`Lower::positions_differ`], a
    /// property of the type alone, so both rules leave out the same values) is LEFT OUT under
    /// both rules: the positions' grain numbers its origins by position, the slot grain
    /// (grain.rs) by slot, so `Arg { slot: k }` would name two different regions and a pair
    /// over it compare nothing true. Counted in `Site::parted` (the census reports it), never
    /// silent. Before the slot grain the one rule refused every such call
    /// (`PositionsNotSlots`), so no comparison made before is lost.
    fn site_labels(&self, site: &CallSite<'_>) -> (Vec<(Origin, Label), A>, u32) {
        let mut out: Vec<(Origin, Label), A> = Vec::new_in(self.alloc);
        let facts: &'b F = self.facts;
        let arity = FactsArity { facts };
        let types = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &[]);
        let parts = |t: PTy| !matches!(self.positions_differ(t, &types, site.e), Ok(None));
        let mut parted = 0u32;
        for (i, v) in site.vs.iter().enumerate() {
            if let At::Place(p) = v.at {
                if parts(v.ty.ty) {
                    parted += 1;
                    continue;
                }
                let pi = self.info(p);
                for k in 0..pi.len {
                    if let Some(&o) = self.origs.get((pi.start + k) as usize) {
                        out.push((o, Label::Arg { arg: u32::try_from(i).unwrap_or(u32::MAX), slot: k }));
                    }
                }
            }
        }
        if parts(site.ty.ty) {
            parted += 1;
        } else {
            for k in 0..site.out.len {
                if let Some(&o) = self.origs.get((site.out.start + k) as usize) {
                    out.push((o, Label::Dest { slot: k }));
                }
            }
        }
        for &(r, o) in self.uni.iter() {
            out.push((o, Label::Uni(r)));
        }
        for po in self.param_origs.iter() {
            out.push((po.origin, Label::Param(po.param)));
        }
        (out, parted)
    }

    fn one_refuse<T>(&self, callee: ItemKey, why: OneRuleWhy, e: ExprId) -> Result<T, Refusal> {
        self.refuse(Form::OneRule { callee, why }, e)
    }

    /// THE ADAPTER: the call's contract inputs built from the lowering's (the callee's head,
    /// the call's generic arguments' and values' slots in one origin column, the selected
    /// impls), `blaze_borrow::call` run, its constraints into the same flow.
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
        let res = self.call_one_in(site, output_override, drop_first, closures_related, &mut sc);
        self.call_scratch = Some(sc);
        res
    }

    fn call_one_in(
        &mut self,
        site: &CallSite<'_>,
        output_override: Option<Typed<'b>>,
        drop_first: bool,
        closures_related: bool,
        sc: &mut CallOneScratch<'b, A>,
    ) -> Result<(), Refusal> {
        let e = site.e;
        let facts: &'b F = self.facts;
        let Some((item, g)) = site.callee else {
            // No head: nothing to instantiate. Where a lifetime is carried, refused by name, as
            // today; else nothing relates.
            let mut any = site.out.len > 0;
            for v in site.vs.iter() {
                any |= self.npos_d(v.ty, e)? > 0;
            }
            return if any { self.refuse(Form::CalleeUnknown, e) } else { Ok(()) };
        };
        let life = match facts.sig(item) {
            Ok(l) => l,
            Err(unread) => {
                let mut any = site.out.len > 0;
                for v in site.vs.iter() {
                    any |= self.npos_d(v.ty, e)? > 0;
                }
                return if any { self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e) } else { Ok(()) };
            }
        };
        let arity = FactsArity { facts };
        // The caller's types counted in the rule's grain: under the slot grain each body type
        // of this body (a closure, an async block) its own slots (grain.rs `BodyTypes`), as its
        // value was laid; under the positions none, so the table is `Columns` alone.
        if <R::Grain as Grain>::SLOTS {
            for &t in self.list(g, e)? {
                self.body_slots(t, &mut sc.bodies, e)?;
            }
            for v in site.vs.iter() {
                self.body_slots(v.ty.ty, &mut sc.bodies, e)?;
            }
            self.body_slots(site.ty.ty, &mut sc.bodies, e)?;
            // Also collect any nested body types inside a closure's own signature type or an
            // async block's output type so `caller.count(...)` knows their slot counts.
            let mut bi = 0usize;
            while bi < sc.bodies.len() {
                let bt = sc.bodies[bi].0;
                bi += 1;
                match self.node(bt, e)? {
                    PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                        if let Some(&sig_ty) = self.ck.closures.column::<2>().get(ordinal as usize) {
                            self.body_slots(sig_ty, &mut sc.bodies, e)?;
                        }
                    }
                    PNode::Future(_, out, _) => {
                        self.body_slots(out, &mut sc.bodies, e)?;
                    }
                    _ => {}
                }
            }
        }
        let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
        let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
        let regions = facts.regions();
        let params = life.params();

        // The origin column: the early-bound lifetimes', each type argument's, each value's,
        // the destination's.
        let mut early = 0u32;
        for i in 0..params.count() {
            if params.is_late(i) == Ok(false) {
                early += 1;
            }
        }
        let lifetimes = self.fresh_slots(&mut sc.col, early, item, e)?;
        for &t in self.list(g, e)? {
            let n = match caller.count(t) {
                Ok(n) => n.get(),
                Err(u) => return self.one_refuse(item, OneRuleWhy::counted(u, CountAt::TypeArg), e),
            };
            self.note_params(t, e, &mut sc.seen)?;
            let at = self.fresh_slots(&mut sc.col, n, item, e)?;
            sc.types.push(Arg { ty: t, at });
        }
        for v in site.vs.iter() {
            let at = match v.at {
                At::Place(p) => Some(self.info(p)),
                At::Const => None,
            };
            let a = self.value_slots(v.ty, at, &caller, &mut sc.col, &mut sc.seen, item, e)?;
            sc.args.push(a);
        }
        let dest = self.value_slots(site.ty, Some(site.out), &caller, &mut sc.col, &mut sc.seen, item, e)?;
        // Each body type among the call's types: the caller's parameters its captures hold
        // (`Owner::body_params`, read by the components rule), their `ρ_P` made with the rest;
        // and for each closure of this body, its laid signature column for `Owner::closure_sig`.
        for &(t, total_slots) in sc.bodies.iter() {
            sc.one.clear();
            if closures_related {
                self.captured_params(t, e, &mut sc.one)?;
            }
            let (Ok(start), Ok(len)) = (u32::try_from(sc.held.len()), u32::try_from(sc.one.len())) else { return self.refuse(Form::Bound, e) };
            for &p in sc.one.iter() {
                if !sc.seen.contains(&p) {
                    sc.seen.push(p);
                }
                sc.held.push(p);
            }
            sc.body_rows.push((t, start, len));
            if closures_related
                && let PNode::Closure { owner, ordinal, .. } = self.node(t, e)?
                && owner == self.body.owner
                && !sc.closure_rows.iter().any(|r| r.0 == ordinal)
                && let Some(&sig_ty) = self.ck.closures.column::<2>().get(ordinal as usize)
                && self.sig_slots(ordinal as usize, e, &mut sc.sslots).is_ok()
                && caller.count(sig_ty) == Ok(SlotCount::new(sc.sslots.len() as u32))
            {
                let (nsig, rstart, rlen) = push_closure_sig_regs(&sc.sslots, &mut sc.closure_regs, self.alloc);
                if let Some(ncap) = total_slots.get().checked_sub(nsig) {
                    sc.closure_rows.push((ordinal, sig_ty, ncap, nsig, rstart, rlen));
                }
            }
        }

        // The callee's signature and clauses, in the heads' table.
        let sig_output = match blaze_borrow::split_fn_col_into(&heads, item, life.regions().col, &mut sc.inputs) {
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
        for o in outs.iter() {
            match *o {
                Outlives::Type { clause, region } => {
                    let Some(cv) = views.iter().find(|c| c.nth == clause) else {
                        return self.one_refuse(item, OneRuleWhy::ClauseUnlaid { clause }, e);
                    };
                    sc.subjects.push(clause);
                    sc.clauses.push(ClauseIn::TypeOutlives { subject: Typed { ty: cv.col.ty(), col: cv.col.as_slice() }, region });
                }
                Outlives::Region { long, short } => {
                    if !params.outlives().contains(&(long, short)) {
                        sc.clauses.push(ClauseIn::RegionOutlives { long, short });
                    }
                }
            }
        }
        // When a closure argument of this body has its exact signature laid in `closure_rows`,
        // `blaze-borrow`'s builtin `Fn*` rule proves its `Fn*` and `Output` clauses directly
        // without coarse `tie_closure_args`. Only skip `sig_clauses` for closures NOT in
        // `closure_rows` (e.g. under the `OneRuleUntied` control).
        let mut need_coarse_closure_tie = false;
        for &t in self.list(g, e)? {
            let PNode::Closure { owner, ordinal, .. } = self.node(t, e)? else { continue };
            if owner != self.body.owner {
                continue;
            }
            if sc.closure_rows.iter().any(|r| r.0 == ordinal) {
                continue;
            }
            need_coarse_closure_tie = true;
            let row = ordinal as usize;
            if let Some(&blaze_typeck::SigFrom::Clause { nth, output, output_trait, .. }) = self.ck.closures.column::<4>().get(row)
                && self.sig_from_call(row, e)?
            {
                sc.sig_clauses.push(nth);
                if output_trait.is_none()
                    && let Some(o) = output
                {
                    sc.sig_clauses.push(o);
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
        for cv in views.iter() {
            if sc.subjects.contains(&cv.nth) || sc.sig_clauses.contains(&cv.nth) {
                continue;
            }
            let clause = Typed { ty: cv.col.ty(), col: cv.col.as_slice() };
            match heads.node(cv.col.ty()) {
                Ok(PNode::ExTrait(..)) => sc.clauses.push(ClauseIn::TraitOf { trait_ref: clause, binders: cv.binders }),
                Ok(PNode::ExProj { .. }) => sc.clauses.push(ClauseIn::ProjOf { proj: clause, binders: cv.binders }),
                Ok(_) => {}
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
        let sig = Sig { item, params, inputs: &sc.inputs, output, clauses: &sc.clauses };

        // The caller's regions the rule may name: `'static`, its own lifetimes, the `ρ_P` of
        // each type parameter its values hold. Made now, as the old paths make them when met.
        let static_ = self.universal(Region::Static);
        let owner = self.body.owner;
        let own = match facts.sig(owner) {
            Ok(own) => own,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        for i in 0..own.params().count() {
            self.universal(Region::Param(i));
        }
        let head_tys = facts.region_tys().unwrap_or(self.tys);
        let bounds: &[ClauseView<'_>] = match regions.clauses(owner) {
            Ok(b) => b,
            Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
        };
        self.seed_owner_params(head_tys, Some(own.regions().col.ty()), bounds, &sc.closure_rows, &mut sc.seen, e)?;
        let c_variadic = facts.callee(item).is_some_and(|c| c.c_variadic);
        let use_filtered = !c_variadic
            && sc.args.len() > sc.inputs.len()
            && self.strip_legacy_const_args(e, g, &heads, &sc.args, &sc.inputs, &mut sc.filtered_args)?;
        if !self.in_nested && self.sig_alias_outlives.is_none() {
            let collected = self.collect_sig_alias_outlives(head_tys, own.regions().col, own.params().outlives());
            self.sig_alias_outlives = Some(collected);
        }
        let mut all_bounds: Vec<ClauseView<'_>, A> = Vec::new_in(self.alloc);
        let has_sig_alias_override = !self.in_nested
            && self.sig_alias_outlives.as_ref().is_some_and(|extra| !extra.is_empty());
        let effective_bounds: &[ClauseView<'_>] = if has_sig_alias_override
            && let Some(extra) = self.sig_alias_outlives.as_ref()
        {
            all_bounds.extend_from_slice(bounds);
            for (rc, rhs) in extra.iter() {
                all_bounds.push(ClauseView { nth: u32::MAX, binders: 0, col: ColView::of(rc), outlives: Some(*rhs) });
            }
            &all_bounds[..]
        } else {
            bounds
        };
        let mut extra_assoc_cols: Vec<RegionCol<A>, A> = Vec::new_in(self.alloc);
        let mut extra_assoc_meta: Vec<(ItemKey, u32, &[ClauseView<'_>], usize), A> = Vec::new_in(self.alloc);
        self.collect_assoc_supertrait_static(g, head_tys, &mut extra_assoc_cols, &mut extra_assoc_meta, e)?;
        let mut extra_assoc_views: Vec<ClauseView<'_>, A> = Vec::new_in(self.alloc);
        let mut extra_assoc_ranges: Vec<(ItemKey, u32, usize, usize), A> = Vec::new_in(self.alloc);
        for &(assoc_item, lts, orig_views, col_idx) in extra_assoc_meta.iter() {
            let Some(rc) = extra_assoc_cols.get(col_idx) else { continue };
            let lo = extra_assoc_views.len();
            extra_assoc_views.extend_from_slice(orig_views);
            extra_assoc_views.push(ClauseView { nth: u32::MAX, binders: 0, col: ColView::of(rc), outlives: Some(Region::Static) });
            let hi = extra_assoc_views.len();
            extra_assoc_ranges.push((assoc_item, lts, lo, hi));
        }
        let mut extra_assoc_slices: Vec<(ItemKey, u32, &[ClauseView<'_>]), A> = Vec::new_in(self.alloc);
        for &(assoc_item, lts, lo, hi) in extra_assoc_ranges.iter() {
            if let Some(slice) = extra_assoc_views.get(lo..hi) {
                extra_assoc_slices.push((assoc_item, lts, slice));
            }
        }
        let sel = CallSel {
            rows: self.ck.call_selections(e),
            body_rows: &self.ck.selected,
            facts,
            tys: self.tys,
            extra_assoc: &extra_assoc_slices[..],
        };
        let res = {
            let who = CallOwner {
                item: owner,
                uni: &self.uni,
                params: &self.param_origs,
                bounds: effective_bounds,
                sig: (!self.in_nested && !has_sig_alias_override).then(|| {
                    let c = own.regions().col;
                    Typed { ty: c.ty(), col: c.as_slice() }
                }),
                heads: &heads,
                bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                closures: ClosureSigs { rows: &sc.closure_rows, regs: &sc.closure_regs },
            };
            let mut sink = Sink { b: &mut self.b, static_, dyn_ph: &mut self.dyn_bound_placeholders, drop_next: drop_first };
            let mut cx = Cx { types: &caller, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
            let call_args = if use_filtered {
                &sc.filtered_args[..]
            } else {
                match sc.args.split_at_checked(sc.inputs.len()) {
                    // C-variadic trailing arguments (`...`, e.g. `libc::syscall(SYS_futex, &FD, op, max)`):
                    // `extern "C" fn(..., ...)` cannot bind any lifetime from `...` into its fixed
                    // parameters, return type, or where-clauses, and each trailing operand's borrow
                    // is already lowered and live at the call site before `call_in` runs.
                    Some((fixed, rest)) if c_variadic && !rest.is_empty() => fixed,
                    _ => &sc.args[..],
                }
            };
            blaze_borrow::call_in(&mut cx, Callee::Fn(sig), GenericArgs { lifetimes, types: &sc.types }, call_args, dest, &mut sc.borrow)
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
        out: &mut Vec<Arg, A>,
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
        if !segs.last().is_some_and(|last| !last.has_args) {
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
            match self.node(ga, e)? {
                PNode::ConstValue { ty, .. } => {
                    if let Some(slot) = const_tys.get_mut(n_const) {
                        *slot = Some(ty);
                    }
                    n_const += 1;
                }
                PNode::ConstParam(_) => {
                    if let Some(slot) = const_tys.get_mut(n_const) {
                        *slot = None;
                    }
                    n_const += 1;
                }
                _ => {}
            }
        }
        if n_const < extra {
            return Ok(false);
        }
        let Some(const_tys_extra) = const_tys.get(..extra) else {
            return Ok(false);
        };
        let is_const_form = |arg_expr: ExprId| -> Result<bool, Refusal> {
            if self.body.legacy_args.binary_search_by_key(&arg_expr, |&(id, _)| id).is_ok() {
                return Ok(true);
            }
            let mut cur = arg_expr;
            for _ in 0..16 {
                match self.expr(cur)? {
                    blaze_typeck::Expr::Paren(inner) => cur = inner,
                    blaze_typeck::Expr::Lit(blaze_typeck::Lit::Int(_) | blaze_typeck::Lit::Bool(_) | blaze_typeck::Lit::Char) => {
                        return Ok(true);
                    }
                    blaze_typeck::Expr::Unary { op: blaze_typeck::UnOp::Neg, operand } => {
                        let mut o = operand;
                        for _ in 0..16 {
                            match self.expr(o)? {
                                blaze_typeck::Expr::Paren(inner) => o = inner,
                                blaze_typeck::Expr::Lit(blaze_typeck::Lit::Int(_)) => return Ok(true),
                                _ => return Ok(false),
                            }
                        }
                        return Ok(false);
                    }
                    blaze_typeck::Expr::Path(_) => {
                        return Ok(matches!(self.expr_def(cur), Some(blaze_typeck::Def::Const(_) | blaze_typeck::Def::TyParam(_))));
                    }
                    _ => return Ok(false),
                }
            }
            Ok(false)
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
            Ok(match (anode, inode) {
                (PNode::Bool, PNode::Bool)
                | (PNode::Char, PNode::Char)
                | (PNode::Str, PNode::Str)
                | (PNode::Never, PNode::Never)
                | (PNode::OutRef(_), PNode::OutRef(_))
                | (PNode::Slice(_), PNode::Slice(_))
                | (PNode::Array(_, _), PNode::Array(_, _))
                | (PNode::Tuple(_), PNode::Tuple(_))
                | (PNode::Record(_, _), PNode::Record(_, _))
                | (PNode::Union(_), PNode::Union(_))
                | (PNode::FnPtr(_, _), PNode::FnPtr(_, _))
                | (PNode::Dynamic(_), PNode::Dynamic(_))
                | (PNode::Pat(_, _), PNode::Pat(_, _)) => true,
                (PNode::Int(a), PNode::Int(b)) => a == b,
                (PNode::Uint(a), PNode::Uint(b)) => a == b,
                (PNode::Float(a), PNode::Float(b)) => a == b,
                (PNode::Ref(a, _), PNode::Ref(b, _)) | (PNode::Ptr(a, _), PNode::Ptr(b, _)) => a == b,
                (PNode::Adt(a, _), PNode::Adt(b, _)) | (PNode::Foreign(a), PNode::Foreign(b)) => a == b,
                _ => false,
            })
        };
        // DP over `(i, k)` where `i` is argument index (`0..=n`) and `k` is number of dropped
        // legacy const arguments so far (`0..=extra`), so matched value input index is `j = i - k`.
        let stride = extra + 1;
        let mut can: Vec<bool, A> = Vec::from_elem_in(false, (n + 1) * stride, self.alloc);
        if let Some(slot) = can.get_mut(n * stride + extra) {
            *slot = true;
        }
        for i in (0..n).rev() {
            let Some(arg_i) = args.get(i) else { return Ok(false) };
            let mask_i = can_drop_mask.get(i).copied().unwrap_or(0);
            let k_lo = i.saturating_sub(m);
            let k_hi = i.min(extra);
            for k in k_lo..=k_hi {
                let j = i - k;
                let keep_ok = match (can.get((i + 1) * stride + k).copied(), inputs.get(j).copied()) {
                    (Some(true), Some(inp)) => matches_input(arg_i, inp)?,
                    _ => false,
                };
                let drop_ok = k < extra
                    && can.get((i + 1) * stride + (k + 1)).copied() == Some(true)
                    && ((mask_i & (1u32 << k)) != 0);
                if let Some(slot) = can.get_mut(i * stride + k) {
                    *slot = keep_ok || drop_ok;
                }
            }
        }
        if can.first().copied() != Some(true) {
            return Ok(false);
        }
        // Reconstruct `m` value arguments (preferring keeping non-const args and dropping const
        // args when both match an identical 0-slot scalar input).
        let mut k = 0usize;
        for (i, &arg_i) in args.iter().enumerate() {
            let mask_i = can_drop_mask.get(i).copied().unwrap_or(0);
            let j = i - k;
            let keep_ok = match (can.get((i + 1) * stride + k).copied(), inputs.get(j).copied()) {
                (Some(true), Some(inp)) => matches_input(&arg_i, inp)?,
                _ => false,
            };
            let drop_ok = k < extra
                && can.get((i + 1) * stride + (k + 1)).copied() == Some(true)
                && ((mask_i & (1u32 << k)) != 0);
            if keep_ok && (!drop_ok || mask_i == 0) {
                out.push(arg_i);
            } else if drop_ok {
                k += 1;
            } else {
                out.clear();
                return Ok(false);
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
    /// `&'r <Alias>` bounds from the signature and prunes any weaker bound strictly dominated by a
    /// known `long: short` region outlives edge (e.g. `'g: 'm`), so `blaze-borrow`'s
    /// `alias_assumed_outlives` sees the maximal unique bound `C::RawMutex: 'g` directly.
    fn collect_sig_alias_outlives(
        &self,
        head_tys: PTys<'_>,
        sig_col: ColView<'_>,
        own_outlives: &[(Region, Region)],
    ) -> Vec<(RegionCol<A>, Region), A> {
        let mut raw: Vec<(RegionCol<A>, Region), A> = Vec::new_in(self.alloc);
        let facts: &'b F = self.facts;
        let arity = FactsArity { facts };
        let slots = sig_col.as_slice();
        let mut stack: Vec<(PTy, Option<Region>), A> = Vec::new_in(self.alloc);
        stack.push((sig_col.ty(), None));
        let mut cursor = 0usize;
        let mut steps = 0u32;
        let mut has_adt_alias = false;
        let mut extracted: Vec<(u32, Region), A> = Vec::new_in(self.alloc);
        let mut edges: Vec<(Region, Region), A> = Vec::new_in(self.alloc);
        edges.extend_from_slice(own_outlives);
        if let Some((_, implied_rs)) = facts.implied_bounds() {
            edges.extend_from_slice(implied_rs);
        }
        while let Some((t, under)) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                break;
            }
            let Ok(node) = head_tys.node(t) else { break };
            let Ok(own_u32) = blaze_typeck::regions::region_arity(t, node, &arity) else { break };
            let Ok(own_len) = usize::try_from(own_u32) else { break };
            let Some(end) = cursor.checked_add(own_len) else { break };
            let Some(own_slots) = slots.get(cursor..end) else { break };
            let node_start = cursor;
            cursor = end;
            if let Some(u) = under {
                for &r in own_slots {
                    if matches!(r, Region::Param(_) | Region::Static) && r != u && !edges.contains(&(r, u)) {
                        edges.push((r, u));
                    }
                }
            }
            match node {
                PNode::Alias { args: l, .. } => {
                    if let Some(u) = under
                        && let Ok(total_u32) = blaze_typeck::regions::slots(head_tys, t, &arity, self.alloc)
                        && let Ok(total) = usize::try_from(total_u32)
                        && let Some(alias_end) = node_start.checked_add(total)
                        && let Some(alias_slots) = slots.get(node_start..alias_end)
                        && let Ok(rc) = RegionCol::lay(head_tys, t, &arity, alias_slots, self.alloc)
                    {
                        raw.push((rc, u));
                    }
                    let Ok(xs) = head_tys.list(l) else { break };
                    for &c in xs.iter().rev() {
                        stack.push((c, under));
                    }
                }
                PNode::Adt(adt_key, args_list) => {
                    let Ok(args) = head_tys.list(args_list) else { break };
                    if let Some(af) = facts.adt(adt_key)
                        && af.lifetimes > 0
                        && args.iter().any(|&a| matches!(head_tys.node(a), Ok(PNode::Alias { .. })))
                    {
                        extracted.clear();
                        crate::param_outlives::extract_adt_param_outlives(facts, head_tys, adt_key, af.is_enum, &mut extracted, self.alloc);
                        if !extracted.is_empty() {
                            // Compute each type argument's slot slice inside `slots[cursor..]`.
                            let mut arg_spans: Vec<(usize, usize), A> = Vec::with_capacity_in(args.len(), self.alloc);
                            let mut cur_off = cursor;
                            let mut spans_ok = true;
                            for &a in args.iter() {
                                let Ok(ac) = blaze_typeck::regions::slots(head_tys, a, &arity, self.alloc) else {
                                    spans_ok = false;
                                    break;
                                };
                                let Ok(ac_usize) = usize::try_from(ac) else {
                                    spans_ok = false;
                                    break;
                                };
                                let Some(next_off) = cur_off.checked_add(ac_usize) else {
                                    spans_ok = false;
                                    break;
                                };
                                if next_off > slots.len() {
                                    spans_ok = false;
                                    break;
                                }
                                arg_spans.push((cur_off, next_off));
                                cur_off = next_off;
                            }
                            if spans_ok {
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
                                    let Ok(rc) = RegionCol::lay(head_tys, arg_ty, &arity, arg_slots, self.alloc) else {
                                        continue;
                                    };
                                    has_adt_alias = true;
                                    raw.push((rc, rhs));
                                }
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
                PNode::Tuple(l)
                | PNode::Record(_, l)
                | PNode::Union(l)
                | PNode::FnDef(_, l)
                | PNode::FnPtr(l, _)
                | PNode::Opaque(_, l)
                | PNode::Dynamic(l)
                | PNode::ExTrait(_, l) => {
                    let Ok(xs) = head_tys.list(l) else { break };
                    for &c in xs.iter().rev() {
                        stack.push((c, under));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    stack.push((term, under));
                    let Ok(xs) = head_tys.list(args) else { break };
                    for &c in xs.iter().rev() {
                        stack.push((c, under));
                    }
                }
                _ => {}
            }
        }
        if !has_adt_alias {
            return Vec::new_in(self.alloc);
        }
        let region_outlives = |long: Region, short: Region| -> bool {
            if long == short || long == Region::Static {
                return true;
            }
            let mut visited: [Option<Region>; 16] = [None; 16];
            let mut vlen = 1usize;
            if let Some(first) = visited.first_mut() {
                *first = Some(long);
            }
            let mut i = 0usize;
            while i < vlen {
                let Some(Some(cur)) = visited.get(i).copied() else { break };
                i += 1;
                for &(a, b) in edges.iter() {
                    if a != cur {
                        continue;
                    }
                    if b == short {
                        return true;
                    }
                    let seen = visited.get(..vlen).is_some_and(|s| s.contains(&Some(b)));
                    if !seen && let Some(slot) = visited.get_mut(vlen) {
                        *slot = Some(b);
                        vlen += 1;
                    }
                }
            }
            false
        };
        let mut out: Vec<(RegionCol<A>, Region), A> = Vec::new_in(self.alloc);
        for (idx, (rc, rhs)) in raw.iter().enumerate() {
            let dominated = raw.iter().enumerate().any(|(j, (orc, orhs))| {
                if j == idx || orc.ty() != rc.ty() || orc.as_slice() != rc.as_slice() {
                    return false;
                }
                if *orhs == *rhs {
                    j < idx
                } else {
                    region_outlives(*orhs, *rhs) && !region_outlives(*rhs, *orhs)
                }
            });
            if !dominated {
                let Ok(cloned) = RegionCol::lay(head_tys, rc.ty(), &arity, rc.as_slice(), self.alloc) else {
                    continue;
                };
                out.push((cloned, *rhs));
            }
        }
        out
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
        cols_out: &mut Vec<RegionCol<A>, A>,
        meta_out: &mut Vec<(ItemKey, u32, &'b [ClauseView<'b>], usize), A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        let facts: &'b F = self.facts;
        let regions = facts.regions();
        let arity = FactsArity { facts };
        let mut seen_items: Vec<ItemKey, A> = Vec::new_in(self.alloc);
        let mut work: Vec<PTy, A> = Vec::new_in(self.alloc);
        work.extend_from_slice(self.list(g, e)?);
        let mut steps = 0u32;
        let mut super_regs: Vec<Region, A> = Vec::new_in(self.alloc);
        while let Some(t) = work.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                break;
            }
            match self.node(t, e)? {
                PNode::Alias { trait_, name, args } => {
                    work.extend_from_slice(self.list(args, e)?);
                    let Some(assoc_item) = facts.assoc_item(trait_, name) else { continue };
                    if seen_items.contains(&assoc_item) {
                        continue;
                    }
                    seen_items.push(assoc_item);
                    let Ok(views) = regions.clauses(assoc_item) else { continue };
                    let Ok(lp) = regions.lifetime_params(assoc_item) else { continue };
                    if views.iter().any(|cv| cv.outlives.is_some() && cv.binders == 0) {
                        continue;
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
                        crate::param_outlives::collect_supertrait_self_outlives(
                            regions,
                            head_tys,
                            bound_tr,
                            cv.col.own(),
                            &mut super_regs,
                            self.alloc,
                        );
                        if !super_regs.contains(&Region::Static) {
                            continue;
                        }
                        let Some(self_slots) = cv.col.child(0) else { continue };
                        let Ok(rc) = RegionCol::lay(head_tys, self_ty, &arity, self_slots, self.alloc) else {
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
                _ => {}
            }
        }
        Ok(())
    }

    /// Relates a call through an `Fn*` callable (`F: Fn*(..)` or `dyn Fn*(..)`) using
    /// `blaze_borrow::Callee::Value` so associated types like `Self::Item<'_>` normalize through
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
        owner_numbered: bool,
        seed: &[(Region, Origin)],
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
        let Ok(tkids) = heads.kids(args_tup) else { return Ok(false) };
        if tkids.len() as usize != args.len() {
            return Ok(false);
        }
        let mut inputs: Vec<Typed<'_>, A> = Vec::with_capacity_in(args.len(), self.alloc);
        let mut rest = args_slots;
        for i in 0..tkids.len() {
            let Some(ty) = tkids.get(i) else { return Ok(false) };
            let Ok(c) = heads.count(ty) else { return Ok(false) };
            let Some((col, after)) = rest.split_at_checked(c.get() as usize) else { return Ok(false) };
            inputs.push(Typed { ty, col });
            rest = after;
        }
        if !rest.is_empty() {
            return Ok(false);
        }
        let mut binder: Option<u32> = None;
        for r in args_slots.iter().chain(out_match.map_or(&[][..], |(_, s)| s).iter()) {
            if let Region::Late { binder: b, .. } = *r {
                binder = Some(binder.map_or(b, |cur| cur.min(b)));
            }
        }
        let binder = binder.unwrap_or(0);
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        sc.clear();
        let res = (|| -> Result<bool, Refusal> {
            if <R::Grain as Grain>::SLOTS {
                for v in args.iter() {
                    self.body_slots(v.ty.ty, &mut sc.bodies, e)?;
                }
                self.body_slots(dest_ty.ty, &mut sc.bodies, e)?;
            }
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let owner = self.body.owner;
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
            for &(t, _) in sc.bodies.iter() {
                sc.one.clear();
                self.captured_params(t, e, &mut sc.one)?;
                let (Ok(start), Ok(len)) = (u32::try_from(sc.held.len()), u32::try_from(sc.one.len())) else { return Ok(false) };
                for &p in sc.one.iter() {
                    if sc.seen.scan_for(&p).is_none() {
                        sc.seen.push(p);
                    }
                    sc.held.push(p);
                }
                sc.body_rows.push((t, start, len));
            }
            let Ok(lifetimes) = self.fresh_slots(&mut sc.col, 0, owner, e) else { return Ok(false) };
            let static_ = self.universal(Region::Static);
            let regions = facts.regions();
            let mut seeded_uni: Vec<(Region, Origin), A> = Vec::new_in(self.alloc);
            let (own_opt, bounds): (Option<_>, &[ClauseView<'_>]) = if owner_numbered {
                let Ok(own) = facts.sig(owner) else { return Ok(false) };
                for i in 0..own.params().count() {
                    self.universal(Region::Param(i));
                }
                let Ok(b) = regions.clauses(owner) else { return Ok(false) };
                (Some(own), b)
            } else {
                seeded_uni.push((Region::Static, static_));
                seeded_uni.extend_from_slice(seed);
                (None, &[])
            };
            let head_tys = facts.region_tys().unwrap_or(self.tys);
            self.seed_owner_params(head_tys, own_opt.map(|own| own.regions().col.ty()), bounds, &[], &mut sc.seen, e)?;
            let sel = CallSel { rows: self.ck.call_selections(e), body_rows: &self.ck.selected, facts, tys: self.tys, extra_assoc: &[] };
            let output = match out_match {
                Some((ty, col)) => Typed { ty, col },
                // When the callable has no `Output = ..` clause (so returns `()`, 0 slots), pass
                // `args_tup` so `well_formed` stays valid and skip relating `output` to `dest`.
                None => Typed { ty: args_tup, col: args_slots },
            };
            let callee = Callee::Value { kind: blaze_borrow::ValueKind::Bound, owner, binder, inputs: &inputs, output };
            let uni: &[(Region, Origin)] = if owner_numbered { &self.uni } else { &seeded_uni };
            let who = CallOwner {
                item: owner,
                uni,
                params: &self.param_origs,
                bounds,
                sig: own_opt.filter(|_| !self.in_nested).map(|own| {
                    let c = own.regions().col;
                    Typed { ty: c.ty(), col: c.as_slice() }
                }),
                heads: &heads,
                bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                closures: ClosureSigs { rows: &[], regs: &[] },
            };
            let mut sink = Sink { b: &mut self.b, static_, dyn_ph: &mut self.dyn_bound_placeholders, drop_next: false };
            let mut cx = Cx { types: &caller, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
            let generics = GenericArgs { lifetimes, types: &[] };
            let call_res = if out_match.is_some() {
                blaze_borrow::call_in(&mut cx, callee, generics, &sc.args, dest_arg, &mut sc.borrow)
            } else {
                let mut inst = match blaze_borrow::instantiate(callee, generics, &mut |_| cx.out.fresh(Kind::Existential), self.alloc) {
                    Ok(i) => i,
                    Err(_) => return Ok(false),
                };
                let mut ok = Ok(());
                for (a, &input) in sc.args.iter().zip(inst.inputs.iter()) {
                    if let Err(err) = blaze_borrow::relate_sides(&mut cx, &mut inst.envs, owner, blaze_borrow::Side::caller(*a), input, Variance::Co) {
                        ok = Err(err);
                        break;
                    }
                }
                if ok.is_ok() {
                    ok = blaze_borrow::well_formed(&mut cx, &mut inst);
                }
                ok
            };
            Ok(call_res.is_ok())
        })();
        self.call_scratch = Some(sc);
        res
    }

    /// Proves unsizing `from_inner -> dyn <preds> + 'q` (with `s` / `d` holding the outer
    /// container's slots and `ref_skip` leading slots for `&` / `&mut`) through `blaze-borrow`'s
    /// one-rule clause solver:
    ///
    /// 1. `from_inner: 'q` (`Clause::TypeOutlives`, full RFC 1214 outlives components including
    ///    caller type parameters and closure/future captures);
    /// 2. every `ExTrait(k, args)` predicate (`Clause::Trait`, walking the selected impl's header
    ///    and its `impl_where` clauses, or the caller's own bounds / supertraits / builtin `Fn*`);
    /// 3. every `ExProj { trait_, name, args, term }` predicate (`Clause::ProjOf` via
    ///    [`UnsizeTypes`], relating `<from_inner as trait_<args>>::name == term` invariantly and
    ///    checking `impl_where`).
    ///
    /// Constraints are buffered and only flushed (along with covariant outer `'r: 's` when
    /// `ref_skip == 1`) if every predicate succeeds; on any unresolved predicate this emits nothing
    /// and returns [`UnsizeBorrow::Unresolved`].
    #[expect(clippy::too_many_arguments, reason = "source/dest slot ranges, inner types, predicates, ref skip and site")]
    pub(crate) fn unsize_via_borrow(
        &mut self,
        s: PInfo,
        from_inner: PTy,
        d: PInfo,
        obj: PTy,
        preds: List,
        ref_skip: u32,
        e: ExprId,
    ) -> Result<UnsizeBorrow, Refusal> {
        if !<R::Grain as Grain>::SLOTS || !s.exact || !d.exact || s.len < ref_skip || d.len < ref_skip + 1 {
            return Ok(UnsizeBorrow::Unresolved);
        }
        let from_start = s.start + ref_skip;
        let from_len = s.len - ref_skip;
        let Some(&q_origin) = usize::try_from(d.start + ref_skip).ok().and_then(|i| self.origs.get(i)) else {
            return Ok(UnsizeBorrow::Unresolved);
        };
        let mut pred_spans: Vec<(PTy, u32, u32), A> = Vec::new_in(self.alloc);
        let mut pred_at = d.start + ref_skip + 1;
        for &pred in self.list(preds, e)? {
            let pn = self.npos(pred, e)?;
            if pred_at.checked_add(pn).is_none_or(|end| end > d.start + d.len) {
                return Ok(UnsizeBorrow::Unresolved);
            }
            pred_spans.push((pred, pred_at, pn));
            pred_at += pn;
        }
        if pred_at != d.start + d.len {
            return Ok(UnsizeBorrow::Unresolved);
        }
        let mut sc = self.call_scratch.take().unwrap_or_else(|| CallOneScratch::new_in(self.alloc));
        sc.clear();
        let res = (|| -> Result<UnsizeBorrow, Refusal> {
            let facts: &'b F = self.facts;
            let arity = FactsArity { facts };
            self.body_slots(from_inner, &mut sc.bodies, e)?;
            self.body_slots(obj, &mut sc.bodies, e)?;
            let mut bi = 0usize;
            while bi < sc.bodies.len() {
                let bt = sc.bodies[bi].0;
                bi += 1;
                match self.node(bt, e)? {
                    PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => {
                        if let Some(&sig_ty) = self.ck.closures.column::<2>().get(ordinal as usize) {
                            self.body_slots(sig_ty, &mut sc.bodies, e)?;
                        }
                    }
                    PNode::Future(_, out, _) => {
                        self.body_slots(out, &mut sc.bodies, e)?;
                    }
                    _ => {}
                }
            }
            let caller_base = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            if caller_base.count(from_inner) != Ok(SlotCount::new(from_len)) {
                return Ok(UnsizeBorrow::Unresolved);
            }
            self.note_params(from_inner, e, &mut sc.seen)?;
            self.note_params(obj, e, &mut sc.seen)?;
            let mut all_closures_laid = true;
            for &(t, total_slots) in sc.bodies.iter() {
                sc.one.clear();
                self.captured_params(t, e, &mut sc.one)?;
                let (Ok(start), Ok(len)) = (u32::try_from(sc.held.len()), u32::try_from(sc.one.len())) else {
                    return Ok(UnsizeBorrow::Unresolved);
                };
                for &p in sc.one.iter() {
                    if sc.seen.scan_for(&p).is_none() {
                        sc.seen.push(p);
                    }
                    sc.held.push(p);
                }
                sc.body_rows.push((t, start, len));
                if let PNode::Closure { owner, ordinal, .. } = self.node(t, e)?
                    && owner == self.body.owner
                    && !sc.closure_rows.iter().any(|r| r.0 == ordinal)
                {
                    let mut laid = false;
                    if let Some(&sig_ty) = self.ck.closures.column::<2>().get(ordinal as usize)
                        && self.sig_slots(ordinal as usize, e, &mut sc.sslots).is_ok()
                        && caller_base.count(sig_ty) == Ok(SlotCount::new(sc.sslots.len() as u32))
                    {
                        let (nsig, rstart, rlen) = push_closure_sig_regs(&sc.sslots, &mut sc.closure_regs, self.alloc);
                        if let Some(ncap) = total_slots.get().checked_sub(nsig) {
                            sc.closure_rows.push((ordinal, sig_ty, ncap, nsig, rstart, rlen));
                            laid = true;
                        }
                    }
                    if !laid {
                        all_closures_laid = false;
                    }
                }
            }
            let push_origs = |origs: &[Origin], col: &mut Vec<Origin, A>, start: u32, len: u32| -> Option<SlotRange> {
                let lo = usize::try_from(start).ok()?;
                let hi = lo.checked_add(usize::try_from(len).ok()?)?;
                let slice = origs.get(lo..hi)?;
                let col_start = u32::try_from(col.len()).ok()?;
                col.extend_from_slice(slice);
                SlotRange::new(Slot::new(col_start), SlotCount::new(len))
            };
            let Some(from_range) = push_origs(&self.origs, &mut sc.col, from_start, from_len) else {
                return Ok(UnsizeBorrow::Unresolved);
            };
            let from_arg = Arg { ty: from_inner, at: from_range };
            let Some(q_idx) = u32::try_from(sc.col.len()).ok() else {
                return Ok(UnsizeBorrow::Unresolved);
            };
            sc.col.push(q_origin);
            let q_slot = Slot::new(q_idx);

            let mut ex_trait_slots: Vec<(ItemKey, u32, u32), A> = Vec::new_in(self.alloc);
            for &(pred, pred_start, pred_len) in pred_spans.iter() {
                if let PNode::ExTrait(k, _) = self.node(pred, e)?
                    && let Some(tl) = facts.trait_lifetimes(k)
                    && tl > 0
                    && tl <= pred_len
                {
                    ex_trait_slots.push((k, pred_start, tl));
                }
            }

            let mut clauses: Vec<blaze_borrow::Clause<'_>, A> = Vec::new_in(self.alloc);
            clauses.push(blaze_borrow::Clause::TypeOutlives {
                subject: blaze_borrow::Side::caller(from_arg),
                region: blaze_borrow::Reg::Slot(q_slot),
            });
            let mut ex_proj_args_buf: Vec<PTy, A> = Vec::new_in(self.alloc);
            let mut ex_proj_meta: Vec<(PTy, PTy, usize, usize, PTy), A> = Vec::new_in(self.alloc);
            let mut extra_eqs: Vec<(Origin, Origin), A> = Vec::new_in(self.alloc);

            for &(pred, pred_start, pred_len) in pred_spans.iter() {
                match self.node(pred, e)? {
                    PNode::ExAuto(_) => {}
                    PNode::ExTrait(_, _) => {
                        if caller_base.count(pred) != Ok(SlotCount::new(pred_len)) {
                            return Ok(UnsizeBorrow::Unresolved);
                        }
                        let Some(pred_range) = push_origs(&self.origs, &mut sc.col, pred_start, pred_len) else {
                            return Ok(UnsizeBorrow::Unresolved);
                        };
                        let pred_arg = Arg { ty: pred, at: pred_range };
                        clauses.push(blaze_borrow::Clause::Trait {
                            subject: blaze_borrow::Side::caller(from_arg),
                            trait_ref: blaze_borrow::Side::caller(pred_arg),
                        });
                    }
                    PNode::ExProj { trait_: k, name, args, term } => {
                        let Some(own) = facts.alias_lifetimes(k, name) else {
                            return Ok(UnsizeBorrow::Unresolved);
                        };
                        if own > pred_len || caller_base.count(pred) != Ok(SlotCount::new(pred_len)) {
                            return Ok(UnsizeBorrow::Unresolved);
                        }
                        let Some(meta_idx) = u32::try_from(ex_proj_meta.len()).ok() else {
                            return Ok(UnsizeBorrow::Unresolved);
                        };
                        let synth = PTy(u32::MAX - meta_idx);
                        if self.tys.node(synth).is_ok() {
                            return Ok(UnsizeBorrow::Unresolved);
                        }
                        let args_lo = ex_proj_args_buf.len();
                        ex_proj_args_buf.push(from_inner);
                        ex_proj_args_buf.extend_from_slice(self.list(args, e)?);
                        let args_hi = ex_proj_args_buf.len();
                        ex_proj_meta.push((synth, pred, args_lo, args_hi, term));

                        let Some(col_start) = u32::try_from(sc.col.len()).ok() else {
                            return Ok(UnsizeBorrow::Unresolved);
                        };
                        if push_origs(&self.origs, &mut sc.col, pred_start, own).is_none()
                            || push_origs(&self.origs, &mut sc.col, from_start, from_len).is_none()
                            || push_origs(&self.origs, &mut sc.col, pred_start + own, pred_len - own).is_none()
                        {
                            return Ok(UnsizeBorrow::Unresolved);
                        }
                        let Some(total_proj_len) = from_len.checked_add(pred_len) else {
                            return Ok(UnsizeBorrow::Unresolved);
                        };
                        let Some(synth_range) = SlotRange::new(Slot::new(col_start), SlotCount::new(total_proj_len)) else {
                            return Ok(UnsizeBorrow::Unresolved);
                        };
                        clauses.push(blaze_borrow::Clause::ProjOf {
                            proj: blaze_borrow::Side::caller(Arg { ty: synth, at: synth_range }),
                            binders: 0,
                        });
                        // `proj_of_in` returns early when `term` is inert (e.g. `Out = u8`), so
                        // explicitly equate `ExProj`'s leading trait lifetime slots with the
                        // principal `ExTrait`'s trait lifetime slots.
                        if let Some(tl) = facts.trait_lifetimes(k)
                            && tl > 0
                            && tl <= own
                            && let Some(&(_, tr_start, tr_tl)) = ex_trait_slots.iter().find(|&&(tk, _, _)| tk == k)
                            && tr_tl == tl
                        {
                            for i in 0..tl {
                                let (Some(&a), Some(&b)) = (
                                    usize::try_from(tr_start + i).ok().and_then(|ix| self.origs.get(ix)),
                                    usize::try_from(pred_start + i).ok().and_then(|ix| self.origs.get(ix)),
                                ) else {
                                    return Ok(UnsizeBorrow::Unresolved);
                                };
                                extra_eqs.push((a, b));
                                extra_eqs.push((b, a));
                            }
                        }
                    }
                    _ => return Ok(UnsizeBorrow::Unresolved),
                }
            }

            let mut unsize_projs: Vec<UnsizeProj<'_>, A> = Vec::with_capacity_in(ex_proj_meta.len(), self.alloc);
            for &(synth, orig, lo, hi, term) in ex_proj_meta.iter() {
                unsize_projs.push(UnsizeProj { synth, orig, args: &ex_proj_args_buf[lo..hi], term });
            }
            let unsize_types = UnsizeTypes { inner: caller_base, projs: &unsize_projs };
            let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
            let regions = facts.regions();
            let static_ = self.universal(Region::Static);
            let owner = self.body.owner;
            // The owner's head and bounds not read: refused by name (as `call_one_in`), never
            // a proof without the owner's universals or with no bounds assumed.
            let own = match facts.sig(owner) {
                Ok(own) => own,
                Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
            };
            for i in 0..own.params().count() {
                self.universal(Region::Param(i));
            }
            let head_tys = facts.region_tys().unwrap_or(self.tys);
            let bounds: &[ClauseView<'_>] = match regions.clauses(owner) {
                Ok(b) => b,
                Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
            };
            self.seed_owner_params(head_tys, Some(own.regions().col.ty()), bounds, &sc.closure_rows, &mut sc.seen, e)?;
            let own_opt = Some(own);
            let sel = CallSel { rows: self.ck.call_selections(e), body_rows: &self.ck.selected, facts, tys: self.tys, extra_assoc: &[] };
            let mut buffered_subsets: Vec<(Origin, Origin), A> = Vec::new_in(self.alloc);
            let proven = {
                let who = CallOwner {
                    item: owner,
                    uni: &self.uni,
                    params: &self.param_origs,
                    bounds,
                    sig: own_opt.filter(|_| !self.in_nested).map(|own| {
                        let c = own.regions().col;
                        Typed { ty: c.ty(), col: c.as_slice() }
                    }),
                    heads: &heads,
                    bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                    closures: ClosureSigs { rows: &sc.closure_rows, regs: &sc.closure_regs },
                };
                let mut sink = BufferedSink {
                    b: &mut self.b,
                    static_,
                    dyn_ph: &mut self.dyn_bound_placeholders,
                    subsets: &mut buffered_subsets,
                    created_existentials: None,
                };
                let mut cx = Cx { types: &unsize_types, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
                let mut inst = blaze_borrow::Inst {
                    item: owner,
                    inputs: Vec::new_in(self.alloc),
                    output: blaze_borrow::Side::caller(from_arg),
                    clauses,
                    envs: blaze_borrow::Envs::new_in(self.alloc),
                };
                blaze_borrow::clauses(&mut cx, &mut inst).is_ok()
            };
            if !proven {
                return Ok(UnsizeBorrow::Unresolved);
            }
            if ref_skip == 1
                && let (Some(&s0), Some(&d0)) = (
                    usize::try_from(s.start).ok().and_then(|i| self.origs.get(i)),
                    usize::try_from(d.start).ok().and_then(|i| self.origs.get(i)),
                )
            {
                self.b.subset(s0, d0);
            }
            for &(a, b) in buffered_subsets.iter() {
                self.b.subset(a, b);
            }
            for &(a, b) in extra_eqs.iter() {
                self.b.subset(a, b);
            }
            Ok(UnsizeBorrow::Proven { closures_tied: all_closures_laid })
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
    /// `blaze_borrow::relate_sides` (buffering all subset constraints so a failed normalization
    /// leaves `self.b` and `self.origs` untouched and falls back to `Ok(None)`).
    #[allow(clippy::too_many_arguments)]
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
        let mut at: Vec<(u32, u32), A> = Vec::new_in(self.alloc);
        let mut total = lifetimes;
        for &a in args {
            let n = self.npos(a, e)?;
            at.push((total, n));
            total += n;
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
                self.body_slots(a, &mut sc.bodies, e)?;
            }
            self.body_slots(field_ty.ty, &mut sc.bodies, e)?;
            let caller = BodyTypes::new(Columns::new(self.tys, &arity, &arity), &sc.bodies);
            let heads = Columns::new(facts.region_tys().unwrap_or(self.tys), &arity, &arity);
            if caller.count(field_ty.ty) != Ok(SlotCount::new(want)) {
                return Ok(None);
            }
            let Some(of_lo) = usize::try_from(of.start).ok() else { return Ok(None) };
            let Some(of_hi) = of_lo.checked_add(of.len as usize) else { return Ok(None) };
            let Some(of_origs) = self.origs.get(of_lo..of_hi) else { return Ok(None) };
            sc.col.extend_from_slice(of_origs);
            let mut type_args: Vec<Arg, A> = Vec::with_capacity_in(args.len(), self.alloc);
            for (&a, &(off, n)) in args.iter().zip(at.iter()) {
                if caller.count(a) != Ok(SlotCount::new(n)) {
                    return Ok(None);
                }
                let Some(range) = SlotRange::new(Slot::new(off), SlotCount::new(n)) else {
                    return Ok(None);
                };
                type_args.push(Arg { ty: a, at: range });
                self.note_params(a, e, &mut sc.seen)?;
            }
            self.note_params(field_ty.ty, e, &mut sc.seen)?;
            for &(t, _) in sc.bodies.iter() {
                sc.one.clear();
                self.captured_params(t, e, &mut sc.one)?;
                let (Ok(bstart), Ok(blen)) = (u32::try_from(sc.held.len()), u32::try_from(sc.one.len())) else {
                    return Ok(None);
                };
                for &p in sc.one.iter() {
                    if sc.seen.scan_for(&p).is_none() {
                        sc.seen.push(p);
                    }
                    sc.held.push(p);
                }
                sc.body_rows.push((t, bstart, blen));
            }
            let Ok(start) = u32::try_from(self.origs.len()) else { return Ok(None) };
            let Ok(field_col_start) = u32::try_from(sc.col.len()) else { return Ok(None) };
            let mut probe_origs: Vec<Origin, A> = Vec::with_capacity_in(want as usize, self.alloc);
            let mut created_existentials: Vec<Origin, A> = Vec::with_capacity_in(want as usize, self.alloc);
            for _ in 0..want {
                let o = self.b.origin(false);
                probe_origs.push(o);
                created_existentials.push(o);
                sc.col.push(o);
            }
            let Some(actual_range) = SlotRange::new(Slot::new(field_col_start), SlotCount::new(want)) else {
                return Ok(None);
            };
            let Some(lt_range) = SlotRange::new(Slot::new(0), SlotCount::new(lifetimes)) else {
                return Ok(None);
            };
            let actual_arg = Arg { ty: field_ty.ty, at: actual_range };
            let static_ = self.universal(Region::Static);
            let owner = self.body.owner;
            // The owner's head and bounds not read: refused by name (as `call_one_in`), never
            // a proof without the owner's universals or with no bounds assumed.
            let own = match facts.sig(owner) {
                Ok(own) => own,
                Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
            };
            for i in 0..own.params().count() {
                self.universal(Region::Param(i));
            }
            let head_tys = facts.region_tys().unwrap_or(self.tys);
            let bounds: &[ClauseView<'_>] = match facts.regions().clauses(owner) {
                Ok(b) => b,
                Err(unread) => return self.refuse(Form::RegionsUnread { item: unread.item, why: unread.why }, e),
            };
            self.seed_owner_params(head_tys, Some(own.regions().col.ty()), bounds, &[], &mut sc.seen, e)?;
            let own_opt = Some(own);
            let sel = CallSel { rows: self.ck.call_selections(e), body_rows: &self.ck.selected, facts, tys: self.tys, extra_assoc: &[] };
            let field_typed = Typed { ty: col.ty(), col: col.as_slice() };
            let fields = [field_typed];
            let callee = Callee::Ctor { adt, variant, lifetimes, fields: &fields, output: field_typed };
            let generics = GenericArgs { lifetimes: lt_range, types: &type_args };
            let mut buffered_subsets: Vec<(Origin, Origin), A> = Vec::new_in(self.alloc);
            let ok = {
                let who = CallOwner {
                    item: owner,
                    uni: &self.uni,
                    params: &self.param_origs,
                    bounds,
                    sig: own_opt.filter(|_| !self.in_nested).map(|own| {
                        let c = own.regions().col;
                        Typed { ty: c.ty(), col: c.as_slice() }
                    }),
                    heads: &heads,
                    bodies: BodyParams { rows: &sc.body_rows, held: &sc.held },
                    closures: ClosureSigs { rows: &[], regs: &[] },
                };
                let mut sink = BufferedSink {
                    b: &mut self.b,
                    static_,
                    dyn_ph: &mut self.dyn_bound_placeholders,
                    subsets: &mut buffered_subsets,
                    created_existentials: Some(&mut created_existentials),
                };
                let mut cx = Cx { types: &caller, sig_types: &heads, selected: &sel, owner: &who, origins: &sc.col, out: &mut sink };
                match blaze_borrow::instantiate(callee, generics, &mut |_| cx.out.fresh(Kind::Existential), self.alloc) {
                    Ok(mut inst) => match inst.inputs.first().copied() {
                        Some(declared) => blaze_borrow::relate_sides(
                            &mut cx,
                            &mut inst.envs,
                            adt,
                            declared,
                            blaze_borrow::Side::caller(actual_arg),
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
            let has_edge = |u: Origin, v: Origin| buffered_subsets.iter().any(|&(a, b)| a == u && b == v);
            let bidir = |u: Origin, v: Origin| (u == static_ || has_edge(u, v)) && (v == static_ || has_edge(v, u));
            let mut resolved_map: Vec<(Origin, Origin), A> = Vec::with_capacity_in(created_existentials.len(), self.alloc);
            let mut bfs: Vec<Origin, A> = Vec::new_in(self.alloc);
            for &cr in created_existentials.iter() {
                if resolved_map.iter().any(|&(k, _)| k == cr) {
                    continue;
                }
                bfs.clear();
                bfs.push(cr);
                let mut head = 0usize;
                let mut pre_existing: Option<Origin> = None;
                let mut first_probe: Option<Origin> = None;
                while head < bfs.len() {
                    let cur = bfs[head];
                    head += 1;
                    if created_existentials.scan_for(&cur).is_none() {
                        // Prefer a non-`'static` pre-existing origin (e.g. a lifetime of `of`)
                        // over `'static` so an existential equated to both `o_w` and `'static`
                        // preserves `o_w`'s loans while still emitting `(o_w, static_)` in
                        // `final_subsets`. Never expand through pre-existing origins so distinct
                        // existentials cannot cross-merge via a shared pre-existing `'static`.
                        if pre_existing.is_none() || (pre_existing == Some(static_) && cur != static_) {
                            pre_existing = Some(cur);
                        }
                        continue;
                    }
                    if first_probe.is_none() && probe_origs.scan_for(&cur).is_some() {
                        first_probe = Some(cur);
                    }
                    for &(a, b) in buffered_subsets.iter() {
                        let next = if a == cur && bidir(cur, b) {
                            b
                        } else if b == cur && bidir(cur, a) {
                            a
                        } else {
                            continue;
                        };
                        if bfs.scan_for(&next).is_none() {
                            bfs.push(next);
                        }
                    }
                }
                if let Some(target) = pre_existing {
                    for &member in bfs.iter() {
                        if created_existentials.scan_for(&member).is_some()
                            && !resolved_map.iter().any(|&(k, _)| k == member)
                        {
                            resolved_map.push((member, target));
                        }
                    }
                } else {
                    // An unconstrained bound region (e.g. `for<'r> fn(&'r u8)`) or an isolated
                    // internal existential class: valid only if no one-way edge connects this
                    // equivalence class to an outside origin.
                    let rep = first_probe.unwrap_or(bfs[0]);
                    for &(a, b) in buffered_subsets.iter() {
                        let a_in = bfs.scan_for(&a).is_some();
                        let b_in = bfs.scan_for(&b).is_some();
                        if a_in != b_in {
                            return Ok(None);
                        }
                    }
                    for &member in bfs.iter() {
                        if created_existentials.scan_for(&member).is_some()
                            && !resolved_map.iter().any(|&(k, _)| k == member)
                        {
                            resolved_map.push((member, rep));
                        }
                    }
                }
            }
            let map_orig = |o: Origin| -> Origin {
                resolved_map.iter().find(|&&(k, _)| k == o).map_or(o, |&(_, v)| v)
            };
            let mut field_origs: Vec<Origin, A> = Vec::with_capacity_in(want as usize, self.alloc);
            for &p in probe_origs.iter() {
                field_origs.push(map_orig(p));
            }
            let mut final_subsets: Vec<(Origin, Origin), A> = Vec::new_in(self.alloc);
            for &(a, b) in buffered_subsets.iter() {
                let ma = map_orig(a);
                let mb = map_orig(b);
                if ma == mb {
                    continue;
                }
                if created_existentials.scan_for(&ma).is_some() || created_existentials.scan_for(&mb).is_some() {
                    return Ok(None);
                }
                if final_subsets.scan_for(&(ma, mb)).is_none() {
                    final_subsets.push((ma, mb));
                }
            }
            self.origs.extend_from_slice(&field_origs);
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
    #[allow(clippy::too_many_arguments)]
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
            return self.one_refuse(item, OneRuleWhy::Malformed { node: PTy(0), why: MalformedWhy::ClosureArgCount }, e);
        }
        // Each type argument's slots are its positions in this grain (`npos` and the count the
        // rule laid agree), so `origin(p, k)` below is position `k` of argument `p`.
        for (p, a) in types.iter().enumerate() {
            if self.npos(gl[p], e)? != a.at.count().get() {
                return self.one_refuse(item, OneRuleWhy::Malformed { node: gl[p], why: MalformedWhy::ClosureArgSlots }, e);
            }
        }
        // The callee's early-bound lifetimes as the rule instanced them (the `lifetimes` run of
        // the column, in parameter order). A lifetime written in a where-clause is early-bound
        // (the Reference, "Generic parameters": late-bound only when it appears in no bound);
        // a `Late` one asked is the old paths' fresh origin (`Lower::instance`).
        let mut inst: Vec<(Region, Origin), A> = Vec::new_in(self.alloc);
        let mut j = 0u32;
        for i in 0..params.count() {
            if params.is_late(i) != Ok(false) {
                continue;
            }
            let Some(o) = lifetimes.nth(j).and_then(|s| col.get(s.index())) else {
                return self.one_refuse(item, OneRuleWhy::Malformed { node: PTy(0), why: MalformedWhy::EarlyLifetimeSlot }, e);
            };
            inst.push((Region::Param(i), *o));
            j += 1;
        }
        self.tie_closure_sigs(item, gl, &mut inst, |_, p, k| types.get(p as usize).and_then(|a| a.at.nth(k)).and_then(|s| col.get(s.index())).copied(), e)
    }

    /// `n` fresh origins appended to `col`: their slot range.
    fn fresh_slots(&mut self, col: &mut Vec<Origin, A>, n: u32, item: ItemKey, e: ExprId) -> Result<SlotRange, Refusal> {
        let start = u32::try_from(col.len()).unwrap_or(u32::MAX);
        for _ in 0..n {
            col.push(self.b.origin(false));
        }
        match SlotRange::new(Slot::new(start), SlotCount::new(n)) {
            Some(r) => Ok(r),
            None => self.one_refuse(item, OneRuleWhy::Malformed { node: PTy(0), why: MalformedWhy::FreshSlots }, e),
        }
    }

    /// A value's slots in `col`: a place's own origins when they are its type's slots, laid
    /// exactly; a constant's fresh. Refused by name where the flow's origins are not the slots.
    #[allow(clippy::too_many_arguments)]
    fn value_slots(&mut self, ty: TyD, at: Option<PInfo>, caller: &BodyTypes<'_>, col: &mut Vec<Origin, A>, seen: &mut Vec<u32, A>, item: ItemKey, e: ExprId) -> Result<Arg, Refusal> {
        if ty.wrap.is_some() {
            return self.one_refuse(item, OneRuleWhy::Wrapped, e);
        }
        // Under the slot grain a place's origins ARE its type's slots (grain.rs): nothing to
        // part. Under the positions, the first node where they part is refused by name.
        if !<R::Grain as Grain>::SLOTS
            && let Some(node) = self.positions_differ(ty.ty, caller, e)?
        {
            return self.one_refuse(item, OneRuleWhy::PositionsNotSlots { node }, e);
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
        if !pi.exact || pi.len != n {
            return self.one_refuse(item, OneRuleWhy::PositionsNotSlots { node: ty.ty }, e);
        }
        let start = u32::try_from(col.len()).unwrap_or(u32::MAX);
        for k in pi.start..pi.start + pi.len {
            match self.origs.get(k as usize) {
                Some(&o) => col.push(o),
                None => return self.refuse(Form::Malformed, e),
            }
        }
        match SlotRange::new(Slot::new(start), SlotCount::new(n)) {
            Some(at) => Ok(Arg { ty: ty.ty, at }),
            None => self.one_refuse(item, OneRuleWhy::Malformed { node: ty.ty, why: MalformedWhy::ValueSlots }, e),
        }
    }

    /// The first node of `t` where the flow's positions (`npos`) and the type's slots
    /// (`Columns`) part: an opaque type, an alias, a fn item with argument slots, a trait
    /// object with predicate slots, a body's type, an inference leftover.
    fn positions_differ(&self, t: PTy, caller: &BodyTypes<'_>, e: ExprId) -> Result<Option<PTy>, Refusal> {
        let mut stack = crate::TyStack::new(t, self.alloc);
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
                    _ => return Ok(Some(t)),
                },
                PNode::FnDef(..) => match caller.count(t) {
                    Ok(c) if c.get() == 0 => None,
                    _ => return Ok(Some(t)),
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
                _ => None,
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
        seen: &mut Vec<u32, A>,
        e: ExprId,
    ) -> Result<(), Refusal> {
        for &(_, sig_ty, _, _, _, _) in closure_rows {
            self.note_params(sig_ty, e, seen)?;
        }
        for cv in bounds {
            self.note_params_in(head_tys, cv.col.ty(), e, seen)?;
        }
        if let Some(sig_ty) = own_sig {
            self.note_params_in(head_tys, sig_ty, e, seen)?;
        }
        for &p in seen.iter() {
            self.param_origin(p);
        }
        Ok(())
    }

    /// Each type parameter of the caller `t` holds, into `seen` (their `ρ_P` are made before
    /// the call: `Owner::param` only reads).
    fn note_params(&self, t: PTy, e: ExprId, seen: &mut Vec<u32, A>) -> Result<(), Refusal> {
        self.note_params_in(self.tys, t, e, seen)
    }

    fn note_params_in(&self, tys: blaze_typeck::PTys<'_>, t: PTy, e: ExprId, seen: &mut Vec<u32, A>) -> Result<(), Refusal> {
        let mut stack = crate::TyStack::new(t, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Malformed, e);
            }
            let Ok(node) = tys.node(t) else { return self.refuse(Form::Malformed, e) };
            let list = match node {
                PNode::Param(p) => {
                    if !seen.contains(&p) {
                        seen.push(p);
                    }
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
                _ => None,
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

    /// The expression that makes body type `t` of this body (a closure's, an async block's),
    /// as grain.rs `body_slots` reads it; `None` for any other type.
    fn body_expr(&self, t: PTy, e: ExprId) -> Result<Option<ExprId>, Refusal> {
        match self.node(t, e)? {
            PNode::Closure { owner, ordinal, .. } if owner == self.body.owner => match self.ck.closures.column::<0>().get(ordinal as usize) {
                Some(&ce) => Ok(Some(ce)),
                None => self.refuse(Form::Malformed, e),
            },
            PNode::Future(fe, _, _) => Ok(Some(fe)),
            _ => Ok(None),
        }
    }

    /// Each type parameter of the caller that body type `t` holds BY ITS CAPTURES, at any
    /// depth (a captured value's type, a captured closure's own captures), into `out`, no
    /// repeats. The Reference, "Closure types": a closure is `'static` only where its captured
    /// values' types are (rustc's outlives components of a closure are its upvars' types,
    /// `compute_components`), so `F: 'static` of a closure holding a `P` asks `P: 'static`.
    fn captured_params(&self, t: PTy, e: ExprId, out: &mut Vec<u32, A>) -> Result<(), Refusal> {
        let ck = self.ck;
        let mut stack = crate::TyStack::new(t, self.alloc);
        let mut steps = 0u32;
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_POSITIONS {
                return self.refuse(Form::Bound, e);
            }
            if let Some(expr) = self.body_expr(t, e)? {
                for f in ck.env_fields_by::<blaze_typeck::Places>(expr) {
                    let Some(c) = f.place_ty(ck) else { return self.refuse(Form::Malformed, e) };
                    stack.push(c);
                }
                continue;
            }
            let list = match self.node(t, e)? {
                PNode::Param(p) => {
                    if !out.contains(&p) {
                        out.push(p);
                    }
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
                _ => None,
            };
            if let Some(l) = list {
                for &c in self.list(l, e)? {
                    stack.push(c);
                }
            }
        }
        Ok(())
    }
}

/// The caller's type parameters each body type among a call's types holds by its captures
/// ([`Lower::captured_params`]): `(body type, start, len)` into `held`.
struct BodyParams<'s> {
    rows: &'s [(PTy, u32, u32)],
    held: &'s [u32],
}

impl<'s> BodyParams<'s> {
    fn of(&self, t: PTy) -> Option<&'s [u32]> {
        let &(_, start, len) = self.rows.iter().find(|r| r.0 == t)?;
        self.held.get(start as usize..start.checked_add(len)? as usize)
    }
}

/// THE KEY (D190 step 2 (i)): [`CallSel`] answers a call's rows by the asked arguments, and
/// rows of one trait and name that disagree are a typed refusal, never the first row's answer.
#[cfg(test)]
mod keyed {
    use blaze_borrow::inst::{AskArgs, Keyed, SelfHead, Unkeyed};
    use blaze_borrow::{Ask, NotSelected, Selected, Selection};
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{ItemKey, List, Name, PTy, Projected};

    use super::CallSel;
    use crate::{AdtFacts, CallBounds, CalleeFacts, Facts};

    struct World;

    impl Facts for World {
        // Every other fact not known here, written out: `Facts` has no default answer.
        fn regions(&self) -> &dyn crate::RegionFacts {
            &crate::NoRegions
        }
        fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
            None
        }
        fn adt_variances(&self, _: blaze_typeck::ItemKey) -> Option<&[crate::Variance]> {
            None
        }
        fn implied_bounds(&self) -> Option<(&[(u32, crate::Region)], &[(crate::Region, crate::Region)])> {
            None
        }
        fn constant_initializer(&self) -> bool {
            false
        }
        fn fn_binders(&self) -> bool {
            true
        }
        fn closure_bodies_checked(&self) -> bool {
            false
        }
        fn closure_requirements(&self, _: blaze_typeck::ExprId) -> &[crate::Requirement] {
            &[]
        }
        fn async_bodies_checked(&self) -> bool {
            false
        }
        fn is_future(&self, _: blaze_typeck::PTy) -> Option<bool> {
            None
        }
        fn shape(&self, _: blaze_typeck::ItemKey) -> Option<crate::Shape<'_>> {
            None
        }
        fn object_trait_lifetimes(&self, _: blaze_typeck::ItemKey) -> Option<bool> {
            None
        }
        fn trait_lifetimes(&self, _: blaze_typeck::ItemKey) -> Option<u32> {
            None
        }
        fn alias_lifetimes(&self, _: blaze_typeck::ItemKey, _: blaze_typeck::Name) -> Option<u32> {
            None
        }
        fn ties(&self, _: blaze_typeck::ItemKey) -> Option<crate::Ties<'_>> {
            None
        }
        fn field_param(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<u32> {
            None
        }
        fn field_lead(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<crate::FieldLead> {
            None
        }
        fn field_regions(&self, _: blaze_typeck::ItemKey, _: u32, _: u32) -> Option<&[crate::FieldRegion]> {
            None
        }
        fn copy_args(&self, _: blaze_typeck::ItemKey) -> Option<&[bool]> {
            None
        }
        fn adt(&self, _: ItemKey) -> Option<AdtFacts> {
            None
        }
        fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
            None
        }
        fn call_bounds(&self, _: ItemKey) -> Option<CallBounds<'_>> {
            None
        }
        fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> {
            None
        }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
            None
        }
        fn param_copy(&self, _: u32) -> bool {
            false
        }
    }

    /// The asked arguments: `n` of them, `Self` erased-equal to `self_` only, the rest equal.
    struct Want {
        n: u32,
        self_: PTy,
    }

    impl AskArgs for Want {
        fn count(&self) -> Option<u32> {
            Some(self.n)
        }
        fn compare(&self, k: u32, ty: PTy) -> Keyed {
            match (k, ty == self.self_) {
                (0, true) | (1.., _) => Keyed::Same,
                (0, false) => Keyed::Differ,
            }
        }
    }

    /// One call's rows of `trait Tr<A>`: `P0: Tr<u8>` (generic), `S: Tr<u8>` (`s_row`), and the
    /// asked `Self` types.
    struct Rows {
        fx: Fx,
        rows: [Projected; 2],
        trait_: ItemKey,
        p0: PTy,
        s: PTy,
        u8_: PTy,
    }

    fn rows(s_row: blaze_typeck::Selected, global_env: bool, generic_row: blaze_typeck::Selected) -> Rows {
        let mut fx = Fx::new();
        let trait_ = fx.tr("Tr", 2, std::vec![], &[]);
        let sk = fx.strukt("S", 0, &[]);
        let s = fx.adt(sk, &[]);
        let p0 = fx.param(0);
        let u8_ = fx.u8();
        let of_p0: List = fx.list(&[p0, u8_]);
        let of_s: List = fx.list(&[s, u8_]);
        fx.finish();
        let mut b = Bb::new();
        let x = b.param("x");
        let expr = b.local(x);
        let row = |at: u32, args: List, global_env: bool, selected: blaze_typeck::Selected| Projected { expr, at, trait_, name: None, args, global_env, selected };
        let rows = [row(0, of_p0, false, generic_row), row(1, of_s, global_env, s_row)];
        Rows { fx, rows, trait_, p0, s, u8_ }
    }

    fn ask(r: &Rows, args: &dyn AskArgs) -> Selection<'static> {
        let sel = CallSel { rows: &r.rows, body_rows: &[], facts: &World, tys: r.fx.t.view(), extra_assoc: &[] };
        match sel.select_keyed(Ask { trait_: r.trait_, name: None, written: r.u8_ }, args) {
            Selection::Not(why) => Selection::Not(why),
            Selection::Impl { .. } => panic!("no row here selects an impl"),
        }
    }

    /// KEYED: `S: Tr<u8>` and `P0: Tr<u8>` at one call are told apart by the asked `Self`.
    /// TWIN: asked unkeyed, the two rows disagree and the answer is `TwoSources`, never the
    /// first row's.
    #[test]
    fn rows_of_one_trait_are_told_apart_by_their_arguments() {
        let r = rows(blaze_typeck::Selected::NotImpl, false, blaze_typeck::Selected::Generic);
        let s = ask(&r, &Want { n: 2, self_: r.s });
        assert!(matches!(s, Selection::Not(NotSelected::NotImpl)), "keyed at `S`: {s:?}");
        let p = ask(&r, &Want { n: 2, self_: r.p0 });
        assert!(matches!(p, Selection::Not(NotSelected::GenericSelf(SelfHead::Param))), "keyed at `P0`: {p:?}");
        let twin = ask(&r, &Unkeyed);
        assert!(matches!(twin, Selection::Not(NotSelected::TwoSources)), "unkeyed, two answers: {twin:?}");
    }

    /// `push_closure_sig_regs` canonicalizes `SigSlot::Late(Some((u32::MAX, 0)))` (produced by
    /// `lay_written_param` for `param == 0` elided lifetimes like `|input: ParseStream<'_>|`)
    /// into binder `0` so it never collides with `blaze-borrow`'s `Region::Late { binder: u32::MAX, .. }`
    /// GAT-lifetime sentinel (which previously caused `Bad::LifetimePast`).
    #[test]
    fn push_closure_sig_regs_avoids_gat_sentinel_binder() {
        use super::{Region, Vec, push_closure_sig_regs};
        let alloc = crate::region_fixture::alloc();
        let sslots = [
            crate::closure::SigSlot::Late(Some((u32::MAX, 0))),
            crate::closure::SigSlot::Late(Some((u32::MAX, 0))),
            crate::closure::SigSlot::Owner(0),
            crate::closure::SigSlot::Static,
            crate::closure::SigSlot::InnerBound(u32::MAX - 1, 2),
        ];
        let mut regs: Vec<Region, _> = Vec::new_in(alloc);
        let (nsig, rstart, rlen) = push_closure_sig_regs(&sslots, &mut regs, alloc);
        assert_eq!((nsig, rstart, rlen), (1, 0, 5));
        assert_eq!(
            regs.as_slice(),
            &[
                Region::Late { binder: 0, var: 0 },
                Region::Late { binder: 0, var: 0 },
                Region::Param(0),
                Region::Static,
                Region::Late { binder: 1, var: 2 },
            ]
        );
        assert!(regs.iter().all(|r| !matches!(r, Region::Late { binder: u32::MAX, .. })));
    }

    /// AGREEING ROWS ARE ONE ANSWER: two rows with one selection are not two sources, and a
    /// builtin proof (`NotImpl` where the caller assumes only `Sized`) is named `Builtin`.
    /// TWIN: the same rows where the caller has its own where-clauses stay `NotImpl` (the
    /// proof may be the caller's clause, whose regions the rule must not drop).
    #[test]
    fn agreeing_rows_are_one_answer_and_builtin_is_named() {
        let r = rows(blaze_typeck::Selected::NotImpl, true, blaze_typeck::Selected::NotImpl);
        let at_s = ask(&r, &Want { n: 2, self_: r.s });
        assert!(matches!(at_s, Selection::Not(NotSelected::Builtin)), "global env, keyed at `S`: {at_s:?}");
        let twin = rows(blaze_typeck::Selected::NotImpl, false, blaze_typeck::Selected::NotImpl);
        let local = ask(&twin, &Unkeyed);
        assert!(matches!(local, Selection::Not(NotSelected::NotImpl)), "own where-clauses, unkeyed: {local:?}");
    }

    /// A COUNT THAT DIFFERS SELECTS NOTHING: asked with three arguments, no two-argument row
    /// answers (`Unanswered`). TWIN: asked with two, the `S` row answers.
    #[test]
    fn an_argument_count_that_differs_selects_no_row() {
        let r = rows(blaze_typeck::Selected::NotImpl, false, blaze_typeck::Selected::Generic);
        let none = ask(&r, &Want { n: 3, self_: r.s });
        assert!(matches!(none, Selection::Not(NotSelected::Unanswered)), "three asked: {none:?}");
        let twin = ask(&r, &Want { n: 2, self_: r.s });
        assert!(matches!(twin, Selection::Not(NotSelected::NotImpl)), "two asked: {twin:?}");
    }
}
