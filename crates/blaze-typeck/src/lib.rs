//! blaze's type-check driver for one body, written as the ideal one (docs/plan/design/typeck.md).
//!
//! [`check`] is a pure function of the body, the world's answers and the hints: it walks the
//! body with an explicit work stack in rustc's order of inference, asks the world only through
//! the sealed recorder (`world::Reads`), and returns a record in columns with its read list
//! ([`Outcome::Done`]), or the questions it could not have answered ([`Outcome::Need`]). The
//! type tables and the solver are behind [`TypeCtx`], which blaze-ty implements over
//! `rustc_type_ir` and the next solver; the tests implement it over a toy type language.
//!
//! Layout: the data (`ids`, `body`, `portable`, `ty`, `world`, `columns`, `diag`, `error`), the
//! machine (`machine`: frames, queues, coercion sites, lowering, autoderef), and one rule
//! module per family of nodes under `rules`, each naming the rustc file it follows.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

#[cfg(any(test, feature = "testing"))]
extern crate std;

mod asks;
mod asm;
mod body;
pub mod borrow_air;
/// Closure captures as places (RFC 2229): what each closure and async block captures.
mod capture_places;
mod columns;
/// A closure's environment field by field (stage 2 of captures as places): THE ONE LIST every
/// reader of captures takes, behind the `WholeBindings`/`Places` seam.
pub mod env_fields;
/// The checked body as one record (D163 R1): `encode`, `decode`, `CheckedRecord` read in place.
pub mod checked_record;
/// A coroutine's identity across bodies: an async block's ordinal (the rule blaze-build's
/// `coroutines_in` shares) and the solver def of `(owner, ordinal)`.
pub mod coroutine_id;
mod diag;
mod drop_impl;
/// Dyn compatibility: the rule's one home (facts in, verdict out).
pub mod dyn_compat;
mod error;
mod erasure;
pub use erasure::{CheckedExecBody, VerificationBody, project_exec, project_owned, project_owned_body};
mod expr_buckets;
mod filed;
mod hash;
mod ids;
/// The real type context over blaze-ty and blaze-solve.
pub mod infer;
mod impl_kinds;
mod impl_tree;
pub mod trait_bitmat;
mod instance;
mod intern;
mod obligation_cache;
mod specialize;
mod machine;
pub mod parametric;
/// Why a written path names nothing: the world's answer E0425 names the failing segment by.
mod path_miss;
mod portable;
/// Regions beside the erased types: the one numbering, the one counter and the region column
/// of a declared type (design review RT1, piece P0).
pub mod regions;
/// What a head says of its lifetimes and how a reader asks for them (D148, piece L2).
pub mod region_facts;
/// Compile-time `re"..."` DFA exhaustiveness/shadowing prover and single-pass multi-arm matcher.
#[cfg(feature = "regex")]
pub use blaze_regex_dfa as regex_dfa;
/// A kept check's read list asked again of today's world (read-addressed.md, "End state").
mod replay;
mod rules;
/// Auto-trait goals of an async block's future decided on its exact interior (async plan P13).
mod stalled;
/// The impl chosen for each projection of a callee's signature at each call (impl-per-call).
mod selected;
mod ty;
pub use blaze_air as typed_body;
mod world;
/// ZIR body conversion and the caller's written-type adapter.
pub mod zir;
pub use blaze_zir::FnMode;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod overlay_tests;
#[cfg(test)]
mod suite;
/// A world and bodies written by hand, for the body suite and `examples/cost.rs`.
#[cfg(any(test, feature = "testing"))]
pub mod fixture;
/// The tests' toy world (the type context is the real one, [`InferCtx`]).
#[cfg(test)]
mod toy;

use blaze_own::{Alloc, DropWith, cap::Vec as CapVec};
pub(crate) use blaze_own::blaze_int::idx as u32_to_usize;

fn table_index(n: usize) -> Result<u32, CheckError> {
    blaze_own::blaze_int::len32(n).map_err(|cause| CheckError::Limit(Limit::Narrowed(cause)))
}

fn table_index16(n: usize) -> Result<u16, CheckError> {
    blaze_own::blaze_int::Cast::<usize, u16>::narrow(n)
        .map_err(|cause| CheckError::Limit(Limit::Narrowed(cause)))
}

/// Keep the allocation grant with the lexical cleanup, including early exits.
fn scratch_vec<'a, T>(
    alloc: Alloc<'a>,
) -> blaze_own::LinearGuard<blaze_own::cap::Vec<T>, impl FnOnce(blaze_own::cap::Vec<T>) + 'a> {
    blaze_own::LinearGuard::new(blaze_own::cap::Vec::<T>::new(), move |v| v.drop_with(alloc))
}

/// Keep the outer buffer and each row's owned allocations under one cleanup.
fn guard_nested_vec<'a, T: blaze_own::DropWith<Alloc<'a>>>(
    #[blaze::consumes] rows: blaze_own::cap::Vec<T>,
    alloc: Alloc<'a>,
) -> blaze_own::LinearGuard<blaze_own::cap::Vec<T>, impl FnOnce(blaze_own::cap::Vec<T>) + 'a> {
    blaze_own::LinearGuard::new(rows, move |rows| rows.drop_with_alloc_elems(alloc))
}

/// An unsuccessful push leaves ownership of the row with the caller.
fn push_linear<'a, T: blaze_own::DropWith<Alloc<'a>>>(
    rows: &mut blaze_own::cap::Vec<T>,
    #[blaze::consumes] row: T,
    alloc: Alloc<'a>,
) -> Result<(), CheckError> {
    with alloc = alloc { rows.try_push(row) }.map_err(|r| {
        r.value.drop_with(alloc);
        error::table_alloc(r.why)
    })
}

pub use infer::{InferCtx, InferCtxIn, InferScratch, InferSnapshot};
pub use body::{check_body, check_body_with_scratch};
pub use obligation_cache::SharedObligationCache;
pub use replay::{Replay, replay};
pub use instance::{ResolveError, Resolved, holds, normalize_projection, resolve_instance};
pub use impl_tree::select_impl;
pub use trait_bitmat::{BitMatVerdict, ObligationFilter, TraitBitMatrix, TraitBitRow};
// The hidden TypeCtx::select_writeback_impl hook must have a nameable argument.
#[doc(hidden)]
pub use instance::OwnClosures;
pub use drop_impl::{adt_drop_impl, drop_with_impls};
pub use rules::{checked_arith, comptime_types, const_requires, const_try, context, effect_row, named_args};
pub use rules::{explicit_variance, semantic_lints};
pub use checked_arith::{CheckedArithPolicy, CheckedArithReport};
pub use named_args::{
    ParamDefaultError, check_zir_param_defaults,
    AdjacentSameTypeRun, ArgBindingError, ArgBindingPlan, ArgSlotMapping, CallArgSpec, NamedArgFix,
    CANONICAL_SYMMETRIC_PAIRS, bind_named_call_args, check_adjacent_same_type_positional,
    check_adjacent_same_type_positional_with_opt_outs, is_canonical_symmetric_pair, is_positional_opt_out_name,
};
pub use rules::using_regions::{UsingMissingWitness, format_add_using_witness};
pub use world::{extract_param_names_from_zir, extract_param_positional_opt_out_from_zir};
pub use rules::region_escape::RegionEscapeError;
pub use error::AllocationCause;
#[cfg(feature = "contracts")]
pub use rules::contracts;
pub use rules::drop_with;
pub use rules::pure_inline;
pub use rules::smartcast;
#[cfg(feature = "machine-check")]
pub use rules::machine_check;
pub use rules::pattern_domain;
pub use rules::pod_check;
pub use rules::verified_by;
pub use rules::async_fn::{EXTERNAL_WITNESS_GAP, INTERIOR_GAP};
pub use rules::args_inline::{ArgsMisuse, PodAttrKind, TypedFinding};
pub use rules::view_types::{InferredMethodView, infer_private_method_view, infer_private_method_view_with_bindings};
pub use blaze_ty::view_ty::{FieldSet, FieldView};
pub use rules::capability::{
    CapabilityFinding, CoarseKeyFinding, SansIoBodyFinding, check_adt_capabilities,
    check_body_syscall_policy, check_item_query_params, check_sans_io_body, check_sans_io_effects,
};
pub use rules::cost::{CostViolation, EffectiveCost, effective_cost, loop_effective_cost};
pub use rules::uniformity::{ConvergenceError, DeviceEffectError, Uniformity, UniformityTracker};
pub use rules::unsafety::Undecided;
pub use stalled::{Stalled, StalledDecision, StalledError, check_deferring, decide_stalled, decide_stalled_listed};
pub use asks::{Ask, AskLog, Clock, Order, QUESTION_KINDS, R_THRESHOLD, Restarts, Solve, Tally, entries_histogram, question_kind, restarts};
pub use body::{
    Anchor, Arm, BinOp, BindAnn, BodyPath, BodyView, Capture, ClosureParamRegion, CoroutineKind, Expr, FieldInit, FieldPat,
    FmtTrait, FmtUse, ForIndicesLoop, IntSuffix, Lit, LoopCost, Pat, Segment, Stmt, StructBase, UnOp, WrittenRegion,
};
pub use borrow_air::{BorrowAirOutcome, check_with_borrow_air};
pub use columns::{
    AdjustKind, Adjusts, Callees, CaptureKind, CapturePlaceRows, CaptureProjs, Captures, Checked, Closures,
    ConstArgs, DefaultFields, ExprDefs, Fields, FruFields, PatConstArgs, PatDefs, ResolvedUsingArg, UnionPat,
    UnionPats, UsingPassMode,
};
pub use columns::CoroutineWitness;
pub use columns::{SigFrom, SupertraitOrigin};
pub use env_fields::{ActiveEnv, CaptureProj, EnvField, EnvFields, EnvRule, Places, WholeBindings};
pub use selected::{Projected, Selected};
pub use diag::{Because, ConstCallOp, Diag, DiagCode, MOST_PENDING_SHOWN, Node, UndecidedVar, UnmetGoal, UnsafeOp, VarOrigin, Why, WhyCand, WhyDef, WhyLeaf, WhyLimit, WhyReached, WhyStep, expr_form, node_form, pat_form, range_shared, sketch};
pub use asm::{ASM_NORETURN, AsmArch, AsmKind, AsmOperand, AsmPiece, AsmReg};
pub use path_miss::{MissWhy, PathAnswer, PathMiss, PathPrefix, Refusal};
/// The fix offered for a name that does not resolve: `Checked::suggests` and `suggest::pick`.
pub use rules::suggest;
pub use error::{CheckError, Limit, Malformed, ParamSite, Recorded, RegionColumnWhy, Stop, UndecidedLeaf};
pub use filed::Filed;
pub use hash::{ContentHash, StableHasher};
pub use edition::BlazeEdition;
pub use ids::{
    Abi, Edition, ExprId, FloatTy, FnPtrHeader, IntTy, ItemKey, LangItem, List, Mutbl, Name, PatId, PathIdx, Range,
    RecordSchema, Safety, ScopeId, StmtId, UintTy,
};
pub use portable::{
    Full, MAX_OBJECT_PREDS, MAX_PATTERN_RANGES, MAX_PATTERN_SET_MEMBERS, OwnTys, PNode, PTy, PTys,
    PortableTys, Stable, canonical_const_set, canonical_ranges, node_shape, object_principal,
};
pub use ty::{Cause, ClosureKind, FulfillError, FulfillErrorKind, Goal, Obligation, Ty, TyList, TyView, TypeCtx, Var, VarKind};
pub use world::{
    Adt, AdtHeader, AdtKind, AdtVariantNames, AliasDef, ArgsAfterSelf, Asking, SplitSelf, AssocGenerics, AssocItem, AssocKind, AssocParent, AssocTyDef, ClosureFacts, ConstCallStatus, CoroutineFacts, ConstHolds, ConstParams, CostClass, CostContract, CtorKind, Def, Fetch, Field, FnSig,
    Hidden, ImplHeader, ImplPolarity, InteriorIs, Missing, Needs, PClause, PathRes, Predicates, Prim, Question, ReadList, Reads, RecordKind, Seal, Shape, SyncCost,
    TraitDef, TraitDefaults, TraitFlags, TraitMembers, TypeAttrs, DiscrRepr, UsingCap, UsingParam, Variant, World, ground_args_digest,
};

use machine::{Machine, Plant};

#[cfg(feature = "typed-lints")]
pub use rules::dispatch::{ActiveLintMask, TypedLintFinding};
#[cfg(feature = "typed-lints")]
pub use blaze_lint_defs::{Level as TypedLintLevel, LintId as TypedLintId};

#[cfg(feature = "typed-lints")]
type LintRunOpt<'s> = Option<rules::dispatch::LintRun<'s>>;
#[cfg(not(feature = "typed-lints"))]
type LintRunOpt<'s> = Option<core::marker::PhantomData<&'s ()>>;

/// What a check gives: the record, or the questions it needed and the world could not answer.
pub enum Outcome<'a> {
    Done(Checked<'a>),
    /// Every question asked before the stop and the one the world missed. The caller fetches
    /// them and checks again with these as the hints; that run equals one that never stopped.
    Need(Needs<'a>),
}

impl Checked<'_> {
    /// Lowers this checked body directly to structural Stage A ownership AIR.
    pub fn emit_borrow_air<'m, F>(
        &self,
        body: &BodyView<'_>,
        facts: &F,
        alloc: Alloc<'m>,
    ) -> Result<zir::Guarded<'m, borrow_air::EmittedBorrowAir<'m>>, borrow_air::BorrowAirError>
    where
        F: borrow_air::Facts,
    {
        with alloc = alloc { borrow_air::emit_structural_air(body, self, facts) }
    }

    /// Lowers the checked body and consumes the checked record.
    pub fn into_borrow_air<'m, F>(
        self,
        body: &BodyView<'_>,
        facts: &F,
        alloc: Alloc<'m>,
    ) -> Result<zir::Guarded<'m, borrow_air::EmittedBorrowAir<'m>>, borrow_air::BorrowAirError>
    where
        F: borrow_air::Facts,
    {
        let emitted = self.emit_borrow_air(body, facts, alloc);
        drop(self);
        emitted
    }
}

/// Checks one body (typeck.md, "The function").
///
/// `hints` is the previous record's `needs` (or empty): it goes to the world's `prefetch`
/// before the walk and changes nothing else. A user's type error is a diagnostic in the record;
/// `Err` is only a malformed body or a bound passed.
pub fn check<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, CheckError> {
    check_with(body, world, ty, hints, Plant::None, alloc)
}

/// Like [`check`], with anonymous constants awaiting resolution of their callee.
/// For an inference slot in a const position, pass the body's type-list index
/// and the declared type in the world's const parameter table. Returning a key
/// suspends this check until the caller replaces the slot with its typed value.
pub fn check_with_const_args<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    deferred: &dyn Fn(u32, PTy) -> Option<ItemKey>,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    reads.deferred_const = Some(deferred);
    run(body, reads, ty, hints, Plant::None, stalled::Interior::Gap, alloc).map(|(o, _)| o)
}

/// `check` with a planted bug for the read-list control; `Plant::None` outside tests.
pub(crate) fn check_with<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    plant: Plant,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, CheckError> {
    let reads = Reads::new_in(world, alloc);
    run(body, reads, ty, hints, plant, stalled::Interior::Gap, alloc).map(|(o, _)| o)
}

/// `check` that also writes the ask log (asks.rs), reading `clock`: the measurement that
/// decides whether re-entry from the top stays. The outcome equals `check`'s.
pub fn check_logged<'a, 'w, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &'w W,
    ty: &mut C,
    hints: &Needs<'_>,
    clock: &'w dyn Clock,
    alloc: Alloc<'a>,
) -> Result<(Outcome<'a>, crate::zir::Guarded<'a, AskLog>), CheckError> {
    let reads = Reads::logged_in(world, clock, alloc);
    let (o, log) = run(body, reads, ty, hints, Plant::None, stalled::Interior::Gap, alloc)?;
    let log = log.ok_or(CheckError::Malformed(Malformed::HoleInAnswer))?;
    Ok((o, log))
}

/// `check` that also adds what it asked and what the answers cost into `tally` (asks.rs
/// `Tally`), reading `clock`. The outcome equals `check`'s.
pub fn check_counted<'a, 'w, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &'w W,
    ty: &mut C,
    hints: &Needs<'_>,
    tally: &'w mut Tally,
    clock: &'w dyn Clock,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, CheckError> {
    let start = clock.now_ns();
    let mut mine = Tally::default();
    let out = {
        let reads = Reads::counted_in(world, &mut mine, clock, alloc);
        run(body, reads, ty, hints, Plant::None, stalled::Interior::Gap, alloc).map(|(o, _)| o)
    };
    mine.checks = 1;
    mine.check_ns = clock.now_ns().saturating_sub(start);
    tally.add(&mine);
    out
}

fn run<'a, 'w, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    reads: Reads<'w, 'a, W>,
    ty: &mut C,
    hints: &Needs<'_>,
    plant: Plant,
    interior: stalled::Interior,
    alloc: Alloc<'a>,
) -> Result<(Outcome<'a>, Option<crate::zir::Guarded<'a, AskLog>>), CheckError> {
    run_with_reports(body, reads, ty, hints, plant, interior, None, CheckExtras::default(), None, false, alloc)
}

/// Checks one body and returns the late lint findings separately from the checked record.
/// `source`, when available, starts at the same item origin as the body's ranges.
/// A check that needs outside facts returns no findings until it finishes.
/// Release the returned findings with `drop_with(alloc)`.
#[cfg(feature = "typed-lints")]
pub fn check_with_typed_lints<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    active: ActiveLintMask,
    source: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<(Outcome<'a>, blaze_own::cap::Vec<TypedLintFinding>), CheckError> {
    let mut findings = scratch_vec(alloc);
    let lints = rules::dispatch::LintRun { active, source, findings: &mut findings };
    let reads = Reads::new_in(world, alloc);
    let (outcome, _) = run_with_reports(
        body, reads, ty, hints, Plant::None, stalled::Interior::Gap, Some(lints), CheckExtras::default(), None, false, alloc,
    )?;
    if matches!(&outcome, Outcome::Need(_)) {
        findings.clear();
    }
    Ok((outcome, blaze_own::LinearGuard::dismiss(findings)))
}

/// Independently select which side tables to keep. Inputs and policy always
/// apply, even if their output is discarded. None means target-independent proofs.
#[derive(Clone, Copy, Default)]
pub struct CheckExtras<'s> {
    pub named_specs: Option<&'s [CallArgSpec]>,
    pub arith_policy: CheckedArithPolicy,
    pub target_ptr_bits: Option<blaze_air::checked_arith::TargetPtrBits>,
    /// Keep label insertions. Successful binding plans are always returned.
    pub collect_named: bool,
    pub collect_arith: bool,
}

/// Only successfully bound labeled calls need storage. All other calls are
/// in source order. Neither column includes a method receiver.
#[blaze::linear]
struct CallBindings(blaze_hash::cap::OrderMap<ExprId, ArgBindingPlan>);

impl CallBindings {
    fn new() -> Self {
        Self(blaze_hash::cap::OrderMap::new())
    }

    fn source_to_param(&self, call: ExprId, source: usize) -> usize {
        ArgBindingPlan::source_to_param(self.0.get(&call), source)
    }

    fn param_to_source(&self, call: ExprId, param: usize) -> usize {
        ArgBindingPlan::param_to_source(self.0.get(&call), param)
    }

    fn rollback(&mut self, len: usize, alloc: Alloc<'_>) {
        while self.0.len() > len && let Some((_, plan)) = self.0.pop() {
            plan.drop_with(alloc);
        }
    }
}

impl DropWith<Alloc<'_>> for CallBindings {
    #[blaze::consumes]
    fn drop_with(mut self, alloc: Alloc<'_>) {
        self.rollback(0, alloc);
        self.0.drop_with(alloc);
    }
}

/// A successfully bound labeled call. Unlabeled calls use source order.
#[blaze::linear]
pub struct CallArgBinding {
    pub call: ExprId,
    pub plan: ArgBindingPlan,
}

impl CallArgBinding {
    pub(crate) fn lookup(bindings: &[Self], call: ExprId) -> Option<&ArgBindingPlan> {
        let Ok(index) = bindings.binary_search_by_key(&call, |binding| binding.call) else { return None };
        Some(&bindings.get(index)?.plan)
    }
}

impl DropWith<Alloc<'_>> for CallArgBinding {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.plan.drop_with(alloc);
    }
}

/// Label edits and the binding plans used by view inference.
#[blaze::linear]
pub struct NamedArgsReport {
    pub fixes: CapVec<NamedArgFix>,
    /// Sorted by call ID. Pass the entire slice to `infer_private_method_view_with_bindings`.
    pub bindings: CapVec<CallArgBinding>,
}

impl DropWith<Alloc<'_>> for NamedArgsReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.fixes.drop_with(alloc);
        self.bindings.drop_with_alloc_elems(alloc);
    }
}

/// Companion output for a single body. Release it with `drop_with(alloc)`.
#[blaze::linear]
pub struct CheckExtrasReport {
    pub named_fixes: CapVec<NamedArgFix>,
    pub arith_report: CheckedArithReport,
    pub bindings: CapVec<CallArgBinding>,
}

impl CheckExtrasReport {
    fn new() -> Self {
        Self {
            named_fixes: CapVec::new(),
            arith_report: CheckedArithReport::new(),
            bindings: CapVec::new(),
        }
    }

    pub fn binding_plan(&self, call: ExprId) -> Option<&ArgBindingPlan> {
        CallArgBinding::lookup(&self.bindings, call)
    }

    pub fn source_to_param(&self, call: ExprId, source: usize) -> usize {
        ArgBindingPlan::source_to_param(self.binding_plan(call), source)
    }

    /// A parameter supplied by its declaration has no source argument and returns `usize::MAX`.
    pub fn param_to_source(&self, call: ExprId, param: usize) -> usize {
        ArgBindingPlan::param_to_source(self.binding_plan(call), param)
    }
}

impl DropWith<Alloc<'_>> for CheckExtrasReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.named_fixes.drop_with(alloc);
        self.arith_report.drop_with(alloc);
        self.bindings.drop_with_alloc_elems(alloc);
    }
}

/// Check once with labels and arithmetic enabled together. A suspended check
/// returns an empty report. Argument expressions must be unique and in bounds.
pub fn check_with_extras<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    extras: CheckExtras<'_>,
    alloc: Alloc<'a>,
) -> Result<(Outcome<'a>, CheckExtrasReport), CheckError> {
    use blaze_own::LinearGuard;
    let mut sorted = scratch_vec::<CallArgSpec>(alloc);
    with alloc = alloc { sorted.try_extend_from_slice(extras.named_specs.unwrap_or_default()) }.map_err(error::table_alloc)?;
    sorted.sort_unstable_by_key(|spec| spec.expr.0);
    let mut previous = None;
    for spec in sorted.iter() {
        if previous == Some(spec.expr) || u32_to_usize(spec.expr.0) >= body.exprs.len() {
            return Err(CheckError::Malformed(Malformed::Expr(spec.expr)));
        }
        previous = Some(spec.expr);
    }
    let mut report = LinearGuard::new(CheckExtrasReport::new(), |r: CheckExtrasReport| r.drop_with(alloc));
    let config = CheckExtras { named_specs: Some(&sorted), ..extras };
    let (outcome, _) = run_with_reports(
        body, Reads::new_in(world, alloc), ty, hints, Plant::None, stalled::Interior::Gap,
        None, config, Some(&mut report), false, alloc,
    )?;
    if matches!(&outcome, Outcome::Need(_)) {
        return Ok((outcome, CheckExtrasReport::new()));
    }
    Ok((outcome, LinearGuard::dismiss(report)))
}

/// Supply source labels by argument expression, in any order. Each expression can
/// occur once. Release the returned edits and bindings with `drop_with(alloc)`.
pub fn check_with_named_args<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    specs: &[CallArgSpec],
    alloc: Alloc<'a>,
) -> Result<(Outcome<'a>, NamedArgsReport), CheckError> {
    let extras = CheckExtras { named_specs: Some(specs), collect_named: true, ..CheckExtras::default() };
    let (outcome, report) = check_with_extras(body, world, ty, hints, extras, alloc)?;
    let CheckExtrasReport { named_fixes, arith_report, bindings } = report;
    arith_report.drop_with(alloc);
    Ok((outcome, NamedArgsReport { fixes: named_fixes, bindings }))
}

/// A suspended body has no settled operations. Pass the missing facts back as
/// hints on the next check. A malformed body retains its original error.
#[derive(Debug)]
pub enum ArithmeticCheckError<'a> {
    Need(Needs<'a>),
    Check(CheckError),
}

/// Return the settled integer operations alongside the checked body.
/// Release the report with `drop_with(alloc)`.
pub fn check_with_checked_arith<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    policy: CheckedArithPolicy,
    alloc: Alloc<'a>,
) -> Result<(Checked<'a>, CheckedArithReport), ArithmeticCheckError<'a>> {
    let extras = CheckExtras { arith_policy: policy, collect_arith: true, ..CheckExtras::default() };
    let (outcome, report) = check_with_extras(body, world, ty, hints, extras, alloc)
        .map_err(ArithmeticCheckError::Check)?;
    match outcome {
        Outcome::Done(checked) => {
            let CheckExtrasReport { named_fixes, arith_report, bindings } = report;
            bindings.drop_with_alloc_elems(alloc);
            named_fixes.drop_with(alloc);
            Ok((checked, arith_report))
        }
        Outcome::Need(needs) => {
            report.drop_with(alloc);
            Err(ArithmeticCheckError::Need(needs))
        }
    }
}

#[cfg(test)]
#[test]
fn extras_keep_source_order_and_target_proofs_together() -> Result<(), CheckError> {
    use blaze_air::checked_arith::TargetPtrBits;
    use blaze_ty::effect_ty::{EffectRow, EffectSet};
    use fixture::{Bb, Fx};

    let alloc = blaze_own::testing::heap().alloc();
    let mut fx = Fx::new();
    let n = fx.usize();
    let flag = fx.ty(PNode::Bool);
    let unit = fx.unit();
    let f = fx.func("f", 0, &[n, flag], unit, [].into());
    let owner = fx.func("caller", 0, &[], unit, [].into());
    fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PANIC));
    let a = Name::of("a");
    let b = Name::of("b");
    fx.set_param_names(f, &[Some(a), Some(b)]);
    fx.finish();
    let mut body = Bb::new();
    body.blaze_edition(Some(BlazeEdition::Blaze2026_11));
    let callee = body.path(&["f"]);
    let flag = body.bool();
    let suffix = Some(IntSuffix::Uint(UintTy::Usize));
    let lhs = body.int_valued(suffix, u128::from(u32::MAX));
    let rhs = body.int_valued(suffix, 1);
    let sum = body.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
    let call = body.call(callee, &[flag, sum]);
    let specs = [
        CallArgSpec { expr: sum, label: Some(a), span_start: Some(14) },
        CallArgSpec { expr: flag, label: Some(b), span_start: Some(5) },
    ];
    for target in [None, Some(TargetPtrBits::Bits32), Some(TargetPtrBits::Bits64)] {
        let mut cx = InferCtx::analysis_in(alloc);
        let extras = CheckExtras {
            named_specs: Some(&specs),
            target_ptr_bits: target,
            collect_named: true,
            collect_arith: true,
            ..CheckExtras::default()
        };
        let (out, report) = check_with_extras(
            &body.view(owner, call), &fx, &mut cx, &Needs::new_in(alloc), extras, alloc,
        )?;
        let report = zir::Guarded::new(report, alloc);
        let Outcome::Done(result) = out else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
        assert!(result.diags.is_empty(), "{:?}", result.diags);
        assert_eq!(report.source_to_param(call, 0), 1);
        assert_eq!(report.param_to_source(call, 0), 1);
        let entry = report.arith_report.table.lookup(sum.0).ok_or(CheckError::Malformed(Malformed::Expr(sum)))?;
        assert_eq!(entry.proven_no_overflow(), target == Some(TargetPtrBits::Bits64));
    }
    Ok(())
}

fn run_with_reports<'a, 'w, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    mut reads: Reads<'w, 'a, W>,
    ty: &mut C,
    hints: &Needs<'_>,
    plant: Plant,
    interior: stalled::Interior,
    lints: LintRunOpt<'_>,
    extras: CheckExtras<'_>,
    report: Option<&mut CheckExtrasReport>,
    verified_private_sig: bool,
    alloc: Alloc<'a>,
) -> Result<(Outcome<'a>, Option<crate::zir::Guarded<'a, AskLog>>), CheckError> {
    if hints.questions.is_empty() {
        // A body with no record: one round of syntactic prefetches before the walk.
        reads.prefetch_syntactic(body, alloc);
    } else {
        reads.prefetch(&hints.questions);
    }
    // A note left by an earlier run on this context was that run's failure, already returned.
    let _ = ty.take_malformed();
    // Boxed, made and consumed in frames of their own: this frame stays on the stack under the
    // whole walk (the deepest of the check: a debug build gives each `Machine` value, the
    // `Result` it comes in and the one `writeback` takes, a slot of this frame).
    let mut m = machine_boxed(*body, reads, ty, plant, alloc)?;
    m.verified_private_sig = verified_private_sig;
    m.interior = interior;
    m.arg_specs = extras.named_specs.unwrap_or_default();
    m.arith_policy = extras.arith_policy;
    m.target_ptr_bits = extras.target_ptr_bits;
    let walked = walk(&mut *m, lints);
    // Successful walks still ask layout questions during writeback.
    let mut log = if walked.is_err() || m.reads.holed() { m.reads.take_log() } else { None };
    // A handle the context could not read fails the body by name (rule 20), unless the run met
    // a hole: then it makes no result at all and the next run reads again.
    let unreadable = m.ty.take_malformed();
    if let Some(bad) = unreadable {
        if !m.reads.holed() {
            return Err(CheckError::Malformed(bad));
        }
    }
    // A run that met a hole makes no result: not its types, not its diagnostics, not an
    // error met past the hole (world.rs `Hole`). Only a run that met none answers.
    match walked {
        Ok(()) if !m.reads.holed() => {
            // The caller guards the buffers across writeback, which may still
            // suspend the check or reject a malformed type handle.
            if let Some(report) = report {
                with alloc = alloc { report.bindings.try_reserve_exact(m.bindings.0.len()) }
                    .map_err(error::table_alloc)?;
                while let Some((call, plan)) = m.bindings.value_mut().0.pop() {
                    push_linear(&mut report.bindings, CallArgBinding { call, plan }, alloc)?;
                }
                report.bindings.sort_unstable_by_key(|binding| binding.call);
                if extras.collect_named {
                    core::mem::swap(&mut report.named_fixes, m.named_fixes.value_mut());
                }
                if extras.collect_arith {
                    core::mem::swap(&mut report.arith_report, m.arith_report.value_mut());
                }
            }
            let done = writeback_boxed(m, &mut log)?;
            // The writeback reads too: a handle it could not read fails the body as above.
            match ty.take_malformed() {
                Some(bad) => Err(CheckError::Malformed(bad)),
                None => Ok((done, log)),
            }
        }
        // The machine is boxed (its frame was 43 KiB in `run`); `finish_need` takes the reads by
        // value, so the box is opened here, on the two exits that need it.
        Ok(()) | Err(Stop::Error(_)) if m.reads.holed() => Ok((Outcome::Need(blaze_own::Box::into_inner(m).reads.finish_need(None, alloc)), log)),
        Err(Stop::Need(q)) => Ok((Outcome::Need(blaze_own::Box::into_inner(m).reads.finish_need(Some(q), alloc)), log)),
        Ok(()) => Err(CheckError::Malformed(Malformed::HoleInAnswer)),
        Err(Stop::Error(e)) => Err(e),
    }
}

/// The machine of one run, made in this frame and boxed in `alloc` ([`run`]'s frame holds the
/// box's pointer, not the machine).
#[inline(never)]
fn machine_boxed<'b, 'w, 'c, 'a, W: World, C: TypeCtx>(
    body: BodyView<'b>,
    reads: Reads<'w, 'a, W>,
    ty: &'c mut C,
    plant: Plant,
    alloc: Alloc<'a>,
) -> Result<blaze_own::Box<Machine<'b, 'w, 'c, 'a, W, C>, Alloc<'a>>, CheckError> {
    blaze_own::Box::try_new_in(Machine::new_in(body, reads, ty, plant, alloc)?, alloc)
        .map_err(|r| error::table_alloc(r.why))
}

/// [`Machine::writeback`] of a boxed machine, moved out in this frame, not [`run`]'s.
#[inline(never)]
fn writeback_boxed<'a, W: World, C: TypeCtx>(
    m: blaze_own::Box<Machine<'_, '_, '_, 'a, W, C>, Alloc<'a>>,
    log: &mut Option<crate::zir::Guarded<'a, AskLog>>,
) -> Result<Outcome<'a>, CheckError> {
    blaze_own::Box::into_inner(m).writeback(log)
}

/// The size of [`run`]'s frame's one machine handle: a pointer and the allocator, never the
/// machine (the frame-size guard: blaze-ladder tests/front2_alias_opaques.rs
/// `a_seeded_body_checks_on_a_small_stack`).
const _: () = assert!(core::mem::size_of::<blaze_own::Box<u8, Alloc<'static>>>() == 2 * core::mem::size_of::<usize>());

/// `check` with a planted bug of the hole tests (world.rs `HolePlant`).
#[cfg(test)]
pub(crate) fn check_hole_plant<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    plant: world::HolePlant,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, CheckError> {
    let mut reads = Reads::new_in(world, alloc);
    reads.hole_plant = plant;
    run(body, reads, ty, hints, Plant::None, stalled::Interior::Gap, alloc).map(|(o, _)| o)
}

/// The walk and the end sequence (typeck.md, "The walk: a work stack in rustc's order").
fn walk<'a, W: World, C: TypeCtx>(
    m: &mut Machine<'_, '_, '_, 'a, W, C>,
    lints: LintRunOpt<'_>,
) -> Result<(), Stop> {
    let output = m.start_body()?;
    m.run()?;
    m.finish_body(output)?;
    m.end_sequence()?;
    #[cfg(feature = "typed-lints")]
    if let Some(lints) = lints {
        rules::dispatch::run(m, lints)?;
    }
    #[cfg(not(feature = "typed-lints"))]
    let _ = lints;
    // The typed lints, over the settled types (rules/args_inline.rs).
    m.args_inline(output)?;
    // What only `unsafe` code may do, over the settled types and callees (rules/unsafety.rs).
    m.unsafety()?;
    // Constant-context call checking (`E0015` and `#[rustc_const_unstable]`, rules/const_check.rs).
    m.const_check()?;
    // Each `become`'s callee signature against the caller's, over the settled types
    // (rules/tail_call.rs).
    m.tail_call_signatures()?;
    // Opt-in checked complexity cost contracts (`#[blaze::cost(..)]`, rules/cost.rs).
    m.cost_contract()?;
    // Sans-IO capability firewall (`#[blaze::capability]` in `#![blaze::sans_io]` ADTs).
    m.capability_in_sans_io()?;
    // No `.do` suspension inside a `#![blaze::sans_io]` body (rules/capability.rs).
    m.suspend_in_sans_io()?;
    // Item-grained query boundary: no `#[blaze::coarse_key]` parameter in `#[blaze::item_query]` fns.
    m.coarse_key_in_item_query()?;
    // No local borrow held across a `.do` suspension point (rules/do_expr.rs).
    m.local_borrow_across_do()?;
    // Definite-initialization verification for `&out T` and `&out [T]` parameters (rules/out_init.rs).
    m.check_out_refs()?;
    // Pattern-matrix exhaustiveness verification for `match` expressions (rules/match_exhaust.rs).
    m.check_match_exhaustiveness()?;
    m.check_wildcard_enum_match()?;
    // Address-stability move prohibition for `#[blaze::immovable]` types (rules/immovable.rs).
    m.check_immovable()
}
