//! Auto-trait goals on an async block's future, decided on its EXACT interior after the body's
//! flow (async plan P13, D-A12; port27/tempo-run/ASYNC.md).
//!
//! The rule: the Reference, "Auto traits": "`Send`, `Sync`, `Unpin`, `UnwindSafe`, and
//! `RefUnwindSafe` are auto traits ... a closure is `Send` if all of its captures are `Send`"
//! and, for an async block, its future's state is "roughly equivalent to an enum with one variant
//! per await point, where each variant stores the data needed to resume from its corresponding
//! point" ("Async blocks"): its auto traits are its interior's, its captures and every value held
//! across an `.await` (blaze-solve structural.rs: `Coroutine(_, [output, interior])` asks the
//! interior). Which values are held across an `.await` is the flow's answer (borrow lowering
//! `interior`, P2), and the flow runs after the check, on the check's record.
//!
//! The record keeps the candidate types for flow. A saved reference may need `T: Sync`
//! even when the candidate `T` satisfies `Send`. An obligation that needs the saved state is:
//!
//! - under [`check`](crate::check) (and every entry that does not defer), the typed gap
//!   `INTERIOR_GAP`, as before: a caller that never decides it gets no answer, never a pass;
//! - under [`check_deferring`], a [`Stalled`] row of the record holding the E0277 finding the
//!   check would make there. The caller lowers each async block's flow, computes its exact
//!   interior, and calls [`decide_stalled`]: each row's goal re-solved with every future's
//!   interior replaced by its exact one; the finding is returned when it fails there.
//!
//! The decision is the solver's own (the same `register` and `select_all` a check makes), in the
//! owner's where-clauses as the check assumes them (rules/control.rs `start_body`).

use blaze_own::blaze_int::idx;
use blaze_own::cap::Vec as CapVec;
use crate::error::table_alloc;
use blaze_own::{Alloc, DropWith, LinearGuard, Vec};
use crate::zir::Guarded;
use core::mem::DropGuard;

use crate::body::{BodyView, Expr};
use crate::columns::Checked;
use crate::diag::{Because, Diag, DiagCode, PendingWhyStep, UnmetGoal, Why, WhyDef, WhyLeaf, WhyReached, WhyStep};
use crate::error::{CheckError, Limit, Malformed, Stop};
use crate::ids::{ExprId, ItemKey, Name};
use crate::infer::{InferCtx, InferCtxIn};
use crate::instance::{Asked, ClosureSource, Keep, NoClosures, export_as, export_list_as, import, import_list};
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::ty::{Cause, FulfillErrorKind, Goal, Obligation, Ty, TyList, TyView, TypeCtx};
use crate::machine::{MAX_TYPE_STEPS, Plant};
use crate::world::{Needs, PClause, Question, ReadList, Reads, World};
use crate::Outcome;

/// What the check does with an auto-trait goal of an async block's future that failed on the
/// superset interior and is not known to fail on the exact one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Interior {
    /// The typed gap `INTERIOR_GAP` (every entry but [`check_deferring`]).
    Gap,
    /// A [`Stalled`] row of the record, decided by [`decide_stalled`] after the flow.
    Defer,
}

/// A stalled goal while the walk runs: the goal's trait and self type as handles, and the E0277
/// finding the check would make, exported at writeback.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PendingStalled {
    pub trait_: ItemKey,
    pub ty: Ty,
    pub diag: crate::diag::PendingDiag,
}

/// An auto-trait goal `ty: trait_` on a type holding an async block's future of this body, left
/// for the exact interior (the module doc).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stalled {
    /// The auto trait (`Send`, `Sync`, ..).
    pub trait_: ItemKey,
    /// The goal's self type, in the record's table, its futures' interiors the superset.
    pub ty: PTy,
    /// The finding when the goal fails on the exact interior: E0277 at the obligation's site,
    /// the goal entire, as the check makes it from an unmet goal.
    pub diag: Diag,
}

/// Why stalled goals could not be decided. Each names the thing it is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StalledError {
    /// A future in a stalled goal's type has no exact interior among those passed: the async
    /// block at `block` was not lowered as its own flow.
    NoExactInterior { block: ExprId },
    /// The table passed does not hold the record's table as its prefix: the stalled type `ty`
    /// is not the same node in both (P2's `interior` extends a fork of the record's table).
    TableNotExtended { ty: PTy },
    /// The solver left the goal open on the exact interior. `site` is the
    /// obligation's range. `storage` identifies a block and stored type when
    /// probing that type separately reproduced the ambiguity.
    /// `undecided` is the goal under it that is undecided by itself and why
    /// ([`crate::UndecidedLeaf`], the solver's undecided walk on the same goal). It is `None`
    /// when the walk found no undecided goal, or for the structural No on a local future that
    /// names no stored value.
    Ambiguous { trait_: ItemKey, site: crate::ids::Range, storage: Option<(ExprId, PTy)>, undecided: Option<crate::error::UndecidedLeaf> },
    /// The world had no answer to `Question` (a closure's facts, the owner's predicates).
    Need(Question),
    /// The check's own error while importing or solving.
    Check(CheckError),
}

impl From<CheckError> for StalledError {
    fn from(e: CheckError) -> StalledError {
        StalledError::Check(e)
    }
}

impl From<Stop> for StalledError {
    fn from(s: Stop) -> StalledError {
        match s {
            Stop::Need(q) => StalledError::Need(q),
            Stop::Error(e) => StalledError::Check(e),
        }
    }
}

/// [`check`](crate::check), with each auto-trait goal of an async block's future that failed
/// only on the superset interior filed as a [`Stalled`] row (`Checked::stalled`) instead of the
/// typed gap. The caller MUST pass every row to [`decide_stalled`] with the exact interiors
/// before the record's findings are whole: a row is an undecided goal, not a pass.
pub fn check_deferring<'a, W: World, C: TypeCtx>(
    body: &BodyView<'_>,
    world: &W,
    ty: &mut C,
    hints: &Needs<'_>,
    alloc: Alloc<'a>,
) -> Result<Outcome<'a>, CheckError> {
    let reads = Reads::new_in(world, alloc);
    crate::run(body, reads, ty, hints, Plant::None, Interior::Defer, alloc).map(|(o, _)| o)
}

/// Decides each stalled goal of `checked` on the exact interiors: `exact` holds, per async
/// block of the body lowered as its own flow, its exact interior (borrow lowering
/// `interior`), both of `types`, a table holding `checked.types` as its prefix (the table
/// `interior` extended). Returns the findings of the goals that fail there, in row order: each
/// row's own E0277. A goal that holds adds nothing.
pub fn decide_stalled<'a, W: World>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    types: PTys<'_>,
    exact: &[(ExprId, PTy)],
    world: &W,
    alloc: Alloc<'a>,
) -> Result<Vec<Diag, Alloc<'a>>, StalledError> {
    decide_stalled_listed(body, checked, types, exact, world, alloc).map(|(found, _)| found)
}

/// [`decide_stalled`], with the read list of the decision: what it asked the world (the
/// owner's predicates, each auto trait's impls for the exact interiors' types, which the check
/// on the superset may never have asked). A caller filing the verdict files this list with
/// the check's (rule 21: front2 stalled_goals.rs). The findings carry no why-chain (`why`
/// is `None`): [`Checked::decide_stalled_with_storage`] gives it, in a table it extends.
pub fn decide_stalled_listed<'a, W: World>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    types: PTys<'_>,
    exact: &[(ExprId, PTy)],
    world: &W,
    alloc: Alloc<'a>,
) -> Result<(Vec<Diag, Alloc<'a>>, ReadList<'a>), StalledError> {
    checked.decide_rows(body, types, exact, None, world, alloc, alloc, |_, _, _| {})
}

/// What [`Checked::decide_stalled_with_storage`] decided: the findings, the read list, and each
/// finding's why-chain over the exact interiors with the table its goals are in.
pub struct StalledDecision<'a> {
    /// The findings of the goals that fail on the exact interiors, in row order: each row's own
    /// E0277, its `why` (where the solver walked one) naming rows of [`StalledDecision::why`].
    pub found: Vec<Diag, Alloc<'a>>,
    /// What the decision asked the world ([`decide_stalled_listed`]).
    pub reads: ReadList<'a>,
    /// The why-chain column the findings' `Diag::why` name, as `Checked::why` is the check's:
    /// root first, each goal's types in [`StalledDecision::types`]. A `CoroutineSlot { slot }`
    /// step of a block of this body is element `slot` of the exact tuple the caller passed for
    /// the block (its sorted, deduplicated stored values).
    pub why: Vec<WhyStep, Alloc<'a>>,
    /// The caller's table read in place (every type of the findings and the exact interiors is
    /// at its own index), with the chain's goal types after it.
    pub types: PortableTys<'a>,
}

impl Checked<'_> {
    /// As [`decide_stalled_listed`], also reporting a stored type that independently
    /// fails a local future's auto trait (its portable type is in the exact table), and each
    /// finding's why-chain on the exact interiors ([`StalledDecision`]). `types` is a table of
    /// its own (no overlay: the record's table forked, then the exact interiors interned).
    pub fn decide_stalled_with_storage<'a, W: World>(
        &self, body: &BodyView<'_>, types: &'a PortableTys<'a>, exact: &[(ExprId, PTy)],
        world: &W, alloc: Alloc<'a>, failed_field: impl FnMut(Diag, ExprId, PTy),
    ) -> Result<StalledDecision<'a>, StalledError> {
        self.decide_stalled_with_storage_in(body, types, exact, world, alloc, alloc, failed_field)
    }

    /// As [`Self::decide_stalled_with_storage`], placing the per-round `InferCtx`, `Reads` and
    /// witness-walk scratch in `scratch` while allocating only the final [`StalledDecision`] in
    /// `out_alloc`, so retry rounds (`Need`, `OpaqueHiddenUnknown`) reclaim 100% of their solver
    /// memory when `scratch` resets.
    pub fn decide_stalled_with_storage_in<'a, 's, W: World>(
        &self, body: &BodyView<'_>, types: &'a PortableTys<'a>, exact: &[(ExprId, PTy)],
        world: &W, scratch: Alloc<'s>, out_alloc: Alloc<'a>, failed_field: impl FnMut(Diag, ExprId, PTy),
    ) -> Result<StalledDecision<'a>, StalledError> {
        let mut table = PortableTys::over(types, out_alloc)?;
        let mut why = Vec::new_in(out_alloc);
        let chains = Chains { table: &mut table, why: &mut why };
        let (found, reads) = self.decide_rows(body, types.view(), exact, Some(chains), world, scratch, out_alloc, failed_field)?;
        Ok(StalledDecision { found, reads, why, types: table })
    }

    /// The decision, with the findings' chains into `chains` when given.
    fn decide_rows<'a, 's, W: World>(
        &self, body: &BodyView<'_>, types: PTys<'_>, exact: &[(ExprId, PTy)], chains: Option<Chains<'_, '_, 'a>>,
        world: &W, scratch: Alloc<'s>, out_alloc: Alloc<'a>, mut failed_field: impl FnMut(Diag, ExprId, PTy),
    ) -> Result<(Vec<Diag, Alloc<'a>>, ReadList<'a>), StalledError> {
        let mut reads = Reads::new_in(world, scratch);
        let mut fields = crate::scratch_vec::<(Diag, ExprId, PTy)>(scratch);
        let result = decide(body, self, types, exact, &mut reads, scratch, out_alloc, &mut fields, chains);
        // Reads supplies stand-ins while a round runs. Its first missing answer
        // takes precedence over *every* decision made from those stand-ins.
        if let Some(question) = reads.first_hole() {
            return Err(StalledError::Need(question));
        }
        let found = result?;
        for &(diag, block, field) in fields.iter() {
            failed_field(diag, block, field);
        }
        Ok((found, reads.finish(out_alloc).0))
    }
}

/// Where the decision writes its findings' why-chains: the column and the table its goals'
/// types are interned in (an overlay over the caller's).
struct Chains<'c, 't, 'a> {
    table: &'c mut PortableTys<'t>,
    why: &'c mut Vec<WhyStep, Alloc<'a>>,
}

fn decide<'a, 's, W: World>(
    body: &BodyView<'_>, checked: &Checked<'_>, types: PTys<'_>, exact: &[(ExprId, PTy)],
    reads: &mut Reads<'_, '_, W>, alloc: Alloc<'s>, out_alloc: Alloc<'a>, fields: &mut CapVec<(Diag, ExprId, PTy)>,
    mut chains: Option<Chains<'_, '_, 'a>>,
) -> Result<Vec<Diag, Alloc<'a>>, StalledError> {
    let mut out: Vec<Diag, Alloc<'a>> = Vec::new_in(out_alloc);
    if checked.stalled.is_empty() {
        return Ok(out);
    }
    let record = checked.types.view();
    // Rows store IDs into both tables. Equal root nodes can still name different
    // children through the list column. Check only the reachable graph, once.
    let mut verified = LinearGuard::new(blaze_hash::cap::Set::<PTy>::new(), |v| v.drop_with(alloc));
    let mut pending = crate::scratch_vec::<PTy>(alloc);
    let mut children = crate::scratch_vec::<PTy>(alloc);
    let mut remaining = MAX_TYPE_STEPS;
    for row in checked.stalled.iter() {
        let mismatch = StalledError::TableNotExtended { ty: row.ty };
        with alloc = alloc { pending.try_push(row.ty) }.map_err(|r| table_alloc(r.why))?;
        if let Some(Because::Unmet { goal, leaf }) = row.diag.because {
            for g in core::iter::once(goal).chain(leaf) {
                let args = match g {
                    UnmetGoal::Trait { args, .. } => args,
                    UnmetGoal::Projection { args, term, .. } => {
                        with alloc = alloc { pending.try_push(term) }.map_err(|r| table_alloc(r.why))?;
                        args
                    }
                };
                let original = record.list(args)?;
                if types.list_slice(args) != Some(original) {
                    return Err(mismatch);
                }
                if original.len() > remaining.saturating_sub(pending.len()) {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                with alloc = alloc { pending.try_extend_from_slice(original) }.map_err(table_alloc)?;
            }
        }
        while let Some(t) = pending.pop() {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let first = with alloc = alloc { verified.try_insert(t) }.map_err(|r| table_alloc(r.why))?;
            if !first {
                continue;
            }
            if idx(t.0) >= record.len() {
                return Err(mismatch);
            }
            let node = record.node(t)?;
            if types.get(t) != Some(&node) {
                return Err(mismatch);
            }
            if let PNode::Record(schema, _) = node {
                if record.record_names(schema) != types.record_names(schema)
                    || record.record_defaults_tag(t) != types.record_defaults_tag(t)
                {
                    return Err(mismatch);
                }
            }
            let start = pending.len();
            with alloc = alloc { record.collect_children(node, &mut pending) }?;
            if pending.len() > remaining {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            children.clear();
            // The same node and child count already passed the record walk.
            // A missing list in the supplied table breaks the prefix contract.
            let supplied = with alloc = alloc { types.collect_children(node, &mut children) };
            if let Err(error) = supplied {
                if let CheckError::Malformed(Malformed::List { .. }) = error {
                    return Err(mismatch);
                }
                return Err(error.into());
            }
            if pending.get(start..) != Some(children.as_slice())
                || children.iter().any(|c| c.0 >= t.0)
            {
                return Err(mismatch);
            }
        }
    }
    let exact = LocalWitnesses { checked, flow: exact };
    let mut cx = InferCtx::analysis_in(alloc);
    assume_where_clauses(&mut cx, reads, body.owner)?;
    for row in checked.stalled.iter() {
        let (goal, first_superset) = {
            let mut src = Exact {
                asked: Asked { reads },
                body,
                types,
                exact,
                superset_open: false,
                in_foreign: false,
                first_superset: None,
                open_interiors: Guarded::new(CapVec::new(), alloc),
                remaining: MAX_TYPE_STEPS,
            };
            let g = import_row(row, &mut cx, &mut src, record, body.owner)?;
            (g, src.first_superset)
        };
        cx.register(Obligation { goal, cause: Cause::Body })?;
        cx.select_all(reads)?;
        // Bounded: one obligation was registered, and each `next_error` removes one error.
        let mut saw_unsatisfied = false;
        let mut saw_mismatch = false;
        let mut saw_ambiguous = false;
        while let Some(err) = cx.next_error() {
            match err.kind {
                FulfillErrorKind::Mismatch => saw_mismatch = true,
                FulfillErrorKind::Unsatisfied => saw_unsatisfied = true,
                FulfillErrorKind::Ambiguous => saw_ambiguous = true,
            }
        }
        // A deferred projection whose trait/where-clauses now select cleanly on exact interiors
        // and normalize to a different type than its term is E0271 (`DiagCode::ProjectionMismatch`),
        // matching `Machine::report_each_fulfill_error`.
        if saw_mismatch {
            if let (Goal::Projection { trait_, args, name, .. },
                Some(Because::Unmet { goal: UnmetGoal::Projection { term: expected_term, .. }, leaf: None }),
            ) = (goal, row.diag.because) {
                let found = with alloc = alloc { projection_found(&mut cx, reads, trait_, args, name) }?;
                if let Some(found_ty) = found {
                    let mut diag = row.diag;
                    diag.code = DiagCode::ProjectionMismatch;
                    diag.expected = Some(expected_term);
                    diag.name = Some(name);
                    diag.found = match chains.as_mut() {
                        Some(c) => export_as(&mut cx.exporter(), found_ty, c.table, Keep::Owner, 0)?,
                        None => None,
                    };
                    out.try_push(diag).map_err(|r| table_alloc(r.why))?;
                    continue;
                }
            }
        }
        let definitive_pass1 = saw_unsatisfied || (saw_mismatch && !saw_ambiguous);
        if !definitive_pass1 && saw_ambiguous {
            // Undecided because the solver stalled on another fn's opaque, at any depth
            // (a revealed future's interior holds a third fn's future): the typed gap naming it,
            // which the caller answers by revealing it and deciding again (front2
            // stalled_goals.rs `decide_stalled_goals`), never the witness gap.
            if let Some(err) = ambiguous_foreign_witness(row, goal, &mut cx, reads, first_superset, alloc)? {
                return Err(err);
            }
            let storage = row.unproved_storage(goal, types, exact, &mut cx, reads, FulfillErrorKind::Ambiguous)?;
            // What it rests on (rule 19): the solver's undecided walk on the same goal, in a
            // probe (nothing is bound). It is bounded by the solver's `MAX_WHY_ROWS` and
            // `MAX_WHY_DEPTH`.
            let mut steps = crate::scratch_vec::<PendingWhyStep>(alloc);
            let undecided = cx.why_maybe_chain(goal, &mut steps, reads, alloc)?.map(|leaf| crate::error::UndecidedLeaf {
                trait_: steps.iter().rev().find_map(|s| s.goal.map(|(t, _)| t)),
                depth: u32::try_from(steps.len().saturating_sub(1)).unwrap_or(u32::MAX),
                leaf,
            });
            return Err(StalledError::Ambiguous { trait_: row.trait_, site: row.diag.at, storage, undecided });
        }
        if definitive_pass1 {
            // If Pass 1 imported any foreign `Superset` coroutine, verify that the solver's `No`
            // still holds when every foreign `Superset` coroutine's interior is left open.
            // If it becomes `Ambiguous` or no longer fails, the `No` relied on provisional
            // superset state -> `EXTERNAL_WITNESS_GAP`, never a false E0277. If it still fails
            // definitively (`No && Ambiguous == No`), use the verified context so `unproved_storage`
            // and `why_chain` blame only the definitively failing constituent.
            let mut verified: Option<(InferCtx<'_>, Goal)> = None;
            if let Some(fallback) = first_superset {
                verified = Some(verify_without_superset(row, body, record, types, exact, reads, fallback, alloc)?);
            }
            let (active_cx, active_goal) = match verified.as_mut() {
                Some((cx2, g2)) => (cx2, *g2),
                None => (&mut cx, goal),
            };
            let stored = match row.unproved_storage(active_goal, types, exact, active_cx, reads, FulfillErrorKind::Unsatisfied)? {
                Some((block, field)) => Some((block, field)),
                None => {
                    if matches!(types.node(row.ty)?, PNode::Future(..))
                        && (reads.lang_item(crate::LangItem::Send)? == Some(row.trait_)
                            || reads.lang_item(crate::LangItem::Sync)? == Some(row.trait_))
                    {
                        // A structural No for a local future must have a non-Send/non-Sync
                        // capture or saved value. The root failure alone cannot identify one.
                        return Err(StalledError::Ambiguous { trait_: row.trait_, site: row.diag.at, storage: None, undecided: None });
                    }
                    with alloc = alloc { unsize_storage(row, active_goal, body, types, exact, active_cx, reads) }?
                }
            };
            // The row's own goal walked by the solver on the exact interiors: root, the
            // interior's slot, the clauses under it, and why the last goal fails by itself.
            let diag = match chains.as_mut() {
                Some(c) => row.chained(active_goal, active_cx, reads, exact, c)?,
                None => row.diag,
            };
            if let Some((block, field)) = stored {
                with alloc = alloc { fields.try_push((diag, block, field)) }.map_err(|r| table_alloc(r.why))?;
            }
            out.try_push(diag).map_err(|r| table_alloc(r.why))?;
        }
    }
    drop_implied_projections(&mut out, fields, record)?;
    Ok(out)
}

/// Import a stalled row's goal through `src`, turning a missing record for a `Superset` foreign
/// coroutine into `CheckError::ForeignWitness`.
fn import_row<W: World>(
    row: &Stalled,
    cx: &mut InferCtx<'_>,
    src: &mut Exact<'_, '_, '_, '_, '_, '_, '_, '_, W>,
    record: PTys<'_>,
    owner: ItemKey,
) -> Result<Goal, StalledError> {
    match row.import_witness_goal(cx, src, record) {
        Ok(goal) => Ok(goal),
        Err(StalledError::Check(e)) => {
            if let CheckError::Malformed(Malformed::NoRecord(Question::Coroutine(cor_owner, ordinal))) = e {
                if src.asked.reads.coroutine_record(cor_owner, ordinal)?.is_some_and(|f| f.is == crate::InteriorIs::Superset) {
                    return Err(CheckError::ForeignWitness {
                        gap: crate::EXTERNAL_WITNESS_GAP, item: cor_owner, ordinal: Some(ordinal), at: row.diag.at,
                    }.into());
                }
            }
            Err(e.at_coroutine_import(owner, row.diag.at).into())
        }
        Err(other) => Err(other),
    }
}

/// Classify an `Ambiguous` replay result when the solver stalled on an unrevealed opaque,
/// an opaque backed by a foreign `Superset` coroutine, or an open foreign coroutine interior.
fn ambiguous_foreign_witness<W: World>(
    row: &Stalled,
    goal: Goal,
    cx: &mut InferCtx<'_>,
    reads: &mut Reads<'_, '_, W>,
    first_superset: Option<(ItemKey, u32)>,
    alloc: Alloc<'_>,
) -> Result<Option<StalledError>, StalledError> {
    if let Some(opaque) = cx.hidden_unknown(goal, &|_| false, reads)? {
        return Ok(Some(opaque_witness_gap(opaque, row, reads, alloc)?));
    }
    let mut steps = crate::scratch_vec::<PendingWhyStep>(alloc);
    match cx.why_maybe_chain(goal, &mut steps, reads, alloc)? {
        Some(WhyLeaf::InteriorUnknown { coroutine: WhyDef::Of { owner, ordinal } }) => {
            return Ok(Some(CheckError::ForeignWitness {
                gap: crate::EXTERNAL_WITNESS_GAP, item: owner, ordinal: Some(ordinal), at: row.diag.at,
            }.into()));
        }
        Some(WhyLeaf::HiddenUnknown { opaque }) => {
            return Ok(Some(opaque_witness_gap(opaque, row, reads, alloc)?));
        }
        None | Some(WhyLeaf::InteriorUnknown { coroutine: WhyDef::Expr(_) }
            | WhyLeaf::NoImpl | WhyLeaf::NegativeImpl { .. } | WhyLeaf::Refused { .. }
            | WhyLeaf::BuiltinNo | WhyLeaf::Cycle | WhyLeaf::NotKept | WhyLeaf::Unresolved { .. }
            | WhyLeaf::Ambiguous { .. } | WhyLeaf::Limit { .. } | WhyLeaf::CapturesUnknown { .. }
            | WhyLeaf::Unnormalized { .. } | WhyLeaf::RuleUndecided { .. }) => {}
    }
    if let Some((item, ordinal)) = first_superset {
        return Ok(Some(CheckError::ForeignWitness {
            gap: crate::EXTERNAL_WITNESS_GAP, item, ordinal: Some(ordinal), at: row.diag.at,
        }.into()));
    }
    Ok(None)
}

/// For an opaque that caused ambiguity: `ForeignWitness` if its record is already known and
/// reaches a `Superset` coroutine, else `OpaqueHiddenUnknown` so the driver reveals it.
fn opaque_witness_gap<W: World>(
    opaque: ItemKey,
    row: &Stalled,
    reads: &mut Reads<'_, '_, W>,
    alloc: Alloc<'_>,
) -> Result<StalledError, StalledError> {
    if let Some(h) = reads.opaque_record(opaque)? {
        use crate::rules::async_fn::{SupersetFrom, superset_record};
        if let Some((item, ordinal)) = superset_record(reads, SupersetFrom::Import(h), alloc)? {
            return Ok(CheckError::ForeignWitness {
                gap: crate::EXTERNAL_WITNESS_GAP, item, ordinal: Some(ordinal), at: row.diag.at,
            }.into());
        }
    }
    Ok(StalledError::Check(CheckError::OpaqueHiddenUnknown { opaque, trait_: row.trait_ }))
}

/// Re-solve `row` with every foreign `Superset` coroutine's interior replaced by an open
/// inference variable. Returns `Ok((cx2, goal2))` if the goal is still definitively `No`
/// (independent of provisional foreign state), or `Err(ForeignWitness / OpaqueHiddenUnknown)`
/// if the failure relied on a foreign `Superset` interior.
fn verify_without_superset<'a, W: World>(
    row: &Stalled,
    body: &BodyView<'_>,
    record: PTys<'_>,
    types: PTys<'_>,
    exact: LocalWitnesses<'_, '_>,
    reads: &mut Reads<'_, '_, W>,
    fallback: (ItemKey, u32),
    alloc: Alloc<'a>,
) -> Result<(InferCtx<'a>, Goal), StalledError> {
    let mut cx2 = InferCtx::analysis_in(alloc);
    assume_where_clauses(&mut cx2, reads, body.owner)?;
    let mut src = Exact {
        asked: Asked { reads },
        body,
        types,
        exact,
        superset_open: true,
        in_foreign: false,
        first_superset: None,
        open_interiors: Guarded::new(CapVec::new(), alloc),
        remaining: MAX_TYPE_STEPS,
    };
    let goal2 = import_row(row, &mut cx2, &mut src, record, body.owner)?;
    let superset_hint = src.first_superset.unwrap_or(fallback);
    cx2.register(Obligation { goal: goal2, cause: Cause::Body })?;
    cx2.select_all(reads)?;
    let mut saw_unsatisfied = false;
    let mut saw_mismatch = false;
    let mut saw_ambiguous = false;
    while let Some(err) = cx2.next_error() {
        match err.kind {
            FulfillErrorKind::Unsatisfied => saw_unsatisfied = true,
            FulfillErrorKind::Mismatch => saw_mismatch = true,
            FulfillErrorKind::Ambiguous => saw_ambiguous = true,
        }
    }
    if saw_unsatisfied || (saw_mismatch && !saw_ambiguous) {
        return Ok((cx2, goal2));
    }
    if let Some(err) = ambiguous_foreign_witness(row, goal2, &mut cx2, reads, Some(superset_hint), alloc)? {
        return Err(err);
    }
    Err(CheckError::ForeignWitness {
        gap: crate::EXTERNAL_WITNESS_GAP,
        item: superset_hint.0,
        ordinal: Some(superset_hint.1),
        at: row.diag.at,
    }.into())
}

/// Drop any replayed `Unsatisfied` projection finding whose owning trait goal also failed as
/// `Unsatisfied` at the same site with the same arguments, matching
/// `Machine::drop_projections_of_unmet_traits`.
fn drop_implied_projections(
    out: &mut Vec<Diag, Alloc<'_>>,
    fields: &mut CapVec<(Diag, ExprId, PTy)>,
    record: PTys<'_>,
) -> Result<(), StalledError> {
    let len = out.len();
    if len <= 1 {
        return Ok(());
    }
    let alloc = *out.allocator();
    let mut trait_head = LinearGuard::new(
        blaze_hash::cap::Map::<(crate::ids::Range, ItemKey), usize>::new(),
        |v| v.drop_with(alloc),
    );
    let mut trait_entries = crate::scratch_vec::<(crate::ids::List, usize)>(alloc);
    for o in out.iter() {
        if let (
            DiagCode::Unsatisfied,
            Some(Because::Unmet { goal: UnmetGoal::Trait { trait_, args }, .. }),
        ) = (o.code, o.because)
        {
            let idx = trait_entries.len();
            let prev = with alloc = alloc { trait_head.try_insert((o.at, trait_), idx) }
                .map_err(|r| table_alloc(r.why))?.unwrap_or(usize::MAX);
            with alloc = alloc { trait_entries.try_push((args, prev)) }.map_err(|r| table_alloc(r.why))?;
        }
    }
    if trait_entries.is_empty() {
        return Ok(());
    }
    let is_implied = |d: Diag| -> Result<bool, StalledError> {
        if let (
            DiagCode::Unsatisfied,
            Some(Because::Unmet { goal: UnmetGoal::Projection { trait_, args, .. }, .. }),
        ) = (d.code, d.because) {
            if let Some(&head) = trait_head.get(&(d.at, trait_)) {
                let proj_args = record.list(args)?;
                let mut cur = head;
                while cur != usize::MAX {
                    let &(a2, next) = trait_entries.get(cur).ok_or(CheckError::Limit(Limit::Table))?;
                    if record.list(a2)? == proj_args {
                        return Ok(true);
                    }
                    cur = next;
                }
            }
        }
        Ok(false)
    };
    let mut write = 0usize;
    let mut dropped_any = false;
    for read in 0..len {
        let d = *out.get(read).ok_or(CheckError::Limit(Limit::Table))?;
        if is_implied(d)? {
            dropped_any = true;
        } else {
            *out.get_mut(write).ok_or(CheckError::Limit(Limit::Table))? = d;
            write += 1;
        }
    }
    out.truncate(write);
    if dropped_any {
        let mut f_write = 0usize;
        for f_read in 0..fields.len() {
            let entry = *fields.get(f_read).ok_or(CheckError::Limit(Limit::Table))?;
            if !is_implied(entry.0)? {
                *fields.get_mut(f_write).ok_or(CheckError::Limit(Limit::Table))? = entry;
                f_write += 1;
            }
        }
        fields.truncate(f_write);
    }
    Ok(())
}

impl Stalled {
    /// Isolate the stored type responsible for a negative or undecided
    /// structural auto trait. A definitive failure requires a known witness.
    fn unproved_storage<W: World>(
        &self, goal: Goal, types: PTys<'_>, exact: LocalWitnesses<'_, '_>, cx: &mut InferCtx<'_>, reads: &mut Reads<'_, '_, W>,
        kind: FulfillErrorKind,
    ) -> Result<Option<(ExprId, PTy)>, StalledError> {
        let PNode::Future(block, _, stored) = types.node(self.ty)? else { return Ok(None) };
        let Goal::Trait { trait_, args } = goal else { return Ok(None) };
        if cx.list_len(args) != 1 { return Ok(None); }
        let interior = exact.interior(block, stored, self.diag.at)?;
        let PNode::Tuple(list) = types.node(interior)? else { return Ok(None) };
        let TyView::Future(_, _, stored) = cx.view(cx.list_get(args, 0)) else { return Ok(None) };
        let TyView::Tuple(fields) = cx.view(stored) else { return Ok(None) };
        let stored_types = types.list(list)?;
        let field_count = cx.list_len(fields);
        if stored_types.len() != idx(field_count) {
            return Err(StalledError::TableNotExtended { ty: interior });
        }
        for (i, &field) in (0..field_count).zip(stored_types.iter()) {
            let args = cx.mk_list(&[cx.list_get(fields, i)])?;
            let goal = Goal::Trait { trait_, args };
            let matches = if kind == FulfillErrorKind::Ambiguous {
                ambiguous_interior_goal(cx, reads, Obligation { goal, cause: Cause::Body })?
            } else {
                !cx.may_hold(goal, reads)?
            };
            if matches {
                return Ok(Some((block, field)));
            }
        }
        Ok(None)
    }

    /// The row's finding with its why-chain: the solver's walk of `goal` (`TypeCtx::why_chain`,
    /// in `cx`'s assumptions, the futures' interiors the exact ones), each step's goal written
    /// into the chain's table in the owner's terms, appended to its column. The finding as it
    /// is when the solver finds no `No` to explain (an ambiguity, a rule the walk does not
    /// see). A step's goal the table cannot hold (a variable the walk made, this body's
    /// closure) is `None`, as the check's are.
    fn chained<W: World>(
        &self, goal: Goal, cx: &mut InferCtx<'_>, reads: &mut Reads<'_, '_, W>, exact: LocalWitnesses<'_, '_>,
        c: &mut Chains<'_, '_, '_>,
    ) -> Result<Diag, StalledError> {
        let alloc = cx.alloc();
        let mut steps = crate::scratch_vec::<PendingWhyStep>(alloc);
        let Some(leaf) = cx.why_chain(goal, &mut steps, reads, alloc)? else { return Ok(self.diag) };
        let limit = |_| CheckError::Limit(Limit::Steps);
        let start = u32::try_from(c.why.len()).map_err(limit)?;
        let len = u32::try_from(steps.len()).map_err(limit)?;
        start.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
        for step in steps.iter() {
            let goal = match step.goal {
                Some((trait_, args)) => export_list_as(&mut cx.exporter(), args, c.table, Keep::Owner, 0)?
                    .map(|args| UnmetGoal::Trait { trait_, args }),
                None => None,
            };
            let reached = match step.reached {
                WhyReached::CoroutineSlot { coroutine: WhyDef::Expr(block), slot } => WhyReached::CoroutineSlot {
                    coroutine: WhyDef::Expr(block),
                    slot: exact.flow_slot(block, slot, goal, c.table.view())?,
                },
                WhyReached::Root | WhyReached::ImplClause { .. } | WhyReached::Field { .. }
                | WhyReached::AdtArg { .. } | WhyReached::RefTarget | WhyReached::PtrTarget
                | WhyReached::Element | WhyReached::TupleElement { .. } | WhyReached::Capture { .. }
                | WhyReached::CoroutineSlot { coroutine: WhyDef::Of { .. }, .. }
                | WhyReached::Captures { .. } | WhyReached::Interior { .. } | WhyReached::Phantom
                | WhyReached::Hidden { .. } | WhyReached::Other { .. } => step.reached,
            };
            c.why.try_push(WhyStep { goal, reached }).map_err(|r| table_alloc(r.why))?;
        }
        let mut diag = self.diag;
        diag.why = Some(Why { start, len, leaf });
        Ok(diag)
    }
}

/// For a failed `Unsize` / `CoerceUnsized` row (`Pin<Box<{async}>>` to `Pin<Box<dyn Future<..> +
/// Send>>`, filed by rules/coerce_interior.rs `defer_local_unsizing`): the first value a local
/// future of the source stores, on its exact interior, that misses an auto trait the target's
/// objects name. `unproved_storage` asks only a unary auto-trait goal, so such a row's finding
/// named no stored value: tempo's zone_node rpc.rs:1180 was a bare "`Pin<Box<Future>>:
/// CoerceUnsized<..>`" (rule 19: the finding names the thing). `None` when no stored value of
/// a local future is the reason (the `Output` disagrees, or a foreign future's record is).
fn unsize_storage<W: World>(
    row: &Stalled, goal: Goal, body: &BodyView<'_>, types: PTys<'_>, exact: LocalWitnesses<'_, '_>,
    cx: &mut InferCtx<'_>, reads: &mut Reads<'_, '_, W>,
) -> Result<Option<(ExprId, PTy)>, StalledError> using alloc: Alloc<'_> {
    let Goal::Trait { trait_, args } = goal else { return Ok(None) };
    let unsize = reads.lang_item(crate::LangItem::Unsize)?;
    let coerce = reads.lang_item(crate::LangItem::CoerceUnsized)?;
    if (unsize != Some(trait_) && coerce != Some(trait_)) || cx.list_len(args) != 2 {
        return Ok(None);
    }
    // The auto traits of the target's objects, through ADT arguments and pointers (the paths
    // rules/coerce_nested.rs walks to the object).
    let mut autos = crate::scratch_vec::<ItemKey>(alloc);
    let mut work = crate::scratch_vec::<Ty>(alloc);
    work.try_push(cx.list_get(args, 1)).map_err(|r| table_alloc(r.why))?;
    let mut steps = 0u32;
    while let Some(t) = work.pop() {
        steps += 1;
        if steps > 65_536 {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        match cx.view(t) {
            TyView::Dynamic(rows) => {
                for i in 0..cx.list_len(rows) {
                    if let TyView::ExAuto(k) = cx.view(cx.list_get(rows, i)) {
                        autos.try_push(k).map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            TyView::Adt(_, l) => {
                for i in 0..cx.list_len(l) {
                    work.try_push(cx.list_get(l, i)).map_err(|r| table_alloc(r.why))?;
                }
            }
            TyView::Ref(_, p) | TyView::Ptr(_, p) => work.try_push(p).map_err(|r| table_alloc(r.why))?,
            TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_)
            | TyView::Str | TyView::Never | TyView::Tuple(_) | TyView::Record(..) | TyView::Union(_)
            | TyView::OutRef(_) | TyView::Array(..) | TyView::Slice(_) | TyView::Pat(..)
            | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }
            | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(_) | TyView::Alias { .. }
            | TyView::Opaque(..) | TyView::Infer(_) | TyView::Error | TyView::ConstValue { .. }
            | TyView::ConstParam(_) | TyView::ConstInfer(_) | TyView::ExTrait(..)
            | TyView::ExProj { .. } | TyView::ExAuto(_) | TyView::Foreign(_) => {}
        }
    }
    if autos.is_empty() {
        return Ok(None);
    }
    // The local futures of the source, by the record's nodes; another fn's future is its
    // record's, not a value this body stores.
    let mut nodes = crate::scratch_vec::<PTy>(alloc);
    nodes.try_push(row.ty).map_err(|r| table_alloc(r.why))?;
    steps = 0;
    while let Some(t) = nodes.pop() {
        steps += 1;
        if steps > 65_536 {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        match types.node(t)? {
            PNode::Future(block, _, stored) => {
                let interior = exact.interior(block, stored, row.diag.at)?;
                let PNode::Tuple(list) = types.node(interior)? else { continue };
                for &field in types.list(list)?.iter() {
                    let ty = {
                        let mut src = Exact {
                            asked: Asked { reads },
                            body,
                            types,
                            exact,
                            superset_open: true,
                            in_foreign: false,
                            first_superset: None,
                            open_interiors: Guarded::new(CapVec::new(), alloc),
                            remaining: MAX_TYPE_STEPS,
                        };
                        import(cx, &mut src, types, field, &[], 0)?
                    };
                    for &k in autos.iter() {
                        let one = cx.mk_list(&[ty])?;
                        if !cx.may_hold(Goal::Trait { trait_: k, args: one }, reads)? {
                            return Ok(Some((block, field)));
                        }
                    }
                }
            }
            PNode::Opaque(..) | PNode::Coroutine { .. } | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Dynamic(_) => {}
            n @ (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
            | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_)
            | PNode::Pat(..) | PNode::Adt(..) | PNode::Closure { .. } | PNode::Param(_)
            | PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
            | PNode::ConstParam(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(_) | PNode::Foreign(_)) => types.collect_children(n, &mut nodes)?,
        }
    }
    Ok(None)
}

/// Test just this stored value's obligation. The caller may be reporting other
/// errors already. Rolling back restores its obligations and its error cursor.
pub(crate) fn ambiguous_interior_goal<W: World, C: TypeCtx>(
    ty: &mut C, reads: &mut Reads<'_, '_, W>, obligation: Obligation,
) -> Result<bool, Stop> {
    let snapshot = ty.snapshot();
    let mut probe = DropGuard::new((ty, snapshot), |(ty, snap)| ty.rollback_to(snap));
    while probe.0.next_error().is_some() {}
    probe.0.register(obligation)?;
    probe.0.select_all(reads)?;
    while let Some(error) = probe.0.next_error() {
        if error.obligation == obligation && error.kind == FulfillErrorKind::Ambiguous {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The type `<args[0] as trait_<args[1..]>>::name` normalizes to when one impl or bound
/// selects it and decides it with no fresh variable of its own and no failing nested alias
/// (in a probe: nothing stays bound), matching `Machine::projection_found`.
fn projection_found<W: World>(
    cx: &mut InferCtx<'_>,
    reads: &mut Reads<'_, '_, W>,
    trait_: ItemKey,
    args: TyList,
    name: Name,
) -> Result<Option<Ty>, Stop> using alloc: Alloc<'_> {
    let snapshot = cx.snapshot();
    let mut probe = DropGuard::new((cx, snapshot), |(cx, snap)| cx.rollback_to(snap));
    let mark = probe.0.var_mark();
    let Some(crate::ty::Normalized::Certain(value)) = probe.0.normalize(trait_, args, name, reads)? else {
        return Ok(None);
    };
    let value = probe.0.resolve(value)?;
    let one = probe.0.mk_list(&[value])?;
    if probe.0.list_has_infer_since(one, mark) {
        return Ok(None);
    }
    if probe.0.ty_flags(value).has(crate::ty::TyFlags::HAS_ALIAS) {
        // Verify every nested projection inside `value` (e.g. `Result<<F as Ext>::Output, ()>`)
        // also normalizes cleanly; otherwise the failure is an unmet nested trait bound (E0277),
        // not a type mismatch (E0271).
        let mut work = crate::scratch_vec::<Ty>(alloc);
        let mut seen = LinearGuard::new(blaze_hash::cap::Set::<Ty>::new(), |v| v.drop_with(alloc));
        work.try_push(value).map_err(|r| table_alloc(r.why))?;
        let mut steps = 0u32;
        while let Some(t) = work.pop() {
            let t = probe.0.shallow_resolve(t);
            if !seen.try_insert(t).map_err(|r| table_alloc(r.why))? {
                continue;
            }
            steps += 1;
            if steps > 65_536 {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if !probe.0.ty_flags(t).has(crate::ty::TyFlags::HAS_ALIAS) {
                continue;
            }
            match probe.0.view(t) {
                TyView::Alias { trait_: at, name: an, args: aa } => {
                    let Some(crate::ty::Normalized::Certain(inner)) = probe.0.normalize(at, aa, an, reads)? else {
                        return Ok(None);
                    };
                    let inner = probe.0.resolve(inner)?;
                    if inner == t {
                        if !probe.0.may_hold(Goal::Trait { trait_: at, args: aa }, reads)? {
                            return Ok(None);
                        }
                        // An opaque whose own item bounds declare `<Opaque as at>::an = ...` only
                        // falls back to rigid when that defining bound failed to evaluate (e.g. an
                        // inner `!Send` bound). Any other unchanged alias whose trait goal holds
                        // (including composite self types like `<&T as Ext>::Out` from an owner
                        // where-clause) is genuinely rigid and can definitively mismatch (E0271).
                        // Either way the goal already failed (`saw_mismatch` at the caller): this
                        // chooses only which code reports it (E0271 or E0277), never a pass.
                        if probe.0.list_len(aa) > 0 {
                            let head = probe.0.list_get(aa, 0);
                            let head = probe.0.shallow_resolve(head);
                            if let TyView::Opaque(k, _) = probe.0.view(head) {
                                if reads.predicates(k)?.clauses.iter().any(|c| {
                                    matches!(c, PClause::Projection { trait_, name, .. } if *trait_ == at && *name == an)
                                }) {
                                    return Ok(None);
                                }
                            }
                        }
                        continue;
                    }
                    let list = probe.0.mk_list(&[inner])?;
                    if probe.0.list_has_infer_since(list, mark) {
                        return Ok(None);
                    }
                    work.try_push(inner).map_err(|r| table_alloc(r.why))?;
                }
                TyView::Tuple(l)
                | TyView::Record(_, l)
                | TyView::Union(l)
                | TyView::Adt(_, l)
                | TyView::FnDef(_, l)
                | TyView::FnPtr(l, _)
                | TyView::Opaque(_, l)
                | TyView::Dynamic(l)
                | TyView::ExTrait(_, l)
                | TyView::ExProj { args_term: l, .. }
                | TyView::ClosureOf { args: l, .. } => {
                    for i in 0..probe.0.list_len(l) {
                        work.try_push(probe.0.list_get(l, i)).map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::CoroutineOf { args: l, output, interior, .. } => {
                    work.try_push(output).map_err(|r| table_alloc(r.why))?;
                    work.try_push(interior).map_err(|r| table_alloc(r.why))?;
                    for i in 0..probe.0.list_len(l) {
                        work.try_push(probe.0.list_get(l, i)).map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Ref(_, c)
                | TyView::Ptr(_, c)
                | TyView::Slice(c)
                | TyView::Closure(_, c)
                | TyView::ConstValue { ty: c, .. } => work.try_push(c).map_err(|r| table_alloc(r.why))?,
                TyView::Future(_, a, b) | TyView::Array(a, b) => {
                    work.try_push(a).map_err(|r| table_alloc(r.why))?;
                    work.try_push(b).map_err(|r| table_alloc(r.why))?;
                }
                TyView::Pat(b, l) => {
                    work.try_push(b).map_err(|r| table_alloc(r.why))?;
                    for i in 0..probe.0.list_len(l) {
                        work.try_push(probe.0.list_get(l, i)).map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::OutRef(_) | TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_)
                | TyView::Str | TyView::Never | TyView::Param(_) | TyView::Infer(_) | TyView::Error
                | TyView::ConstParam(_) | TyView::ConstInfer(_) | TyView::ExAuto(_) | TyView::Foreign(_) => {}
            }
        }
    }
    Ok(Some(value))
}

/// The owner's where-clauses as assumptions of `cx`, as the check's `start_body` makes them:
/// each clause's types imported with the owner's parameters left as parameters.
fn assume_where_clauses<W: World>(cx: &mut InferCtx<'_>, reads: &mut Reads<'_, '_, W>, owner: ItemKey) -> Result<(), StalledError> {
    let preds = reads.predicates(owner)?;
    for clause in preds.clauses {
        let goal = match *clause {
            PClause::Trait { trait_, args } => Goal::Trait { trait_, args: import_list(cx, &mut NoClosures, preds.types, args, &[], 0)? },
            PClause::Projection { trait_, args, name, term } => Goal::Projection {
                trait_,
                args: import_list(cx, &mut NoClosures, preds.types, args, &[], 0)?,
                name,
                term: import(cx, &mut NoClosures, preds.types, term, &[], 0)?,
            },
            PClause::Const { cond, args } => Goal::ConstHolds { cond, args: import_list(cx, &mut NoClosures, preds.types, args, &[], 0)? },
            PClause::ForFields { container, trait_, args } => Goal::ForFields {
                container: import(cx, &mut NoClosures, preds.types, container, &[], 0)?,
                trait_,
                args: import_list(cx, &mut NoClosures, preds.types, args, &[], 0)?,
            },
            // Outlives clauses are the borrow checker's (D148); the checker takes them as true.
            PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } | PClause::RowLacks { .. } => continue,
        };
        cx.assume(goal)?;
    }
    Ok(())
}

/// Both selection and its diagnostic must inspect the same state. The type
/// table from flow extends the checked table, so both answers are handles in it.
#[derive(Clone, Copy)]
struct LocalWitnesses<'s, 'c> {
    checked: &'s Checked<'c>,
    flow: &'s [(ExprId, PTy)],
}

impl LocalWitnesses<'_, '_> {
    fn interior(self, block: ExprId, stored: PTy, at: crate::ids::Range) -> Result<PTy, StalledError> {
        match self.checked.coroutine_witness(block) {
            Some(crate::CoroutineWitness::Complete) => Ok(stored),
            Some(crate::CoroutineWitness::NeedsSavedLocals) => self.flow.iter()
                .find_map(|&(e, p)| (e == block).then_some(p)).ok_or(StalledError::NoExactInterior { block }),
            Some(crate::CoroutineWitness::NeedsCapturePlaces) => Err(CheckError::FutureWitness {
                reason: "the coroutine witness needs the types and borrow modes of its captured places", at,
            }.into()),
            None => Err(StalledError::NoExactInterior { block }),
        }
    }

    /// Slot `slot` of block `block`'s interior as the decision walked it ([`Self::interior`]),
    /// numbered as the caller's exact tuple for the block (`flow`: its stored values' types,
    /// sorted and deduplicated, front2 stalled_goals.rs `storage_tuple`). The same slot where
    /// the walked interior IS that tuple (`NeedsSavedLocals`), or where the caller passed none
    /// for the block (no tuple of its to number). A `Complete` block's walked interior is the
    /// record's tuple, ordered by the check's own type handles: its slot is renumbered by its
    /// type (the step's goal's self type, `goal_types` its table), refused when that type is
    /// no element of the caller's tuple or the goal was not written.
    fn flow_slot(self, block: ExprId, slot: u32, goal: Option<UnmetGoal>, goal_types: PTys<'_>) -> Result<u32, StalledError> {
        if self.checked.coroutine_witness(block) == Some(crate::CoroutineWitness::NeedsSavedLocals) {
            return Ok(slot);
        }
        let Some(&(_, flow)) = self.flow.iter().find(|&&(e, _)| e == block) else { return Ok(slot) };
        let unheld = || StalledError::Check(CheckError::Malformed(Malformed::WhySlotUnheld { block, slot }));
        let Some(UnmetGoal::Trait { args, .. }) = goal else { return Err(unheld()) };
        let Some(&self_ty) = goal_types.list(args)?.first() else { return Err(unheld()) };
        let PNode::Tuple(list) = goal_types.node(flow)? else { return Err(unheld()) };
        match goal_types.list(list)?.iter().position(|&t| t == self_ty) {
            Some(i) => u32::try_from(i).map_err(|_: core::num::TryFromIntError| CheckError::Limit(Limit::Steps).into()),
            None => Err(unheld()),
        }
    }
}

/// The import source of a stalled type: a future of this body takes its exact interior; a
/// closure of this body its signature from the record; anything else is asked of the world.
struct Exact<'s, 'r, 'w, 'a, 'b, 'c, 'p, 'o, W: World> {
    asked: Asked<'r, 'w, 'a, W>,
    body: &'s BodyView<'b>,
    types: PTys<'p>,
    exact: LocalWitnesses<'s, 'c>,
    /// When true, import every foreign `Superset` coroutine with a fresh open interior variable
    /// instead of its provisional superset tuple so the solver leaves its auto traits `Ambiguous`.
    superset_open: bool,
    /// True while importing the output or interior of a foreign coroutine record, so nested
    /// `PNode::Future`/`PNode::Closure` cannot accidentally match this body's own locals.
    in_foreign: bool,
    /// First foreign `Superset` coroutine imported during this pass, if any.
    first_superset: Option<(ItemKey, u32)>,
    /// Memoized open interior variables per `(owner, ordinal, args)` when `superset_open` is true,
    /// so repeated occurrences of the same foreign `Superset` coroutine unify identically.
    open_interiors: Guarded<'o, CapVec<((ItemKey, u32, TyList), Ty)>>,
    /// Shared across nested imports, which each have a fresh local worklist.
    remaining: usize,
}

impl<W: World> ClosureSource for Exact<'_, '_, '_, '_, '_, '_, '_, '_, W> {
    type Error = StalledError;

    fn closure_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, StalledError> {
        self.remaining = self.remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        if self.in_foreign || owner != self.body.owner {
            let Some((facts, env)) = self.asked.reads.closure(owner, ordinal)? else {
                return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(Question::Closure(owner, ordinal))).into());
            };
            let mut subst = crate::scratch_vec::<Ty>(cx.alloc());
            with alloc = cx.alloc() {
                subst.try_extend_from_iter((0..cx.list_len(args)).map(|i| cx.list_get(args, i))).map_err(table_alloc)?;
            }
            let prev_foreign = self.in_foreign;
            self.in_foreign = true;
            let sig = import(cx, self, facts.types, facts.sig, &subst, depth);
            let env = match sig {
                Ok(_) => env.map(|p| import(cx, self, facts.types, p, &subst, depth)).transpose(),
                Err(e) => Err(e),
            };
            self.in_foreign = prev_foreign;
            let sig = sig?;
            let env = env?;
            return Ok(cx.imported_closure(owner, ordinal, args, sig, facts.kind, env)?);
        }
        // The `ordinal`-th closure expression of this body (rules/writeback.rs
        // `closure_ordinal`), and its row of `Checked::closures`.
        let mut seen = 0u32;
        let mut at: Option<ExprId> = None;
        for (i, x) in self.body.exprs.iter().enumerate() {
            if matches!(x, Expr::Closure { .. }) {
                if seen == ordinal {
                    at = Some(ExprId(crate::table_index(i)?));
                    break;
                }
                seen += 1;
            }
        }
        let refused = CheckError::Malformed(crate::error::Malformed::BodyTypeInRecord(Question::Closure(owner, ordinal)));
        let Some(e) = at else { return Err(refused.into()) };
        let checked = self.exact.checked;
        let rows = checked.closures.column::<0>();
        let Some(row) = rows.iter().position(|&c| c == e) else { return Err(refused.into()) };
        let kind = *checked.closures.column::<1>().get(row).ok_or(refused)?;
        let sig = *checked.closures.column::<2>().get(row).ok_or(refused)?;
        let env = *checked.closures.column::<3>().get(row).ok_or(refused)?;
        let mut subst = crate::scratch_vec::<Ty>(cx.alloc());
        with alloc = cx.alloc() {
            subst.try_extend_from_iter((0..cx.list_len(args)).map(|i| cx.list_get(args, i))).map_err(table_alloc)?;
        }
        // An async closure's result is itself a future of this body.
        let record = checked.types.view();
        let sig = import(cx, self, record, sig, &subst, depth)?;
        let upvars = env.map(|p| import(cx, self, record, p, &subst, depth)).transpose()?;
        Ok(cx.imported_closure(owner, ordinal, args, sig, kind, upvars)?)
    }

    fn future_of(&mut self, cx: &mut InferCtxIn<'_, '_>, types: PTys<'_>, e: ExprId, output: PTy, stored: PTy, subst: &[Ty], depth: u32) -> Result<Ty, StalledError> {
        self.remaining = self.remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        if self.in_foreign {
            return self.asked.future_of(cx, types, e, output, stored, subst, depth).map_err(Into::into);
        }
        let interior = self.exact.interior(e, stored, self.body.expr_range(e))?;
        let o = import(cx, self, types, output, subst, depth)?;
        let interior_types = self.types;
        let i = import(cx, self, interior_types, interior, subst, depth)?;
        Ok(cx.mk(TyView::Future(e, o, i))?)
    }

    /// Another fn's future held in this body's exact interior (`c.resolve().await` stores
    /// `resolve`'s future). Its record may be only its check's superset
    /// ([`crate::InteriorIs::Superset`]: its own flow was refused); Pass 1 imports that record
    /// as it is so a `Yes` over a superset holds immediately, while `verify_without_superset`
    /// re-imports it with an open interior variable (`superset_open = true`) so any `No` that
    /// depended on provisional superset state turns into `EXTERNAL_WITNESS_GAP`. Nested
    /// coroutines inside it flow through this same `coroutine_of` (with `in_foreign = true` so
    /// foreign records never consult this body's own locals). The record is read through `Reads`,
    /// so its digest, superset tag included, is in this body's read list (rule 21).
    fn coroutine_of(&mut self, cx: &mut InferCtxIn<'_, '_>, owner: ItemKey, ordinal: u32, args: crate::ty::TyList, depth: u32) -> Result<Ty, StalledError> {
        self.remaining = self.remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
        let q = Question::Coroutine(owner, ordinal);
        let facts = self.asked.reads.coroutine_record(owner, ordinal)?.ok_or(CheckError::Malformed(Malformed::NoRecord(q)))?;
        if facts.is == crate::InteriorIs::Superset && self.first_superset.is_none() {
            self.first_superset = Some((owner, ordinal));
        }
        let mut subst = crate::scratch_vec::<Ty>(cx.alloc());
        with alloc = cx.alloc() {
            subst.try_extend_from_iter((0..cx.list_len(args)).map(|i| cx.list_get(args, i))).map_err(table_alloc)?;
        }
        let nested = |e: StalledError| -> StalledError {
            match e {
                StalledError::Check(CheckError::Malformed(Malformed::FutureOutsideOwner { block, reader })) => {
                    CheckError::Malformed(Malformed::NestedFutureIdentity { owner, ordinal, block, reader }).into()
                }
                other => other,
            }
        };
        let prev_foreign = self.in_foreign;
        self.in_foreign = true;
        let output = import(cx, self, facts.types, facts.output, &subst, depth);
        let interior = match output {
            Ok(_) if self.superset_open && facts.is == crate::InteriorIs::Superset => {
                if let Some(&(_, v)) = self.open_interiors.iter().find(|&&(k, _)| k == (owner, ordinal, args)) {
                    Ok(v)
                } else {
                    match cx.fresh(crate::ty::VarKind::Ty) {
                        Ok(v) => {
                            with alloc = cx.alloc() {
                                self.open_interiors.value_mut().try_push(((owner, ordinal, args), v))
                            }.map(|()| v).map_err(|r| StalledError::Check(table_alloc(r.why)))
                        }
                        Err(e) => Err(StalledError::Check(e.into())),
                    }
                }
            }
            Ok(_) => import(cx, self, facts.types, facts.interior, &subst, depth),
            Err(e) => Err(e),
        };
        self.in_foreign = prev_foreign;
        let output = output.map_err(nested)?;
        let interior = interior.map_err(nested)?;
        Ok(cx.imported_coroutine(owner, ordinal, args, output, interior)?)
    }
}
