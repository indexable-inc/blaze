//! The move and borrow check of one of the program's own bodies, for `blaze check`'s BORROWS
//! stage (docs/plan/design/flow.md): the body type checked by [`ProjectWorld::check`]'s
//! path, its `Checked` record lowered to the flow form (crates/blaze-borrow/src/lower), then the
//! move check and the two loans tiers (crates/blaze-flow `check`: tier two only for a body
//! tier one cannot accept). One [`BorrowVerdict`] per body: its findings, each with a code and
//! an item-relative range (rule 71: relative to the start of the text the body was lowered
//! from, as [`super::project::BodyDiagnostic`]'s are), or the one reason it was NOT checked
//! (never a clean verdict for a body that was not lowered and checked to its end).
//!
//! The facts the type checker's record does not hold (which ADTs are `Copy`, which implement
//! `Drop`, which declare lifetimes, each callee's signature and its lifetime part) are gathered
//! here, ONE home: [`gather_facts`], which the census (tests/flow_census.rs) calls too.
//!
//! Borrow checking runs under `OneRule` (`blaze-borrow` + `RegionSlots`) and its findings are
//! errors (`blaze-cli body_types.rs` `BORROWS_ARE_ERRORS = true`); any body whose borrows cannot
//! be lowered whole files a refusal (`BORROWS_NOT_CHECKED`) so `check` reports it honestly.

use blaze_borrow::lower::{CallLacks, Refusal};
use blaze_flow::loans::{Access, conflicts, for_each_access};
use blaze_flow::{BorrowFinding, BorrowKind, Flow, Loan, MoveFindingKind, MoveOut, Point, StmtKind, Value};
use blaze_hash::cap::{Map, Set};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Arc};
use crate::guarded::SharedVec;
use blaze_typeck as tc;
use blaze_typeck::borrow_air::{
    AdtFacts, CalleeFacts, Facts, FieldLead, FieldRegion, NoRegions, RegionFacts, ShapeRefusal, SigLife,
};
use core::alloc::Allocator;
use core::fmt::Write as _;

use crate::guarded::{Covariant, ExtendScratch, dedup_sorted};

use super::body::Body;
use super::borrow_reads::{AdtAnswer, HeadAnswer, adt_read, assoc_copy_read, clauses_read, copy_supertrait_read, file_borrow_reads, head_read, impl_read};
use super::check::{Records, answer_impls, eval_len};
use super::reads::Read;
use super::borrows_nested::{
    ClosureEnvUse, FlowOf, NestedFacts, Requirements, classify_closure_env_use, env_escapes_closure, flow_of,
    nested_inner_first, nested_range,
    next_nested, prepare_closure_env, propagate_nested_requirement,
};
use super::stalled_goals::{AsyncInteriors, Decision, Stalls, decide_stalled_goals};
use super::borrows_unmade::{AdtUnmade, HeadClass};
use super::heads::{Want, member_fn_want};
use super::index::Index;
use super::keys::{Origin, checker_of};
use super::project::{BodyRef, BodyVerdict, MOST_LENS, ProjectWorld};
use super::project_records::BodySource;
use super::source::NamesSource;
use super::tables::view::BodyHeadFacts;

/// The facts a callee's generic shape is counted by (D148: the same as its signature column's):
/// each declared count from the names (`HeadsArity`), an opaque's captures from its head record
/// (`RegionFacts::opaque_captures`, head_record.rs `RegionReader`), as the column was laid.
/// Never the in-process maps for an opaque: they hold only heads made in this process, so a
/// callee whose head came from its record was `CountUnknown(OpaqueCaptures)` (tempo's 102).
struct ShapeArity<'a, H: super::types::Heads + ?Sized, S, R: RegionFacts + ?Sized> {
    declared: super::types::HeadsArity<'a, H, S>,
    regions: &'a R,
}

impl<'n, H: super::types::Heads + ?Sized, S: NamesSource<'n>, R: RegionFacts + ?Sized> tc::regions::Arity for ShapeArity<'_, H, S, R> {
    fn adt_lifetimes(&self, adt: tc::ItemKey) -> tc::regions::Count {
        tc::regions::Arity::adt_lifetimes(&self.declared, adt)
    }
    fn opaque_captures(&self, opaque: tc::ItemKey) -> tc::regions::Count {
        self.regions.opaque_captures(opaque).map_or(tc::regions::Count::NotKnown, tc::regions::Count::Known)
    }
    fn alias_lifetimes(&self, trait_: tc::ItemKey, name: tc::Name) -> tc::regions::Count {
        tc::regions::Arity::alias_lifetimes(&self.declared, trait_, name)
    }
    fn trait_lifetimes(&self, trait_: tc::ItemKey) -> tc::regions::Count {
        tc::regions::Arity::trait_lifetimes(&self.declared, trait_)
    }
}

/// Each head's trait bounds with lifetime arguments (piece RB8).
#[path = "borrows_ties.rs"]
mod ties;

/// Each field's regions from its head record's field column (D148), and each `Copy` impl's
/// demands of the ADT's arguments (lane B11).
#[path = "borrow_fields.rs"]
mod fields;
pub(crate) use fields::{NO_ROW, declared_lifetimes, freeze_field_regions};

/// The linearity check (linear.md, errors-must-be-handled.md phase 2) of each body.
#[path = "borrow_linear.rs"]
mod linear;

/// Original uncached worklist, retained as an independent equivalence oracle.
#[cfg(test)]
#[path = "view_infer.rs"]
mod view_infer;

/// The region projection of an ADT's head. A body holds a share of these immutable
/// columns, so reading a field never copies the other fields' regions into its frame.
pub type AdtFieldRegions = Arc<FieldRegions, Alloc<'static>>;
pub struct FieldRegions {
    pub at: Covariant<'static, Vec<(u32, u32)>>,
    pub list: Covariant<'static, Vec<FieldRegion>>,
}

impl FieldRegions {
    pub(crate) fn new(at: Covariant<'static, Vec<(u32, u32)>>, list: Covariant<'static, Vec<FieldRegion>>, alloc: Alloc<'static>) -> AdtFieldRegions {
        Arc::new_in(FieldRegions { at, list }, alloc)
    }

    fn field(&self, index: usize) -> Option<&[FieldRegion]> {
        let &(start, len) = self.at.as_slice().get(index)?;
        if (start, len) == NO_ROW {
            return None;
        }
        self.list.as_slice().get(usize::try_from(start).ok()?..)?.get(..usize::try_from(len).ok()?)
    }
}

struct RegionFields {
    first_variant: usize,
    variant_count: usize,
    first_field: usize,
    regions: AdtFieldRegions,
    /// Per-body slice `(start, len)` into `BorrowFacts::suppressed_field_regions` naming field
    /// indices whose `PNode::Alias` may normalize in this body and must return `None` from
    /// `Facts::field_regions`.
    suppressed: Option<(u32, u32)>,
}

/// One finding of the move or borrow check: its code (rustc's error code where one names the
/// same rule, else a word), what it says, and its item-relative range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BorrowDiagnostic {
    pub start: u32,
    pub end: u32,
    pub code: &'static str,
    pub text: &'static str,
    /// An `Invalidated` finding's borrow: the item-relative range of the statement that took
    /// it (blaze-flow `LoanParts::issued`, rule 71); `None` for any other finding.
    pub borrowed: Option<(u32, u32)>,
    /// What keeps that loan live at the conflict (blaze-flow `LoanParts::kept`); `None` for any
    /// other finding.
    pub kept: Option<KeptAt>,
}

/// What keeps a loan live where it is invalidated (blaze-flow `Kept`), its range item-relative.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum KeptAt {
    /// The later use: rustc's "borrow later used here".
    Use { start: u32, end: u32 },
    /// A lifetime of the signature holds the loan: it must outlive the call.
    Signature,
    /// None was found, or the finding had no parts row: blaze-flow's liveness invariant broke.
    /// Named in the note, never dropped (rule 3).
    Unfound,
}

/// Why a body's type check gave no record to lower: the borrow check runs over a body whose
/// types were checked clean (the Reference's rules for moves and borrows are stated over typed
/// places), so such a body is NOT checked for borrows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Untyped {
    /// The body has type errors.
    TypeErrors,
    /// Its type check stopped (a refusal, a gap): `BodyVerdict::refused` or `gaps` says why.
    TypesNotChecked,
}

/// Why a body was not checked for moves and borrows: each a refusal, never a pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowRefused {
    /// Its types were not checked clean.
    Untyped(Untyped),
    /// A fact the lowering needs about an ADT is not known: whether it is `Copy` (an unknown
    /// taken as not `Copy` makes false move findings) or implements `Drop` (an unknown taken
    /// as no `Drop` would accept a move out of such a type's field): the ADT's checker key and
    /// which trait, the ADT's library item when its key begins one, and why the selection gave
    /// no answer (the refused candidate impl, by key and crate, for a gap).
    FactUnknown { adt: tc::ItemKey, item: Option<blaze_id::ItemKey>, fact: &'static str, why: ImplsUnknown },
    /// A fact the gathering reads could not be read (a head the store could not make, a node of
    /// the type table, a head's region facts, a nested ADT's `Copy` or `Drop` answer, a walk
    /// past its bound): the first such, by what and where ([`FactUnread`]). Never checked under
    /// the default the reading left behind (rule 3: before, each was taken as "not Copy", "no
    /// clause", "needs drop" or "no head", accepting or refusing the body on a guess).
    FactUnread(FactUnread),
    /// The body's types over the store's table could not be viewed.
    TypeTable(tc::CheckError),
    /// The lowering refused a form, by name, at an item-relative range.
    Lower(Refusal),
    /// A finding that reads regions, in a body one of whose flows the lowering related at some
    /// step by a relation stricter than Rust's (blaze-borrow `Lowered::coarse`: the first
    /// such step's form and item-relative range, `CallGenericUnaligned`, `AwaitValueUnrelated`
    /// or `ProjectionUnbound`): the finding may be the relation's artifact, so the body's
    /// borrows are not checked, by that step's name. A body clean under it stands checked;
    /// move findings read no region and are kept (`check_borrows`).
    Stricter(Refusal),
    /// A check went past its stated bound (rule 18): a bug of the checker, named.
    Bound(blaze_flow::Bound<tc::ItemKey>),
    /// A closure's or async block's body needs a lifetime relation among its captures,
    /// parameters and result that its owner would have to prove and that is no requirement on
    /// the closure's or future's value's own regions (one that is becomes the owner's to prove:
    /// borrows_nested.rs `Requirements`, closures and async blocks alike; one that names a
    /// closure's parameter or result, an async block's output or a closure's environment
    /// reference is this): at the item-relative range of the first.
    NestedOutlives { from: Option<blaze_typeck::borrow_air::External>, into: Option<blaze_typeck::borrow_air::External>, start: u32, end: u32 },
    /// The lowering refused an ADT it has no facts for (`Form::UnknownAdt`, at the
    /// item-relative `start..end`) because the store could not make the ADT's row: the first
    /// such ADT of the body by checker key, why its row was not made, and how many others of
    /// the body were not made either (borrows_unmade.rs).
    AdtNotMade { adt: tc::ItemKey, why: AdtUnmade, others: u32, start: u32, end: u32 },
    /// The linearity check (blaze-borrow linear.rs) asked about ADT `adt` where it met it
    /// (`at`: an expression's, pattern's or statement's range, or a local's place rows), and
    /// the summaries borrow_linear.rs gathered for the body hold no answer for it: a bug of
    /// the asking or the gathering (each gathered ADT is made or the body is refused before
    /// the check runs), named by the ADT's path (`path`, rule 19: the key alone names nothing
    /// to a reader and is elided from notes) and where. Never taken as unmarked.
    LinearUngathered { adt: tc::ItemKey, path: Words, at: blaze_borrow::lower::linear::MetAt },
    /// The lowering refused a call of `callee` (or the body of `callee` itself), with an
    /// argument or the result carrying a lifetime, at the item-relative `start..end`, because
    /// its head regions were not read from its head record (`Form::RegionsUnread`, D148): the
    /// callee by checker key and library item, its head's first words, and why (`NoHead`: no
    /// head record holds them; `HeadRefused`: the head was refused, its own error reported
    /// there; `RecordForm`: a record of another form, rebuilt). Never checked under a guess.
    /// `gap`: when this store made the callee's head (the body's own fn, or a callee made
    /// here), the making store's detail of the refusal (heads.rs `RegionGap::say`: for E0107
    /// the path, its declared and its written lifetime counts); empty for a head read from
    /// another store's record, whose answer is its kind alone (`why`) beside `head`.
    /// `unlaid`: the refusal's typed kind as this store filed it (made here, or read from the
    /// callee's frozen head, form 12: the same in every store), whose class is printed first
    /// (`[NotLaid/ProjectionBoundElsewhere/Output]`); `None` when the head was not filed whole.
    RegionsUnread {
        callee: tc::ItemKey,
        item: Option<blaze_id::ItemKey>,
        head: Words,
        why: tc::region_facts::UnreadWhy,
        unlaid: Option<super::head_record::Unlaid>,
        gap: Words,
        start: u32,
        end: u32,
    },
    /// The lowering refused a call of `callee`, whose head writes lifetimes and whose lifetime
    /// part WAS read, at the item-relative `start..end`, because the call could not be related
    /// through that signature (`Form::CallWritesLifetimes`):
    /// `lacks` says what (`Shape`: the head's generic shape was not read, `shape_why` says at
    /// which input or output and why; `Bounds`: its declared bounds were not filed;
    /// `Unaligned`: the call's types did not line up with the instantiated head, its `Misfit`
    /// says where), with the callee by checker key and library item and its head's first words
    /// (rule 19).
    CallUnrelated {
        callee: tc::ItemKey,
        item: Option<blaze_id::ItemKey>,
        head: Words,
        lacks: CallLacks,
        shape_why: Option<ShapeRefusal>,
        start: u32,
        end: u32,
    },
}

impl BorrowRefused {
    /// The refusal's class, for a table or a note.
    pub fn text(&self) -> &'static str {
        match self {
            BorrowRefused::Untyped(Untyped::TypeErrors) => "the body has type errors",
            BorrowRefused::Untyped(Untyped::TypesNotChecked) => "the body's types were not checked",
            BorrowRefused::FactUnknown { .. } => "a trait fact of an ADT is not known",
            BorrowRefused::FactUnread(_) => "a fact the borrow check reads could not be read",
            BorrowRefused::TypeTable(_) => "the body's type table could not be read",
            BorrowRefused::Lower(_) => "the flow lowering refused a form",
            BorrowRefused::Stricter(_) => "a borrow finding under a relation stricter than Rust's, which may be the relation's own",
            BorrowRefused::Bound(_) => "the check went past its bound",
            BorrowRefused::NestedOutlives { .. } => {
                "a closure or async block needs a lifetime relation its owner must prove that is no requirement on the closure value's regions"
            }
            BorrowRefused::AdtNotMade { .. } => "an ADT the body moves or drops could not be made from the records",
            BorrowRefused::LinearUngathered { .. } => "the linearity check asked about an ADT its gathered summaries hold no answer for",
            BorrowRefused::RegionsUnread { .. } => "a callee's head regions were not read",
            BorrowRefused::CallUnrelated { .. } => "the call could not be related through the callee's signature",
        }
    }

    /// The item-relative range the refusal is about: the refused form's, else none.
    pub fn range(&self) -> Option<(u32, u32)> {
        match self {
            BorrowRefused::Lower(r) | BorrowRefused::Stricter(r) => Some((r.range.start, r.range.end)),
            BorrowRefused::NestedOutlives { start, end, .. } => Some((*start, *end)),
            BorrowRefused::AdtNotMade { start, end, .. } => Some((*start, *end)),
            BorrowRefused::LinearUngathered { at: blaze_borrow::lower::linear::MetAt::Range { lo, hi }, .. } => Some((*lo, *hi)),
            BorrowRefused::RegionsUnread { start, end, .. } => Some((*start, *end)),
            BorrowRefused::CallUnrelated { start, end, .. } => Some((*start, *end)),
            BorrowRefused::LinearUngathered { at: blaze_borrow::lower::linear::MetAt::Row { .. }, .. }
            | BorrowRefused::Untyped(_) | BorrowRefused::FactUnknown { .. } | BorrowRefused::FactUnread(_)
            | BorrowRefused::TypeTable(_) | BorrowRefused::Bound(_) => None,
        }
    }
}

impl core::fmt::Display for BorrowRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::RegionsUnread { why, unlaid, gap, .. } => {
                use tc::region_facts::UnreadWhy;
                match (why, unlaid) {
                    (UnreadWhy::NoHead, _) => f.write_str("[NoHead] ")?,
                    (UnreadWhy::HeadRefused, _) => f.write_str("[HeadRefused] ")?,
                    (UnreadWhy::RecordForm { found }, _) => write!(f, "[RecordForm/{found}] ")?,
                    // The typed class first and short (blaze-cli `first_refusal_class` keeps
                    // up to the first `] `), then the cause in Rust's words and its part.
                    (UnreadWhy::Refused { what }, Some(u)) => {
                        f.write_str("[")?;
                        u.class(&mut *f)?;
                        use super::head_record::Unlaid;
                        match u {
                            Unlaid::NotLaid { part, .. } => write!(f, "] {what}, in {part}. ")?,
                            Unlaid::Counts | Unlaid::NoContainer | Unlaid::Undeclared | Unlaid::LifetimeArgs
                            | Unlaid::ObjectDefault | Unlaid::NoType | Unlaid::Form | Unlaid::Columns
                            | Unlaid::NotMade | Unlaid::Disagree => write!(f, "] {what}. ")?,
                        }
                    }
                    (UnreadWhy::Refused { what }, None) => write!(f, "[Refused: {what}] ")?,
                }
                // The making store's detail, when this store made the head (rule 19).
                if !gap.as_str().is_empty() {
                    write!(f, "[{}] ", gap.as_str())?;
                }
            }
            Self::CallUnrelated { lacks, shape_why, .. } => write!(f, "[{}] ", call_relation_reason(*lacks, *shape_why))?,
            // The unread fact's class first: what the "refused by cause" line counts by.
            Self::FactUnread(u) => write!(f, "[{}] ", u.class())?,
            // The class first, then the ADT by path and where it was met (rule 19).
            Self::LinearUngathered { path, at, .. } => {
                use blaze_borrow::lower::linear::MetAt;
                write!(f, "[LinearUngathered] `{}` ", path.as_str())?;
                match at {
                    MetAt::Range { lo, hi } => write!(f, "met at {lo}..{hi}; ")?,
                    MetAt::Row { local } => write!(f, "met laying out the rows of local {local}; ")?,
                }
            }
            // The stricter step by form and reason, first: the class the refusals are counted by.
            Self::Stricter(r) => {
                if let Some((form, why)) = stricter_reason(r.form) {
                    write!(f, "[{form}/{why}] ")?;
                }
            }
            Self::NestedOutlives { from, into, .. } => {
                use blaze_typeck::borrow_air::External;
                let endpoint = |end| match end {
                    Some(External::Sig) => "External::Sig",
                    Some(External::SigOwner(_)) => "External::SigOwner",
                    Some(External::Late) => "External::Late",
                    Some(External::Env) => "External::Env",
                    Some(External::Capture(_)) => "capture",
                    Some(External::Static) => "'static",
                    Some(External::OwnerParam(_)) => "owner param",
                    Some(External::Param(_)) => "type param",
                    Some(External::DynPlaceholder(_)) => "dyn placeholder",
                    None => "hidden",
                };
                write!(f, "[{} -> {}] ", endpoint(*from), endpoint(*into))?;
            }
            // A closure's refusal by its condition, first: the class the refusals are counted
            // by (each condition a different fix).
            Self::Lower(r) => {
                if let blaze_borrow::lower::Form::Closure { why } = r.form {
                    write!(f, "[Closure/{why:?}] ")?;
                }
            }
            Self::Untyped(_) | Self::FactUnknown { .. } | Self::TypeTable(_) | Self::Bound(_)
            | Self::AdtNotMade { .. } => {}
        }
        write!(f, "{}: {self:?}", self.text())
    }
}

fn call_relation_reason(lacks: CallLacks, shape: Option<ShapeRefusal>) -> &'static str {
    use blaze_typeck::borrow_air::Misfit;
    match lacks {
        CallLacks::Bounds => "Bounds",
        CallLacks::JoinedSuperset => "JoinedSuperset",
        CallLacks::Shape => match shape {
            None => "Shape",
            Some(ShapeRefusal::Unknown { .. }) => "Shape/Unknown",
            Some(ShapeRefusal::Bound { .. }) => "Shape/Bound",
            Some(ShapeRefusal::AdtUnknown { .. }) => "Shape/AdtUnknown",
            Some(ShapeRefusal::CountUnknown { .. }) => "Shape/CountUnknown",
            Some(ShapeRefusal::Unnameable { .. }) => "Shape/Unnameable",
            Some(ShapeRefusal::NoHead) => "Shape/NoHead",
        },
        CallLacks::Unaligned(why) => match why {
            Misfit::NotTried => "Unaligned/NotTried",
            Misfit::Inputs { .. } => "Unaligned/Inputs",
            Misfit::Malformed { .. } => "Unaligned/Malformed",
            Misfit::RegionCount { .. } => "Unaligned/RegionCount",
            Misfit::InputProjection { .. } => "Unaligned/InputProjection",
            Misfit::Skeleton { .. } => "Unaligned/Skeleton",
            Misfit::ProjectionLoose { .. } => "Unaligned/ProjectionLoose",
            Misfit::Positions { .. } => "Unaligned/Positions",
        },
    }
}

/// The stricter step's class for a [`BorrowRefused::Stricter`] note, its form and the reason
/// it carries (`lacks`, `why`) by variant name: what the "refused by cause" line counts by
/// (blaze-cli engine_bodies.rs `first_refusal_class` keeps the bracket). The callee, trait and
/// range are in the rest of the note, not the class.
fn stricter_reason(form: blaze_borrow::lower::Form) -> Option<(&'static str, &'static str)> {
    use blaze_borrow::lower::{AwaitUnrelated as A, Form, ProjectionUnbound as P};
    Some(match form {
        Form::CallGenericUnaligned { lacks, .. } => ("CallGenericUnaligned", call_relation_reason(lacks, None)),
        Form::AwaitValueUnrelated { why, .. } => (
            "AwaitValueUnrelated",
            match why {
                A::NotACall => "NotACall",
                A::NoHead => "NoHead",
                A::NotIdentity => "NotIdentity",
                A::HeadUnread => "HeadUnread",
                A::NoWrittenReturn => "NoWrittenReturn",
                A::OpaqueOutputUnread { .. } => "OpaqueOutputUnread",
                A::OpaqueOutputUnaligned { .. } => "OpaqueOutputUnaligned",
                A::NoBounds => "NoBounds",
                A::BoundUnread { .. } => "BoundUnread",
                A::ShapeUnread => "ShapeUnread",
                A::SignatureUnaligned => "SignatureUnaligned",
                A::GenericUnaligned(m) => call_relation_reason(CallLacks::Unaligned(m), None),
            },
        ),
        Form::ProjectionUnbound { why, .. } => (
            "ProjectionUnbound",
            match why {
                P::NoRow => "NoRow",
                P::RowNotImpl => "RowNotImpl",
                P::RowUnanswered => "RowUnanswered",
                P::RowsDisagree => "RowsDisagree",
                P::SlotsUncounted { .. } => "SlotsUncounted",
                P::InsideImplValue => "InsideImplValue",
                P::ImplHeaderUnread => "ImplHeaderUnread",
                P::ImplAssocUnread => "ImplAssocUnread",
                P::ImplParamsUnread => "ImplParamsUnread",
                P::GatLifetimes => "GatLifetimes",
                P::SelfTypeUnread => "SelfTypeUnread",
                P::SelfSlotsDiffer { .. } => "SelfSlotsDiffer",
                P::SelfRegionUnnumbered => "SelfRegionUnnumbered",
                P::BoundTwice => "BoundTwice",
                P::ValueUnaligned => "ValueUnaligned",
            },
        ),
        // A statement-level stricter relation (blaze-borrow `Unified`): each by its own
        // name, so the refusals split by it.
        Form::Unified { why } => (
            "Unified",
            match why {
                blaze_borrow::lower::Unified::ValueInexact => "ValueInexact",
                blaze_borrow::lower::Unified::BorrowInexact => "BorrowInexact",
                blaze_borrow::lower::Unified::SlotInexact => "SlotInexact",
                blaze_borrow::lower::Unified::BinaryOperator => "BinaryOperator",
                blaze_borrow::lower::Unified::DerefTarget => "DerefTarget",
                blaze_borrow::lower::Unified::AsyncBlockOutput => "AsyncBlockOutput",
                blaze_borrow::lower::Unified::ClosureValueCall => "ClosureValueCall",
                blaze_borrow::lower::Unified::ClosureCallSig => "ClosureCallSig",
                blaze_borrow::lower::Unified::ClosureSigTies => "ClosureSigTies",
                blaze_borrow::lower::Unified::VarianceUnknown { .. } => "VarianceUnknown",
                blaze_borrow::lower::Unified::VarianceInexact => "VarianceInexact",
                blaze_borrow::lower::Unified::AggregateHub => "AggregateHub",
            },
        ),
        // A closure's inputs laid per call since its expecting trait object was not read
        // (closure.rs `object_sig_unread`: a `let`'s written type).
        Form::ClosureObjectSigUnread => ("ClosureObjectSigUnread", "ObjectUnread"),
        // blaze-borrow records no other form as `coarse` (lib.rs `Lowered::coarse`): no
        // bracket, the note's rest names the form by its `Debug`.
        Form::Closure { .. } | Form::ConstBlockBodyUnchecked | Form::ConstBlockResultStatic | Form::AsyncBlock
        | Form::Await | Form::Coroutine | Form::InlineAsm | Form::AsyncClosure | Form::AwaitOperand
        | Form::InteriorTable | Form::Union | Form::StaticMut | Form::DestructuringAssign | Form::OrPatternBinding
        | Form::SlicePatternBinding | Form::PeelUnderAdtField | Form::BindingMode | Form::FieldRegionsUnaligned { .. }
        | Form::CopyArgsUnaligned { .. } | Form::GuardMovesBinding | Form::CallWritesLifetimes { .. }
        | Form::CalleeUnknown | Form::RegionsUnread { .. } | Form::CalleeValueUnknown | Form::CapturePlace
        | Form::CalleeParamPastArgs { .. } | Form::CallOutlivesUnread { .. } | Form::CallTieUnplaced { .. }
        | Form::ParamOutlivesUnread { .. } | Form::SigUnaligned | Form::SigPositionsUnaligned { .. }
        | Form::SigColumnRoot | Form::CallOutputUntied { .. } | Form::SigColumnType | Form::AsyncOutputUnread
        | Form::AsyncFnCapture | Form::RpitCapturesUnread | Form::ElisionAmbiguous | Form::LetOutsideCondition
        | Form::Missing | Form::UnknownAdt | Form::UnknownLocal | Form::UnknownField | Form::UnknownVariant
        | Form::BreakTarget | Form::TypeNode | Form::Malformed | Form::Bound | Form::Builder | Form::IdentityTwice
        | Form::SuperLet | Form::ClosureClauseUnread { .. } | Form::ClosureSigUnaligned { .. }
        | Form::ClosureCallUnaligned { .. } | Form::ClosureSigHigherRanked { .. } | Form::ClosureSigErased
        | Form::OneRule { .. } | Form::DropFactUnread { .. } | Form::DropFactUnaligned { .. } => return None,
    })
}

/// What one body's move and borrow check gave.
#[derive(Debug)]
pub struct BorrowVerdict<'a> {
    /// The findings, sorted by range then code, each once.
    pub findings: Covariant<'a, Vec<BorrowDiagnostic>>,
    /// The one reason the body was not checked; `None` only for a body lowered and checked to
    /// its end (its findings then whole).
    pub refused: Option<BorrowRefused>,
    /// The item-relative range of the closure or async block whose own flow gave `refused`;
    /// `None` for the owner's flow (the flow census names the closure a refusal is in).
    pub within: Option<(u32, u32)>,
}

impl<'a> BorrowVerdict<'a> {
    fn new_in(alloc: Alloc<'a>) -> BorrowVerdict<'a> {
        BorrowVerdict { findings: Covariant::new(Vec::new(), alloc), refused: None, within: None }
    }

    /// Checked to its end with no finding.
    pub fn is_clean(&self) -> bool {
        self.findings.is_empty() && self.refused.is_none()
    }
}

/// The lang items [`gather_facts`] asks impls of, as checker keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BorrowLangs {
    pub copy: Option<tc::ItemKey>,
    pub drop: Option<tc::ItemKey>,
    pub owned_box: Option<tc::ItemKey>,
    pub pin: Option<tc::ItemKey>,
    pub manually_drop: Option<tc::ItemKey>,
    pub phantom_data: Option<tc::ItemKey>,
    /// `Clone`: a `Copy` impl's `T: Clone` bound beside `T: Copy` asks nothing more of `T`
    /// (`Copy: Clone`), read by [`Facts::copy_args`]'s provider (borrow_fields.rs).
    pub clone: Option<tc::ItemKey>,
    /// The traits whose every proof relates no region ([`Facts::trait_relates_nothing`]):
    /// `Sized`, `MetaSized`, `PointeeSized`, `Destruct`, `DiscriminantKind`, and `Pointee`.
    /// Each is `#[rustc_deny_explicit_impl]` in core (no impl can be written), and its builtin
    /// rule reads no region.
    pub relates_nothing: [Option<tc::ItemKey>; 4],
    /// The callable traits (`Fn`, `FnMut`, `FnOnce`), for [`Facts::is_fn_trait`].
    pub fn_traits: [Option<tc::ItemKey>; 3],
    /// `Deref`: for [`Facts::deref_impl`].
    pub deref: Option<tc::ItemKey>,
    /// `core::future::Future`, for [`Facts::is_future_trait`].
    pub future: Option<tc::ItemKey>,
    /// Compiler-builtin traits whose associated types always have zero lifetimes:
    /// `DiscriminantKind::Discriminant` and `Pointee::Metadata`.
    pub discriminant_kind: Option<tc::ItemKey>,
    pub pointee: Option<tc::ItemKey>,
    /// `core::marker::Tuple`, used by `inst_needs_drop` when verifying `FnMut` blanket impls.
    pub tuple_trait: Option<tc::ItemKey>,
    /// `core::any::TryAsDynCompatible` (`#[lang = "try_as_dyn"]`). Note: NOT in `relates_nothing`
    /// because `dyn Trait + 'b: TryAsDynCompatible<'a>` requires `'b == 'a` for soundness of
    /// `core::any::try_as_dyn`.
    pub try_as_dyn: Option<tc::ItemKey>,
    /// `blaze_own::DropWith<C>` (`#[blaze::drop_with]` / `"blaze_drop_with"`): contextual teardown
    /// trait for `#[blaze::linear]` types.
    pub drop_with: Option<tc::ItemKey>,
}

impl BorrowLangs {
    pub fn of(index: &Index<'_>) -> BorrowLangs {
        let lang = |n: &str| index.lang(n).map(checker_of);
        let discriminant_kind = lang("discriminant_kind");
        let pointee = lang("pointee_trait");
        BorrowLangs {
            copy: lang("copy"),
            drop: lang("drop"),
            owned_box: lang("owned_box"),
            pin: lang("pin"),
            manually_drop: lang("manually_drop"),
            phantom_data: lang("phantom_data"),
            clone: lang("clone"),
            relates_nothing: [lang("sized"), lang("meta_sized"), lang("pointee_sized"), lang("destruct")],
            fn_traits: [lang("fn"), lang("fn_mut"), lang("fn_once")],
            deref: lang("deref"),
            future: lang("future_trait"),
            discriminant_kind,
            pointee,
            tuple_trait: lang("tuple_trait"),
            try_as_dyn: lang("try_as_dyn"),
            drop_with: lang("blaze_drop_with"),
        }
    }
}

#[derive(Clone, Copy)]
enum InstCopyEntry {
    Yes,
    No,
    IfOutlives(u32, u32),
    Unknown,
}

/// The facts of one body, gathered before it is lowered (blaze-borrow's [`Facts`]): every
/// table sorted by checker key, looked up by binary search.
pub struct BorrowFacts<'a> {
    adts: Covariant<'a, Vec<(u128, AdtFacts)>>,
    /// Per (ADT, variant): where its field names start in `fields`, and how many.
    variants: Covariant<'a, Vec<(u128, u32, u32, u32)>>,
    fields: Covariant<'a, Vec<tc::Name>>,
    /// Beside `fields`: the type parameter each field is declared as, when its declared type
    /// is a bare one (blaze-borrow `Facts::field_param`).
    field_params: Covariant<'a, Vec<Option<u32>>>,
    /// Beside `fields`: how each field's declared type begins ([`field_lead`]), what a pattern
    /// that peels references under the field peels (blaze-borrow `Facts::field_lead`).
    field_leads: Covariant<'a, Vec<FieldLead>>,
    /// Frozen field region columns by ADT, addressed by variant and field in constant time.
    field_regions: Covariant<'a, Map<tc::ItemKey, RegionFields>>,
    /// Per-body suppressed field indices referenced by [`RegionFields::suppressed`].
    suppressed_field_regions: Covariant<'a, Vec<u32>>,
    /// Per ADT whose one `Copy` impl was read, sorted by checker key: where its arguments'
    /// needs are in `copy_need` (borrow_fields.rs `copy_args_of`; `Facts::copy_args`).
    copy_args: Covariant<'a, Vec<(u128, u32, u32)>>,
    copy_need: Covariant<'a, Vec<bool>>,
    /// Instantiated body `PTy`s (sorted by `PTy::0`) whose `Copy` impl was resolved by
    /// `borrow_fields::InstDropEval` when `copy_args` returned `None` (e.g. conditional `Copy`
    /// impls with associated-type projection bounds or extra outlives obligations), for
    /// `Facts::inst_is_copy`.
    inst_copy: Covariant<'a, Vec<(u32, InstCopyEntry)>>,
    inst_copy_outlives: Covariant<'a, Vec<blaze_typeck::borrow_air::CopyOutlives>>,
    /// Per ADT whose structural drop summary was read, sorted by checker key: where its
    /// arguments' drop flags are in `drop_need` (borrow_fields.rs `drop_facts_of`; `Facts::drop_args`).
    drop_args: Covariant<'a, Vec<(u128, u32, u32)>>,
    drop_need: Covariant<'a, Vec<bool>>,
    /// Instantiated body `PTy`s (sorted by `PTy::0`) whose structural drop glue was resolved by
    /// `borrow_fields::InstDropEval` (normalizing `PNode::Alias` fields), for `Facts::inst_needs_drop`.
    inst_drop: Covariant<'a, Vec<(u32, bool)>>,
    /// Per ADT whose strict-drop summary was read (RFC 1327 `#[may_dangle]`), sorted by checker
    /// key: where its arguments' strict flags are in `drop_strict_need` (`Facts::drop_strict`).
    drop_strict: Covariant<'a, Vec<(u128, u32, u32)>>,
    drop_strict_need: Covariant<'a, Vec<bool>>,
    /// Per ADT whose per-lifetime drop-liveness summary was read, sorted by checker key: where
    /// its lifetime flags are in `drop_lt_need` (`Facts::drop_lifetimes`).
    drop_lifetimes: Covariant<'a, Vec<(u128, u32, u32)>>,
    drop_lt_need: Covariant<'a, Vec<bool>>,
    /// The body owner's type parameters bounded by `Copy` in its clauses (own and inherited:
    /// `Preds::clauses`), sorted, each once (`Facts::param_copy`).
    param_copy: Covariant<'a, Vec<u32>>,
    /// `PNode::Alias` types in this body bounded by `Copy` (via their associated type's own
    /// trait bounds or the body owner's `where` clauses), sorted by `PTy::0` (`Facts::alias_copy`).
    alias_copy: Covariant<'a, Vec<u32>>,
    /// Per callee with a made head, sorted. Its signature regions are NOT here: the lowering
    /// reads them from the head records ([`BorrowFacts::read_by`], D148), each in place.
    callees: Covariant<'a, Vec<(u128, CalleeFacts)>>,
    /// Each head's declared type-outlives bounds and their read rows (front2 call_generics.rs):
    /// a call of a head that writes lifetimes, with lifetime-carrying generic arguments, is
    /// related through them (blaze-borrow generic_call.rs, pieces BR3 and BR4).
    calls: super::call_generics::CallBoundsTable<'a>,
    /// Each head's trait bounds with lifetime arguments and their read rows (borrows_ties.rs):
    /// a callee's trait lifetimes are the caller's at a call.
    ties: ties::TiesTable<'a>,
    /// The generic shape of each callee head whose signature was read (blaze-borrow
    /// `read_shape`): a call whose type arguments carry origins is related through it.
    shapes: Covariant<'a, Vec<(u128, blaze_typeck::borrow_air::ShapeBuf<Alloc<'a>>)>>,
    /// Each head whose lifetime part was read but whose generic shape was not, and why, sorted
    /// by checker key: what a `CallWritesLifetimes { lacks: Shape }` refusal is worded with.
    shape_refused: Covariant<'a, Vec<(u128, ShapeRefusal)>>,
    /// Each trait that is the principal of a trait object of the body's types, sorted, and
    /// whether it declares a lifetime: its head record's lifetime count (`None`: unread), its
    /// row filed once with the ties' (borrows_ties.rs `trait_count`).
    object_traits: Covariant<'a, Vec<(u128, Option<bool>)>>,
    /// Each trait an `ExTrait` node of the body's types or of the heads' columns names, sorted,
    /// and how many lifetime parameters it declares, from the one region counter (types.rs
    /// `HeadsArity`, `Arity::trait_lifetimes`; `None`: not known), for blaze-borrow
    /// `Facts::trait_lifetimes` (the one call rule). The read: the names source files the
    /// trait's `Item` cell as it answers (tables/view.rs `declared_lifetimes`, D155).
    trait_counts: Covariant<'a, Vec<(u128, Option<u32>)>>,
    /// Sorted checker keys of gathered traits marked `auto trait` (`TraitFlags::AUTO`), for
    /// `blaze_typeck::borrow_air::Facts::is_auto_trait`.
    auto_traits: Covariant<'a, Vec<u128>>,
    /// Each `<_ as trait_>::name` of those types, sorted, and its lifetime count (the trait's
    /// plus the associated type's own, `Arity::alias_lifetimes`), for `Facts::alias_lifetimes`;
    /// its reads the trait's `Item` and `Members` cells, filed by the names source likewise.
    alias_counts: Covariant<'a, Vec<(u128, tc::Name, Option<u32>)>>,
    /// Whether a fn-pointer type's bound lifetimes are read as bound (`Facts::fn_binders`);
    /// `false` only under the control `FactsPlant::FnBindersFree`.
    fn_binders: bool,
    /// The variance of each ADT's lifetime, type and const parameters, lifetimes first, from
    /// the ADT facts (adt_facts.rs, [`adt_variances_in`]), for blaze-borrow
    /// `Facts::adt_variances`: per ADT where its run is in `variance_list`. An ADT with no row
    /// (its facts refused) is taken invariant by the lowering, which records that stricter
    /// step (`Unified::VarianceUnknown`).
    variance_at: Covariant<'a, Vec<(u128, u32, u32)>>,
    variance_list: Covariant<'a, Vec<blaze_typeck::borrow_air::Variance>>,
    /// The body's owner and its callees, sorted: the fns whose heads were asked.
    items: Covariant<'a, Vec<u128>>,
    /// Each ADT whose `Copy` or `Drop` answer was not known (the census takes it as `false`;
    /// the command refuses the body: [`BorrowRefused::FactUnknown`]).
    unknown: Covariant<'a, Vec<(u128, &'static str)>>,
    /// Why each of `unknown` was not known, in its order.
    unknown_why: Covariant<'a, Vec<ImplsUnknown>>,
    /// The first fact the gathering could not read ([`FactUnread`]): the gathering goes on past
    /// it, so every read row is still filed (rule 21: the refusal is keyed by what it read),
    /// and the command refuses the body by it ([`BorrowRefused::FactUnread`]).
    unread: Option<FactUnread>,
    /// Each ADT of the body's types whose row the store could not make, and why, sorted by
    /// checker key (borrows_unmade.rs; the lowering refuses such an ADT as `UnknownAdt`).
    unmade: Covariant<'a, Vec<(u128, AdtUnmade)>>,
    /// One read row per ADT and per head the facts were taken of (front2 borrow_reads.rs),
    /// for the body's read list (rule 21).
    reads: Covariant<'a, Vec<Read>>,
    /// The bounds the owner's signature types and its impl's header types imply (RFC 1214;
    /// [`owner_implied`]), in the owner's numbering: `T: 'r` and `'long: 'short`.
    implied: super::adt_outlives::OutlivesBuf<'a>,
    /// Whether `implied` was computed: `None` under `FactsPlant::NoVariances` (no ADT facts),
    /// `Some(Err(why))` where it was refused (then nothing is implied beyond what is declared).
    implied_state: Option<Result<(), super::adt_facts::ImpliedRefusal>>,
    /// Whether the owner is a `const` or `static` item (an associated const too): its body is
    /// a constant initializer (blaze-borrow `Facts::constant_initializer`). The owner's
    /// kind is its own text's, so the body's key covers it.
    constant_initializer: bool,
    /// [`BorrowLangs::relates_nothing`], copied by the gather: the core lang items, read from
    /// the toolchain's library (its key covers them).
    relates_nothing: [Option<tc::ItemKey>; 4],
    fn_traits: [Option<tc::ItemKey>; 3],
    future_trait: Option<tc::ItemKey>,
    pin: Option<tc::ItemKey>,
    into_future_trait: Option<tc::ItemKey>,
    from_trait: Option<tc::ItemKey>,
    discriminant_kind: Option<tc::ItemKey>,
    pointee: Option<tc::ItemKey>,
    try_as_dyn: Option<tc::ItemKey>,
    /// Unique `Deref` impl per ADT, sorted by ADT key (`Facts::deref_impl`).
    deref_impls: Covariant<'a, Vec<(u128, tc::ItemKey)>>,
    /// `(trait_key, assoc_name, assoc_item)` sorted by `(trait_key, assoc_name)` (`Facts::assoc_item`).
    assoc_items: Covariant<'a, Vec<(u128, tc::Name, tc::ItemKey)>>,
    /// RPITIT opaques sorted by opaque key (`Facts::rpitit_opaque`).
    rpitit_opaques: Covariant<'a, Vec<(u128, blaze_typeck::borrow_air::RpititOpaque)>>,
    /// Trait-impl methods overriding RPITIT fns, sorted by `(imp, fn_name)` (`Facts::impl_fn`).
    impl_fns: Covariant<'a, Vec<(u128, tc::Name, tc::ItemKey)>>,
    /// Enclosing trait impl of `owner` and its `Self`-supertrait impls (when unique for `SelfTy`).
    owner_trait_impls: Covariant<'a, Vec<blaze_typeck::borrow_air::OwnerTraitImpl>>,
    /// Declared or auto-inferred partial-borrow `FieldView`s per `(callee_key, param_idx)`, sorted.
    callee_param_views: Covariant<'a, Vec<(u128, u16, tc::FieldView)>>,
}

/// The facts the lowering asks: a body's gathered [`BorrowFacts`] with the head records' region
/// facts (head_record.rs `RegionReader` over `Store::regions`, D148), the one home of every
/// fn's signature regions, read in place. Made by [`BorrowFacts::read_by`] once the gathering
/// has let go of the records.
#[derive(Clone, Copy)]
pub struct ReadBy<'f, 'a> {
    pub facts: &'f BorrowFacts<'a>,
    regions: CallRegions<'f>,
    /// The table `regions`' columns are laid over: the head store's (`Store::tys`, heads.rs
    /// lays each signature there), never the checked record's, whose `PTy`s are a fresh
    /// numbering (blaze-typeck writeback.rs, `PortableTys::new_in`).
    tys: tc::PTys<'f>,
}

impl<'a> BorrowFacts<'a> {
    /// These facts with `regions`, the head records' region facts, and `tys`, the table their
    /// columns are laid over (`r.store.tys.view()`), as the lowering's [`Facts`].
    pub fn read_by<'f>(&'f self, regions: &'f dyn RegionFacts, tys: tc::PTys<'f>) -> ReadBy<'f, 'a> {
        ReadBy { facts: self, regions: CallRegions { base: regions, calls: &[], omit_fields: false }, tys }
    }

    /// The bounds the owner's signature and impl header imply (RFC 1214: a fn assumes its
    /// inputs and output well-formed, an impl its header types), in the owner's numbering:
    /// `(type parameter, region)` and `(long, short)`, each sorted. `Ok(None)`: not computed
    /// (the control `FactsPlant::NoVariances`); `Err(why)`: refused, nothing implied.
    pub fn implied(&self) -> Result<Option<(&[(u32, tc::regions::Region)], &[(tc::regions::Region, tc::regions::Region)])>, super::adt_facts::ImpliedRefusal> {
        match self.implied_state {
            None => Ok(None),
            Some(Err(why)) => Err(why),
            Some(Ok(())) => Ok(Some((self.implied.params.as_slice(), self.implied.regions.as_slice()))),
        }
    }

    fn new_in(alloc: Alloc<'a>) -> BorrowFacts<'a> {
        BorrowFacts {
            adts: Covariant::new(Vec::new(), alloc),
            variants: Covariant::new(Vec::new(), alloc),
            fields: Covariant::new(Vec::new(), alloc),
            field_params: Covariant::new(Vec::new(), alloc),
            field_leads: Covariant::new(Vec::new(), alloc),
            field_regions: Covariant::new(Map::new(), alloc),
            suppressed_field_regions: Covariant::new(Vec::new(), alloc),
            copy_args: Covariant::new(Vec::new(), alloc),
            copy_need: Covariant::new(Vec::new(), alloc),
            inst_copy: Covariant::new(Vec::new(), alloc),
            inst_copy_outlives: Covariant::new(Vec::new(), alloc),
            drop_args: Covariant::new(Vec::new(), alloc),
            drop_need: Covariant::new(Vec::new(), alloc),
            inst_drop: Covariant::new(Vec::new(), alloc),
            drop_strict: Covariant::new(Vec::new(), alloc),
            drop_strict_need: Covariant::new(Vec::new(), alloc),
            drop_lifetimes: Covariant::new(Vec::new(), alloc),
            drop_lt_need: Covariant::new(Vec::new(), alloc),
            param_copy: Covariant::new(Vec::new(), alloc),
            alias_copy: Covariant::new(Vec::new(), alloc),
            callees: Covariant::new(Vec::new(), alloc),
            calls: super::call_generics::CallBoundsTable::new_in(alloc),
            ties: ties::TiesTable::new_in(alloc),
            shapes: Covariant::new(Vec::new(), alloc),
            shape_refused: Covariant::new(Vec::new(), alloc),
            object_traits: Covariant::new(Vec::new(), alloc),
            trait_counts: Covariant::new(Vec::new(), alloc),
            auto_traits: Covariant::new(Vec::new(), alloc),
            alias_counts: Covariant::new(Vec::new(), alloc),
            fn_binders: true,
            variance_at: Covariant::new(Vec::new(), alloc),
            variance_list: Covariant::new(Vec::new(), alloc),
            items: Covariant::new(Vec::new(), alloc),
            unknown: Covariant::new(Vec::new(), alloc),
            unknown_why: Covariant::new(Vec::new(), alloc),
            unread: None,
            unmade: Covariant::new(Vec::new(), alloc),
            reads: Covariant::new(Vec::new(), alloc),
            implied: super::adt_outlives::OutlivesBuf::new_in(alloc),
            implied_state: None,
            constant_initializer: false,
            relates_nothing: [None; 4],
            fn_traits: [None; 3],
            future_trait: None,
            pin: None,
            into_future_trait: None,
            from_trait: None,
            discriminant_kind: None,
            pointee: None,
            try_as_dyn: None,
            deref_impls: Covariant::new(Vec::new(), alloc),
            assoc_items: Covariant::new(Vec::new(), alloc),
            rpitit_opaques: Covariant::new(Vec::new(), alloc),
            impl_fns: Covariant::new(Vec::new(), alloc),
            owner_trait_impls: Covariant::new(Vec::new(), alloc),
            callee_param_views: Covariant::new(Vec::new(), alloc),
        }
    }

    /// What the facts were read from, as rows of the body's read list (front2
    /// borrow_reads.rs): one `BorrowAdt` per ADT, one `BorrowHead` per head, unsorted.
    pub fn reads(&self) -> &[Read] {
        &self.reads
    }

    /// The fns whose heads were asked: the body's owner and its callees, by checker key.
    pub fn items(&self) -> &[u128] {
        &self.items
    }

    /// Each ADT whose `Copy` or `Drop` answer was not known, and which.
    pub fn unknown(&self) -> &[(u128, &'static str)] {
        &self.unknown
    }

    /// Why each of [`BorrowFacts::unknown`] was not known, in its order.
    pub fn unknown_why(&self) -> &[ImplsUnknown] {
        &self.unknown_why
    }

    /// The first fact the gathering could not read, if any: the body is then not checked.
    pub fn unread(&self) -> Option<FactUnread> {
        self.unread
    }

    /// Each ADT whose row was not made, and why, by checker key.
    pub fn unmade(&self) -> &[(u128, AdtUnmade)] {
        &self.unmade
    }

    /// Whether `trait_` is `core::any::TryAsDynCompatible` (`#[lang = "try_as_dyn"]`).
    pub fn is_try_as_dyn_trait(&self, trait_: tc::ItemKey) -> bool {
        Some(trait_) == self.try_as_dyn
    }

    fn variant(&self, adt: tc::ItemKey, variant: u32) -> Option<(u32, u32)> {
        let at = self.variants.binary_search_by_key(&(adt.0, variant), |&(a, v, _, _)| (a, v)).ok()?;
        self.variants.as_slice().get(at).map(|&(_, _, first, count)| (first, count))
    }
}

fn argument_flags<'a>(adt: tc::ItemKey, rows: &[(u128, u32, u32)], flags: &'a [bool]) -> Option<&'a [bool]> {
    let at = rows.binary_search_by_key(&adt.0, |&(k, _, _)| k).ok()?;
    let &(_, start, len) = rows.get(at)?;
    flag_slice(flags, Some((start, len)))
}

fn flag_slice(flags: &[bool], span: Option<(u32, u32)>) -> Option<&[bool]> {
    let (start, len) = span?;
    let start = usize::try_from(start).ok()?;
    flags.get(start..start.checked_add(usize::try_from(len).ok()?)?)
}

impl<'f> ReadBy<'f, '_> {
    fn bind_calls(&mut self, calls: Option<&'f BorrowCalls<'f>>, done: &'f tc::Checked<'f>) -> &'f tc::Checked<'f> {
        let Some(calls) = calls else { return done };
        self.regions.calls = calls.rows.as_slice();
        self.tys = calls.tys.view();
        &calls.checked
    }
}

impl Facts for ReadBy<'_, '_> {
    /// A fn's signature regions (`Facts::sig`, provided over this) and every other head region
    /// fact: the head records', never a text read here (D148).
    fn regions(&self) -> &dyn RegionFacts {
        &self.regions
    }
    fn region_tys(&self) -> Option<tc::PTys<'_>> {
        Some(self.tys)
    }
    fn fn_binders(&self) -> bool {
        self.facts.fn_binders
    }
    fn call_bounds(&self, item: tc::ItemKey) -> Option<blaze_typeck::borrow_air::CallBounds<'_>> {
        self.facts.calls.get(self.regions.original(item))
    }
    fn ties(&self, item: tc::ItemKey) -> Option<blaze_typeck::borrow_air::Ties<'_>> {
        self.facts.ties.get(self.regions.original(item))
    }
    fn adt(&self, adt: tc::ItemKey) -> Option<AdtFacts> {
        let at = self.facts.adts.binary_search_by_key(&adt.0, |&(k, _)| k).ok()?;
        self.facts.adts.as_slice().get(at).map(|&(_, f)| f)
    }
    fn callee(&self, item: tc::ItemKey) -> Option<CalleeFacts> {
        let item = self.regions.original(item);
        let at = self.facts.callees.binary_search_by_key(&item.0, |&(k, _)| k).ok()?;
        self.facts.callees.as_slice().get(at).map(|&(_, f)| f)
    }
    fn callee_param_view(&self, callee: tc::ItemKey, param: u16) -> Option<tc::FieldView> {
        let (callee, param) = match self.regions.call(callee) {
            Some(call) => {
                let &formal = call.params.as_slice().get(usize::from(param))?;
                let Ok(formal) = u16::try_from(formal) else { return None };
                (call.item, formal)
            }
            None => (callee, param),
        };
        let at = self
            .facts
            .callee_param_views
            .binary_search_by_key(&(callee.0, param), |&(k, p, _)| (k, p))
            .ok()?;
        self.facts.callee_param_views.as_slice().get(at).map(|&(_, _, v)| v)
    }
    fn field(&self, adt: tc::ItemKey, variant: u32, name: tc::Name) -> Option<u32> {
        let (first, count) = self.facts.variant(adt, variant)?;
        let names = self.facts.fields.as_slice().get(usize::try_from(first).ok()?..)?.get(..usize::try_from(count).ok()?)?;
        u32::try_from(names.iter().position(|n| *n == name)?).ok()
    }
    fn field_count(&self, adt: tc::ItemKey, variant: u32) -> Option<u32> {
        self.facts.variant(adt, variant).map(|(_, count)| count)
    }
    fn field_param(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<u32> {
        let (first, count) = self.facts.variant(adt, variant)?;
        if field >= count {
            return None;
        }
        self.facts.field_params.as_slice().get(usize::try_from(first.checked_add(field)?).ok()?).copied().flatten()
    }
    fn field_lead(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<FieldLead> {
        let (first, count) = self.facts.variant(adt, variant)?;
        if field >= count {
            return None;
        }
        self.facts.field_leads.as_slice().get(usize::try_from(first.checked_add(field)?).ok()?).copied()
    }
    fn field_regions(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Option<&[FieldRegion]> {
        let row = self.facts.field_regions.get().0.get(&adt)?;
        let variant = usize::try_from(variant).ok()?;
        if variant >= row.variant_count {
            return None;
        }
        let &(_, _, first, count) = self.facts.variants.as_slice().get(row.first_variant.checked_add(variant)?)?;
        if field >= count {
            return None;
        }
        let field_idx = usize::try_from(first).ok()?.checked_sub(row.first_field)?.checked_add(usize::try_from(field).ok()?)?;
        if let Some((start, len)) = row.suppressed {
            if let Ok(fi) = u32::try_from(field_idx) {
                if self.facts.suppressed_field_regions.as_slice()
                    .get(usize::try_from(start).ok()?..)?.get(..usize::try_from(len).ok()?)
                    .is_some_and(|sl| sl.iter().any(|&x| x == fi))
                {
                    return None;
                }
            }
        }
        row.regions.field(field_idx)
    }
    fn copy_args(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        argument_flags(adt, &self.facts.copy_args, &self.facts.copy_need)
    }
    fn inst_is_copy(&self, ty: tc::PTy) -> Option<blaze_typeck::borrow_air::InstCopy<'_>> {
        let at = self.facts.inst_copy.binary_search_by_key(&ty.0, |&(k, _)| k).ok()?;
        match self.facts.inst_copy.as_slice().get(at)?.1 {
            InstCopyEntry::Yes => Some(blaze_typeck::borrow_air::InstCopy::Yes),
            InstCopyEntry::No => Some(blaze_typeck::borrow_air::InstCopy::No),
            InstCopyEntry::IfOutlives(start, len) => {
                let s = usize::try_from(start).ok()?;
                let e = s.checked_add(usize::try_from(len).ok()?)?;
                Some(blaze_typeck::borrow_air::InstCopy::IfOutlives(self.facts.inst_copy_outlives.as_slice().get(s..e)?))
            }
            InstCopyEntry::Unknown => Some(blaze_typeck::borrow_air::InstCopy::Unknown),
        }
    }
    fn drop_args(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        argument_flags(adt, &self.facts.drop_args, &self.facts.drop_need)
    }
    fn inst_needs_drop(&self, ty: tc::PTy) -> Option<bool> {
        let at = self.facts.inst_drop.binary_search_by_key(&ty.0, |&(k, _)| k).ok()?;
        self.facts.inst_drop.as_slice().get(at).map(|&(_, v)| v)
    }
    fn drop_strict(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        argument_flags(adt, &self.facts.drop_strict, &self.facts.drop_strict_need)
    }
    fn drop_lifetimes(&self, adt: tc::ItemKey) -> Option<&[bool]> {
        argument_flags(adt, &self.facts.drop_lifetimes, &self.facts.drop_lt_need)
    }
    fn param_copy(&self, index: u32) -> bool {
        self.facts.param_copy.binary_search(&index).is_ok()
    }
    fn alias_copy(&self, alias: tc::PTy) -> bool {
        self.facts.alias_copy.binary_search(&alias.0).is_ok()
    }
    fn shape(&self, item: tc::ItemKey) -> Option<blaze_typeck::borrow_air::Shape<'_>> {
        let item = self.regions.original(item);
        let at = self.facts.shapes.binary_search_by_key(&item.0, |(k, _)| *k).ok()?;
        self.facts.shapes.as_slice().get(at).map(|(_, s)| s.shape())
    }
    fn object_trait_lifetimes(&self, trait_: tc::ItemKey) -> Option<bool> {
        let at = self.facts.object_traits.binary_search_by_key(&trait_.0, |&(k, _)| k).ok()?;
        self.facts.object_traits.as_slice().get(at).and_then(|&(_, l)| l)
    }
    fn trait_lifetimes(&self, trait_: tc::ItemKey) -> Option<u32> {
        let at = self.facts.trait_counts.binary_search_by_key(&trait_.0, |&(k, _)| k).ok()?;
        self.facts.trait_counts.as_slice().get(at).and_then(|&(_, n)| n)
    }
    fn alias_lifetimes(&self, trait_: tc::ItemKey, name: tc::Name) -> Option<u32> {
        let at = self.facts.alias_counts.binary_search_by_key(&(trait_.0, name), |&(k, n, _)| (k, n)).ok()?;
        self.facts.alias_counts.as_slice().get(at).and_then(|&(_, _, n)| n)
    }
    fn trait_relates_nothing(&self, trait_: tc::ItemKey) -> bool {
        self.facts.relates_nothing.contains(&Some(trait_))
            || Some(trait_) == self.facts.discriminant_kind
            || Some(trait_) == self.facts.pointee
    }
    fn is_auto_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.auto_traits.binary_search(&trait_.0).is_ok()
    }
    fn is_try_as_dyn_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.is_try_as_dyn_trait(trait_)
    }
    fn is_fn_trait(&self, trait_: tc::ItemKey) -> bool {
        self.facts.fn_traits.contains(&Some(trait_))
    }
    fn is_future_trait(&self, trait_: tc::ItemKey) -> bool {
        Some(trait_) == self.facts.future_trait
    }
    fn is_pin_adt(&self, adt: tc::ItemKey) -> bool {
        Some(adt) == self.facts.pin
    }
    fn is_into_future_trait(&self, trait_: tc::ItemKey) -> bool {
        Some(trait_) == self.facts.into_future_trait
    }
    fn assoc_item(&self, trait_: tc::ItemKey, name: tc::Name) -> Option<tc::ItemKey> {
        let at = self.facts.assoc_items.binary_search_by_key(&(trait_.0, name), |&(k, n, _)| (k, n)).ok()?;
        Some(self.facts.assoc_items.as_slice().get(at)?.2)
    }
    fn owner_trait_impl(&self, trait_: tc::ItemKey) -> Option<blaze_typeck::borrow_air::OwnerTraitImpl> {
        self.facts.owner_trait_impls.iter().copied().find(|oti| oti.trait_ == trait_)
    }
    fn deref_impl(&self, adt: tc::ItemKey) -> Option<tc::ItemKey> {
        let at = self.facts.deref_impls.binary_search_by_key(&adt.0, |&(k, _)| k).ok()?;
        Some(self.facts.deref_impls.as_slice().get(at)?.1)
    }
    fn is_zero_slot_builtin_assoc(&self, trait_: tc::ItemKey, name: tc::Name) -> bool {
        (Some(trait_) == self.facts.discriminant_kind && name == tc::Name::of("Discriminant"))
            || (Some(trait_) == self.facts.pointee && name == tc::Name::of("Metadata"))
    }
    fn rpitit_opaque(&self, opaque: tc::ItemKey) -> Option<blaze_typeck::borrow_air::RpititOpaque> {
        let at = self.facts.rpitit_opaques.binary_search_by_key(&opaque.0, |&(k, _)| k).ok()?;
        self.facts.rpitit_opaques.as_slice().get(at).map(|&(_, v)| v)
    }
    fn impl_fn(&self, imp: tc::ItemKey, fn_name: tc::Name) -> Option<tc::ItemKey> {
        let at = self.facts.impl_fns.binary_search_by_key(&(imp.0, fn_name), |&(k, n, _)| (k, n)).ok()?;
        self.facts.impl_fns.as_slice().get(at).map(|&(_, _, v)| v)
    }
    fn adt_variances(&self, adt: tc::ItemKey) -> Option<&[blaze_typeck::borrow_air::Variance]> {
        let at = self.facts.variance_at.binary_search_by_key(&adt.0, |&(k, _, _)| k).ok()?;
        let &(_, lo, hi) = self.facts.variance_at.as_slice().get(at)?;
        self.facts.variance_list.as_slice().get(usize::try_from(lo).ok()?..usize::try_from(hi).ok()?)
    }
    // A refused answer is no answer: nothing implied beyond what `signature` reads itself, so
    // the lowering's own unsure marks stand (stricter, never a guess).
    fn implied_bounds(&self) -> Option<(&[(u32, tc::regions::Region)], &[(tc::regions::Region, tc::regions::Region)])> {
        self.facts.implied().ok().flatten()
    }
    fn constant_initializer(&self) -> bool {
        self.facts.constant_initializer
    }
    // The nested bodies are the caller's to say (borrows_nested.rs `NestedFacts` answers them
    // for `borrows_of`, which checks each closure and async block first): these facts alone
    // say no closure or async block body is checked, and nothing is required of one.
    fn closure_bodies_checked(&self) -> bool {
        false
    }
    fn closure_requirements(&self, _: tc::ExprId) -> &[blaze_typeck::borrow_air::Requirement] {
        &[]
    }
    fn async_bodies_checked(&self) -> bool {
        false
    }
    // Not gathered: whether a type implements `Future` is not answered, so an `.await` whose
    // operand is not this body's own future is refused `Form::AwaitOperand` by name.
    fn is_future(&self, _: tc::PTy) -> Option<bool> {
        None
    }
}

impl blaze_borrow::lower::LowerFacts for ReadBy<'_, '_> {
    fn from_trait(&self) -> Option<tc::ItemKey> {
        self.facts.from_trait
    }
}

fn sort_unique_by_key<T: Copy, K: Ord>(values: &mut Vec<T>, key: impl Fn(&T) -> K) {
    values.sort_unstable_by_key(&key);
    let mut previous = None;
    values.retain_mut(|value| {
        let current = key(value);
        let keep = previous.as_ref() != Some(&current);
        previous = Some(current);
        keep
    });
}

/// Collects a trait's sorted direct `Self` supertraits and `Self: 'r` outlives bounds (excluding
/// `Region::Late`) for the parameter and alias walks (rule 21).
fn trait_self_supers(
    def: &super::heads::TraitExtra,
    tys: tc::PTys<'_>,
    direct: &mut Vec<u128>,
    self_outlives: &mut Vec<tc::regions::Region>,
) using alloc: Alloc<'_> {
    direct.clear();
    self_outlives.clear();
    for sc in def.supertraits.iter() {
        if let Some((sup, _)) = trait_subject(tys, sc).filter(|&(_, first)| matches!(tys.node(first), Ok(tc::PNode::Param(0)))) {
            direct.push(sup.0);
        } else if let tc::PClause::TypeOutlives { ty, region } = *sc {
            if matches!(tys.node(ty), Ok(tc::PNode::Param(0))) && !matches!(region, tc::regions::Region::Late { .. }) {
                self_outlives.push(region);
            }
        }
    }
    direct.sort_unstable();
    dedup_sorted(direct);
    self_outlives.sort_unstable();
    dedup_sorted(self_outlives);
}

/// Structural equality of two erased `PTy`s residing in different `PTys` tables (bounded,
/// zero-allocation, used to match owner `where` clauses against body `PNode::Alias` types).
fn pty_eq_across(ta: tc::PTys<'_>, a: tc::PTy, tb: tc::PTys<'_>, b: tc::PTy) -> bool {
    use tc::PNode as N;

    let mut stack = [(a, b); 64];
    let mut sp = 1usize;
    for _ in 0..256 {
        if sp == 0 {
            return true;
        }
        sp -= 1;
        let Some(&(x, y)) = stack.get(sp) else { return false };
        let (Ok(nx), Ok(ny)) = (ta.node(x), tb.node(y)) else { return false };
        let push = |x, y, stack: &mut [(tc::PTy, tc::PTy)], sp: &mut usize| {
            let Some(slot) = stack.get_mut(*sp) else { return false };
            *slot = (x, y);
            *sp += 1;
            true
        };
        let lists = |lx, ly, stack: &mut [(tc::PTy, tc::PTy)], sp: &mut usize| {
            let (Ok(xs), Ok(ys)) = (ta.list(lx), tb.list(ly)) else { return false };
            if xs.len() != ys.len() {
                return false;
            }
            for (&x, &y) in xs.iter().zip(ys.iter()) {
                if !push(x, y, stack, sp) {
                    return false;
                }
            }
            true
        };
        let equal = match (nx, ny) {
            (N::Bool | N::Char | N::Str | N::Never | N::Int(_) | N::Uint(_) | N::Float(_)
                | N::Param(_) | N::ConstParam(_), _) => nx == ny,
            (N::ConstValue { ty: x, bits: a }, N::ConstValue { ty: y, bits: b }) => a == b && push(x, y, &mut stack, &mut sp),
            (N::Ref(a, x), N::Ref(b, y)) | (N::Ptr(a, x), N::Ptr(b, y)) => a == b && push(x, y, &mut stack, &mut sp),
            (N::Slice(x), N::Slice(y)) => push(x, y, &mut stack, &mut sp),
            // Lengths are table-local type IDs too. Compare their const nodes.
            (N::Array(x, a), N::Array(y, b)) => push(x, y, &mut stack, &mut sp) && push(a, b, &mut stack, &mut sp),
            (N::Tuple(x), N::Tuple(y)) | (N::Union(x), N::Union(y)) | (N::Dynamic(x), N::Dynamic(y)) => lists(x, y, &mut stack, &mut sp),
            (N::Adt(a, x), N::Adt(b, y)) | (N::Opaque(a, x), N::Opaque(b, y))
            | (N::FnDef(a, x), N::FnDef(b, y)) | (N::ExTrait(a, x), N::ExTrait(b, y)) => a == b && lists(x, y, &mut stack, &mut sp),
            (N::FnPtr(x, a), N::FnPtr(y, b)) => a == b && lists(x, y, &mut stack, &mut sp),
            (N::Alias { trait_: a, name: m, args: x }, N::Alias { trait_: b, name: n, args: y }) => a == b && m == n && lists(x, y, &mut stack, &mut sp),
            // Mismatched constructors, or forms for which this owner-bound check proves no equality.
            (N::ConstValue { .. } | N::Ref(..) | N::Ptr(..) | N::Slice(_) | N::Array(..)
                | N::Tuple(_) | N::Union(_) | N::Dynamic(_) | N::Adt(..) | N::Opaque(..)
                | N::FnDef(..) | N::ExTrait(..) | N::FnPtr(..) | N::Alias { .. }
                | N::OutRef(_) | N::Pat(..) | N::Record(..) | N::Closure { .. } | N::Future(..)
                | N::Coroutine { .. } | N::Infer | N::Error | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_), _) => false,
        };
        if !equal {
            return false;
        }
    }
    sp == 0
}

fn field_lead(tys: tc::PTys<'_>, t: tc::PTy) -> FieldLead {
    use tc::PNode as N;
    let Ok(node) = tys.node(t) else { return FieldLead::Unread };
    let (mutbl, lead) = if let N::Ref(m, inner) = node {
        let Ok(lead) = tys.node(inner) else { return FieldLead::Unread };
        (Some(m), lead)
    } else {
        (None, node)
    };
    let param = match lead {
        N::Param(p) => Some(p),
        N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
        | N::Tuple(_) | N::Record(..) | N::Union(_) | N::Ptr(..) | N::Array(..) | N::Slice(_)
        | N::Adt(..) | N::FnDef(..) | N::FnPtr(..) => None,
        N::Ref(..) | N::OutRef(_) | N::Pat(..) | N::Closure { .. } | N::Future(..) | N::Coroutine { .. }
        | N::Alias { .. } | N::Opaque(..) | N::Infer | N::Error | N::ConstValue { .. } | N::ConstParam(_)
        | N::Dynamic(_) | N::ExTrait(..) | N::ExProj { .. } | N::ExAuto(_) | N::Foreign(_) => return FieldLead::Unread,
    };
    match mutbl {
        Some(mutbl) => FieldLead::Ref { mutbl, param },
        None => param.map_or(FieldLead::Plain, FieldLead::Param),
    }
}

/// Asks the store for one head, evaluating the array lengths it names, at most [`MOST_LENS`],
/// with the store's refusal kept, by its class: the last `HeadError` met (an array length that
/// did not evaluate is the `NeedConst` that asked for it). A gathering site asks
/// [`ensure_fact`], which names what the head was for.
fn ensure_why<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, w: Want) -> Result<(), HeadClass> {
    let mut lens = 0;
    while let Err(e) = r.store.ensure(r.names, r.keys, w) {
        let class = HeadClass::of(&e);
        let Some(c) = e.need_const() else { return Err(class) };
        if lens >= MOST_LENS || eval_len(r, c).is_err() {
            return Err(class);
        }
        lens += 1;
    }
    Ok(())
}

/// [`ensure_why`] of `want`, the head of checker key `item` a fact is read from, its refusal
/// the fact's ([`FactUnread::Unmade`], `what` naming the fact). Before, a refusal here was a
/// `bool` the gathering dropped (`ensure_one`), and the fact was read from no head.
fn ensure_fact<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, item: tc::ItemKey, want: Want, what: &'static str) -> Result<(), FactUnread> {
    ensure_why(r, want).map_err(|class| FactUnread::Unmade { item, why: AdtUnmade::Head(class), what })
}

/// A container's head (an impl's, or a trait's with its members) made, `item` its checker key;
/// the store's refusal of either want is the fact's.
fn container_head<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, item: tc::ItemKey, lib: blaze_id::ItemKey, is_trait: bool) -> Result<(), FactUnread> {
    if is_trait {
        ensure_fact(r, item, Want::Head(lib), "a trait's head")?;
        ensure_fact(r, item, Want::Members(lib), "a trait's members")
    } else {
        ensure_fact(r, item, Want::Impl(lib), "an impl's head")
    }
}

/// Keeps `why` in `slot` when it holds none yet: the first unread fact is the body's refusal
/// ([`BorrowFacts::unread`]); the reading goes on so every read row is still filed (rule 21).
fn note_unread(slot: &mut Option<FactUnread>, why: FactUnread) {
    if slot.is_none() {
        *slot = Some(why);
    }
}

/// `result`'s error kept in `slot` ([`note_unread`]); whether it was `Ok`.
fn noted<T>(slot: &mut Option<FactUnread>, result: Result<T, FactUnread>) -> Option<T> {
    match result {
        Ok(v) => Some(v),
        Err(why) => {
            note_unread(slot, why);
            None
        }
    }
}

/// A fact the gathering ([`gather_facts`]) could not read, by what and where (rule 19). Each
/// was once a default the reading took and went on with: no head, no clause, "not `Copy`",
/// "needs drop". The body is refused by the first ([`BorrowRefused::FactUnread`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactUnread {
    /// The head of checker key `item` that `what` is read from was not made: the store's
    /// refusal by class (`AdtUnmade::Head`), a key that begins no library item
    /// (`NoLibraryKey`), or a want answered with no row (`NoRow`, a bug of the store, named).
    Unmade { item: tc::ItemKey, why: AdtUnmade, what: &'static str },
    /// A node or list of a type table did not read while reading `what` of `item` (`None`: a
    /// walk over the body's own or an evaluator's interned types, named by `what` alone): the
    /// tables are the checked ones, so this is their invariant broken (`Malformed`), named.
    Table { item: Option<tc::ItemKey>, what: &'static str, error: tc::CheckError },
    /// The store's rows disagree with themselves while reading `what` of `item` (a type
    /// parameter past the declared count, an argument list shorter than a parameter it is
    /// indexed by): an invariant of the made heads broken, named.
    Malformed { item: tc::ItemKey, what: &'static str },
    /// A head's region facts (head_record.rs `RegionReader`) were not read for `what`.
    Regions { what: &'static str, unread: tc::region_facts::RegionsUnread },
    /// The selection gave no answer whether `adt`, an ADT another ADT's summary reaches, has
    /// the trait `fact` names (`Copy`, `Drop`), and why.
    Impls { adt: tc::ItemKey, fact: &'static str, why: ImplsUnknown },
    /// A walk of `what` from `item` went past its stated bound of `most` steps (rule 18).
    Bound { item: tc::ItemKey, what: &'static str, most: u32 },
    /// The `impl Trait` return rows of `trait_` (rpitit.rs `trait_rows`) were refused at
    /// `item` (`Need::Refused`; its words stay with rpitit.rs until it gives a typed why).
    Rpitit { trait_: tc::ItemKey, item: tc::ItemKey },
}

impl FactUnread {
    /// The class, for the note's bracket and a census.
    pub fn class(&self) -> &'static str {
        match self {
            FactUnread::Unmade { why: AdtUnmade::Head(_), .. } => "Unmade/Head",
            FactUnread::Unmade { why: AdtUnmade::NoLibraryKey, .. } => "Unmade/NoLibraryKey",
            FactUnread::Unmade { why: AdtUnmade::NoRow, .. } => "Unmade/NoRow",
            FactUnread::Table { .. } => "Table",
            FactUnread::Malformed { .. } => "Malformed",
            FactUnread::Regions { .. } => "Regions",
            FactUnread::Impls { .. } => "Impls",
            FactUnread::Bound { .. } => "Bound",
            FactUnread::Rpitit { .. } => "Rpitit",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CopyImpl {
    None,
    Positive,
    Negative,
}

/// Whether `trait_` has a positive, negative, or no explicit impl for `adt`.
fn copy_impl_state<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    trait_: Option<tc::ItemKey>,
    adt: tc::ItemKey,
) -> Result<CopyImpl, ImplsUnknown> using alloc: Alloc<'_> {
    let trait_ = trait_.ok_or(ImplsUnknown::NoLangItem)?;
    let shape = tc::Shape::Adt(adt);
    // Keep the owned answer across mutable head queries. Only a partial answer needs a copy.
    let answer = answer_impls(r, trait_, shape);
    let copy;
    let list = if let Some(answer) = &answer {
        answer.as_slice()
    } else {
        let partial = partial_impls(r, trait_, shape)?;
        copy = Covariant::new(Vec::from_slice(partial), alloc);
        copy.as_slice()
    };
    let mut saw_neg = false;
    for &imp in list.iter() {
        // The impl's polarity is its head's: one not made is not known, never taken as
        // positive (that took the ADT as `Copy` on no answer and accepted a use after a move).
        if !r.store.impls.contains_key(&imp) {
            let lib = r.keys.library_in(r.names, imp).ok_or(ImplsUnknown::ImplUnmade { imp, why: AdtUnmade::NoLibraryKey })?;
            ensure_why(r, Want::Impl(lib)).map_err(|class| ImplsUnknown::ImplUnmade { imp, why: AdtUnmade::Head(class) })?;
        }
        match r.store.impls.get(&imp).map(|h| h.polarity) {
            Some(tc::ImplPolarity::Positive) => return Ok(CopyImpl::Positive),
            Some(tc::ImplPolarity::Negative) => saw_neg = true,
            Some(tc::ImplPolarity::Reservation) => {}
            None => return Err(ImplsUnknown::ImplUnmade { imp, why: AdtUnmade::NoRow }),
        }
    }
    Ok(if saw_neg { CopyImpl::Negative } else { CopyImpl::None })
}

/// Whether an `AUTO_COPY_PUB` struct `root` is `Copy` (for instantiations where its required
/// generic parameters are `Copy`), pushing its required-parameter mask onto `need` when
/// `generics > 0`. Iterative worklist (no recursion), bounded to [`MOST_AUTO_COPY_STEPS`].
/// `Ok((false, None))` only for a field type that is not `Copy`; a fact the walk could not read
/// (a head not made, a node of the table, the selection's answer, the bound) is the error,
/// never "not `Copy`" (that refused a valid copy as a move).
fn auto_copy_of<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: BorrowLangs,
    root: tc::ItemKey,
    need: &mut Covariant<'a, Vec<bool>>,
) -> Result<(bool, Option<(u32, u32)>), FactUnread> using alloc: Alloc<'a> {
    let generics = r.store.adts.get(&root).ok_or(FactUnread::Unmade { item: root, why: AdtUnmade::NoRow, what: "an auto-`Copy` struct's row" })?.generics;
    let start = need.len();
    let bound = FactUnread::Bound { item: root, what: "a body's copy-argument masks", most: u32::MAX };
    let offset = u32::try_from(start).map_err(|_| bound)?;
    let end = offset.checked_add(generics).ok_or(bound)?;
    need.resize(usize::try_from(end).map_err(|_| bound)?, false);
    let walked = auto_copy_walk(r, langs, root, start, need);
    if matches!(walked, Ok(true)) && generics > 0 {
        return Ok((true, Some((offset, generics))));
    }
    need.truncate(start);
    walked.map(|copy| (copy, None))
}

/// The most steps one [`auto_copy_of`] walk takes (rule 18): past it, the walk is refused by
/// name ([`FactUnread::Bound`]), never answered "not `Copy`".
const MOST_AUTO_COPY_STEPS: u32 = 256;

/// [`auto_copy_of`]'s walk of `root`'s fields: whether every field is `Copy`, each type
/// parameter a field needs `Copy` set in `need[start..]`.
fn auto_copy_walk<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    langs: BorrowLangs,
    root: tc::ItemKey,
    start: usize,
    need: &mut Covariant<'a, Vec<bool>>,
) -> Result<bool, FactUnread> using alloc: Alloc<'a> {
    use tc::PNode as N;
    const WHAT: &str = "an auto-`Copy` struct's field types";
    let table = |error| FactUnread::Table { item: Some(root), what: WHAT, error };
    let mut stack = Covariant::new(Vec::<(tc::PTy, Option<usize>)>::new(), alloc);
    let mut envs = Covariant::new(Vec::<(Option<usize>, tc::List)>::new(), alloc);
    let mut nested_need: Covariant<'a, Vec<bool>> = Covariant::new(Vec::new(), alloc);
    if let Some(row) = r.store.adts.get(&root) {
        for f in row.fields.iter() {
            stack.push((f.ty, None));
        }
    }
    let mut steps = 0u32;
    while let Some((ty, env)) = stack.pop() {
        steps += 1;
        if steps > MOST_AUTO_COPY_STEPS {
            return Err(FactUnread::Bound { item: root, what: WHAT, most: MOST_AUTO_COPY_STEPS });
        }
        let node = r.store.tys.view().node(ty).map_err(table)?;
        match node {
            N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Never | N::Ptr(..)
            | N::FnDef(..) | N::FnPtr(..) | N::ConstValue { .. } | N::ConstParam(_)
            | N::Ref(tc::Mutbl::Not, _) => {}
            N::Array(inner, _) | N::Pat(inner, _) => {
                stack.push((inner, env));
            }
            N::Tuple(l) | N::Record(_, l) | N::Union(l) => {
                for &item in r.store.tys.view().list(l).map_err(table)? {
                    stack.push((item, env));
                }
            }
            N::Param(p) => match env {
                None => {
                    let slot = need
                        .as_mut_slice().get_mut(start..).and_then(|mask| mask.get_mut(blaze_own::blaze_int::idx(p)))
                        .ok_or(FactUnread::Malformed { item: root, what: "an auto-`Copy` struct's field names a type parameter past its generics" })?;
                    *slot = true;
                }
                Some(e) => {
                    let &(parent, args_list) =
                        envs.as_slice().get(e).ok_or(FactUnread::Malformed { item: root, what: "an auto-`Copy` walk's environment was not pushed" })?;
                    let items = r.store.tys.view().list(args_list).map_err(table)?;
                    let &arg = items
                        .get(blaze_own::blaze_int::idx(p))
                        .ok_or(FactUnread::Malformed { item: root, what: "a nested ADT's field names a type parameter past its arguments" })?;
                    stack.push((arg, parent));
                }
            },
            N::Adt(nested_k, nested_args) => {
                if !r.store.adts.contains_key(&nested_k) {
                    let lib = r.keys.library_in(r.names, nested_k).ok_or(FactUnread::Unmade {
                        item: nested_k,
                        why: AdtUnmade::NoLibraryKey,
                        what: "an ADT an auto-`Copy` struct's field names",
                    })?;
                    ensure_fact(r, nested_k, Want::Adt(lib), "an ADT an auto-`Copy` struct's field names")?;
                }
                let copy = copy_impl_state(r, langs.copy, nested_k).map_err(|why| FactUnread::Impls { adt: nested_k, fact: "Copy", why })?;
                match copy {
                    CopyImpl::Positive => {
                        nested_need.clear();
                        let mask = fields::copy_args_of(r, langs, nested_k, Some(true), &mut nested_need, alloc)?;
                        let args = r.store.tys.view().list(nested_args).map_err(table)?;
                        let flags = mask.and_then(|(start, len)| {
                            let start = usize::try_from(start).ok()?;
                            if usize::try_from(len).ok()? != args.len() {
                                return None;
                            }
                            nested_need.as_slice().get(start..start + args.len())
                        });
                        // Without an exact mask every argument is required.
                        for (i, &arg) in args.iter().enumerate() {
                            if flags.and_then(|f| f.get(i)) != Some(&false) {
                                stack.push((arg, env));
                            }
                        }
                    }
                    CopyImpl::None if r.store.is_auto_copy_pub(r.names, r.keys, nested_k) => {
                        // No `Drop` impl (none without the lang item) and no negative `Clone`
                        // impl: each asked in turn, an unanswered one the walk's error.
                        let has_drop = match has_impl(r, langs.drop, nested_k) {
                            Ok(has) => has,
                            Err(ImplsUnknown::NoLangItem) => false,
                            Err(why) => return Err(FactUnread::Impls { adt: nested_k, fact: "Drop", why }),
                        };
                        if has_drop {
                            return Ok(false);
                        }
                        match copy_impl_state(r, langs.clone, nested_k) {
                            Ok(CopyImpl::Negative) => return Ok(false),
                            Ok(CopyImpl::None | CopyImpl::Positive) | Err(ImplsUnknown::NoLangItem) => {}
                            Err(why) => return Err(FactUnread::Impls { adt: nested_k, fact: "Clone", why }),
                        }
                        let env_id = envs.len();
                        envs.push((env, nested_args));
                        let nrow = r.store.adts.get(&nested_k).ok_or(FactUnread::Unmade {
                            item: nested_k,
                            why: AdtUnmade::NoRow,
                            what: "an ADT an auto-`Copy` struct's field names",
                        })?;
                        for f in nrow.fields.iter() {
                            stack.push((f.ty, Some(env_id)));
                        }
                    }
                    CopyImpl::None | CopyImpl::Negative => return Ok(false),
                }
            }
            N::Str | N::Slice(_) | N::Ref(tc::Mutbl::Mut, _) | N::OutRef(_) | N::Closure { .. }
            | N::Future(..) | N::Coroutine { .. } | N::Alias { .. } | N::Opaque(..) | N::Infer
            | N::Error | N::Dynamic(_) | N::ExTrait(..) | N::ExProj { .. } | N::ExAuto(_)
            | N::Foreign(_) => return Ok(false),
        }
    }
    Ok(true)
}

/// Whether `trait_` has an impl for the ADT `adt`: refused when the question could not be
/// answered (no such lang item, or the selection could not be made), with why.
fn has_impl<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, trait_: Option<tc::ItemKey>, adt: tc::ItemKey) -> Result<bool, ImplsUnknown> {
    let trait_ = trait_.ok_or(ImplsUnknown::NoLangItem)?;
    let shape = tc::Shape::Adt(adt);
    if let Some(v) = answer_impls(r, trait_, shape) {
        return Ok(!v.is_empty());
    }
    partial_impls(r, trait_, shape).map(|v| !v.is_empty())
}

// A known impl survives any refused candidate. Only a negative answer needs all candidates.
fn partial_impls<'r, 'n, S: NamesSource<'n>>(
    r: &'r Records<'_, 'n, S>,
    trait_: tc::ItemKey,
    shape: tc::Shape,
) -> Result<&'r [tc::ItemKey], ImplsUnknown> {
    let b = r.buckets.as_ref().ok_or(ImplsUnknown::NotAnswered)?;
    if let Some(got) = b.impls_of(trait_, shape) {
        if !got.is_empty() {
            return Ok(got);
        }
    }
    let (candidate, why) = b.trait_gap(trait_, shape).ok_or(ImplsUnknown::NotAnswered)?;
    let mut said = Words::EMPTY;
    let _ = write!(said, "candidate {candidate:x}, header `");
    if let Some(t) = r.names.signature_text_of(candidate) {
        for (i, word) in t.impl_header.unwrap_or(t.text).split_whitespace().take(24).enumerate() {
            let _ = write!(said, "{}{word}", if i == 0 { "" } else { " " });
        }
    } else {
        let _ = write!(said, "(no text)");
    }
    let _ = write!(said, "`: {why}");
    Err(ImplsUnknown::RefusedCandidate { candidate, krate: b.krate(candidate), why: said })
}

/// At most [`Words::MOST`] bytes of a refusal's words, kept inline so the refusal stays a
/// `Copy` value; words past the bound are cut at a character's boundary and marked `...`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Words {
    len: u16,
    cut: bool,
    bytes: [u8; Words::MOST],
}

impl Words {
    pub const MOST: usize = 400;
    pub const EMPTY: Words = Words { len: 0, cut: false, bytes: [0u8; Words::MOST] };

    pub fn as_str(&self) -> &str {
        // Only whole characters are ever written ([`Words::write_str`]): always UTF-8.
        core::str::from_utf8(self.bytes.get(..usize::from(self.len)).unwrap_or_default()).unwrap_or("")
    }
}

impl core::fmt::Write for Words {
    /// Appends as much of `s` as fits before the last three bytes, cut at a character's
    /// boundary; a cut writes `...` there and keeps the rest out.
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        if self.cut {
            return Ok(());
        }
        let at = usize::from(self.len);
        let room = (Words::MOST - 3).saturating_sub(at);
        let mut end = s.len().min(room);
        while !s.is_char_boundary(end) {
            end -= 1;
        }
        self.bytes.get_mut(at..at + end).ok_or(core::fmt::Error)?
            .copy_from_slice(s.as_bytes().get(..end).ok_or(core::fmt::Error)?);
        let mut len = at + end;
        if end < s.len() {
            self.bytes.get_mut(len..len + 3).ok_or(core::fmt::Error)?.copy_from_slice(b"...");
            len += 3;
            self.cut = true;
        }
        self.len = u16::try_from(len).map_err(|_| core::fmt::Error)?;
        Ok(())
    }
}

impl core::fmt::Debug for Words {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

/// Why the selection gave no answer to "does this ADT implement this trait": each a named
/// refusal, never an empty answer taken as no.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplsUnknown {
    /// The program has no lang item for the trait asked about (`copy`, `drop`).
    NoLangItem,
    /// The question was not answered: the trait's head or the question's fill (the
    /// candidates' headers lowered, then the answer) refused.
    NotAnswered,
    /// A candidate impl of the trait at the asked shape was refused, so the answer may miss
    /// it: the least such candidate by key, the crate it is written in when known, and the
    /// candidate's key, header and why it was refused, in words.
    RefusedCandidate { candidate: blaze_id::ItemKey, krate: Option<usize>, why: Words },
    /// An impl the selection answered with (checker key `imp`) has no head here, so its
    /// polarity is not known: why its head was not made.
    ImplUnmade { imp: tc::ItemKey, why: AdtUnmade },
}

/// The facts of the body of `owner` checked as `c`, gathered before it is lowered: per ADT its
/// record type names (asked of the store when not made yet), its fields, whether it is `Copy`
/// and implements `Drop` (asked of the selection), whether it declares lifetimes; per callee
/// (and the owner) its head made, whether it writes lifetimes and takes `&self`, its generic
/// shape and its clauses' outlives and ties, each over its head record's regions (D148; no
/// fn's text is read: the lowering reads the signature column itself, [`BorrowFacts::read_by`]).
/// THE ONE HOME of this gathering: the command
/// ([`ProjectWorld::check_borrows`]) and the census (tests/flow_census.rs) both call it.
pub fn gather_facts<'n, 'a, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, owner: tc::ItemKey, c: &tc::Checked<'_>, langs: BorrowLangs, alloc: Alloc<'a>) -> BorrowFacts<'a> {
    gather_facts_planted(r, owner, c, langs, FactsPlant::None, alloc)
}

/// A provider of [`gather_facts`] turned off, for a test's control (rule 23: the cause removed,
/// the effect gone). Never used by the command.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactsPlant {
    /// Every provider on: what the command runs.
    None,
    /// No field's regions (`Facts::field_regions` answers nothing).
    NoFieldRegions,
    /// No `Copy` impl read (`Facts::copy_args` answers nothing).
    NoCopyArgs,
    /// The lowering given no head records' regions (blaze-borrow `NoRegions`): every call
    /// and body that carries a lifetime refused `RegionsUnread`. Its name is the old control's
    /// (heads read with no alias world): the producer now expands an alias where it lays a
    /// head's column (D148, piece L1a), so removing the column is what removes that cause.
    NoAliases,
    /// No closure requirement filed (borrows_nested.rs `Requirements` left empty): each
    /// closure's and nested async block's outlives result is then the `NestedOutlives`
    /// refusal, as before the wiring (lanes B11, B14).
    NoClosureRequirements,
    /// No ADT's variances filed (`Facts::adt_variances` answers nothing): every parameter of
    /// every ADT is related both ways (invariant), as before piece B13.
    NoVariances,
    /// Every lifetime a fn-pointer type's binder binds read as FREE (`Facts::fn_binders`
    /// false): the body's own a placeholder like a named lifetime, a call through a fn-pointer
    /// parameter relating it to the parameter's own position, as before lane B15 a reading that
    /// knew no binder would.
    FnBindersFree,
    /// No trait's and no alias's lifetime count filed (`Facts::trait_lifetimes` and
    /// `Facts::alias_lifetimes` answer nothing): the one call rule refuses each call whose
    /// contract holds an alias or a trait reference by `Count`, and each selected impl read
    /// for an associated value by `HeadUnread`, as before the counts reached the flows
    /// (borrows_nested.rs `NestedFacts`).
    NoTraitCounts,
}

/// [`gather_facts`] with one provider turned off ([`FactsPlant`]).
#[doc(hidden)]
pub fn gather_facts_planted<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: tc::ItemKey,
    c: &tc::Checked<'_>,
    langs: BorrowLangs,
    plant: FactsPlant,
    alloc: Alloc<'a>,
) -> BorrowFacts<'a> {
    with alloc = alloc {
        gather_facts_in(r, owner, c, langs, plant)
    }
}

#[derive(Clone, Copy)]
struct GatherCtx<'b, 'c> {
    owner: tc::ItemKey,
    c: &'c tc::Checked<'b>,
    langs: BorrowLangs,
    plant: FactsPlant,
}

struct GatherWork<'a> {
    items: Covariant<'a, Vec<u128>>,
    opaques: Covariant<'a, Vec<u128>>,
    traits: Covariant<'a, Vec<u128>>,
    selected: Covariant<'a, Vec<(u128, Option<tc::Name>)>>,
}

impl<'a> GatherWork<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            items: Covariant::new(Vec::new(), alloc),
            opaques: Covariant::new(Vec::new(), alloc),
            traits: Covariant::new(Vec::new(), alloc),
            selected: Covariant::new(Vec::new(), alloc),
        }
    }
}

fn gather_facts_in<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: tc::ItemKey,
    c: &tc::Checked<'_>,
    langs: BorrowLangs,
    plant: FactsPlant,
) -> BorrowFacts<'a> using alloc: Alloc<'a> {
    let ctx = GatherCtx { owner, c, langs, plant };
    let mut g = BorrowFacts::new_in(alloc);
    g.fn_binders = plant != FactsPlant::FnBindersFree;
    g.relates_nothing = langs.relates_nothing;
    g.fn_traits = langs.fn_traits;
    g.future_trait = langs.future;
    g.pin = langs.pin;
    g.into_future_trait = super::langs::find(r.index, crate::resolve::Paths { names: r.names }, tc::LangItem::IntoFuture).ok().flatten().map(checker_of);
    g.from_trait = super::langs::find(r.index, crate::resolve::Paths { names: r.names }, tc::LangItem::From).ok().flatten().map(checker_of);
    g.discriminant_kind = langs.discriminant_kind;
    g.pointee = langs.pointee;
    g.try_as_dyn = langs.try_as_dyn;
    // A `const` or `static` item's body (module-level, local in a fn/macro, associated, or
    // anonymous) is a constant initializer: its extending borrows' temporaries live for `'static`
    // (the Reference, "Temporary lifetime extension").
    g.constant_initializer = matches!(
        super::by_origin::kind_of_key(r.names, &*r.keys, owner),
        Ok(
            super::by_origin::KeyKind::Item(super::by_origin::ItemKind::Const(_) | super::by_origin::ItemKind::Static(_))
                | super::by_origin::KeyKind::MemberConst { .. }
                | super::by_origin::KeyKind::Anon { .. }
        )
    );
    let param_outlives = gather_owner_param_bounds(r, owner, langs, &mut g);
    let mut work = GatherWork::new_in(alloc);
    gather_callees_and_seeds(r, ctx, &mut g, &mut work);
    gather_selected_impls_and_traits(r, ctx, &mut g, &mut work);
    gather_transitive_trait_heads(r, owner, &mut g, &mut work);
    let mut owner_copy_adts = Covariant::new(Vec::<u128>::new(), alloc);
    if let Some(copy_tr) = langs.copy {
        gather_alias_copy(r, ctx, copy_tr, &mut g, &mut owner_copy_adts);
    }
    gather_rpitit_metadata(r, &mut g, &mut work);
    let adts = collect_body_adts(r, c, &g, &work);
    // The types the owner assumes well-formed (RFC 1214): its signature's and its impl's
    // header's, laid now; the ADTs they name join the roots of the ADT facts.
    let implied_in = owner_implied_input(r, owner, alloc);
    let mut roots = Covariant::new(Vec::with_capacity(adts.len()), alloc);
    roots.extend_from_slice(&adts);
    roots.extend_from_iter(implied_in.adts());
    roots.sort_unstable();
    dedup_sorted(&mut roots);
    // The variance of every parameter of every ADT of the body's types, and of the ADTs their
    // fields name, and their outlives requirements (adt_facts.rs, D190 point 2): one fixed
    // point per group, before the rows below take each answer. Each ADT it read is a row of
    // the body's read list (rule 21).
    let adt_facts = if plant == FactsPlant::NoVariances { None } else { Some(adt_facts_of(r, &roots)) };
    if let Some(t) = &adt_facts {
        for (k, input) in t.reads() {
            g.reads.push(Read {
                fact: super::reads::Fact { kind: super::reads::FactKind::BorrowAdt, key: k, detail: super::adt_facts::ADT_FACTS_DETAIL },
                answer: Some(input),
            });
        }
        // The owner's implied bounds, from the same table; what it read of the owner and its
        // impl is a row each.
        g.implied_state = Some(implied_in.solve(t, &mut g.implied));
        for (k, digest) in implied_in.reads() {
            g.reads.push(Read {
                fact: super::reads::Fact { kind: super::reads::FactKind::BorrowHead, key: k, detail: super::adt_facts::IMPLIED_DETAIL },
                answer: Some(digest),
            });
        }
    }
    gather_adt_rows(r, ctx, &adts, adt_facts.as_ref(), &mut g);
    gather_inst_drop_and_copy(r, ctx, adt_facts.as_ref(), owner_copy_adts.as_slice(), &mut g);
    ensure_deref_selected_impls(r, &mut g, &mut work.selected);
    // From here the records are only read. Each head's regions (D148) are its head record's,
    // read in place through ONE reader (head_record.rs `RegionReader` over `Store::regions`):
    // no fn's text is read here, and a head whose regions were not made (no record, the head
    // refused, an old form) is named by the lowering at the call that needs them
    // (`Form::RegionsUnread`), never related under a guess.
    {
        let regions = r.store.regions.reader(alloc);
        gather_head_reads_and_shapes(r, ctx, &param_outlives, &work, &regions, &mut g);
        gather_trait_and_alias_counts(r, ctx, &work, &roots, &regions, &mut g);
    }
    resolve_rpitit_alias_counts(r, &mut g);
    g.items = work.items;
    g
}

// The owner's `T: Copy` and transitive supertrait `T: 'r` clauses (own and inherited),
// including transitive supertraits (`T: Tr` where `trait Tr: Copy` or `trait Tr: 'static`,
// e.g. `Planted<P>: Copy`, `Relation: 'static`, `Prefab: 'static`, or parameterized
// `L: LoadItems<'a>` where `trait LoadItems<'a>: 'a` implies `L: 'a`). Each inspected
// trait's direct `Self` supertraits and `Self: 'r` outlives bounds are filed as a
// `BorrowHead` read row (rule 21).
fn collect_owner_param_traits<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    owner: tc::ItemKey,
    langs: BorrowLangs,
    g: &mut BorrowFacts<'a>,
    lt_pool: &mut Vec<Option<tc::regions::Region>>,
    param_traits: &mut Vec<(u32, tc::ItemKey, usize, usize)>,
) using alloc: Alloc<'a> {
    let owner_regions = r.store.regions.reader(alloc);
    // Kept as read: an error is the body's refusal where a clause's lifetimes are needed
    // (before, `.ok()` and the clause taken with no lifetimes).
    let owner_views = owner_regions.clauses(owner);
    // An owner whose outlives hold a type clause (`T: 'a`) reads its clause columns, so
    // the read is filed (rule 21); an unread outlives list is noted and the read filed.
    let mut read_owner_clauses = match owner_regions.outlives(owner) {
        Ok(os) => has_type_bounds(os),
        Err(unread) => {
            if !(g.constant_initializer && unread.why == tc::region_facts::UnreadWhy::NoHead) {
                note_unread(&mut g.unread, FactUnread::Regions { what: "the owner's outlives, for whether its clause columns are read", unread });
            }
            true
        }
    };
    if let Some(head) = r.store.fns.get(&owner) {
        if let super::types::SelfTy::Trait(lib) = head.self_ {
            let tk = checker_of(lib);
            let lt_start = lt_pool.len();
            if let Ok(params) = owner_regions.lifetime_params(tk) {
                for i in 0..params.count() {
                    lt_pool.push(Some(tc::regions::Region::Param(i)));
                }
            }
            param_traits.push((0, tk, lt_start, lt_pool.len() - lt_start));
        }
    }
    if let Some(p) = r.store.preds.get(&owner) {
        let tys = r.store.tys.view();
        let mut index = Covariant::new(Map::new(), alloc);
        if let Ok(views) = owner_views {
            for (at, cv) in views.iter().enumerate().rev() {
                index.insert(cv.nth, at);
            }
        }
        for (nth, c) in p.clauses.iter().enumerate() {
            if let Some((trait_, first)) = trait_subject(tys, c) {
                if let Ok(tc::PNode::Param(i)) = tys.node(first) {
                    if Some(trait_) == langs.copy {
                        g.param_copy.push(i);
                    } else {
                        let lt_start = lt_pool.len();
                        let views = match owner_views {
                            Ok(views) => Some(views),
                            Err(unread) => {
                                note_unread(&mut g.unread, FactUnread::Regions { what: "the owner's clause columns, for a parameter's trait lifetimes", unread });
                                None
                            }
                        };
                        if let Some(views) = views {
                            if let Ok(nth_u32) = u32::try_from(nth) {
                                if let Some(&at) = index.get().0.get(&nth_u32) {
                                    if let Some(cv) = views.get(at) {
                                        read_owner_clauses = true;
                                        for &reg in cv.col.own() {
                                            lt_pool.push(match reg {
                                                tc::regions::Region::Static | tc::regions::Region::Param(_) => Some(reg),
                                                tc::regions::Region::Late { .. } => None,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        param_traits.push((i, trait_, lt_start, lt_pool.len() - lt_start));
                    }
                }
            }
        }
    }
    if read_owner_clauses {
        g.reads.push(clauses_read(owner.0, &owner_regions, r.store.tys.view(), alloc));
    }
}

fn has_type_bounds(bounds: &[tc::region_facts::Outlives]) -> bool {
    bounds.iter().any(|o| matches!(o, tc::region_facts::Outlives::Type { .. }))
}

fn trait_subject(tys: tc::PTys<'_>, clause: &tc::PClause) -> Option<(tc::ItemKey, tc::PTy)> {
    let tc::PClause::Trait { trait_, args } = *clause else { return None };
    Some((trait_, *tys.list(args).ok()?.first()?))
}

fn ensure_trait_members<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>, t: tc::ItemKey, unread: &mut Option<FactUnread>, what: &'static str,
) {
    if matches!(r.store.trait_defs.probe(t), super::heads::CacheHit::Unknown) {
        if let Some(lib) = r.keys.library_in(r.names, t) {
            noted(unread, ensure_fact(r, t, Want::Members(lib), what));
        } else {
            note_unread(unread, FactUnread::Unmade { item: t, why: AdtUnmade::NoLibraryKey, what });
        }
    }
}

// Reuse scratch across the walk. File one read for each inspected trait,
// including an absent definition, even if another path reaches it later.
struct CopySupers<'a> {
    direct: Covariant<'a, Vec<u128>>,
    outlives: Covariant<'a, Vec<tc::regions::Region>>,
    recorded: Covariant<'a, Set<tc::ItemKey>>,
}

impl<'a> CopySupers<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            direct: Covariant::new(Vec::new(), alloc),
            outlives: Covariant::new(Vec::new(), alloc),
            recorded: Covariant::new(Set::new(), alloc),
        }
    }

    fn read<'n, S: NamesSource<'n>>(
        &mut self, r: &mut Records<'_, 'n, S>, t: tc::ItemKey, g: &mut BorrowFacts<'_>, what: &'static str,
    ) -> bool using alloc: Alloc<'_> {
        ensure_trait_members(r, t, &mut g.unread, what);
        let Some(def) = r.store.trait_defs.probe(t).loaded() else {
            if self.recorded.insert(t) {
                g.reads.push(copy_supertrait_read(t.0, None));
            }
            return false;
        };
        trait_self_supers(def, r.store.tys.view(), &mut self.direct, &mut self.outlives);
        if self.recorded.insert(t) {
            g.reads.push(copy_supertrait_read(t.0, Some((&self.direct, &self.outlives))));
        }
        true
    }
}

fn gather_owner_param_bounds<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: tc::ItemKey,
    langs: BorrowLangs,
    g: &mut BorrowFacts<'a>,
) -> Covariant<'a, Vec<(u32, tc::regions::Region)>> using alloc: Alloc<'a> {
    let mut param_outlives = Covariant::new(Vec::<(u32, tc::regions::Region)>::new(), alloc);
    let mut lt_pool = Covariant::new(Vec::<Option<tc::regions::Region>>::new(), alloc);
    let mut param_traits = Covariant::new(Vec::<(u32, tc::ItemKey, usize, usize)>::new(), alloc);
    collect_owner_param_traits(r, owner, langs, g, &mut lt_pool, &mut param_traits);
    if !param_traits.is_empty() {
        let mut visited = Covariant::new(Vec::<(tc::ItemKey, usize, usize)>::new(), alloc);
        let mut stack = Covariant::new(Vec::<(tc::ItemKey, usize, usize)>::new(), alloc);
        let mut supers = CopySupers::new(alloc);
        let mut clauses_recorded = Covariant::new(Set::new(), alloc);
        let mut known = Covariant::new(Map::<u32, (bool, bool)>::new(), alloc);
        for &param in g.param_copy.iter() {
            known.insert(param, (true, false));
        }
        let mut next_view = Covariant::new(Vec::new(), alloc);
        for &(param, start_trait, start_lo, start_len) in param_traits.iter() {
            let (mut found_copy, mut found_static) = known.get().0.get(&param).copied().unwrap_or((false, false));
            if found_copy && found_static {
                continue;
            }
            visited.clear();
            stack.clear();
            stack.push((start_trait, start_lo, start_len));
            'walk: while let Some((t, t_lo, t_len)) = stack.pop() {
                if Some(t) == langs.copy {
                    found_copy = true;
                    if found_static {
                        break;
                    }
                    continue;
                }
                if visited.len() >= 64 {
                    continue;
                }
                for &(vk, vlo, vlen) in visited.iter() {
                    if vk == t && lt_pool.as_slice().get(vlo..).and_then(|v| v.get(..vlen))
                        .is_some_and(|v| Some(v) == lt_pool.as_slice().get(t_lo..).and_then(|u| u.get(..t_len)))
                    {
                        continue 'walk;
                    }
                }
                visited.push((t, t_lo, t_len));
                if !supers.read(r, t, g, "a parameter's trait, for its `Copy` and outlives supertraits") {
                    continue;
                }
                let tys = r.store.tys.view();
                let map_region = |reg, pool: &[Option<tc::regions::Region>]| match reg {
                    tc::regions::Region::Static => Some(reg),
                    tc::regions::Region::Param(k) => usize::try_from(k).ok()
                        .and_then(|i| pool.get(t_lo..t_lo + t_len)?.get(i).copied().flatten()),
                    tc::regions::Region::Late { .. } => None,
                };
                for &reg in supers.outlives.iter() {
                    if let Some(mapped) = map_region(reg, &lt_pool) {
                        found_static |= mapped == tc::regions::Region::Static;
                        param_outlives.push((param, mapped));
                    }
                }
                if found_copy && found_static {
                    break;
                }
                let t_regions = r.store.regions.reader(alloc);
                let t_views = if !supers.direct.is_empty() && t_len > 0 {
                    if clauses_recorded.insert(t) {
                        g.reads.push(clauses_read(t.0, &t_regions, r.store.tys.view(), alloc));
                    }
                    match t_regions.clauses(t) {
                        Ok(views) => Some(views),
                        Err(unread) => {
                            note_unread(&mut g.unread, FactUnread::Regions { what: "a supertrait's clause columns, for its lifetimes", unread });
                            None
                        }
                    }
                } else {
                    None
                };
                // Keep the original clause order per supertrait, including
                // repeated bounds with different lifetime substitutions.
                // Clearing a retained map would scan the largest previous capacity.
                let mut by_trait = Covariant::new(Map::new(), alloc);
                next_view.clear();
                let views = t_views.unwrap_or(&[]);
                for (at, cv) in views.iter().enumerate().rev() {
                    let index = next_view.len();
                    let mut next = None;
                    if let Ok(tc::PNode::ExTrait(ct, args)) = tys.node(cv.col.ty()) {
                        if let Ok(list) = tys.list(args) {
                            if list.first().is_some_and(|&first| matches!(tys.node(first), Ok(tc::PNode::Param(0)))) {
                                next = by_trait.insert(ct, index);
                            }
                        }
                    }
                    next_view.push((at, next));
                }
                for &sup in supers.direct.iter() {
                    let key = tc::ItemKey(sup);
                    let mut cursor = by_trait.get().0.get(&key).copied();
                    if cursor.is_none() {
                        stack.push((key, 0, 0));
                    }
                    while let Some(i) = cursor {
                        let Some(&(at, next)) = next_view.as_slice().get(i) else {
                            note_unread(&mut g.unread, FactUnread::Malformed { item: key, what: "supertrait view link" });
                            break;
                        };
                        let Some(view) = views.get(at) else {
                            note_unread(&mut g.unread, FactUnread::Malformed { item: key, what: "supertrait view" });
                            break;
                        };
                        let start = lt_pool.len();
                        for &reg in view.col.own() {
                            let mapped = map_region(reg, &lt_pool);
                            lt_pool.push(mapped);
                        }
                        stack.push((key, start, lt_pool.len() - start));
                        cursor = next;
                    }
                }
            }
            let previous = known.insert(param, (found_copy, found_static));
            if found_copy && !matches!(previous, Some((true, _))) {
                g.param_copy.push(param);
            }
        }
    }
    g.param_copy.sort_unstable();
    dedup_sorted(&mut g.param_copy);
    param_outlives.sort_unstable();
    dedup_sorted(&mut param_outlives);
    param_outlives
}

// Ensure callees, FnDef value items, selected impls, and supertrait heads BEFORE collecting
// ADTs so every ADT named inside a signature, selected impl header/assoc value, or supertrait
// clause gets its `AdtFacts` and variances (preventing `Count/Contract/AdtLifetimes`).
fn gather_callees_and_seeds<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    g: &mut BorrowFacts<'a>,
    work: &mut GatherWork<'a>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, .. } = ctx;
    let items: &mut Vec<u128> = &mut work.items;
    let opaques: &mut Vec<u128> = &mut work.opaques;
    let traits: &mut Vec<u128> = &mut work.traits;
    for k in c.callees.column::<1>().iter() {
        items.push(k.0);
    }
    let mut has_value_callable = false;
    for &node in c.types.view().nodes() {
        if let tc::PNode::FnDef(k, _) = node {
            items.push(k.0);
        } else if let tc::PNode::Opaque(k, _) = node {
            opaques.push(k.0);
        } else if let tc::PNode::ExTrait(k, _) | tc::PNode::ExProj { trait_: k, .. } | tc::PNode::Alias { trait_: k, .. } = node {
            traits.push(k.0);
        } else if matches!(node, tc::PNode::FnPtr(..) | tc::PNode::Dynamic(_)) {
            has_value_callable = true;
        }
    }
    if has_value_callable {
        for d in c.expr_defs.column::<1>().iter() {
            if let tc::Def::Static(k, _) | tc::Def::Const(k) = *d {
                items.push(k.0);
            }
        }
    }
    items.push(owner.0);
    items.sort_unstable();
    dedup_sorted(items);
    opaques.sort_unstable();
    dedup_sorted(opaques);
    for &k in items.iter() {
        let key = tc::ItemKey(k);
        // A callee's, value's or container's head not made is the body's refusal (before, each
        // `ensure_one` answer was dropped and the callee filed `NotMade` with no why).
        const CALLEE: &str = "a callee or value item the body names";
        if !r.store.fns.contains_key(&key) && !r.store.ctors.contains_key(&key) {
            use blaze_surface::ItemDetail as Detail;
            const CTOR: &str = "an ADT, a constructor the body names";
            match r.keys.origin(key).cloned() {
                Some(Origin::Item(lib)) => {
                    let detail = r.names.detail_of(lib);
                    if let Some(Detail::Variant { .. }) = detail {
                        if let Some((parent, _)) = r.names.variant_of(lib) {
                            noted(&mut g.unread, ensure_fact(r, checker_of(parent), Want::Adt(parent), "a variant's enum, a constructor the body names"));
                        }
                    } else if let Some(Detail::Struct | Detail::Enum | Detail::Union) = detail {
                        noted(&mut g.unread, ensure_fact(r, key, Want::Adt(lib), CTOR));
                    } else {
                        noted(&mut g.unread, ensure_fact(r, key, Want::Fn(lib), CALLEE));
                    }
                }
                Some(Origin::Member { container, kind, .. }) => {
                    if let Some(lib) = r.keys.library_in(r.names, container) {
                        let detail = r.names.detail_of(lib);
                        if let Some(Detail::Impl | Detail::Trait) = detail {
                            noted(&mut g.unread, container_head(r, container, lib, matches!(detail, Some(Detail::Trait))));
                        } else if kind == super::keys::MemberKind::Ctor && matches!(detail, Some(Detail::Struct | Detail::Enum | Detail::Union)) {
                            noted(&mut g.unread, ensure_fact(r, container, Want::Adt(lib), CTOR));
                        }
                    } else {
                        note_unread(&mut g.unread, FactUnread::Unmade { item: container, why: AdtUnmade::NoLibraryKey, what: "a member's container" });
                    }
                    if let Some(w) = member_fn_want(r.names, &*r.keys, key) {
                        noted(&mut g.unread, ensure_fact(r, key, w, CALLEE));
                    }
                }
                None => {}
            }
        }
        if let Some(f) = r.store.fns.get(&key) {
            g.callees.push((k, callee_facts(r.store.tys.view(), f)));
        } else if r.store.ctors.contains_key(&key) {
            g.callees.push((k, CalleeFacts { writes_lifetimes: true, self_ref: false, c_variadic: false }));
        } else {
            g.reads.push(head_read(k, HeadAnswer::NotMade));
        }
    }
    noted(&mut g.unread, gather_callee_param_views(r, owner, items.as_slice(), &mut g.callee_param_views));
}

type ViewAlloc = blaze_own::SharedAlloc<'static>;
type ViewRead = super::tables::recorder::TableRead;
type Summary = Arc<MethodSummary, ViewAlloc>;
type ViewCell = std::sync::OnceLock<Option<Summary>>;
type ViewKey = (blaze_id::ContentId, blaze_id::ContentId, Option<blaze_id::ContentId>, tc::ItemKey, bool, bool);

/// One request's immutable member groups. Only direct facts are caller-independent.
/// Never put the owner's exclusion or the bounded transitive closure in this table.
pub struct MethodViews {
    entries: blaze_core::SharedMap<ViewKey, ViewCell, ViewAlloc>,
    alloc: ViewAlloc,
}

impl MethodViews {
    pub fn new(alloc: ViewAlloc) -> Self {
        Self { entries: blaze_core::SharedMap::new_in("receiver views", alloc), alloc }
    }
}

/// Solved and bare record worlds have no table recorder. One Store owns their session.
/// A nested async witness must never wait for another worker's pending view.
pub(super) struct LocalMethodViews {
    local: blaze_hash::HashMap<tc::ItemKey, Summary, Alloc<'static>>,
    active: Covariant<'static, Vec<tc::ItemKey>>,
    #[cfg(test)]
    checks: usize,
}

impl LocalMethodViews {
    pub(super) fn new(alloc: Alloc<'static>) -> Self {
        Self {
            local: blaze_hash::HashMap::new_in(alloc),
            active: Covariant::new(Vec::new(), alloc),
            #[cfg(test)]
            checks: 0,
        }
    }

    pub(super) fn clear(&mut self) {
        self.local.clear();
        self.active.clear();
        #[cfg(test)]
        { self.checks = 0; }
    }
}

#[derive(Clone, Copy)]
struct Method {
    key: tc::ItemKey,
    lib: blaze_id::ItemKey,
    adt: tc::ItemKey,
    whole: tc::FieldView,
}

fn inferable_receiver<'n>(
    names: impl NamesSource<'n>, store: &super::heads::Store<'n>, key: tc::ItemKey,
) -> Result<Option<Method>, FactUnread> {
    let Some(f) = store.fns.get(&key) else { return Ok(None) };
    if !f.self_param || !f.has_body || f.param_views.iter().any(|v| v.0 == 0) {
        return Ok(None);
    }
    let Some(ih) = f.container.and_then(|container| store.impls.get(&container)) else { return Ok(None) };
    if ih.trait_.is_some() {
        return Ok(None);
    }
    // The impl head normalizes both inherited visibility and pub(self) to SelfMod.
    let vis = ih.fns.iter().position(|&(_, member)| member == key)
        .and_then(|at| ih.fn_vis.as_slice().get(at))
        .ok_or(FactUnread::Malformed { item: key, what: "method's visibility in its impl head" })?;
    if *vis != super::heads::MemberVis::SelfMod {
        let unit = super::const_fn_fact::unit_config(names, f.module)
            .ok_or(FactUnread::Malformed { item: key, what: "method's defining unit for receiver inference" })?;
        if !unit.allows_pub_signature_inference() {
            return Ok(None);
        }
    }
    let tys = store.tys.view();
    let Ok(tc::PNode::Adt(adt, _)) = tys.node(ih.self_ty) else { return Ok(None) };
    let Some(&receiver) = f.inputs.first() else { return Ok(None) };
    let Ok(tc::PNode::Ref(kind, _)) = tys.node(receiver) else { return Ok(None) };
    let whole = if kind == tc::Mutbl::Mut { tc::FieldView::WHOLE_MUT } else { tc::FieldView::WHOLE_SHARED };
    Ok(Some(Method { key, lib: f.lib, adt, whole }))
}

struct ViewUse {
    key: tc::ItemKey,
    param: u16,
    declared: Option<tc::FieldView>,
    method: Option<Method>,
}

struct MethodSummary {
    direct: tc::FieldView,
    uses: SharedVec<ViewUse, ViewAlloc>,
    reads: SharedVec<ViewRead, ViewAlloc>,
}

fn direct_view<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, method: Method, alloc: ViewAlloc, scratch: Alloc<'_>) -> Result<MethodSummary, FactUnread> {
    use super::body::BodyError;
    use super::check::CheckFail;
    use super::lower_made::{LowerTarget, lower_made};
    let item = method.key;
    let mut summary = MethodSummary { direct: method.whole, uses: SharedVec::new_in(alloc), reads: SharedVec::new_in(alloc) };
    let failed = |what| FactUnread::Malformed { item, what };
    let prepared = r.prepared().ok_or_else(|| failed("receiver inference needs prepared macros"))?;
    // A fresh probe may lack a head or named array length already made by
    // the caller. Resolve those needs and record their reads in this probe.
    let body = match lower_made(r, prepared, LowerTarget::Member(item)) {
        Ok(body) => body,
        // The callee's task owns its diagnostics. An unsuccessful inference
        // never grants a split borrow, exactly as for a whole receiver.
        Err(BodyError::Calls { .. }) => return Ok(summary),
        Err(BodyError::Lowered { findings, .. }) if findings.iter().all(|f| matches!(f,
            super::body::BodyFinding::Diag { .. } | super::body::BodyFinding::PointerRow { .. }
        )) => return Ok(summary),
        Err(BodyError::Lowered { .. } | BodyError::Convert { .. } | BodyError::PatternName { .. }
            | BodyError::Generics { .. } | BodyError::Traits { .. } | BodyError::Const { .. }
            | BodyError::Cfg(_) | BodyError::NoBody(_)) => return Err(failed("receiver lowering was refused")),
        Err(BodyError::Head { error, .. }) => return Err(FactUnread::Unmade {
            item, why: AdtUnmade::Head(HeadClass::of(&error)), what: "a method's lowering",
        }),
        Err(BodyError::Table { error, .. }) => return Err(FactUnread::Table {
            item: Some(item), what: "a method's lowering", error,
        }),
        Err(BodyError::NoText(_) | BodyError::NoHead(_) | BodyError::Record { .. }
            | BodyError::Rounds { .. } | BodyError::Made { .. }) => return Err(failed("could not lower the method's body")),
    };
    let lv = body.lowered.view();
    let spell = super::spell::Spelling::of(&lv).map_err(|_| failed("could not read the method's spelling"))?;
    let scope = body.scope(&spell);
    #[cfg(test)]
    { r.store.method_views.checks += 1; }
    let checked = super::body_reads::check_body_keyed(r, &body, &scope, None, None, None);
    let (done, mut report) = match checked {
        Ok(done) => done,
        Err(CheckFail::Diags { .. }) => return Ok(summary),
        Err(CheckFail::Gap { .. } | CheckFail::Resolve { .. } | CheckFail::Const { .. }
            | CheckFail::InlineFor { .. } | CheckFail::ImplQuestion { .. }) => return Err(failed("receiver checking was refused")),
        Err(CheckFail::Head { error, .. }) => return Err(FactUnread::Unmade {
            item, why: AdtUnmade::Head(HeadClass::of(&error)), what: "a method's body",
        }),
        Err(CheckFail::Check { error, .. }) => return Err(FactUnread::Table {
            item: Some(item), what: "a method's body", error,
        }),
        Err(CheckFail::ReadsDiffer { .. }) => return Err(failed("method's type reads differed")),
        Err(CheckFail::Buckets { .. } | CheckFail::Tables { .. }) => return Err(failed("method's impl lookup failed")),
        Err(CheckFail::Frame { .. }) => return Err(failed("method's check could not allocate its frame")),
        Err(CheckFail::NothingToFill { .. } | CheckFail::Rounds { .. }) => return Err(failed("method's check did not converge")),
    };
    if !done.diags.is_empty() {
        // The callee reports its own type diagnostics. No narrowing follows from an ill-typed body.
        return Ok(summary);
    }
    let source = body.typeck.view(r.store.tys.view());
    let projected = with alloc = scratch { tc::project_exec(&source, &done) };
    let Some(exec) = projected.map_err(|error| FactUnread::Table {
        item: Some(item), what: "a method's executable body", error,
    })? else {
        return Ok(summary);
    };
    // Erasure compacts expression IDs. Keep erased plans in the owning report
    // for teardown, but expose only live calls sorted by their executable IDs.
    let bindings = if let Some(report) = report.as_mut() {
        let all = report.bindings.as_mut_slice();
        let projected = exec.body();
        let live_call = |binding: &tc::CallArgBinding| exec.expr(binding.call).filter(|id| {
            matches!(projected.exprs.get(id.ix()), Some(tc::Expr::Call { .. } | tc::Expr::MethodCall { .. }))
        });
        all.sort_unstable_by_key(live_call);
        let first = all.partition_point(|binding| live_call(binding).is_none());
        let live = all.get_mut(first..).ok_or_else(|| failed("receiver binding range"))?;
        for binding in live.iter_mut() {
            binding.call = exec.expr(binding.call).ok_or_else(|| failed("receiver call"))?;
            for slot in binding.plan.source_order.as_mut_slice() {
                slot.expr = exec.expr(slot.expr).ok_or_else(|| failed("receiver argument"))?;
            }
        }
        live
    } else {
        &mut []
    };
    let inf = tc::infer_private_method_view_with_bindings(&exec.body(), exec.checked(), bindings, scratch);
    if !inf.escapes_whole {
        summary.direct = inf.direct;
    }
    for &(key, param) in &inf.callee_uses {
        let declared = r.store.fns.get(&key).and_then(|f| {
            f.param_views.iter().find(|v| v.0 == param).map(|v| v.1)
        });
        let next = if param == 0 { inferable_receiver(r.names, r.store, key)?.filter(|m| m.adt == method.adt) } else { None };
        summary.uses.push_in(ViewUse { key, param, declared, method: next });
    }
    Ok(summary)
}

/// These effects belong to a worker's host, outside the table recorder
/// (notably JobTexts::read_data and the proc-macro sandbox). A method that
/// performs one cannot publish a proof consisting only of table reads.
struct ViewSources<'n> {
    inner: &'n dyn super::body_host::BodySources,
    observed: core::cell::Cell<bool>,
}

impl super::body_host::BodySources for ViewSources<'_> {
    fn read(&self, krate: usize, path: &str) -> Option<&str> {
        self.observed.set(true);
        self.inner.read(krate, path)
    }
    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&[u8]> {
        self.observed.set(true);
        self.inner.read_data(krate, from, path)
    }
    fn source_data(&self, krate: usize, from: &str, path: &str) -> blaze_own::found::Found<&[u8], blaze_own::found::Unread<'_>> {
        self.observed.set(true);
        self.inner.source_data(krate, from, path)
    }
    fn env(&self, krate: usize, name: &str) -> Result<Option<&str>, blaze_expand::HostError> {
        self.observed.set(true);
        self.inner.env(krate, name)
    }
    fn code_environment(
        &self, krate: usize, inputs: &mut blaze_consteval::code_id::CrateInputs,
    ) -> Option<blaze_consteval::code_id::HashedEnvironment> {
        self.observed.set(true);
        self.inner.code_environment(krate, inputs)
    }
    fn folder(&self, krate: usize) -> Option<&str> {
        self.inner.folder(krate)
    }
    fn seen(&self, krate: usize) -> Option<blaze_expand::seen::SeenRoot<'_>> {
        self.inner.seen(krate)
    }
    fn shown_file<'a>(&self, krate: usize, path: &str, alloc: Alloc<'a>) -> Option<Covariant<'a, blaze_own::cap::String>> {
        self.observed.set(true);
        self.inner.shown_file(krate, path, alloc)
    }
    fn script_file(&self, krate: usize, path: &str) -> Option<Result<Option<&[u8]>, blaze_expand::HostError>> {
        self.observed.set(true);
        self.inner.script_file(krate, path)
    }
    fn run_proc_macro<'a>(&self, krate: usize, def: &blaze_expand::MacroDefinition<'_>, call: blaze_expand::ProcCall<'_>, alloc: Alloc<'a>) -> Result<blaze_expand::Produced<'a>, blaze_expand::HostError> {
        self.observed.set(true);
        self.inner.run_proc_macro(krate, def, call, alloc)
    }
    fn file_left_reads(&self, krate: usize, call: blaze_scope::left_reads::CallAt<'_>, reads: &blaze_expand::Reads<'_>, span: core::ops::Range<usize>, alloc: Alloc<'_>) -> u32 {
        self.observed.set(true);
        self.inner.file_left_reads(krate, call, reads, span, alloc)
    }
    fn left_package(&self, krate: usize, left: blaze_scope::include_place::LeftPackage<'_>) {
        self.observed.set(true);
        self.inner.left_package(krate, left);
    }
}

/// The probe has no task verdict whose facts can be placed by collect_body_reads.
/// Capture its frozen inputs at import, including heads consulted only while
/// checking a helper. A local item lowered from this body has no signature cell.
struct ViewSeeds<'n> {
    inner: &'n dyn super::tables::seeds::HeadSeed<'n>,
    records: &'n super::source::Records<'n>,
}

impl<'n> super::tables::seeds::HeadSeed<'n> for ViewSeeds<'n> {
    fn seed(
        &self, store: &super::heads::Store<'n>, keys: &super::keys::Keys, need: Want, scratch: Alloc<'static>,
    ) -> Result<super::heads::Seeded, super::tables::seeds::SeedError> {
        use super::tables::recorder::ReadSink;
        let seeded = self.inner.seed(store, keys, need, scratch)?;
        if seeded == super::heads::Seeded::Filed {
            let cell = super::tables::head::cell_of(self.records, need).map_err(super::tables::seeds::SeedError::Freeze)?;
            let id = super::tables::head::cell_id(cell);
            let mut item = [0; 16];
            for (byte, &source) in item.iter_mut().zip(id.of.subject.0.iter()) {
                *byte = source;
            }
            let recorder = store.maps.const_text_reads.as_ref().ok_or_else(|| {
                use super::tables::head::{FreezeError, FreezeFailure};
                super::tables::seeds::SeedError::Freeze(FreezeError::failed(FreezeFailure::OwnerScope {
                    want: need, why: "missing receiver input recorder",
                }))
            })?;
            recorder.read(ViewRead::Head { item, part: 0 });
        }
        Ok(seeded)
    }
}

/// Use a private store for the producer. The caller cannot see the producer's
/// closure rows, goal hits, gate, or partially imported heads on either path.
/// Every edge carries its signature answer, so a hit needs no foreign type IDs.
fn shared_view<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>, method: Method, records: &'n super::source::Records<'n>,
    langs: &'n [usize], frame: &'n blaze_mem::Frame, alloc: ViewAlloc, scratch: Alloc<'_>,
) -> Result<(Summary, bool), FactUnread> {
    use super::tables::recorder::{Recorder, RecorderOpts, MOST_READS};
    use super::tables::view::{Tables, TablesOpts};
    // The private head store requires item-lifetime handles. Its receiver
    // inference and temporary table recorder only live through this probe.
    let work = r.store.work_alloc();
    let reads = Recorder::new(RecorderOpts { alloc: scratch });
    let names = Tables::new(TablesOpts { records, impls: r.names.impl_tables(), lang_crates: langs, reads: &reads });
    let mut store = super::tables::head::store_boxed(r.store.sized, r.store.pointers, frame, work);
    // Even a seed or lowering can evaluate a constant with a stalled
    // async witness. Such a nested gather must not enter this flight.
    with alloc = store.method_views.active.get().1 { store.method_views.active.push(method.key); }
    let host: Option<&'n ViewSources<'n>> = r.store.sources.map(|inner| &*frame.alloc(ViewSources { inner, observed: core::cell::Cell::new(false) }));
    if let Some(host) = host { store.sources = Some(host); }
    store.prepared = r.store.prepared;
    if let Some(seeds) = r.store.seeds {
        store.seeds = Some(frame.alloc(ViewSeeds { inner: seeds, records }));
    }
    store.maps.const_text_reads = Some(Recorder::new(RecorderOpts { alloc: work }));
    store.maps.const_proofs = Some(super::heads::ConstProofs::new(work));
    let mut keys = super::keys::Keys::new_in(work);
    let mut consts = super::consts::Consts::new_in(work);
    // check_rounds_as initializes the private bucket index from this same
    // recording view, including the seeded path before round zero.
    let mut buckets = None;
    let mut probe = Records {
        names, keys: &mut keys, index: r.index, store: &mut *store, buckets: &mut buckets,
        order: r.order, consts: r.prepared().map(|prepared| (&mut consts, prepared)),
    };
    let answer = ensure_method(&mut probe, method).and_then(|()| {
        // source_member records the actual method body (or expansion),
        // which can change independently of the frozen signature.
        // Only the caller has the worker's D189 BodyScopes provider. Never
        // resolve a block's local items against a different set of modules.
        let source = probe.store.fns.get(&method.key)
            .and_then(|head| probe.keys.source_member(names, method.key, head.text))
            .ok_or(FactUnread::Malformed { item: method.key, what: "method's member row" })?;
        if source.1.body_holds_items {
            return Ok(None);
        }
        direct_view(&mut probe, method, alloc, scratch).map(Some)
    });
    let seed_failed = store.seed_error.is_some();
    if let Some(error) = store.seed_error.take() {
        r.store.seed_error.get_or_insert(error);
    }
    let full = |_| FactUnread::Bound {
        item: method.key, what: "receiver dependency reads", most: u32::try_from(MOST_READS).unwrap_or(u32::MAX),
    };
    let inputs = store.maps.const_text_reads.take().ok_or(FactUnread::Malformed {
        item: method.key, what: "receiver constant recorder",
    })?.finish().map_err(full)?;
    reads.replay(Ok(&inputs));
    let inputs = reads.finish().map_err(full)?;
    for &read in inputs.iter() {
        r.names.impls_read(read);
    }
    let Some(mut summary) = answer? else {
        return local_view(r, method, scratch).map(|summary| (summary, false));
    };
    let reusable = !seed_failed && records.errors().is_empty() && !host.is_some_and(|h| h.observed.get());
    if reusable { summary.reads.extend_in(inputs.iter().copied()); }
    Ok((Arc::new_in(summary, alloc), reusable))
}

/// A dependency freeze can enter another Store on this reader. No nested
/// request, including a different key, may wait for a peer's producer.
struct ViewFlight<'a>(&'a core::cell::Cell<bool>);

impl Drop for ViewFlight<'_> {
    fn drop(&mut self) {
        self.0.set(false);
    }
}

fn method_summary<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, method: Method, scratch: Alloc<'_>) -> Result<Summary, FactUnread> {
    let key = method.key;
    if r.store.method_views.active.is_empty() && !method.lib.is_inner() {
        if let Some(records) = r.names.obligation_records() {
            if !records.method_views_active().get() {
                if let Some((views, langs, lang_id, frame)) = records.method_views(r.index.scope()) {
                    if let Some(snapshot) = records.solver_snapshot(r.names.impl_tables()) {
                        let _flight = ViewFlight(records.method_views_active());
                        _flight.0.set(true);
                        let pinned = views.entries.pin();
                        let incoherent = records.incoherent_crates().map(|(_, id)| id);
                        // Lowering heads directly and importing them produce different read
                        // sets. A hostless refusal must not stand for a host-backed expansion.
                        let identity = (snapshot, lang_id, incoherent, key, r.store.seeds.is_some(), r.store.sources.is_some());
                        let entry = pinned.get_or_insert(identity, ViewCell::new());
                        let mut produced = None;
                        let cached = entry.get_or_init(|| {
                            let result = shared_view(r, method, records, langs, frame, views.alloc, scratch);
                            let publish = match &result {
                                Ok((summary, true)) => Some(summary.clone()),
                                Ok((_, false)) | Err(_) => None,
                            };
                            produced = Some(result);
                            publish
                        });
                        if let Some(result) = produced {
                            return result.map(|(summary, _)| summary);
                        }
                        if let Some(summary) = cached {
                            for &read in summary.reads.iter() {
                                r.names.impls_read(read);
                            }
                            return Ok(summary.clone());
                        }
                        return shared_view(r, method, records, langs, frame, views.alloc, scratch).map(|(summary, _)| summary);
                    }
                }
            }
        }
    }
    local_view(r, method, scratch)
}

fn ensure_method<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, method: Method) -> Result<(), FactUnread> {
    ensure_fact(r, checker_of(method.lib), Want::Impl(method.lib), "method's impl")?;
    ensure_fact(r, method.key, Want::MemberFn(method.lib, method.key), "method's signature")
}

fn local_view<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, method: Method, scratch: Alloc<'_>) -> Result<Summary, FactUnread> {
    let key = method.key;
    let frame = r.names.unrecorded_frame();
    let local = r.store.method_views.active.is_empty() && r.store.seeds.is_none() && r.store.maps.const_text_reads.is_none()
        && (frame.is_some() || (r.names.solved().is_some() && r.store.sources.is_none()));
    if local {
        if let Some(hit) = r.store.method_views.local.get(&key) {
            return Ok(hit.clone());
        }
    }
    let alloc = ViewAlloc::global();
    let sources = r.store.sources;
    let host: Option<&'n ViewSources<'n>> = if let (true, Some(frame), Some(inner)) = (local, frame, sources) {
        Some(frame.alloc(ViewSources { inner, observed: core::cell::Cell::new(false) }))
    } else {
        None
    };
    if let Some(host) = host { r.store.sources = Some(host); }
    with alloc = r.store.method_views.active.get().1 { r.store.method_views.active.push(key); }
    // A transitive edge can come from another worker's probe. Its local
    // signatures and member key origins do not travel with the summary.
    let result = r.with_callee_facts(|r| {
        ensure_method(r, method)?;
        r.store.read_const_body(r.names, r.keys, key)
            .map_err(|_| FactUnread::Malformed { item: key, what: "method's defining text" })?;
        direct_view(r, method, alloc, scratch)
    });
    r.store.sources = sources;
    assert_eq!(r.store.method_views.active.pop(), Some(key));
    let summary = Arc::new_in(result?, alloc);
    if local && !host.is_some_and(|h| h.observed.get()) && r.names.obligation_records().map_or(true, |records| records.errors().is_empty()) {
        r.store.method_views.local.insert(key, summary.clone());
    }
    Ok(summary)
}

fn gather_callee_param_views<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>, owner: tc::ItemKey, items: &[u128],
    out: &mut Covariant<'a, Vec<(u128, u16, tc::FieldView)>>,
) -> Result<(), FactUnread> using alloc: Alloc<'a> {
    const MAX_METHODS: usize = 32;
    // Across crates, lower_member resolves the defining crate from the method head
    // and source_member records the body read for the caller's dependencies.
    let mut queue = Covariant::new(Vec::new(), alloc);
    let mut slots = blaze_hash::HashMap::new_in(alloc);
    // Items are already sorted and unique. Even with more than 32 roots,
    // every explicit parameter (including receiver views) must be emitted.
    for &k in items {
        let key = tc::ItemKey(k);
        let Some(f) = r.store.fns.get(&key) else { continue };
        for &(idx, view) in &f.param_views {
            if !view.is_whole() {
                out.push((k, idx, view));
            }
        }
        if queue.len() < MAX_METHODS && r.consts.is_some() && key != owner {
            if let Some(method) = inferable_receiver(r.names, r.store, key)? {
                if !r.store.method_views.active.contains(&key) {
                    slots.insert(key, queue.len());
                    queue.push(method);
                }
            }
        }
    }
    let roots = queue.len();
    let mut summaries = Covariant::new(Vec::new(), alloc);
    let mut views = Covariant::new(Vec::new(), alloc);
    while let Some(&method) = queue.as_slice().get(summaries.len()) {
        let summary = method_summary(r, method, alloc)?;
        for edge in summary.uses.iter() {
            if queue.len() < MAX_METHODS {
                if let Some(next) = edge.method {
                    if next.key != owner && !slots.contains_key(&next.key) && !r.store.method_views.active.contains(&next.key) {
                        slots.insert(next.key, queue.len());
                        queue.push(next);
                    }
                }
            }
        }
        views.push(summary.direct);
        summaries.push(summary);
    }
    // Each round propagates at least one more edge along every reachable
    // path. No body check runs inside this caller-specific fixed point.
    for _round in 0..=summaries.len() * 2 {
        let mut changed = false;
        for (i, (summary, method)) in summaries.iter().zip(queue.iter()).enumerate() {
            let missing = FactUnread::Malformed { item: method.key, what: "receiver view" };
            let current = *views.as_slice().get(i).ok_or(missing)?;
            if current.is_whole() { continue; }
            let mut next = current;
            for edge in summary.uses.iter() {
                let inferred = if edge.param == 0 {
                    slots.get(&edge.key).map(|&j| views.as_slice().get(j).copied().ok_or(missing)).transpose()?
                } else { None };
                next = next.union(&inferred.or(edge.declared).unwrap_or(method.whole));
            }
            changed |= next != current;
            *views.as_mut_slice().get_mut(i).ok_or(missing)? = next;
        }
        if !changed { break; }
    }
    for (method, &view) in queue.iter().zip(views.iter()).take(roots) {
        if !view.is_whole() {
            out.push((method.key.0, 0, view));
        }
    }
    if roots != 0 {
        out.sort_unstable_by_key(|&(k, idx, _)| (k, idx));
    }
    Ok(())
}

fn callee_facts(tys: tc::PTys<'_>, f: &super::heads::FnHead<'_>) -> CalleeFacts {
    let self_ref = f.self_param && f.inputs.first().is_some_and(|&t| matches!(tys.node(t), Ok(tc::PNode::Ref(..))));
    CalleeFacts { writes_lifetimes: f.qualifiers.writes_lifetimes(), self_ref, c_variadic: f.c_variadic }
}

fn gather_selected_impls_and_traits<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    g: &mut BorrowFacts<'a>,
    work: &mut GatherWork<'a>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, .. } = ctx;
    let items: &[u128] = &work.items;
    let traits: &mut Vec<u128> = &mut work.traits;
    let selected: &mut Vec<(u128, Option<tc::Name>)> = &mut work.selected;
    if let Some(Origin::Member { container, .. }) = r.keys.origin(owner).cloned() {
        if let Some(ih) = r.store.impls.get(&container) {
            if let Some(tr) = ih.trait_ {
                let tys = r.store.tys.view();
                let (self_shape, tc_shape) = match tys.node(ih.self_ty) {
                    Ok(tc::PNode::Adt(k, _)) => (Some(blaze_typeck::borrow_air::SelfShape::Adt(k)), Some(tc::Shape::Adt(k))),
                    Ok(tc::PNode::Ref(m, _)) => (Some(blaze_typeck::borrow_air::SelfShape::Ref(m)), Some(tc::Shape::Ref(m))),
                    Ok(tc::PNode::Ptr(m, _)) => (Some(blaze_typeck::borrow_air::SelfShape::Ptr(m)), Some(tc::Shape::Ptr(m))),
                    Ok(tc::PNode::Tuple(l)) => {
                        let n = tys.list(l).ok().and_then(|ks| u32::try_from(ks.len()).ok());
                        (n.map(blaze_typeck::borrow_air::SelfShape::Tuple), n.map(tc::Shape::Tuple))
                    }
                    Ok(tc::PNode::Bool) => (Some(blaze_typeck::borrow_air::SelfShape::Bool), Some(tc::Shape::Bool)),
                    Ok(tc::PNode::Char) => (Some(blaze_typeck::borrow_air::SelfShape::Char), Some(tc::Shape::Char)),
                    Ok(tc::PNode::Int(i)) => (Some(blaze_typeck::borrow_air::SelfShape::Int(i)), Some(tc::Shape::Int(i))),
                    Ok(tc::PNode::Uint(u)) => (Some(blaze_typeck::borrow_air::SelfShape::Uint(u)), Some(tc::Shape::Uint(u))),
                    Ok(tc::PNode::Float(f)) => (Some(blaze_typeck::borrow_air::SelfShape::Float(f)), Some(tc::Shape::Float(f))),
                    Ok(tc::PNode::Str) => (Some(blaze_typeck::borrow_air::SelfShape::Str), Some(tc::Shape::Str)),
                    Ok(tc::PNode::Slice(_)) => (Some(blaze_typeck::borrow_air::SelfShape::Slice), Some(tc::Shape::Slice)),
                    Ok(tc::PNode::Array(..)) => (Some(blaze_typeck::borrow_air::SelfShape::Array), Some(tc::Shape::Array)),
                    Err(_) | Ok(tc::PNode::Never | tc::PNode::Record(..) | tc::PNode::Union(_) | tc::PNode::OutRef(_)
                        | tc::PNode::Pat(..) | tc::PNode::FnDef(..) | tc::PNode::FnPtr(..) | tc::PNode::Closure { .. }
                        | tc::PNode::Future(..) | tc::PNode::Coroutine { .. } | tc::PNode::Param(_) | tc::PNode::Alias { .. }
                        | tc::PNode::Opaque(..) | tc::PNode::Infer | tc::PNode::Error | tc::PNode::ConstValue { .. }
                        | tc::PNode::ConstParam(_) | tc::PNode::Dynamic(_) | tc::PNode::ExTrait(..) | tc::PNode::ExProj { .. }
                        | tc::PNode::ExAuto(_) | tc::PNode::Foreign(_)) => (None, None),
                };
                if let (Some(self_shape), Some(tc_shape)) = (self_shape, tc_shape) {
                    g.owner_trait_impls.push(blaze_typeck::borrow_air::OwnerTraitImpl {
                        imp: container,
                        trait_: tr,
                        generics: ih.generics,
                        self_shape,
                        is_enclosing: true,
                    });
                    traits.push(tr.0);
                    selected.push((container.0, None));
                    // Also record unique impls of `tr`'s `Self`-supertraits for `SelfTy` (e.g.
                    // `Cloned<I>: Iterator` inside `impl DoubleEndedIterator for Cloned<I>`).
                    let mut work = Covariant::new(Vec::<tc::ItemKey>::new(), alloc);
                    let mut seen = Covariant::new(Set::new(), alloc);
                    work.push(tr);
                    seen.insert(tr);
                    while let Some(cur) = work.pop() {
                        if seen.len() >= 32 {
                            break;
                        }
                        ensure_trait_members(r, cur, &mut g.unread, "the enclosing impl's trait or a supertrait of it");
                        let start = work.len();
                        if let Some(def) = r.store.trait_defs.probe(cur).loaded() {
                            let tys = r.store.tys.view();
                            for sc in def.supertraits.iter() {
                                if let Some((sup, first)) = trait_subject(tys, sc) {
                                    if matches!(tys.node(first), Ok(tc::PNode::Param(0))) && seen.insert(sup) {
                                        work.push(sup);
                                    }
                                }
                            }
                        }
                        for &sup in work.iter().skip(start) {
                            if let Some(impls) = answer_impls(r, sup, tc_shape) {
                                if let &[imp] = impls.as_slice() {
                                    if let Some(lib) = r.keys.library_in(r.names, imp) {
                                        if noted(&mut g.unread, container_head(r, imp, lib, false)).is_some() {
                                            if let Some(sup_ih) = r.store.impls.get(&imp) {
                                                g.owner_trait_impls.push(blaze_typeck::borrow_air::OwnerTraitImpl {
                                                    imp,
                                                    trait_: sup,
                                                    generics: sup_ih.generics,
                                                    self_shape,
                                                    is_enclosing: false,
                                                });
                                                traits.push(sup.0);
                                                selected.push((imp.0, None));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for p in c.selected.iter() {
        traits.push(p.trait_.0);
        if let tc::Selected::Impl { imp, .. } = p.selected {
            selected.push((imp.0, p.name));
        }
    }
    if let Some(p) = r.store.preds.get(&owner) {
        for cl in p.clauses.iter() {
            if let tc::PClause::Trait { trait_, .. } | tc::PClause::Projection { trait_, .. } = *cl {
                traits.push(trait_.0);
            }
        }
    }
    ensure_selected_impls(r, g, selected);
    let mut previous = None;
    for k in items.iter().copied().chain(selected.iter().map(|&(k, _)| k)) {
        if previous == Some(k) {
            continue;
        }
        previous = Some(k);
        if let Some(p) = r.store.preds.get(&tc::ItemKey(k)) {
            for cl in p.clauses.iter() {
                if let tc::PClause::Trait { trait_, .. } | tc::PClause::Projection { trait_, .. } = *cl {
                    traits.push(trait_.0);
                }
            }
        }
    }
}

fn ensure_selected_impls<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    g: &mut BorrowFacts<'_>,
    selected: &mut Vec<(u128, Option<tc::Name>)>,
) {
    selected.sort_unstable_by_key(|&(k, n)| (k, n.is_some(), n.map_or(0, |n| n.0)));
    dedup_sorted(selected);
    let mut last_impl = None;
    for &(k, _) in selected.iter() {
        if last_impl == Some(k) {
            continue;
        }
        last_impl = Some(k);
        let imp = tc::ItemKey(k);
        if let Some(lib) = r.keys.library_in(r.names, imp) {
            if matches!(r.names.detail_of(lib), Some(blaze_surface::ItemDetail::Impl)) {
                noted(&mut g.unread, container_head(r, imp, lib, false));
            }
        }
    }
}

// Ensure trait heads transitively through supertraits, trait where-clauses, associated-type
// item bounds, and nested alias traits so `regions.clauses` and `assoc_items` are loaded for
// supertrait elaboration in `blaze-borrow`.
fn gather_transitive_trait_heads<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    owner: tc::ItemKey,
    g: &mut BorrowFacts<'a>,
    work: &mut GatherWork<'a>,
) using alloc: Alloc<'a> {
    let traits: &mut Vec<u128> = &mut work.traits;
    let opaques: &mut Vec<u128> = &mut work.opaques;
    let mut walk = TypeWalk::new(alloc);
    let mut seen_traits = Covariant::new(Set::new(), alloc);
    for &k in traits.iter() {
        seen_traits.insert(k);
    }
    let mut push_clause_traits = |tys: tc::PTys<'_>, cl: &tc::PClause, traits: &mut Vec<u128>, unread: &mut Option<FactUnread>| {
        match *cl {
            tc::PClause::Trait { trait_, args } | tc::PClause::Projection { trait_, args, .. } => {
                if seen_traits.insert(trait_.0) {
                    traits.push(trait_.0);
                }
                walk.list(tys, args);
                if let tc::PClause::Projection { term, .. } = *cl {
                    walk.push(term);
                }
            }
            tc::PClause::TypeOutlives { ty, .. } => walk.push(ty),
            tc::PClause::ForFields { .. } | tc::PClause::RegionOutlives { .. }
            | tc::PClause::Const { .. } | tc::PClause::RowLacks { .. } => return,
        }
        let most = super::adt_variance::MOST_LAID_NODES;
        let complete = walk.visit(tys, Some(most), |node| {
            if let tc::PNode::Alias { trait_: k, .. } | tc::PNode::ExTrait(k, _) | tc::PNode::ExProj { trait_: k, .. } = node {
                if seen_traits.insert(k.0) {
                    traits.push(k.0);
                }
            } else if let tc::PNode::Opaque(k, _) = node {
                opaques.push(k.0);
            }
        });
        if !complete {
            note_unread(unread, FactUnread::Bound { item: owner, what: "a clause's nested trait and opaque types", most });
        }
    };

    // Gather nested traits and opaques inside `owner`'s `TypeOutlives` subjects (e.g.
    // `where (<() as UnusedProj<'a>>::Assoc, &'b U): 'k`) so their heads, RPITIT rows,
    // and arities are loaded before `load_declared_bounds` decomposes the subject.
    if let Some(p) = r.store.preds.get(&owner) {
        let stys = r.store.tys.view();
        for cl in p.clauses.iter() {
            if matches!(cl, tc::PClause::TypeOutlives { .. }) {
                push_clause_traits(stys, cl, traits, &mut g.unread);
            }
        }
    }
    // Gather opaques in `owner`'s declared return type (`-> impl Trait + 'r` or nested
    // `Result<impl Trait + 'static, E>`) so their head region outlives bounds are filed as
    // body reads (Rule 21) even when the body's own type table holds only the hidden type.
    if let Some(f) = r.store.fns.get(&owner) {
        let stys = r.store.tys.view();
        let out_cl = tc::PClause::TypeOutlives { ty: f.output, region: tc::regions::Region::Static };
        push_clause_traits(stys, &out_cl, traits, &mut g.unread);
    }

    let mut ti = 0usize;
    traits.sort_unstable();
    dedup_sorted(traits);
    while traits.len() < 1024 {
        let Some(&key) = traits.as_slice().get(ti) else { break };
        let tk = tc::ItemKey(key);
        ti += 1;
        if let Some(lib) = r.keys.library_in(r.names, tk) {
            if matches!(r.names.detail_of(lib), Some(blaze_surface::ItemDetail::Trait)) {
                noted(&mut g.unread, container_head(r, tk, lib, true));
                if let Err(error) = r.store.ensure_assoc_regions_checked(r.names, r.keys, lib) {
                    note_unread(&mut g.unread, FactUnread::Unmade {
                        item: tk, why: AdtUnmade::Head(HeadClass::of(&error)),
                        what: "a trait's associated regions",
                    });
                }
            }
        }
        let stys = r.store.tys.view();
        if let Some(p) = r.store.preds.get(&tk) {
            for cl in p.clauses.iter() {
                push_clause_traits(stys, cl, traits, &mut g.unread);
            }
        }
        if let Some(def) = r.store.trait_defs.probe(tk).loaded() {
            for sc in def.supertraits.iter() {
                push_clause_traits(stys, sc, traits, &mut g.unread);
            }
            for a in def.assoc.iter() {
                g.assoc_items.push((tk.0, a.name, a.item));
                if let Some(ap) = r.store.preds.get(&a.item) {
                    for ac in ap.clauses.iter() {
                        push_clause_traits(stys, ac, traits, &mut g.unread);
                    }
                }
            }
        }
    }
    opaques.sort_unstable();
    dedup_sorted(opaques);
    traits.sort_unstable();
    sort_unique_by_key(&mut g.assoc_items, |&(k, n, _)| (k, n));
}

// Check which `PNode::Alias` / `PNode::Opaque` types in this body are bounded by `Copy` (either
// via their item's own trait bounds or the body owner's `where` clauses), and record every ADT
// key bounded by `Copy` (or a subtrait of `Copy`) in the owner's `where` clauses (e.g. `where
// UInt<Ui, Bi>: Copy` in `typenum`) so `gather_inst_drop_and_copy` routes that ADT through
// per-instantiation `eval_body_copy` instead of the generic `copy_args` fast path.
fn gather_alias_copy<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    copy_tr: tc::ItemKey,
    g: &mut BorrowFacts<'a>,
    owner_copy_adts: &mut Vec<u128>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, .. } = ctx;
    let mut visited = Covariant::new(Set::new(), alloc);
    let mut stack = Covariant::new(Vec::new(), alloc);
    let mut supers = CopySupers::new(alloc);
    let mut reaches_copy = |r: &mut Records<'_, 'n, S>, start: tc::ItemKey, g: &mut BorrowFacts<'a>| {
        visited.clear();
        stack.clear();
        stack.push(start);
        while let Some(t) = stack.pop() {
            if t == copy_tr {
                return true;
            }
            if visited.len() < 64 && visited.insert(t)
                && supers.read(r, t, g, "a trait bounding an alias, for whether it reaches `Copy`")
            {
                for &sup in supers.direct.iter() {
                    stack.push(tc::ItemKey(sup));
                }
            }
        }
        false
    };

    // Index owner bounds by the outer item, keeping clause order within each
    // chain. Actual type equality still compares all arguments across tables.
    let mut first = Covariant::new(Map::<(tc::ItemKey, Option<tc::Name>), usize>::new(), alloc);
    let mut bounds = Covariant::new(Vec::new(), alloc);
    let mut owner_adt_traits = Covariant::new(Vec::new(), alloc);
    if let Some(p) = r.store.preds.get(&owner) {
        let tys = r.store.tys.view();
        for cl in p.clauses.iter().rev() {
            let Some((sup, ty)) = trait_subject(tys, cl) else { continue };
            let Ok(node) = tys.node(ty) else { continue };
            if let Some(key) = copy_subject(node) {
                let next = first.insert(key, bounds.len());
                bounds.push((sup, ty, next));
            } else if let tc::PNode::Adt(k, _) = node {
                owner_adt_traits.push((k.0, sup));
            }
        }
    }

    let mut cache = Covariant::new(Map::<tc::ItemKey, bool>::new(), alloc);
    let mut candidates = Covariant::new(Vec::new(), alloc);
    let body_tys = c.types.view();
    for (idx, &node) in body_tys.nodes().enumerate() {
        let Some(key) = copy_subject(node) else { continue };
        let (subject, name) = key;
        let item = if let Some(name) = name {
            g.assoc_items.binary_search_by_key(&(subject.0, name), |&(k, n, _)| (k, n)).ok()
                .and_then(|i| g.assoc_items.as_slice().get(i)).map(|&(_, _, item)| item)
        } else {
            Some(subject)
        };
        let mut is_copy = false;
        if let Some(item) = item {
            if let Some(&cached) = cache.get().0.get(&item) {
                is_copy = cached;
            } else {
                candidates.clear();
                if let Some(p) = r.store.preds.get(&item) {
                    let tys = r.store.tys.view();
                    for cl in p.clauses.iter() {
                        if let Some((sup, ty)) = trait_subject(tys, cl) {
                            if tys.node(ty).ok().and_then(copy_subject) == Some(key) {
                                candidates.push(sup);
                            }
                        }
                    }
                }
                for &sup in candidates.iter() {
                    if reaches_copy(r, sup, g) {
                        is_copy = true;
                        break;
                    }
                }
                cache.insert(item, is_copy);
                g.reads.push(assoc_copy_read(item.0, is_copy));
            }
        }
        let Ok(id) = u32::try_from(idx) else { continue };
        if !is_copy {
            let mut cursor = first.get().0.get(&key).copied();
            while let Some(i) = cursor {
                let Some(&(sup, ty, next)) = bounds.as_slice().get(i) else {
                    note_unread(&mut g.unread, FactUnread::Malformed { item: owner, what: "owner bound link" });
                    break;
                };
                if pty_eq_across(r.store.tys.view(), ty, body_tys, tc::PTy(id)) && reaches_copy(r, sup, g) {
                    is_copy = true;
                    break;
                }
                cursor = next;
            }
        }
        if is_copy {
            g.alias_copy.push(id);
        }
    }
    for &(adt_k, sup) in owner_adt_traits.iter().rev() {
        if reaches_copy(r, sup, g) {
            owner_copy_adts.push(adt_k);
        }
    }
    owner_copy_adts.sort_unstable();
    dedup_sorted(owner_copy_adts);
}

fn copy_subject(node: tc::PNode) -> Option<(tc::ItemKey, Option<tc::Name>)> {
    if let tc::PNode::Alias { trait_, name, .. } = node {
        Some((trait_, Some(name)))
    } else if let tc::PNode::Opaque(k, _) = node {
        Some((k, None))
    } else {
        None
    }
}

// Gather RPITIT synthetic metadata (`rpitit_opaques`, overriding `impl_fns`, and `Twin`
// default opaque regions) before ADT/read collection so every overriding impl fn and Twin
// opaque participates in ADT variance/outlives, read tracking (Rule 21), and signature facts.
fn gather_rpitit_metadata<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    g: &mut BorrowFacts<'a>,
    work: &mut GatherWork<'a>,
) using alloc: Alloc<'a> {
    let items: &mut Vec<u128> = &mut work.items;
    let opaques: &mut Vec<u128> = &mut work.opaques;
    let traits: &[u128] = &work.traits;
    let selected: &[(u128, Option<tc::Name>)] = &work.selected;
    for i in 0..opaques.len() {
        let Some(&ok_u128) = opaques.as_slice().get(i) else { break };
        if let Some(twin) = r.store.rpitit_defaults.get(&tc::ItemKey(ok_u128)) {
            opaques.push(twin.source.0);
        }
    }
    for &tk_u128 in traits.iter() {
        let tk = tc::ItemKey(tk_u128);
        ensure_rpitit_trait_rows(r, tk, &mut g.unread);
        let Some(tr_rows) = r.store.rpitit_traits.get(&tk) else { continue };
        let Some(trait_types) = r.keys.library_in(r.names, tk).and_then(|lib| r.store.maps.traits.get(&lib)).map(|th| th.generics) else {
            continue;
        };
        for s in tr_rows.rows.iter() {
            let default_twin = s.default.and_then(|d| {
                let tc::PNode::Opaque(k, _) = r.store.tys.view().node(d).ok()? else { return None };
                Some(k)
            });
            g.rpitit_opaques.push((
                s.opaque.0,
                blaze_typeck::borrow_air::RpititOpaque {
                    trait_: tk,
                    name: s.name,
                    fn_name: s.fn_name,
                    trait_fn: s.trait_fn,
                    trait_types,
                    default_twin,
                },
            ));
            opaques.push(s.opaque.0);
            if let Some(tw) = default_twin {
                opaques.push(tw.0);
            }
        }
    }
    let mut last_imp = None;
    let mut new_impl_fns = Covariant::new(Set::new(), alloc);
    let initial = items.len();
    let mut functions = Covariant::new(Map::new(), alloc);
    for &(imp_u128, _) in selected.iter() {
        if last_imp == Some(imp_u128) {
            continue;
        }
        last_imp = Some(imp_u128);
        let imp_k = tc::ItemKey(imp_u128);
        let Some(tr) = r.store.impls.get(&imp_k).and_then(|ih| ih.trait_) else { continue };
        ensure_rpitit_trait_rows(r, tr, &mut g.unread);
        let Some(ih) = r.store.impls.get(&imp_k) else { continue };
        let Some(tr_rows) = r.store.rpitit_traits.get(&tr) else { continue };
        functions.clear();
        for &(name, key) in ih.fns.iter().rev() {
            functions.insert(name, key);
        }
        for s in tr_rows.rows.iter() {
            if let Some(&impl_fn) = functions.get().0.get(&s.fn_name) {
                g.impl_fns.push((imp_u128, s.fn_name, impl_fn));
                if items.as_slice().get(..initial).is_some_and(|prefix| prefix.binary_search(&impl_fn.0).is_err())
                    && new_impl_fns.insert(impl_fn)
                {
                    items.push(impl_fn.0);
                }
            }
        }
    }
    let mut stack = Covariant::new(Vec::new(), alloc);
    for &k in items.iter().skip(initial) {
        let impl_fn = tc::ItemKey(k);
        if !r.store.fns.contains_key(&impl_fn) {
            if let Some(w) = member_fn_want(r.names, &*r.keys, impl_fn) {
                noted(&mut g.unread, ensure_fact(r, impl_fn, w, "an impl's fn defining a trait's `impl Trait` return"));
            }
        }
        if let Some(f) = r.store.fns.get(&impl_fn) {
            let tys = r.store.tys.view();
            g.callees.push((impl_fn.0, callee_facts(tys, f)));
            let out = r.store.fn_output(impl_fn).unwrap_or(f.output);
            walk_bounded(tys, out, &mut stack, 1024, |node| {
                if let tc::PNode::Opaque(ok, _) = node {
                    opaques.push(ok.0);
                }
            });
        } else {
            g.reads.push(head_read(impl_fn.0, HeadAnswer::NotMade));
        }
    }

    opaques.sort_unstable();
    dedup_sorted(opaques);
    items.sort_unstable();
    sort_unique_by_key(&mut g.callees, |&(k, _)| k);
    sort_unique_by_key(&mut g.rpitit_opaques, |&(k, _)| k);
    sort_unique_by_key(&mut g.impl_fns, |&(imp, n, _)| (imp, n));
    for &ok_u128 in opaques.iter() {
        let ok = tc::ItemKey(ok_u128);
        if r.store.rpitit_defaults.contains_key(&ok) && r.store.regions.made(ok).is_none() {
            ensure_twin_opaque_regions(r, ok, &mut g.unread);
        }
    }
}

// The budgets count occurrences per root. Reuse storage, but keep the old LIFO
// order even when two paths share a child near the cutoff.
fn walk_bounded(
    tys: tc::PTys<'_>, root: tc::PTy, stack: &mut Vec<tc::PTy>, limit: u32, mut visit: impl FnMut(tc::PNode),
) using alloc: Alloc<'_> {
    stack.clear();
    stack.push(root);
    for _ in 0..limit {
        let Some(t) = stack.pop() else { break };
        let Ok(node) = tys.node(t) else { continue };
        visit(node);
        if let Ok((list, last)) = super::adt_variance::children(tys, t, node) {
            stack.extend_from_slice(list);
            if let Some(child) = last {
                stack.push(child);
            }
        }
    }
}

fn impl_roots(regions: &dyn RegionFacts, key: tc::ItemKey, mut visit: impl FnMut(tc::PTy)) {
    if let Ok((self_col, trait_col)) = regions.impl_header(key) {
        visit(self_col.ty());
        if let Some(col) = trait_col {
            visit(col.ty());
        }
    }
}

// Region records shared by ADT discovery and lifetime counts. The latter
// additionally needs raw heads and the owner's enclosing impl.
fn region_roots<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>, work: &GatherWork<'_>, assoc: &[(u128, tc::Name, tc::ItemKey)],
    regions: &dyn RegionFacts, mut visit: impl FnMut(tc::PTy),
) {
    let mut last = None;
    for &(k, name) in work.selected.iter() {
        let key = tc::ItemKey(k);
        if let Some(n) = name {
            if let Ok(col) = regions.impl_assoc(key, n) {
                visit(col.ty());
            }
        }
        if last == Some(k) {
            continue;
        }
        last = Some(k);
        impl_roots(regions, key, &mut visit);
        if let Some(ih) = r.store.impls.get(&key) {
            for &(n, _) in ih.assoc.iter() {
                if let Ok(col) = regions.impl_assoc(key, n) {
                    visit(col.ty());
                }
            }
        }
        clause_roots(regions, key, &mut visit);
    }
    for &k in work.items.iter() {
        if let Ok(sig) = regions.sig(tc::ItemKey(k)) {
            visit(sig.col.ty());
            if let Some(out) = sig.written_output {
                visit(out.ty());
            }
        }
    }
    for &k in work.items.iter().chain(work.opaques.iter()).chain(work.traits.iter()) {
        clause_roots(regions, tc::ItemKey(k), &mut visit);
    }
    for &(_, _, key) in assoc {
        clause_roots(regions, key, &mut visit);
    }
}

fn clause_roots(regions: &dyn RegionFacts, key: tc::ItemKey, visit: &mut impl FnMut(tc::PTy)) {
    if let Ok(clauses) = regions.clauses(key) {
        for cv in clauses {
            visit(cv.col.ty());
        }
    }
}

fn collect_body_adts<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    c: &tc::Checked<'_>,
    g: &BorrowFacts<'a>,
    work: &GatherWork<'a>,
) -> Covariant<'a, Vec<u128>> using alloc: Alloc<'a> {
    let mut adts = Covariant::new(Vec::<u128>::new(), alloc);
    for n in c.types.view().nodes() {
        if let tc::PNode::Adt(k, _) = n {
            adts.push(k.0);
        }
    }
    let reader = r.store.regions.reader(alloc);
    let tys = r.store.tys.view();
    let mut stack = Covariant::new(Vec::new(), alloc);
    region_roots(r, work, &g.assoc_items, &reader, |root| {
        walk_bounded(tys, root, &mut stack, 4096, |node| {
            if let tc::PNode::Adt(a, _) = node {
                adts.push(a.0);
            }
        });
    });
    adts.sort_unstable();
    dedup_sorted(&mut adts);
    adts
}

fn gather_adt_rows<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    adts: &[u128],
    adt_facts: Option<&super::adt_facts::AdtFactsTable<'a>>,
    g: &mut BorrowFacts<'a>,
) using alloc: Alloc<'a> {
    let mut alias_guard: Option<fields::FieldAliasGuard<'a>> = None;
    let mut variant_lens = Covariant::new(Vec::new(), alloc);
    for &k in adts.iter() {
        variant_lens.clear();
        gather_one_adt(r, ctx, k, adt_facts, &mut alias_guard, &mut variant_lens, g);
    }
    if let Some(guard) = alias_guard {
        guard.push_reads(&mut g.reads);
        if let Some(why) = guard.unread() {
            note_unread(&mut g.unread, why);
        }
    }
}

fn gather_copy_drop<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    key: tc::ItemKey,
    g: &mut BorrowFacts<'a>,
) -> (Option<bool>, Option<(u32, u32)>, Option<bool>) using alloc: Alloc<'a> {
    let GatherCtx { langs, plant, .. } = ctx;
    let k = key.0;
    let copy_state = copy_impl_state(r, langs.copy, key);
    // A `Copy` type has no `Drop` impl: the Reference, "Special types and traits", `Copy`:
    // "Copy cannot be implemented for types that implement Drop" (rustc E0184), so YES to
    // `Copy` is NO to `Drop` without asking (an unread candidate cannot be its `Drop`).
    // Likewise, in a `#![no_core]` crate graph with no `#[lang = "drop"]` trait at all, no ADT
    // can implement `Drop`.
    let drop_impl = if matches!(copy_state, Ok(CopyImpl::Positive)) || langs.drop.is_none() {
        Ok(false)
    } else {
        has_impl(r, langs.drop, key)
    };
    if let Err(why) = copy_state {
        g.unknown.push((k, "Copy"));
        g.unknown_why.push(why);
    }
    if let Err(why) = drop_impl {
        g.unknown.push((k, "Drop"));
        g.unknown_why.push(why);
    }
    let no_drop = matches!(drop_impl, Ok(false) | Err(ImplsUnknown::NoLangItem));
    let (copy, copy_need) = match copy_state {
        Ok(CopyImpl::Positive) => {
            let copy = Some(true);
            let copy_need = if plant == FactsPlant::NoCopyArgs {
                None
            } else {
                noted(&mut g.unread, fields::copy_args_of(r, langs, key, copy, &mut g.copy_need, alloc)).flatten()
            };
            (copy, copy_need)
        }
        Ok(CopyImpl::None) if no_drop && r.store.is_auto_copy_pub(r.names, r.keys, key) => {
            // An auto-`Copy` ADT's `Clone` answer decides it (a negative `Clone` impl: not
            // `Copy`); an answer not given is the body's refusal, not "has no `Clone`"
            // (before, `!matches!(.., Ok(Negative))` took every error as a pass).
            let clone_negative = match copy_impl_state(r, langs.clone, key) {
                Ok(state) => state == CopyImpl::Negative,
                Err(ImplsUnknown::NoLangItem) => false,
                Err(why) => {
                    note_unread(&mut g.unread, FactUnread::Impls { adt: key, fact: "Clone", why });
                    true
                }
            };
            if clone_negative {
                (Some(false), None)
            } else {
                match auto_copy_of(r, langs, key, &mut g.copy_need) {
                    Ok((true, mask)) => (Some(true), if plant == FactsPlant::NoCopyArgs { None } else { mask }),
                    Ok((false, _)) => (Some(false), None),
                    Err(why) => {
                        note_unread(&mut g.unread, why);
                        (None, None)
                    }
                }
            }
        }
        Ok(CopyImpl::None | CopyImpl::Negative) => (Some(false), None),
        Err(_) => (None, None),
    };
    (copy, copy_need, drop_impl.ok())
}

fn gather_one_adt<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    k: u128,
    adt_facts: Option<&super::adt_facts::AdtFactsTable<'a>>,
    alias_guard: &mut Option<fields::FieldAliasGuard<'a>>,
    variant_lens: &mut Vec<u32>,
    g: &mut BorrowFacts<'a>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, langs, plant } = ctx;
    let key = tc::ItemKey(k);
    // The store holds only the ADTs something asked for: ask. One that cannot be made stays
    // unknown here, and the lowering refuses its body by name (`UnknownAdt`).
    // Why a row is missing is kept (rule 3): the key begins no library item, or the
    // store's refusal by class, or (no error and no row) a want that made nothing.
    let mut unmade = AdtUnmade::NoRow;
    if !r.store.adts.contains_key(&key) {
        match r.keys.library_in(r.names, key) {
            Some(lib) => {
                if let Err(class) = ensure_why(r, Want::Adt(lib)) {
                    unmade = AdtUnmade::Head(class);
                }
            }
            None => unmade = AdtUnmade::NoLibraryKey,
        }
    }
    let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(key) else {
        g.unmade.push((k, unmade));
        g.reads.push(adt_read(k, AdtAnswer::NotMade));
        return;
    };
    let kind = row.kind;
    let lifetimes = row.lifetimes;
    let (variants_from, fields_from) = (g.variants.len(), g.fields.len());
    for (vi, v) in row.variants.iter().enumerate() {
        let Some(fields) = row.fields.as_slice().get(v.fields.range()) else {
            note_unread(&mut g.unread, FactUnread::Malformed { item: key, what: "ADT variant field range" });
            return;
        };
        let (Ok(vi), Ok(first), Ok(count)) = (u32::try_from(vi), u32::try_from(g.fields.len()), u32::try_from(fields.len())) else {
            note_unread(&mut g.unread, FactUnread::Bound { item: key, what: "ADT variant or field index", most: u32::MAX });
            return;
        };
        if first.checked_add(count).is_none() {
            note_unread(&mut g.unread, FactUnread::Bound { item: key, what: "ADT field table", most: u32::MAX });
            return;
        }
        for f in fields {
            g.fields.push(f.name);
            let lead = field_lead(r.store.tys.view(), f.ty);
            g.field_params.push(if let FieldLead::Param(p) = lead { Some(p) } else { None });
            g.field_leads.push(lead);
        }
        g.variants.push((k, vi, first, count));
        variant_lens.push(count);
    }
    let regions = row.field_regions.clone();
    let has_alias_field = plant != FactsPlant::NoFieldRegions
        && fields::adt_has_alias_field(r.store.tys.view(), &row.fields);
    let field_count = row.fields.len();
    let variant_count = row.variants.len();
    let (copy, copy_need, drop_impl) = gather_copy_drop(r, ctx, key, g);
    if let Some((start, len)) = copy_need {
        g.copy_args.push((k, start, len));
    }
    // The variance of each lifetime parameter (blaze-borrow `Facts::adt_variances`);
    // ADTs are taken in key order, so `variance_at` stays sorted. What was taken is this
    // ADT's row too (rule 21).
    let variances = match adt_facts {
        None => None,
        Some(t) => adt_variances_in(t, k, &mut g.variance_list),
    };
    if let Some((lo, hi)) = variances {
        g.variance_at.push((k, lo, hi));
    }
    let copy_taken = copy.unwrap_or(false);
    let adt_uncond_copy = copy_need.is_some_and(|(start, len)| {
        let s = blaze_own::blaze_int::idx(start);
        let e = s.saturating_add(blaze_own::blaze_int::idx(len));
        g.copy_need.as_slice().get(s..e).is_some_and(|need| need.iter().all(|&b| !b))
    });
    let drop_summary = fields::drop_facts_of(
        r,
        langs,
        key,
        drop_impl,
        adt_uncond_copy,
        &mut g.drop_need,
        &mut g.drop_strict_need,
        &mut g.drop_lt_need,
        &mut g.reads,
        &mut g.unread,
        alloc,
    );
    let needs_drop = drop_summary.needs_drop;
    let drop_need = drop_summary.drop_args;
    let drop_strict_span = drop_summary.drop_strict;
    let drop_lt_span = drop_summary.drop_lifetimes;
    if let Some((start, len)) = drop_need {
        g.drop_args.push((k, start, len));
    }
    if let Some((start, len)) = drop_strict_span {
        g.drop_strict.push((k, start, len));
    }
    if let Some((start, len)) = drop_lt_span {
        g.drop_lifetimes.push((k, start, len));
    }
    let deref_impl = langs.deref.and_then(|tr| {
        let impls = answer_impls(r, tr, tc::Shape::Adt(key))?;
        let &[imp] = impls.as_slice() else { return None };
        g.deref_impls.push((k, imp));
        Some(imp.0)
    });
    let facts = AdtFacts {
        copy: copy_taken,
        drop_impl: drop_impl.unwrap_or(false),
        needs_drop,
        lifetimes,
        union: kind == tc::AdtKind::Union,
        is_enum: kind == tc::AdtKind::Enum,
        is_box: Some(key) == langs.owned_box,
    };
    g.adts.push((k, facts));
    // File the exact answers read, including unknowns.
    let copy_args = flag_slice(&g.copy_need, copy_need);
    let drop_args = flag_slice(&g.drop_need, drop_need);
    let drop_strict = flag_slice(&g.drop_strict_need, drop_strict_span);
    let drop_lifetimes = flag_slice(&g.drop_lt_need, drop_lt_span);
    let variances = variances.and_then(|(lo, hi)| {
        let s = usize::try_from(lo).ok()?;
        let e = usize::try_from(hi).ok()?;
        g.variance_list.as_slice().get(s..e)
    });
    let suppressed = if has_alias_field {
        let guard = alias_guard.get_or_insert_with(|| fields::FieldAliasGuard::new_in(alloc));
        guard.check_adt(r, owner, c.types.view(), key, &mut g.suppressed_field_regions)
    } else {
        None
    };
    let mut absent = Covariant::new(Vec::new(), alloc);
    let spans = if plant == FactsPlant::NoFieldRegions {
        absent.resize(field_count, NO_ROW);
        absent.as_slice()
    } else if let Some((s, len)) = suppressed {
        absent.extend_from_slice(regions.at.as_slice());
        if let Some(sl) = g.suppressed_field_regions.as_slice().get(blaze_own::blaze_int::idx(s)..).and_then(|tail| tail.get(..blaze_own::blaze_int::idx(len))) {
            for &fi in sl {
                if let Some(slot) = absent.as_mut_slice().get_mut(blaze_own::blaze_int::idx(fi)) {
                    *slot = NO_ROW;
                }
            }
        }
        absent.as_slice()
    } else {
        regions.at.as_slice()
    };
    let (Some(fields), Some(field_params), Some(field_leads)) = (
        g.fields.as_slice().get(fields_from..),
        g.field_params.as_slice().get(fields_from..),
        g.field_leads.as_slice().get(fields_from..),
    ) else {
        note_unread(&mut g.unread, FactUnread::Malformed { item: key, what: "ADT field columns" });
        return;
    };
    let read = adt_read(
        k,
        AdtAnswer::Made {
            copy,
            drop_impl,
            facts,
            variant_lens: variant_lens.as_slice(),
            fields,
            field_params,
            field_leads,
            field_regions: spans,
            region_list: &regions.list,
            copy_args,
            drop_args,
            drop_strict,
            drop_lifetimes,
            deref_impl,
            variances,
        },
    );
    g.reads.push(read);
    if plant != FactsPlant::NoFieldRegions {
        g.field_regions.insert(
            key,
            RegionFields { first_variant: variants_from, variant_count, first_field: fields_from, regions, suppressed },
        );
    }
}

// Evaluate instantiated structural drop glue (when `needs_drop && !drop_impl`) and
// instantiated conditional `Copy` impls (when `copy && copy_args.is_none()`, e.g.
// `impl<T: ?Sized, I: Invariants<Aliasing = Shared>> Copy for Ptr<'_, T, I>`, or when the
// owner's `where` clauses directly bound an ADT instantiation by `Copy`, e.g. `where
// UInt<Ui, Bi>: Copy`).
fn gather_inst_drop_and_copy<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    adt_facts: Option<&super::adt_facts::AdtFactsTable<'a>>,
    owner_copy_adts: &[u128],
    g: &mut BorrowFacts<'a>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, langs, plant } = ctx;
    if !owner_copy_adts.is_empty() && plant != FactsPlant::NoCopyArgs {
        g.copy_args.retain_mut(|entry| owner_copy_adts.binary_search(&entry.0).is_err());
        for &adt_k in owner_copy_adts {
            if let Ok(at) = g.adts.binary_search_by_key(&adt_k, |&(ak, _)| ak) {
                if let Some((_, af)) = g.adts.as_mut_slice().get_mut(at) {
                    af.copy = true;
                }
            }
        }
    }
    let body_tys = c.types.view();
    let mut eval: Option<fields::InstDropEval<'a, '_>> = None;
    for (idx, node) in body_tys.nodes().enumerate() {
        let tc::PNode::Adt(k, _) = *node else { continue };
        let Ok(at) = g.adts.binary_search_by_key(&k.0, |&(ak, _)| ak) else { continue };
        let Some(&(_, af)) = g.adts.as_slice().get(at) else {
            note_unread(&mut g.unread, FactUnread::Malformed { item: k, what: "ADT facts row" });
            return;
        };
        let Ok(pty_id) = u32::try_from(idx) else { continue };
        if af.needs_drop && !af.drop_impl {
            let ev = eval.get_or_insert_with(|| fields::InstDropEval::new_in(adt_facts, alloc));
            if let Some(needs) = ev.eval_body_ty(r, langs, owner, c, tc::PTy(pty_id)) {
                g.inst_drop.push((pty_id, needs));
            }
        }
        if af.copy
            && plant != FactsPlant::NoCopyArgs
            && g.copy_args.binary_search_by_key(&k.0, |&(ak, _, _)| ak).is_err()
        {
            let ev = eval.get_or_insert_with(|| fields::InstDropEval::new_in(adt_facts, alloc));
            if let Some(ans) = ev.eval_body_copy(r, langs, owner, body_tys, tc::PTy(pty_id)) {
                let entry = match ans {
                    fields::InstCopyOwned::Yes => InstCopyEntry::Yes,
                    fields::InstCopyOwned::No => InstCopyEntry::No,
                    fields::InstCopyOwned::IfOutlives(obs) => {
                        let start = g.inst_copy_outlives.len();
                        g.inst_copy_outlives.extend_from_slice(&obs);
                        match (u32::try_from(start).ok(), u32::try_from(obs.len()).ok()) {
                            (Some(s), Some(l)) => InstCopyEntry::IfOutlives(s, l),
                            (None, _) | (_, None) => InstCopyEntry::Unknown,
                        }
                    }
                    fields::InstCopyOwned::Unknown => InstCopyEntry::Unknown,
                };
                g.inst_copy.push((pty_id, entry));
            }
        }
    }
    if let Some(ev) = eval {
        ev.push_reads(&mut g.reads);
        if let Some(why) = ev.unread() {
            note_unread(&mut g.unread, why);
        }
    }
}

fn ensure_deref_selected_impls<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    g: &mut BorrowFacts<'a>,
    selected: &mut Vec<(u128, Option<tc::Name>)>,
) using alloc: Alloc<'a> {
    let target_name = tc::Name::of("Target");
    let prev_selected_len = selected.len();
    for &(_, imp) in g.deref_impls.iter() {
        selected.push((imp.0, Some(target_name)));
    }
    if selected.len() != prev_selected_len {
        ensure_selected_impls(r, g, selected);
    }
}

fn gather_head_reads_and_shapes<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    param_outlives: &[(u32, tc::regions::Region)],
    work: &GatherWork<'a>,
    regions: &dyn RegionFacts,
    g: &mut BorrowFacts<'a>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, .. } = ctx;
    let items: &[u128] = &work.items;
    let opaques: &[u128] = &work.opaques;
    let traits: &[u128] = &work.traits;
    let selected: &[(u128, Option<tc::Name>)] = &work.selected;
    // Each head's row (rule 21): its callee facts and its signature column as read, or
    // why it was not, so a lifetime-only edit of a callee's signature moves the body's
    // read list (the regions digest moves with it: head_record.rs `regions_digest`).
    for &(k, callee) in g.callees.iter() {
        let sig = regions.sig(tc::ItemKey(k)).map(SigLife::new);
        g.reads.push(head_read(k, HeadAnswer::Made { callee, sig }));
    }
    // Each selected impl's row (rule 21): its regions as read (header, lifetimes and the
    // value of each associated type read), so `type A = Inner<'a>` edited to
    // `Inner<'static>` rechecks the body; the type check's reads hold only its types.
    let mut names = Covariant::new(Vec::<tc::Name>::new(), alloc);
    let mut i = 0;
    while let Some(&(imp, _)) = selected.get(i) {
        names.clear();
        while let Some(&(key, name)) = selected.get(i) {
            if key != imp { break; }
            if let Some(n) = name {
                names.push(n);
            }
            i += 1;
        }
        if let Some(ih) = r.store.impls.get(&tc::ItemKey(imp)) {
            for &(an, _) in ih.assoc.iter() {
                names.push(an);
            }
            names.sort_unstable_by_key(|n| n.0);
            dedup_sorted(&mut names);
        }
        g.reads.push(impl_read(imp, &names, regions));
    }
    let stys = r.store.tys.view();
    for &k in traits.iter().chain(opaques.iter()) {
        g.reads.push(clauses_read(k, regions, stys, alloc));
    }
    for &(_, _, a_item) in g.assoc_items.iter() {
        g.reads.push(clauses_read(a_item.0, regions, stys, alloc));
    }
    // The generic shape of each head whose signature regions are filed: where its type
    // parameters stand among its positions (blaze-borrow generic_call.rs), counted by
    // the one region counter. A head whose shape cannot be lined up has none, kept with why
    // (rule 3): the note of a call refused for it says why.
    for &k in items.iter() {
        let key = tc::ItemKey(k);
        if regions.sig(key).is_err() {
            continue;
        }
        let Some(f) = r.store.fns.get(&key) else {
            // Kept with why (rule 19): a call refused for it names it.
            g.shape_refused.push((k, blaze_typeck::borrow_air::ShapeRefusal::NoHead));
            continue;
        };
        // The one region counter's facts (D148) for its generic shape: each declared count
        // the names' (D155: no ADT head is imported to count it), an opaque's captures as
        // the head record filed them (the signature column's own count, head_record.rs
        // `RegionReader::opaque_captures`), never the in-process maps ([`ShapeArity`]).
        let arity = ShapeArity { declared: super::types::HeadsArity { heads: &r.store.maps, opaques: &[], names: r.names }, regions };
        let mut shape = blaze_typeck::borrow_air::ShapeBuf::new_in(alloc);
        let out = r.store.fn_output(key).unwrap_or(f.output);
        match blaze_typeck::borrow_air::read_shape(r.store.tys.view(), f.inputs.as_slice(), out, &arity, &mut shape, alloc) {
            Ok(()) => g.shapes.push((k, shape)),
            Err(why) => g.shape_refused.push((k, why)),
        }
    }
    // Each head's declared outlives and trait-lifetime ties, from its clauses
    // (`Preds::clauses`, own and inherited) and its head record's regions (front2
    // call_generics.rs, borrows_ties.rs; piece L4), and their read rows (rule 21).
    let future = r.index.lang("future_trait");
    for &k in items.iter() {
        let key = tc::ItemKey(k);
        let head = r.store.fns.get(&key);
        let clauses = r.store.preds.get(&key).map(|p| p.clauses.as_slice());
        let extra_outlives: &[(u32, tc::regions::Region)] = if k == owner.0 { param_outlives } else { &[] };
        g.calls.gather(k, head, clauses, r.store.tys.view(), regions, future, extra_outlives, alloc);
        g.ties.gather(k, head, clauses, r.store.tys.view(), regions);
    }
    // Each trait object's principal: whether it declares a lifetime decides how an unsized
    // coercion to it is related (blaze-borrow `Lower::unsize_to_object`). Its count is
    // the trait's head record's (`RegionFacts::lifetime_params`), its row the ties' one
    // trait row (borrows_ties.rs `trait_count`, rule 21); unread is `None`, never a guess.
    for n in c.types.view().nodes() {
        if let tc::PNode::ExTrait(t, _) = n {
            g.object_traits.push((t.0, None));
        }
    }
    sort_unique_by_key(&mut g.object_traits, |&(k, _)| k);
    for o in g.object_traits.iter_mut() {
        o.1 = g.ties.trait_count(tc::ItemKey(o.0), regions).map(|n| n > 0);
    }
}

// Each trait reference and alias of the body's types and the heads' columns, counted
// by the one region counter (D148, D155) for the one call rule (blaze-borrow
// one_call.rs): unknown is `None`, which that rule refuses by `Count`, never 0.
// An alias's trait is asked too (one_call.rs `impl_at` reads `trait_lifetimes` beside
// `alias_lifetimes`), and so is every row the type check selected: a trait need not
// stand as a trait reference in any table (`<I as IntoIterator>::IntoIter` and
// `<I as Iterator>::Item` of a `for` loop name `IntoIterator` and `Iterator` only as
// an alias's trait), and an uncounted trait made every such call `HeadUnread`.
// A projection bound (`ExProj`: `F: Future<Output = T>`, `I: IntoIterator<Item = X>`,
// in a clause column or a `dyn`) is counted as its alias (blaze-typeck regions.rs
// `region_arity`: `alias_lifetimes(trait_, name)`), so it is filed as one; and every
// projection and trait clause of the owner's and each gathered head's where-clauses
// (`Preds::clauses`: the contract the one rule lays as `ExTrait`/`ExProj` nodes,
// blaze-borrow one_call.rs `clause_of`), whether or not such a node was interned
// yet. The census (wave-1119): 54,907 `Count` refusals named an alias's lifetimes "not
// filed". The count itself is the one read below (rule 21).
fn gather_trait_and_alias_counts<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    ctx: GatherCtx<'_, '_>,
    work: &GatherWork<'a>,
    roots: &[u128],
    regions: &dyn RegionFacts,
    g: &mut BorrowFacts<'a>,
) using alloc: Alloc<'a> {
    let GatherCtx { owner, c, plant, .. } = ctx;
    for &node in c.types.view().nodes() {
        count_node(node, g);
    }
    walk_store_trait_and_alias_counts(r, owner, work, roots, regions, g);
    for p in c.selected.iter() {
        g.trait_counts.push((p.trait_.0, None));
        if let Some(name) = p.name {
            g.alias_counts.push((p.trait_.0, name, None));
        }
    }
    // The control: nothing filed, so every count is unknown (rule 23).
    if plant == FactsPlant::NoTraitCounts {
        g.trait_counts.clear();
        g.alias_counts.clear();
    }
    sort_unique_by_key(&mut g.trait_counts, |&(k, _)| k);
    sort_unique_by_key(&mut g.alias_counts, |&(k, n, _)| (k, n));
    {
        let arity = super::types::HeadsArity { heads: &r.store.maps, opaques: &[], names: r.names };
        let count = |got: tc::regions::Count| match got {
            tc::regions::Count::Known(n) => Some(n),
            tc::regions::Count::NotKnown => None,
        };
        for t in g.trait_counts.iter_mut() {
            t.1 = count(tc::regions::Arity::trait_lifetimes(&arity, tc::ItemKey(t.0)));
            if r.keys
                .library_in(r.names, tc::ItemKey(t.0))
                .and_then(|lib| r.store.maps.traits.get(&lib))
                .is_some_and(|td| td.flags.has(tc::TraitFlags::AUTO))
            {
                g.auto_traits.push(t.0);
            }
        }
        for a in g.alias_counts.iter_mut() {
            a.2 = count(tc::regions::Arity::alias_lifetimes(&arity, tc::ItemKey(a.0), a.1));
        }
    }
}

fn count_node(node: tc::PNode, g: &mut BorrowFacts<'_>) using alloc: Alloc<'_> {
    if let tc::PNode::ExTrait(tr, _) = node {
        g.trait_counts.push((tr.0, None));
    } else if let tc::PNode::Alias { trait_, name, .. } | tc::PNode::ExProj { trait_, name, .. } = node {
        g.alias_counts.push((trait_.0, name, None));
        g.trait_counts.push((trait_.0, None));
    }
}

// Queue roots from reachable heads only. Store ids and body ids belong to
// different tables, so the visited set covers just the store.
struct TypeWalk<'a> {
    stack: Covariant<'a, Vec<tc::PTy>>,
    seen: Covariant<'a, Set<u32>>,
}

impl<'a> TypeWalk<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { stack: Covariant::new(Vec::new(), alloc), seen: Covariant::new(Set::new(), alloc) }
    }

    fn push(&mut self, t: tc::PTy) using alloc: Alloc<'_> {
        if self.seen.insert(t.0) {
            self.stack.push(t);
        }
    }

    fn list(&mut self, tys: tc::PTys<'_>, args: tc::List) using alloc: Alloc<'_> {
        if let Ok(list) = tys.list(args) {
            for &t in list {
                self.push(t);
            }
        }
    }

    fn visit(&mut self, tys: tc::PTys<'_>, mut limit: Option<u32>, mut visit: impl FnMut(tc::PNode)) -> bool using alloc: Alloc<'_> {
        while let Some(t) = self.stack.pop() {
            if let Some(left) = limit {
                if left == 0 {
                    // Queued nodes were marked on insertion. Let later clauses
                    // schedule any that this clause did not actually inspect.
                    self.seen.remove(&t.0);
                    while let Some(pending) = self.stack.pop() {
                        self.seen.remove(&pending.0);
                    }
                    return false;
                }
                limit = Some(left - 1);
            }
            let Ok(node) = tys.node(t) else { continue };
            visit(node);
            if let Ok((list, last)) = super::adt_variance::children(tys, t, node) {
                for &child in list {
                    self.push(child);
                }
                if let Some(child) = last {
                    self.push(child);
                }
            }
        }
        true
    }

    fn clause(&mut self, tys: tc::PTys<'_>, cl: &tc::PClause, g: &mut BorrowFacts<'_>) using alloc: Alloc<'_> {
        match *cl {
            tc::PClause::Trait { trait_, args } => {
                g.trait_counts.push((trait_.0, None));
                self.list(tys, args);
            }
            tc::PClause::ForFields { container, trait_, args } => {
                g.trait_counts.push((trait_.0, None));
                self.push(container);
                self.list(tys, args);
            }
            tc::PClause::Projection { trait_, args, name, term } => {
                g.alias_counts.push((trait_.0, name, None));
                g.trait_counts.push((trait_.0, None));
                self.list(tys, args);
                self.push(term);
            }
            tc::PClause::Const { args, .. } => self.list(tys, args),
            tc::PClause::TypeOutlives { ty, .. } => self.push(ty),
            tc::PClause::RowLacks { row, .. } => self.push(row),
            tc::PClause::RegionOutlives { .. } => {}
        }
    }
}

fn walk_store_trait_and_alias_counts<'n, 'a, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    owner: tc::ItemKey,
    work: &GatherWork<'a>,
    roots: &[u128],
    regions: &dyn RegionFacts,
    g: &mut BorrowFacts<'a>,
) using alloc: Alloc<'a> {
    let tys = r.store.tys.view();
    let mut walk = TypeWalk::new(alloc);
    region_roots(r, work, &g.assoc_items, regions, |t| walk.push(t));
    for &k in work.items.iter() {
        let key = tc::ItemKey(k);
        if let Some(f) = r.store.fns.get(&key) {
            for &t in f.inputs.iter() {
                walk.push(t);
            }
            walk.push(r.store.fn_output(key).unwrap_or(f.output));
        }
    }
    let predicates = |key: tc::ItemKey, walk: &mut TypeWalk<'_>, g: &mut BorrowFacts<'_>| {
        if let Some(p) = r.store.preds.get(&key) {
            for cl in p.clauses.iter() {
                walk.clause(tys, cl, g);
            }
        }
    };
    let mut add_impl = |key: tc::ItemKey, include_assoc: bool| {
        if let Some(ih) = r.store.impls.get(&key) {
            walk.push(ih.self_ty);
            walk.list(tys, ih.trait_args.list());
            if include_assoc {
                for &(_, t) in ih.assoc.iter() {
                    walk.push(t);
                }
            }
        }
        predicates(key, &mut walk, g);
    };
    let mut last = None;
    for &(k, _) in work.selected.iter() {
        if last != Some(k) {
            add_impl(tc::ItemKey(k), true);
            last = Some(k);
        }
    }
    if let Some(Origin::Member { container, .. }) = r.keys.origin(owner) {
        add_impl(*container, false);
        impl_roots(regions, *container, |t| walk.push(t));
        clause_roots(regions, *container, &mut |t| walk.push(t));
    }
    for &k in work.items.iter().chain(work.opaques.iter()).chain(work.traits.iter()) {
        predicates(tc::ItemKey(k), &mut walk, g);
    }
    for i in 0..g.assoc_items.len() {
        let Some(&(_, _, item)) = g.assoc_items.as_slice().get(i) else {
            note_unread(&mut g.unread, FactUnread::Malformed { item: owner, what: "associated item row" });
            return;
        };
        predicates(item, &mut walk, g);
    }
    for &k in work.traits.iter() {
        if let Some(def) = r.store.trait_defs.probe(tc::ItemKey(k)).loaded() {
            for cl in def.supertraits.iter() {
                walk.clause(tys, cl, g);
            }
        }
    }
    for &k in roots {
        if let Some(row) = r.store.adts.get(&tc::ItemKey(k)) {
            for f in row.fields.iter() {
                walk.push(f.ty);
            }
        }
    }
    walk.visit(tys, None, |node| count_node(node, g));
}

// Synthetic RPITIT associated types (`async fn` / `-> impl Trait` in traits) are not
// written as `type ...;` members in the trait text, so `NamesSource::assoc_lifetimes`
// answers `None`; their lifetime count is the corresponding RPITIT opaque's captures.
fn resolve_rpitit_alias_counts<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    g: &mut BorrowFacts<'_>,
) using alloc: Alloc<'_> {
    // Alias counts are grouped by trait. Index each made head once, preserving
    // the first row for a name. A failed load is still retried for the next alias.
    let mut indexed = None;
    let mut by_name = Covariant::new(Map::new(), alloc);
    for a in g.alias_counts.iter_mut() {
        if a.2.is_some() {
            continue;
        }
        let tk = tc::ItemKey(a.0);
        if indexed != Some(tk) {
            ensure_rpitit_trait_rows(r, tk, &mut g.unread);
            let Some(tr) = r.store.rpitit_traits.get(&tk) else { continue };
            for s in tr.rows.iter().rev() {
                by_name.insert((tk, s.name), s.opaque);
            }
            indexed = Some(tk);
        }
        if let Some(&opaque) = by_name.get().0.get(&(tk, a.1)) {
            a.2 = r.store.regions.made(opaque).and_then(|f| f.regions().opaque_captures).or_else(|| r.store.maps.opaque_lifetimes.get(&opaque).copied());
        }
    }
}

struct TwinArity<'a> {
    inner: &'a dyn tc::regions::Arity,
    twin: tc::ItemKey,
    source: tc::ItemKey,
    captures: Option<u32>,
}

impl tc::regions::Arity for TwinArity<'_> {
    fn adt_lifetimes(&self, adt: tc::ItemKey) -> tc::regions::Count {
        self.inner.adt_lifetimes(adt)
    }

    fn opaque_captures(&self, opaque: tc::ItemKey) -> tc::regions::Count {
        if opaque == self.twin {
            match self.captures {
                Some(n) => tc::regions::Count::Known(n),
                None => self.inner.opaque_captures(self.source),
            }
        } else {
            self.inner.opaque_captures(opaque)
        }
    }

    fn alias_lifetimes(&self, trait_: tc::ItemKey, name: tc::Name) -> tc::regions::Count {
        self.inner.alias_lifetimes(trait_, name)
    }

    fn trait_lifetimes(&self, trait_: tc::ItemKey) -> tc::regions::Count {
        self.inner.trait_lifetimes(trait_)
    }
}

/// Files `FiledRegions` for a provided trait fn's RPITIT `Twin` opaque (`rpitit::default_key`)
/// by cloning its source opaque's regions and rewriting `Opaque(source, args)` to
/// `Opaque(twin, args)` in each clause column root. The source's owner fn not made is the
/// body's refusal, kept in `unread`. Publish captures and regions together only after
/// every clause has been rewritten and laid.
fn ensure_twin_opaque_regions<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, twin_k: tc::ItemKey, unread: &mut Option<FactUnread>) {
    let Some((source, owner)) = r.store.rpitit_defaults.get(&twin_k).map(|t| (t.source, t.owner)) else {
        return;
    };
    if r.store.regions.made(twin_k).is_some() {
        return;
    }
    if r.store.regions.made(source).is_none() {
        if let Some(w) = member_fn_want(r.names, &*r.keys, owner) {
            noted(unread, ensure_fact(r, owner, w, "a provided trait fn, for its `impl Trait` return's regions"));
        }
    }
    let Some(src_filed) = r.store.regions.made(source) else {
        return;
    };
    let alloc = r.store.tys.alloc();
    let src = src_filed.regions();
    let mut lifetimes = tc::regions::LifetimeParams::new_in(src.params.count(), alloc);
    for i in 0..src.params.count() {
        let copied = src.params.is_late(i).and_then(|late| if late { lifetimes.set_late(i) } else { Ok(()) });
        if copied.is_err() {
            note_unread(unread, FactUnread::Malformed { item: twin_k, what: "a provided opaque's late lifetime parameter" });
            return;
        }
    }
    for &(longer, shorter) in src.params.outlives() {
        if lifetimes.add_outlives(longer, shorter).is_err() {
            note_unread(unread, FactUnread::Malformed { item: twin_k, what: "a provided opaque's lifetime bound" });
            return;
        }
    }
    let mut hr = tc::region_facts::HeadRegions::new_in(lifetimes, alloc);
    hr.opaque_captures = src.opaque_captures;
    hr.outlives.extend_from_slice(&src.outlives);

    let tys = &r.store.tys;
    let swap_one = |t: tc::PTy| -> Option<tc::PTy> {
        if let tc::PNode::Opaque(k, args) = tys.view().node(t).ok()? {
            if k == source {
                return tys.intern_shared(tc::PNode::Opaque(twin_k, args)).ok();
            }
        }
        Some(t)
    };
    let swap_list = |l: tc::List| -> Option<tc::List> {
        let items = tys.view().list(l).ok()?;
        with alloc = alloc {
            let mut out = Covariant::new(Vec::new(), alloc);
            for (i, &it) in items.iter().enumerate() {
                let sw = swap_one(it)?;
                if out.is_empty() {
                    if sw == it { continue; }
                    out.extend_from_slice(items.get(..i)?);
                }
                out.push(sw);
            }
            if out.is_empty() { Some(l) } else { tys.intern_list_shared(&out).ok() }
        }
    };

    let arity = TwinArity { inner: src_filed.arity(), twin: twin_k, source, captures: src.opaque_captures };
    for cl in src.clauses.iter() {
        let root_ty = cl.col.ty();
        let Ok(node) = r.store.tys.view().node(root_ty) else {
            note_unread(unread, FactUnread::Malformed { item: twin_k, what: "a provided opaque's clause root" });
            return;
        };
        let new_ty = if let tc::PNode::ExTrait(tr, args) = node {
            swap_list(args).and_then(|a| tys.intern_shared(tc::PNode::ExTrait(tr, a)).ok())
        } else if let tc::PNode::ExProj { trait_, name, args, term } = node {
            swap_list(args).and_then(|a| {
                let term = swap_one(term)?;
                tys.intern_shared(tc::PNode::ExProj { trait_, name, args: a, term }).ok()
            })
        } else {
            swap_one(root_ty)
        };
        let Some(new_ty) = new_ty else {
            note_unread(unread, FactUnread::Malformed { item: twin_k, what: "a provided opaque's rewritten clause" });
            return;
        };
        let Ok(col) = tc::regions::RegionCol::lay(&r.store.tys.view(), new_ty, &arity, cl.col.as_slice(), alloc) else {
            note_unread(unread, FactUnread::Malformed { item: twin_k, what: "a provided opaque's clause regions" });
            return;
        };
        hr.clauses.push(tc::region_facts::ClauseRegions { nth: cl.nth, binders: cl.binders, col });
    }
    if let Ok(filed) = super::head_record::FiledRegions::new(hr, &arity, r.store.tys.view(), alloc) {
        let publish = || {
            let captures = &r.store.maps.opaque_lifetimes;
            let previous = match src.opaque_captures {
                Some(n) if !captures.contains_key(&twin_k) => Some(captures.push_override(twin_k, n)?),
                Some(_) | None => None,
            };
            if let Err(error) = r.store.regions.file(twin_k, filed) {
                if let Some(index) = previous {
                    captures.restore_override(twin_k, index);
                }
                return Err(error);
            }
            Ok(())
        };
        if let Err(error) = publish() {
            let what = match error {
                super::rows::RowsError::Full { .. } => "provided opaque region table full",
                super::rows::RowsError::ReentrantInsert => "reentrant provided opaque region insertion",
            };
            note_unread(unread, FactUnread::Malformed { item: twin_k, what });
        }
    } else {
        note_unread(unread, FactUnread::Malformed { item: twin_k, what: "a provided opaque's filed regions" });
    }
}

/// Populate `Store::rpitit_traits` for `trait_` if not already computed (e.g. when borrow
/// checking runs against a warm cached `Checked` record without re-running typeck in this process).
/// What it could not read (the trait's head, a fn its rows need, the rows' own refusal) is
/// kept in `unread`, the body's refusal; before, each was dropped and the trait read as having
/// no rows.
fn ensure_rpitit_trait_rows<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, trait_: tc::ItemKey, unread: &mut Option<FactUnread>) {
    if r.store.rpitit_traits.contains_key(&trait_) {
        return;
    }
    let Some(lib) = r.keys.library_in(r.names, trait_) else { return };
    if !matches!(r.names.detail_of(lib), Some(blaze_surface::ItemDetail::Trait)) {
        return;
    }
    if noted(unread, container_head(r, trait_, lib, true)).is_none() {
        return;
    }
    if !r.store.maps.traits.get(&lib).is_some_and(super::rpitit::may_have_rows) {
        return;
    }
    const WHAT: &str = "a fn a trait's `impl Trait` return rows need";
    for _ in 0..MOST_RPITIT_STEPS {
        let fk = {
            let Some(t) = r.store.maps.traits.get(&lib) else {
                note_unread(unread, FactUnread::Unmade { item: trait_, why: AdtUnmade::NoRow, what: "a trait's head, for its `impl Trait` return rows" });
                return;
            };
            let Some(extra) = r.store.trait_defs.probe(trait_).loaded() else {
                note_unread(unread, FactUnread::Unmade { item: trait_, why: AdtUnmade::NoRow, what: "a trait's members, for its `impl Trait` return rows" });
                return;
            };
            match super::rpitit::trait_rows(r.store, trait_, t, &extra.assoc) {
                Ok(_) => return,
                Err(super::rpitit::Need::Fn(fk)) => fk,
                Err(super::rpitit::Need::Refused(item, _)) => {
                    note_unread(unread, FactUnread::Rpitit { trait_, item });
                    return;
                }
            }
        };
        let Some(w) = member_fn_want(r.names, &*r.keys, fk) else {
            note_unread(unread, FactUnread::Malformed { item: fk, what: "a fn a trait's `impl Trait` return rows need, which is no member fn" });
            return;
        };
        if noted(unread, ensure_fact(r, fk, w, WHAT)).is_none() {
            return;
        }
    }
    note_unread(unread, FactUnread::Bound { item: trait_, what: "the fns a trait's `impl Trait` return rows need", most: MOST_RPITIT_STEPS });
}

/// The most fns [`ensure_rpitit_trait_rows`] makes for one trait's rows (rule 18).
const MOST_RPITIT_STEPS: u32 = 256;

/// The variances of ADT `key`'s parameters, lifetimes first then its type and const
/// parameters in order, from the ADT facts (adt_facts.rs, every parameter computed by the
/// fixed point over its group, std's ADTs from their definitions), pushed onto `list`.
/// `None`: its facts were refused (its head unmade, a field's column unread, an ADT it names
/// refused): the ADT gets no row, and the lowering records each relation through it as
/// `Unified::VarianceUnknown` (blaze-borrow variance.rs), never a silent `In`.
fn adt_variances_in(table: &super::adt_facts::AdtFactsTable<'_>, key: u128, list: &mut Vec<blaze_typeck::borrow_air::Variance>) -> Option<(u32, u32)> using alloc: Alloc<'_> {
    let given = table.variances(key)?;
    let lo = u32::try_from(list.len()).ok()?;
    let hi = lo.checked_add(u32::try_from(given.len()).ok()?)?;
    for v in given.iter() {
        list.push(v.answer());
    }
    Some((lo, hi))
}

/// The types body owner `owner` assumes well-formed (RFC 1214, "Implied bounds"): its
/// signature's, inputs and output, laid over its head record's column (`RegionFacts::sig`, over
/// `FnPtr(inputs.., output)`), and, for a member of an impl, the impl header's self type and
/// trait reference (`RegionFacts::impl_header`; a member numbers its impl's lifetimes and type
/// parameters first, as the impl does: heads_regions.rs `impl_header_regions`). A trait's member
/// assumes no header. Each laid by the one region counter; one not read is the answer's
/// refusal, by name ([`super::adt_facts::ImpliedRefusal`]).
fn owner_implied_input<'n, 'a, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, owner: tc::ItemKey, alloc: Alloc<'a>) -> super::adt_facts::ImpliedInput<'a> {
    let mut input = super::adt_facts::ImpliedInput::new_in(alloc);
    let arity = super::types::HeadsArity { heads: &r.store.maps, opaques: &[], names: r.names };
    let reader = r.store.regions.reader(alloc);
    let tys = r.store.tys.view();
    match reader.sig(owner) {
        Ok(sig) => {
            input.piece(owner.0, tys, &arity, sig.col.ty(), sig.col.as_slice());
            if let Some(out) = sig.written_output {
                input.piece(owner.0, tys, &arity, out.ty(), out.as_slice());
            }
        }
        Err(u) => input.unread(owner.0, u),
    }
    if let Some(Origin::Member { container, .. }) = r.keys.origin(owner) {
        if let Some(lib) = r.keys.library_in(r.names, *container) {
            if matches!(r.names.detail_of(lib), Some(blaze_surface::ItemDetail::Impl)) {
                let imp = *container;
                match reader.impl_header(imp) {
                    Ok((self_col, trait_col)) => {
                        input.piece(imp.0, tys, &arity, self_col.ty(), self_col.as_slice());
                        if let Some(t) = trait_col {
                            input.piece(imp.0, tys, &arity, t.ty(), t.as_slice());
                        }
                    }
                    Err(u) => input.unread(imp.0, u),
                }
            }
        }
    }
    input
}

/// The ADT facts (adt_facts.rs) of `roots` and of every ADT their fields name, transitively:
/// each head made first (the store holds only what something asked for), then laid with its
/// fields' region columns (head_record.rs `RegionReader::field`, the one home of a field's
/// regions) and solved group by group. An ADT whose head cannot be made is a typed refusal,
/// and so is every ADT whose answer needs it.
fn adt_facts_of<'n, 'a, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, roots: &[u128]) -> super::adt_facts::AdtFactsTable<'a> using alloc: Alloc<'a> {
    use super::adt_facts::{AdtFactsInput, AdtFactsRefusal, MOST_ADTS};
    use super::adt_variance::{AdtLang, MOST_LAID_NODES, children};
    let cell = r.index.lang("unsafe_cell").map(checker_of);
    let phantom = r.index.lang("phantom_data").map(checker_of);
    let lang_of = |key: tc::ItemKey| {
        if Some(key) == cell {
            AdtLang::UnsafeCell
        } else if Some(key) == phantom {
            AdtLang::PhantomData
        } else {
            AdtLang::Plain
        }
    };
    // Discover each key once in stack order. Sort only the finished rows for filing.
    let mut seen = Covariant::new(Set::new(), alloc);
    let mut rows = Covariant::new(Vec::new(), alloc);
    let mut todo = Covariant::new(Vec::new(), alloc);
    for &k in roots {
        if seen.len() < MOST_ADTS && seen.insert(k) {
            todo.push(k);
        }
    }
    let mut walk = Covariant::new(Vec::<tc::PTy>::new(), alloc);
    let mut traits_found = Covariant::new(Vec::new(), alloc);
    let mut traits_seen = Covariant::new(Set::new(), alloc);
    while let Some(k) = todo.pop() {
        let key = tc::ItemKey(k);
        let mut unmade = AdtUnmade::NoRow;
        if !r.store.adts.contains_key(&key) {
            match r.keys.library_in(r.names, key) {
                Some(lib) => {
                    if let Err(class) = ensure_why(r, Want::Adt(lib)) {
                        unmade = AdtUnmade::Head(class);
                    }
                }
                None => unmade = AdtUnmade::NoLibraryKey,
            }
        }
        traits_found.clear();
        {
            let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(key) else {
                rows.push((k, Some(unmade)));
                continue;
            };
            rows.push((k, None));
            // A lang ADT's variances are fixed, and a 0-parameter ADT has empty variances
            // and can induce no outlives requirement on any caller parameter: neither walks
            // its fields.
            if lang_of(key) != AdtLang::Plain || (row.lifetimes == 0 && row.generics == 0) {
                continue;
            }
            let tys = r.store.tys.view();
            for f in row.fields.iter() {
                walk.clear();
                walk.push(f.ty);
                let mut budget = MOST_LAID_NODES;
                while let Some(t) = walk.pop() {
                    if budget == 0 {
                        break;
                    }
                    budget -= 1;
                    let Ok(node) = tys.node(t) else { continue };
                    if let tc::PNode::Adt(a, _) = node {
                        if seen.len() < MOST_ADTS && seen.insert(a.0) {
                            todo.push(a.0);
                        }
                    } else if let tc::PNode::ExTrait(tr, _) | tc::PNode::ExProj { trait_: tr, .. } | tc::PNode::Alias { trait_: tr, .. } = node {
                        if traits_seen.insert(tr) {
                            traits_found.push(tr);
                        }
                    }
                    // A type the walk cannot read is the lay's refusal, by name, below.
                    if let Ok((list, last)) = children(tys, t, node) {
                        walk.extend_from_slice(list);
                        if let Some(c) = last {
                            walk.push(c);
                        }
                    }
                }
            }
        }
        for &tr in traits_found.iter() {
            if !r.store.maps.trait_lifetimes.contains_key(&tr) {
                if let Some(lib) = r.keys.library_in(r.names, tr) {
                    // Refused heads have no lifetime row. Laying the field below reports the
                    // missing trait as AdtFactsRefusal and uses VarianceUnknown.
                    let _ = ensure_why(r, Want::Head(lib));
                }
            }
        }
    }
    rows.sort_unstable_by_key(|&(k, _)| k);
    // Each laid with its fields' columns, as the head record filed them.
    let arity = super::types::HeadsArity { heads: &r.store.maps, opaques: &[], names: r.names };
    let reader = r.store.regions.reader(alloc);
    let tys = r.store.tys.view();
    let mut input = AdtFactsInput::new_in(alloc);
    for &(k, unmade) in rows.iter() {
        if let Some(u) = unmade {
            input.refused(k, AdtFactsRefusal::Unmade(u));
            continue;
        }
        let key = tc::ItemKey(k);
        let Some(row) = BodyHeadFacts::new(&*r.store, r.names).adt(key) else {
            input.refused(k, AdtFactsRefusal::Unmade(AdtUnmade::NoRow));
            continue;
        };
        let lang = lang_of(key);
        input.adt(k, lang, row.lifetimes, row.generics);
        if lang != AdtLang::Plain || (row.lifetimes == 0 && row.generics == 0) {
            continue;
        }
        input.head_fields(key, row, tys, &arity, &reader);
        // Its declared outlives bounds (where-clauses and parameters' bounds), the seeds of its
        // requirements (RFC 2093: explicit predicates are part of what a use requires). A bound
        // under its own `for<..>` binds its region and is no requirement.
        let refused = |what: &'static str| AdtFactsRefusal::Regions(tc::region_facts::RegionsUnread { item: key, why: tc::region_facts::UnreadWhy::Refused { what } });
        match (reader.outlives(key), reader.clauses(key)) {
            (Ok(outlives), Ok(clauses)) => {
                let mut by_number = Covariant::new(Map::new(), alloc);
                if has_type_bounds(outlives) {
                    for (i, c) in clauses.iter().enumerate() {
                        by_number.entry(c.nth).or_insert(i);
                    }
                }
                for o in outlives.iter() {
                    match *o {
                        tc::region_facts::Outlives::Region { long, short } => input.declared_region(long, short),
                        tc::region_facts::Outlives::Type { clause, region } => match Map::get(&by_number, &clause).and_then(|&i| clauses.get(i)) {
                            Some(c) if c.binders == 0 => input.declared_type(tys, &arity, c.col.ty(), Ok(c.col.as_slice()), region),
                            Some(_) => {}
                            None => input.outlives_refused(refused("a declared `T: 'r` of an ADT has no clause column")),
                        },
                    }
                }
            }
            (Err(u), _) | (_, Err(u)) => input.outlives_refused(AdtFactsRefusal::Regions(u)),
        }
    }
    input.solve()
}

/// A move finding's code and words: the Reference, "Moved and copied types".
fn move_words(kind: MoveFindingKind) -> (&'static str, &'static str) {
    match kind {
        MoveFindingKind::UseOfMoved => ("E0382", "a use of a value after it was moved"),
        MoveFindingKind::AssignToMovedPart => ("E0382", "an assignment to a part of a value after it was moved"),
        MoveFindingKind::MoveOut(MoveOut::Deref) => ("E0507", "a move out of a place behind a reference or raw pointer"),
        MoveFindingKind::MoveOut(MoveOut::Index) => ("E0508", "a move out of an indexed place"),
        MoveFindingKind::MoveOut(MoveOut::DropField) => ("E0509", "a move out of a field of a type that implements `Drop`"),
    }
}

/// Whether finding `d` was decided by regions (a loan's liveness, an outlives result): every
/// finding but a move's ([`move_words`]' codes), which reads only which places were moved.
/// What a stricter relation can make falsely (`check_borrows`, blaze-borrow
/// `Lowered::coarse`).
pub(super) fn reads_regions(d: &BorrowDiagnostic) -> bool {
    !matches!(d.code, "E0382" | "E0507" | "E0508" | "E0509" | "linear" | "must_handle")
}

/// An invalidated loan's code and words, from the statement at `at` and the access of it that
/// conflicts with `loan` (blaze-flow's `conflicts`, the rule tier two applied): the
/// Reference, "References and borrowing" (a `&mut` borrow is unique; a shared one forbids
/// mutation while it is live). `returned`: the return place holds the loan there (blaze-flow
/// `BorrowFinding::Invalidated`), so a local's or temporary's end is the returned value
/// outliving what it borrows: E0515, never E0597 or E0505.
fn invalidated_words<A: Allocator>(flow: &Flow<A>, at: Point, loan: Loan, returned: bool) -> (&'static str, &'static str) {
    let s = at.stmt();
    let held_mut = matches!(flow.loan(loan).kind, BorrowKind::Mut | BorrowKind::TwoPhase);
    let mut found: Option<Access> = None;
    for_each_access(flow, s, |a| {
        if found.is_none() && conflicts(flow, loan, a, true) {
            found = Some(a);
        }
    });
    let Some(a) = found else {
        return ("E0502", "a live borrow is invalidated here");
    };
    match flow.stmt(s).kind {
        StmtKind::StorageDead(_) | StmtKind::Drop(_) if returned => {
            ("E0515", "a reference to a local or temporary value is returned: the value ends with the fn")
        }
        StmtKind::StorageDead(_) => ("E0597", "a borrowed value goes out of scope while the borrow is live"),
        StmtKind::Drop(_) => ("E0505", "a borrowed value is dropped while the borrow is live"),
        // A two-phase borrow is a mutable one (RFC 2025): under a live mutable loan its
        // reservation or its activation is a second mutable borrow (E0499), under a shared one
        // its activation is E0502.
        StmtKind::Activate(_) if held_mut => ("E0499", "a two-phase mutable borrow is used while a mutable borrow is live"),
        StmtKind::Activate(_) => ("E0502", "a two-phase mutable borrow is used while another borrow is live (conflicting view/field borrow)"),
        StmtKind::Assign { value: Value::Borrow { kind, place, .. }, .. } if place == a.place && a.deep && a.write == (kind == BorrowKind::Mut) => {
            match (kind, held_mut) {
                (BorrowKind::Mut | BorrowKind::TwoPhase, true) => ("E0499", "a second mutable borrow while a mutable borrow is live"),
                (BorrowKind::Mut, false) => ("E0502", "a mutable borrow while a shared borrow is live"),
                (BorrowKind::Shared | BorrowKind::Shallow | BorrowKind::Out, _) | (BorrowKind::TwoPhase, false) => ("E0502", "a shared borrow while a mutable borrow is live"),
            }
        }
        StmtKind::Assign { .. } | StmtKind::Call { .. } | StmtKind::StorageLive(_) | StmtKind::Mention(_)
        | StmtKind::Goto(_) | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable | StmtKind::Suspend { .. } => {
            if a.write && a.deep {
                ("E0505", "a move out of a value while it is borrowed")
            } else if a.write {
                ("E0506", "an assignment to a place while it is borrowed")
            } else {
                ("E0503", "a use of a value while it is mutably borrowed")
            }
        }
    }
}

/// Attach the named ADT or callee and its head refusal when the lowering has one.
fn lower_refused<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, lowering: &ReadBy<'_, '_>, refusal: Refusal) -> BorrowRefused {
    use blaze_borrow::lower::Form;
    let refusal = lowering.regions.original_refusal(refusal);
    let facts = lowering.facts;
    let (start, end) = (refusal.range.start, refusal.range.end);
    if let Form::RegionsUnread { item: callee, why } = refusal.form {
        let (head, item) = (head_words(r, callee), r.keys.library_in(r.names, callee));
        let unlaid = r.store.regions.unlaid_of(callee);
        BorrowRefused::RegionsUnread { callee, item, head, why, unlaid, gap: gap_words(r, callee), start, end }
    } else if let Form::CallWritesLifetimes { callee, lacks } = refusal.form {
        let (head, item) = (head_words(r, callee), r.keys.library_in(r.names, callee));
        let shape_why = if let CallLacks::Shape = lacks {
            facts.shape_refused.binary_search_by_key(&callee.0, |&(k, _)| k).ok()
                .and_then(|i| facts.shape_refused.as_slice().get(i)).map(|&(_, why)| why)
        } else { None };
        BorrowRefused::CallUnrelated { callee, item, head, lacks, shape_why, start, end }
    } else if let Some(&(adt, why)) = facts.unmade().first().filter(|_| refusal.form == Form::UnknownAdt) {
        let others = u32::try_from(facts.unmade().len() - 1).unwrap_or(u32::MAX);
        BorrowRefused::AdtNotMade { adt: tc::ItemKey(adt), why, others, start, end }
    } else {
        BorrowRefused::Lower(refusal)
    }
}

/// The first words of `callee`'s head, up to its body (rule 19: a person reads which fn).
fn head_words<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, callee: tc::ItemKey) -> Words {
    let mut head = Words::EMPTY;
    if let Some(f) = r.store.fns.get(&callee) {
        let text = super::head_text::after_outer_trivia(f.text);
        for (i, word) in text.split('{').next().unwrap_or(text).split_whitespace().take(24).enumerate() {
            let _ = write!(head, "{}{word}", if i == 0 { "" } else { " " });
        }
    }
    head
}

/// The making store's detail of `callee`'s regions refusal ([`BorrowRefused::RegionsUnread`]'s
/// `gap`): what this store's walk compared (heads.rs `RegionGap::say`), over the head's text
/// its ranges are relative to; empty when this store did not make the head (its record's kind
/// is the whole answer there).
fn gap_words<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, callee: tc::ItemKey) -> Words {
    let mut gap = Words::EMPTY;
    if let (Some(g), Some(f)) = (r.store.region_gaps.get(&callee), r.store.fns.get(&callee)) {
        // `Words` cuts what does not fit and writes `...`: it never fails.
        let _ = g.say(f.text, &mut gap);
    }
    gap
}

fn append_fact_reads(facts: &BorrowFacts<'_>, reads: &mut impl Extend<Read>) {
    reads.extend(facts.reads().iter().copied());
    reads.extend(facts.calls.reads().iter().copied());
    reads.extend(facts.ties.reads().iter().copied());
}

/// The type check's own path for a stalled auto-trait goal of an async block's future, with no
/// borrow check after it ([`ProjectWorld::check`]): each async block's WITNESS lowered
/// (stalled_goals.rs `AsyncInteriors::witness_all`, over the facts `gather_facts` reads, their
/// one home) and every stalled row decided on the exact interiors (`decide_stalled_goals`),
/// exactly as `check_borrows` does before its borrow lowerings. What it read goes into `reads`
/// (rule 21). A body whose table cannot be viewed, or whose facts were not all read
/// ([`BorrowFacts::unread`], [`BorrowFacts::unknown`]), lowers no block: each stalled row is
/// then `FutureWitness` by `decide_stalled_goals`, never a pass (rule 3).
pub(super) fn witness_and_decide<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'_>,
    done: &tc::Checked<'_>,
    reads: &mut impl Extend<Read>,
    alloc: Alloc<'a>,
) -> Decision<'a> {
    if body.typeck.fn_mode != tc::FnMode::Exec || done.stalled.is_empty() || !done.diags.is_empty() {
        return Decision::Nothing;
    }
    let mut slot = r.store.borrow_scratch.take();
    let result = super::check::with_round_scratch(&mut slot, |scratch| {
        // This path also runs directly from body_reads, before publication.
        let source = body.typeck.view(tc::PTys::EMPTY);
        let projected = with alloc = scratch { tc::project_exec(&source, done) };
        let exec = match projected {
            Ok(Some(exec)) => exec,
            Ok(None) => return Decision::Nothing,
            Err(error) => return Decision::Refused(super::project::Refused::Check(
                super::check::CheckFail::Check { owner: body.owner, error },
            )),
        };
        let done = exec.checked();
        let mut interiors = AsyncInteriors::new_in(done, scratch);
        let langs = BorrowLangs::of(r.index);
        let facts = gather_facts(r, body.owner, done, langs, scratch);
        append_fact_reads(&facts, reads);
        // Facts the gathering could not read or answer lower no block, so each stalled row is
        // `FutureWitness`, never a pass decided on a default (rule 3).
        let whole = facts.unread().is_none() && facts.unknown().is_empty();
        if whole {
            if let Ok(tys) = body.tys.view(&r.store.tys) {
                let reader = r.store.regions.reader(scratch);
                let view = tc::BodyView { types: tys, ..exec.body() };
                let calls = match borrow_arguments(r, &r.store.tys, body, view, done, |id| exec.expr(id), scratch) {
                    Ok(calls) => calls,
                    Err(error) => return Decision::Refused(super::project::Refused::Check(error)),
                };
                let mut lowering = facts.read_by(&reader, r.store.tys.view());
                let done = lowering.bind_calls(calls.as_ref(), done);
                let requirements = Requirements::new_in(scratch);
                interiors.witness_all(&view, done, &NestedFacts::with_requirements(lowering, &requirements), scratch);
            }
        }
        decide_stalled_goals(r, body, &exec, &interiors, reads, scratch, alloc)
    });
    r.store.borrow_scratch = slot;
    result.unwrap_or_else(|error| scratch_refusal(body.owner, error))
}

fn scratch_refusal(owner: tc::ItemKey, error: blaze_mem::MemError) -> Decision<'static> {
    Decision::Refused(super::project::Refused::Check(super::check::CheckFail::Frame { owner, error }))
}

/// Lowering looks up signatures by item, even when two calls to that item
/// use different argument orders. Only the scratch Checked uses these keys.
struct BorrowCall<'a> {
    item: tc::ItemKey,
    params: crate::guarded::OwnedVec<'a, usize>,
    col: tc::regions::RegionCol<Alloc<'a>>,
}

struct BorrowCalls<'a> {
    checked: tc::Checked<'a>,
    tys: tc::PortableTys<'a>,
    rows: crate::guarded::OwnedVec<'a, BorrowCall<'a>>,
}

#[derive(Clone, Copy)]
struct CallRegions<'a> {
    base: &'a dyn RegionFacts,
    calls: &'a [BorrowCall<'a>],
    omit_fields: bool,
}

impl CallRegions<'_> {
    fn call(&self, item: tc::ItemKey) -> Option<&BorrowCall<'_>> {
        let Ok(index) = usize::try_from(!item.0) else { return None };
        self.calls.get(index)
    }

    fn original(&self, item: tc::ItemKey) -> tc::ItemKey {
        self.call(item).map_or(item, |call| call.item)
    }

    /// Only call targets in the scratch check are aliased. Restore them before
    /// looking up diagnostic details or retaining a refusal beyond this body.
    fn original_refusal(&self, mut refusal: Refusal) -> Refusal {
        use blaze_borrow::lower::Form;
        match &mut refusal.form {
            Form::CallWritesLifetimes { callee, .. }
            | Form::CallGenericUnaligned { callee, .. }
            | Form::RegionsUnread { item: callee, .. }
            | Form::CalleeParamPastArgs { callee, .. }
            | Form::CallOutlivesUnread { callee, .. }
            | Form::CallTieUnplaced { callee, .. }
            | Form::ClosureSigHigherRanked { callee }
            | Form::OneRule { callee, .. }
            | Form::AwaitValueUnrelated { callee: Some(callee), .. } => *callee = self.original(*callee),
            Form::AwaitValueUnrelated { callee: None, .. }
            | Form::Closure { .. } | Form::ConstBlockBodyUnchecked | Form::ConstBlockResultStatic | Form::AsyncBlock
            | Form::Await | Form::Coroutine | Form::InlineAsm | Form::AsyncClosure | Form::AwaitOperand
            | Form::InteriorTable | Form::Union | Form::StaticMut | Form::DestructuringAssign | Form::OrPatternBinding
            | Form::SlicePatternBinding | Form::PeelUnderAdtField | Form::BindingMode | Form::FieldRegionsUnaligned { .. }
            | Form::CopyArgsUnaligned { .. } | Form::GuardMovesBinding | Form::CalleeUnknown
            | Form::CalleeValueUnknown | Form::CapturePlace | Form::ParamOutlivesUnread { .. }
            | Form::SigUnaligned | Form::SigPositionsUnaligned { .. } | Form::SigColumnRoot
            | Form::CallOutputUntied { .. } | Form::SigColumnType | Form::AsyncOutputUnread
            | Form::AsyncFnCapture | Form::RpitCapturesUnread | Form::ElisionAmbiguous | Form::LetOutsideCondition
            | Form::Missing | Form::UnknownAdt | Form::UnknownLocal | Form::UnknownField | Form::UnknownVariant
            | Form::BreakTarget | Form::TypeNode | Form::Malformed | Form::Bound | Form::Builder | Form::IdentityTwice
            | Form::SuperLet | Form::ClosureClauseUnread { .. } | Form::ClosureSigUnaligned { .. }
            | Form::ClosureCallUnaligned { .. } | Form::ClosureSigErased | Form::ClosureObjectSigUnread
            | Form::ProjectionUnbound { .. } | Form::Unified { .. } | Form::DropFactUnread { .. }
            | Form::DropFactUnaligned { .. } => {}
        }
        refusal
    }
}

impl RegionFacts for CallRegions<'_> {
    fn sig(&self, item: tc::ItemKey) -> Result<tc::region_facts::SigRegions<'_>, tc::region_facts::RegionsUnread> {
        let Some(call) = self.call(item) else { return self.base.sig(item) };
        let sig = self.base.sig(call.item)?;
        Ok(tc::region_facts::SigRegions { col: tc::region_facts::ColView::of(&call.col), ..sig })
    }
    fn clauses(&self, item: tc::ItemKey) -> Result<&[tc::region_facts::ClauseView<'_>], tc::region_facts::RegionsUnread> {
        self.base.clauses(self.original(item))
    }
    fn outlives(&self, item: tc::ItemKey) -> Result<&[tc::region_facts::Outlives], tc::region_facts::RegionsUnread> {
        self.base.outlives(self.original(item))
    }
    fn field(&self, adt: tc::ItemKey, variant: u32, field: u32) -> Result<tc::region_facts::ColView<'_>, tc::region_facts::RegionsUnread> {
        if self.omit_fields {
            return Err(tc::region_facts::RegionsUnread { item: adt, why: tc::region_facts::UnreadWhy::NoHead });
        }
        self.base.field(adt, variant, field)
    }
    fn impl_header(&self, impl_: tc::ItemKey) -> Result<(tc::region_facts::ColView<'_>, Option<tc::region_facts::ColView<'_>>), tc::region_facts::RegionsUnread> {
        self.base.impl_header(impl_)
    }
    fn opaque_captures(&self, opaque: tc::ItemKey) -> Result<u32, tc::region_facts::RegionsUnread> {
        self.base.opaque_captures(opaque)
    }
    fn lifetime_params(&self, item: tc::ItemKey) -> Result<tc::region_facts::ParamsView<'_>, tc::region_facts::RegionsUnread> {
        self.base.lifetime_params(self.original(item))
    }
    fn impl_assoc(&self, impl_: tc::ItemKey, name: tc::Name) -> Result<tc::region_facts::ColView<'_>, tc::region_facts::RegionsUnread> {
        self.base.impl_assoc(impl_, name)
    }
}

/// Replay the checker binder because persisted checks omit the extras report.
/// Recover non-identity bindings in the projected body. Plan indices exclude
/// the method receiver and any implicit trailing inputs.
pub(super) fn visit_reordered_calls<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>, body: &Body<'_>, view: tc::BodyView<'_>, done: &tc::Checked<'_>,
    project: impl Fn(tc::ExprId) -> Option<tc::ExprId>, alloc: Alloc<'_>,
    mut visit: impl FnMut(tc::ExprId, usize, tc::ItemKey, &tc::ArgBindingPlan) -> Result<(), super::check::CheckFail>,
) -> Result<(), super::check::CheckFail> {
    use super::check::CheckFail;
    use crate::guarded::OwnedVec;
    if !body.lowered.view().has_call_arg_labels() {
        return Ok(());
    }
    let mut labels = OwnedVec::new_in(alloc);
    super::check::visit_labels(body, |call, input, spec, _| {
        if let Some(id) = project(call) {
            labels.push_in((id, input, spec));
        }
        Ok(())
    })?;
    let store = &*r.store;
    let mut specs = OwnedVec::new_in(alloc);
    for group in labels.as_slice().chunk_by(|a, b| a.0 == b.0) {
        let Some(&(call, _, _)) = group.first() else { continue };
        let fail = |error| CheckFail::Check { owner: body.owner, error };
        let bad = || fail(tc::CheckError::Malformed(tc::Malformed::Expr(call)));
        let expr = view.exprs.get(call.ix()).ok_or_else(bad)?;
        let (tc::Expr::Call { args, .. } | tc::Expr::MethodCall { args, .. }) = expr else {
            continue; // A verification-only call replaced during erasure.
        };
        let receiver = usize::from(matches!(expr, tc::Expr::MethodCall { .. }));
        let ids = view.expr_lists.get(args.range()).ok_or_else(bad)?;
        let index = done.callees.column::<0>().binary_search(&call).map_err(|_| bad())?;
        let &key = done.callees.column::<1>().get(index).ok_or_else(bad)?;
        let head = store.fns.get(&key).ok_or_else(bad)?;
        let end = head.fn_sig(head.output, store.tys.view()).explicit_input_count();
        let names = head.input_names.as_slice().get(receiver..end).ok_or_else(bad)?;
        specs.clear();
        specs.extend_in(ids.iter().map(|&expr| tc::CallArgSpec { expr, label: None, span_start: None }));
        for &(_, input, spec) in group {
            let source = input.checked_sub(receiver).ok_or_else(bad)?;
            let arg = specs.as_mut_slice().get_mut(source).ok_or_else(bad)?;
            if project(spec.expr) != Some(arg.expr) {
                return Err(bad());
            }
            arg.label = spec.label;
        }
        // Replay accepts interior holes but requires its last formal to be bound.
        // Search the full explicit column, then restore any trailing defaults in
        // the inverse map so every consumer sees the declaration's full arity.
        let allocation = |cause| fail(tc::CheckError::Limit(tc::Limit::Allocation(cause)));
        let through = if ids.len() < names.len() {
            let mut written = Covariant::new(Set::new(), alloc);
            for label in specs.iter().filter_map(|spec| spec.label) {
                with alloc = alloc { written.try_insert(label) }.map_err(|r| allocation(r.why))?;
            }
            let last = names.iter().rposition(|name| name.is_some_and(|n| written.contains(&n))).ok_or_else(bad)?;
            last.checked_add(1).ok_or_else(bad)?
        } else {
            names.len()
        };
        let params = names.get(..through).ok_or_else(bad)?;
        let plan = with alloc = alloc { tc::bind_named_call_args(params, specs.as_slice()) }
            .map_err(|error| match error {
                tc::ArgBindingError::Alloc(cause) => allocation(cause),
                tc::ArgBindingError::DuplicateLabel(_) | tc::ArgBindingError::UnknownLabel(_)
                | tc::ArgBindingError::MissingRequiredParam(_) | tc::ArgBindingError::PositionalAfterNamed(_)
                | tc::ArgBindingError::ArityMismatch => bad(),
            })?;
        let mut plan = Covariant::new(plan, alloc);
        if ids.len() < names.len() {
            with alloc = alloc { plan.param_to_source.try_resize(names.len(), usize::MAX) }.map_err(allocation)?;
            let defaults = head.param_defaults.as_slice().get(receiver..end).ok_or_else(bad)?;
            if plan.param_to_source.iter().zip(defaults).any(|(&source, &default)| source == usize::MAX && !default) {
                return Err(bad());
            }
        }
        if plan.source_order.iter().any(|slot| slot.param_index != slot.source_index) {
            visit(call, index, key, &plan)?;
        }
    }
    Ok(())
}

/// schedule_call evaluates expr_lists in source order. Give call_one the same
/// order by pairing each formal type with its entire subtree of region slots.
fn borrow_arguments<'a, 'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>, base: &'a tc::PortableTys<'a>, body: &Body<'_>, view: tc::BodyView<'_>,
    done: &tc::Checked<'_>, project: impl Fn(tc::ExprId) -> Option<tc::ExprId>, alloc: Alloc<'a>,
) -> Result<Option<BorrowCalls<'a>>, super::check::CheckFail> {
    use super::check::CheckFail;
    use crate::guarded::OwnedVec;
    let store = &*r.store;
    let reader = store.regions.reader(alloc);
    let arity = ShapeArity {
        declared: super::types::HeadsArity { heads: &store.maps, opaques: &[], names: r.names },
        regions: &reader,
    };
    let mut calls: Option<BorrowCalls<'a>> = None;
    visit_reordered_calls(r, body, view, done, project, alloc, |call, index, key, plan| {
        let fail = |error| CheckFail::Check { owner: body.owner, error };
        let bad = || fail(tc::CheckError::Malformed(tc::Malformed::Expr(call)));
        let expr = view.exprs.get(call.ix()).ok_or_else(bad)?;
        let receiver = usize::from(matches!(expr, tc::Expr::MethodCall { .. }));
        let end = receiver.checked_add(plan.param_to_source.len()).ok_or_else(bad)?;
        // call_done prefers a function value's own FnDef over the call row.
        // Never let that path silently use the unpermuted signature.
        if let tc::Expr::Call { callee, .. } = expr {
            let defs = done.expr_defs.column::<0>();
            let row = defs.partition_point(|id| id < callee);
            if !matches!(view.exprs.get(callee.ix()), Some(tc::Expr::Path(_)))
                || defs.get(row) != Some(callee)
                || !matches!(done.expr_defs.column::<1>().get(row), Some(tc::Def::Fn(_)))
            {
                return Err(fail(tc::CheckError::Unported("reordered named arguments through a function value")));
            }
        }
        if calls.is_none() {
            calls = Some(BorrowCalls {
                checked: done.copy_in(alloc).map_err(fail)?,
                tys: tc::PortableTys::over(base, alloc).map_err(fail)?,
                rows: OwnedVec::new_in(alloc),
            });
        }
        let calls = calls.as_mut().ok_or_else(bad)?;
        // Reserve descending scratch keys only after excluding real heads.
        let alias = tc::ItemKey(!u128::try_from(calls.rows.len()).map_err(|_| bad())?);
        if alias == body.owner || store.fns.get(&alias).is_some() || r.keys.origin(alias).is_some()
            || store.regions.made(alias).is_some()
        {
            return Err(bad());
        }
        let sig = reader.sig(key).map_err(|_| bad())?;
        let heads = base.view();
        let tc::PNode::FnPtr(io, header) = heads.node(sig.col.ty()).map_err(fail)? else { return Err(bad()) };
        let formal = heads.list(io).map_err(fail)?;
        if end >= formal.len() || usize::try_from(sig.col.children()).map_err(|_| bad())? != formal.len() {
            return Err(bad());
        }
        // Keep self, trailing using inputs and the output in place. Borrow
        // lowering selects the supplied prefix and the trailing capabilities.
        // Keep omitted inputs between them, each with its original subtree.
        let mut params = OwnedVec::new_in(alloc);
        params.extend_in(0..receiver);
        for slot in plan.source_order.iter() {
            params.push_in(receiver.checked_add(slot.param_index).ok_or_else(bad)?);
        }
        for (slot, &source) in plan.param_to_source.iter().enumerate() {
            if source == usize::MAX {
                params.push_in(receiver.checked_add(slot).ok_or_else(bad)?);
            }
        }
        params.extend_in(end..formal.len());
        let mut types = OwnedVec::new_in(alloc);
        let mut slots = OwnedVec::new_in(alloc);
        for &param in params.iter() {
            types.push_in(*formal.get(param).ok_or_else(bad)?);
            let child = u32::try_from(param).map_err(|_| bad())?;
            slots.extend_from_slice_in(sig.col.child(child).ok_or_else(bad)?);
        }
        let io = calls.tys.intern_list(types.as_slice()).map_err(fail)?;
        let ty = calls.tys.intern(tc::PNode::FnPtr(io, header)).map_err(fail)?;
        let col = tc::regions::RegionCol::lay(&calls.tys.view(), ty, &arity, slots.as_slice(), alloc)
            .map_err(|_| bad())?;
        calls.rows.push_in(BorrowCall { item: key, params, col });
        *calls.checked.callees.column_mut::<1>().get_mut(index).ok_or_else(bad)? = alias;
        Ok(())
    })?;
    Ok(calls)
}

/// The move and borrow check of `body`, whose type check gave `done`: the facts gathered, the
/// body lowered to its flow, then the move check and the loans tiers.
#[expect(clippy::too_many_arguments, reason = "the records, the body and its check, the two outputs, the test view, the control's plant and the allocator")]
fn borrows_of<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    body: &Body<'n>,
    done: &tc::Checked<'_>,
    reads: &mut Covariant<'a, Vec<Read>>,
    interiors: &mut AsyncInteriors<'a>,
    mut show: Option<&mut (dyn core::fmt::Write + '_)>,
    plant: FactsPlant,
) -> BorrowVerdict<'a> using alloc: Alloc<'a> {
    let mut verdict = BorrowVerdict::new_in(alloc);
    if !done.diags.is_empty() {
        verdict.refused = Some(BorrowRefused::Untyped(Untyped::TypeErrors));
        return verdict;
    }
    let langs = BorrowLangs::of(r.index);
    let facts = gather_facts_planted(r, body.owner, done, langs, plant, alloc);
    // Gather against real item keys before borrowing the completed head table.
    let linear = if facts.unknown().is_empty() && facts.unread().is_none() {
        match linear::summaries(r, body, done, &facts, langs, reads) {
            Ok(summary) => summary,
            Err(why) => {
                verdict.refused = Some(BorrowRefused::FactUnread(why));
                None
            }
        }
    } else {
        None
    };
    // Every fn's signature regions are its head record's, read in place (D148): the lowering's
    // facts are the gathered ones with the head records' reader. The control
    // (`FactsPlant::NoAliases`) gives none: every call carrying a lifetime is then refused.
    // `FactsPlant::NoFieldRegions` suppresses both `Facts::field_regions` and `RegionFacts::field`.
    let reader = r.store.regions.reader(alloc);
    let regions: &dyn RegionFacts = match plant {
        FactsPlant::NoAliases => &NoRegions,
        FactsPlant::NoFieldRegions | FactsPlant::None | FactsPlant::NoCopyArgs | FactsPlant::NoClosureRequirements
        | FactsPlant::NoVariances | FactsPlant::FnBindersFree | FactsPlant::NoTraitCounts => &reader,
    };
    let mut lowering = facts.read_by(regions, r.store.tys.view());
    lowering.regions.omit_fields = matches!(plant, FactsPlant::NoFieldRegions);
    if let Some(out) = show.as_deref_mut() {
        let _ = show_facts(lowering, out);
        let (es, ks) = (done.callees.column::<0>(), done.callees.column::<1>());
        for (e, k) in es.iter().zip(ks.iter()) {
            let _ = writeln!(out, "call at {e:?}: {:x}", k.0);
        }
    }
    // Everything below reads these facts, a refusal included: all of them are the body's reads.
    append_fact_reads(&facts, &mut ExtendScratch(reads, alloc));
    if let (Some(&(adt, fact)), Some(&why)) = (facts.unknown().first(), facts.unknown_why().first()) {
        let item = r.keys.library_in(r.names, tc::ItemKey(adt));
        verdict.refused = Some(BorrowRefused::FactUnknown { adt: tc::ItemKey(adt), item, fact, why });
        return verdict;
    }
    // A fact the gathering could not read refuses the body by what and where, before any
    // lowering reads the default the gathering went on with (rule 3). When the unread fact is
    // the owner's own head regions (e.g. `Unlaid::ObjectDefault` for an ambiguous `dyn`
    // lifetime default), report `BorrowRefused::RegionsUnread` with its typed `Unlaid` class
    // and gap detail, matching the callee path.
    if let Some(why) = facts.unread() {
        verdict.refused = Some(match why {
            FactUnread::Regions { unread, .. } if unread.item == body.owner => {
                let range = body.tys.view(&r.store.tys).ok().and_then(|tys| {
                    let view = body.typeck.view(tys);
                    view.expr_ranges.get(view.root.ix()).copied()
                }).unwrap_or_default();
                let form = blaze_borrow::lower::Form::RegionsUnread { item: unread.item, why: unread.why };
                lower_refused(r, &lowering, Refusal { form, range })
            }
            other => BorrowRefused::FactUnread(other),
        });
        return verdict;
    }
    let tys = match body.tys.view(&r.store.tys) {
        Ok(t) => t,
        Err(e) => {
            verdict.refused = Some(BorrowRefused::TypeTable(e));
            return verdict;
        }
    };
    let view = body.typeck.view(tys);
    let calls = match borrow_arguments(r, &r.store.tys, body, view, done, Some, alloc) {
        Ok(calls) => calls,
        Err(error) => {
            verdict.refused = Some(if let super::check::CheckFail::Check { error, .. } = error {
                BorrowRefused::TypeTable(error)
            } else {
                BorrowRefused::FactUnread(FactUnread::Malformed {
                    item: body.owner, what: "named call parameter mapping",
                })
            });
            return verdict;
        }
    };
    let bound = lowering.bind_calls(calls.as_ref(), done);
    if let Some(summary) = linear {
        let mut resolution = r.store.round_scratch.take();
        linear::check_body(r, &view, bound, lowering, summary, &mut resolution, &mut verdict, show.as_deref_mut(), alloc);
        r.store.round_scratch = resolution;
    }
    // Each closure's and nested async block's body first, innermost first (borrows_nested.rs
    // `nested_inner_first`): an outlives result of one between two positions of its value (or
    // `'static`) is a requirement its maker proves at the expression (borrows_nested.rs
    // `Requirements`, blaze-borrow `requirement`: one mechanism for both, lane B14); then
    // the body's own flow (and an `async fn`'s root block), asked with those requirements. The
    // verdict is all of them, and a refusal of any is the body's (findings already made are
    // kept; never a pass).
    let mut requirements = Requirements::new_in(alloc);
    // The first stricter relation any of the body's flows used, and which flow
    // (blaze-borrow `Lowered::coarse`; applied after the last flow, below).
    let mut coarse: Option<(Refusal, FlowOf)> = None;
    // Each async block's exact interior, when a goal stalled, from its witness lowering, before
    // and apart from the borrow lowerings below (stalled_goals.rs `witness_all`).
    interiors.witness_all(&view, bound, &NestedFacts::with_requirements(lowering, &requirements), alloc);
    // Finish all requirements before the owner, inline consts and async fn root.
    let mut next = Some(FlowOf::Owner);
    let outer = core::iter::from_fn(|| {
        let of = next?;
        next = next_nested(&view, of);
        Some(of)
    }).filter(|of| !of.is_nested(&view));
    let mut forbid_env_escape = Covariant::new(Vec::new(), alloc);
    for of in nested_inner_first(&view, alloc).iter().copied().chain(outer) {
        let closure_usage = if let (true, FlowOf::Closure(closure)) = (plant != FactsPlant::NoClosureRequirements, of) {
            Some(classify_closure_env_use(closure, &view, done, r.store, &langs, &lowering, alloc))
        } else {
            None
        };
        let lowered = {
            let nested = NestedFacts::with_requirements(lowering, &requirements);
            flow_of(of, closure_usage, &view, bound, &nested, alloc)
        };
        let (flow, params, mut externals, flow_coarse) = match lowered {
            Ok(x) => x,
            Err(refusal) => {
                verdict.refused = Some(lower_refused(r, &lowering, refusal));
                verdict.within = nested_range(&view, of);
                break;
            }
        };
        if coarse.is_none() {
            coarse = flow_coarse.map(|c| (c, of));
        }
        if let Some(out) = show.as_deref_mut() {
            let _ = show_flow(&flow, of, out);
        }
        forbid_env_escape.clear();
        if let Some(usage) = closure_usage {
            if usage != ClosureEnvUse::FnOnceOnly {
                if let FlowOf::Closure(closure) = of {
                    let Some(external_rows) = externals.as_deref_mut() else {
                        verdict.refused = Some(BorrowRefused::FactUnread(FactUnread::Malformed {
                            item: body.owner, what: "closure flow externals",
                        }));
                        verdict.within = nested_range(&view, of);
                        break;
                    };
                    prepare_closure_env(closure, done, usage, external_rows, &mut forbid_env_escape, alloc);
                }
            }
        }
        // The control (FactsPlant::NoClosureRequirements): no externals, so no requirement is
        // mapped and each outlives result stays the refusal.
        let externals = if of.is_nested(&view) && plant != FactsPlant::NoClosureRequirements { externals.as_deref() } else { None };
        if file_flow(&flow, &params, of, &view, externals, &forbid_env_escape, &mut requirements, &mut verdict, alloc) {
            break;
        }
    }
    // STRICT RELATIONS REFUSE ONLY ON A FINDING (blaze-borrow `Lowered::coarse`): a flow
    // related by a stricter relation than Rust's (it only adds constraints) is clean under
    // Rust's rules when clean under it, so the body stands checked; a finding of one that reads
    // regions may be the relation's artifact, so the body is refused by the stricter step's
    // name and those findings dropped (rule 3: never a false finding, never a pass). Move
    // findings read no region: kept. A refusal already made stands (its findings already made
    // are kept, as before, except these).
    if let Some((c, of)) = coarse {
        if verdict.findings.iter().any(reads_regions) {
            verdict.findings.retain_mut(|finding| !reads_regions(finding));
            if verdict.refused.is_none() {
                verdict.refused = Some(BorrowRefused::Stricter(lowering.regions.original_refusal(c)));
                verdict.within = nested_range(&view, of);
            }
        }
    }
    verdict.findings.sort_unstable();
    dedup_sorted(&mut verdict.findings);
    verdict
}


/// Checks one lowered flow `of` and files what it found into `verdict`: its findings, a
/// nested flow's outlives result as a closure requirement in `requirements` (when `externals`
/// is a closure's and blaze-borrow `requirement` maps it) or else a `NestedOutlives`
/// refusal. `true`: the body's check stops here (`verdict.refused` is set, `within` with it).
#[expect(clippy::too_many_arguments, reason = "the flow, its parameters, which flow, the body's view, the closure's externals and env-escape list, the two outputs and the allocator")]
fn file_flow<'a>(
    flow: &Flow<Alloc<'a>>,
    params: &[blaze_typeck::borrow_air::ParamOrigin],
    of: FlowOf,
    view: &tc::BodyView<'_>,
    externals: Option<&[(blaze_flow::Origin, blaze_typeck::borrow_air::External)]>,
    forbid_env_escape: &[blaze_flow::Origin],
    requirements: &mut Requirements<'_>,
    verdict: &mut BorrowVerdict<'a>,
    alloc: Alloc<'a>,
) -> bool {
    let record = match blaze_flow::check_named(view.owner, flow, alloc) {
        Ok(record) => record,
        Err(bound) => {
            verdict.refused = Some(BorrowRefused::Bound(bound));
            verdict.within = nested_range(view, of);
            return true;
        }
    };
    {
        // Only the first refusal needs names for its two endpoints.
        let endpoint = |origin| externals?.iter().find(|(o, _)| *o == origin).map(|&(_, end)| end);
        for m in record.moves.iter() {
            let (code, text) = move_words(m.kind);
            with alloc = verdict.findings.get().1 { verdict.findings.push(BorrowDiagnostic { start: m.span.lo, end: m.span.hi, code, text, borrowed: None, kept: None }); }
        }
        // Keep the first placeholder for each origin, as the parameter list does.
        let mut by_origin = Covariant::new(Map::new(), alloc);
        if !of.is_nested(view) && !record.borrows.is_empty() {
            with alloc = alloc {
                for (i, p) in params.iter().enumerate() {
                    by_origin.entry(p.origin).or_insert(i);
                }
            }
        }
        for b in record.borrows.iter() {
            // An `Invalidated` finding's parts: its row of `loan_parts`, sorted by `(at, loan)`
            // as the findings are; a finding with no row says so (`KeptAt::Unfound`).
            let mut parts: Option<Option<blaze_flow::LoanParts>> = None;
            let (span, (code, text)) = match (*b, of) {
                (BorrowFinding::Invalidated { at, loan, span, returned }, _) => {
                    parts = Some(record.loan_parts.binary_search_by_key(&(at, loan), |p| (p.at, p.loan)).ok()
                        .and_then(|i| record.loan_parts.as_slice().get(i)).copied());
                    (span, invalidated_words(flow, at, loan, returned))
                }
                // A nested body's outlives result is its owner's to prove: a closure's, between
                // two positions of its value (or propagated through a late-bound region's
                // non-local upper/lower bound in `flow.known`), is a requirement its maker's flow
                // emits; a region the call chooses escaping into one the closure keeps is E0521;
                // any other is refused (never dropped).
                (BorrowFinding::UnprovenOutlives { span, from, into, .. }, FlowOf::Closure(e) | FlowOf::AsyncBlock(e)) if of.is_nested(view) => {
                    if let Some(req) = externals.and_then(|ext| propagate_nested_requirement(ext, &flow.known, from, into, alloc)) {
                        requirements.add(e, req);
                        continue;
                    }
                    // A region the expecting clause's `for<..>` binds, known to outlive no region
                    // the owner names, that must outlive one the owner names: rustc's E0521 in
                    // the closure (region_infer `try_propagate_universal_region_error`), never a
                    // requirement on the owner (blaze-borrow closure.rs `escapes_closure`).
                    if externals.is_some_and(|ext| blaze_borrow::lower::escapes_closure(ext, &flow.known, from, into, alloc)) {
                        (span, ("E0521", "borrowed data escapes outside of closure: a region each call chooses must outlive one the closure keeps"))
                    } else if externals.is_some_and(|ext| env_escapes_closure(ext, &flow.known, forbid_env_escape, from, into, alloc)) {
                        (span, ("E0521", "captured variable cannot escape closure body: a per-call environment reference must outlive a region the closure's owner names"))
                    } else {
                        if verdict.refused.is_none() {
                            verdict.refused = Some(BorrowRefused::NestedOutlives { from: endpoint(from), into: endpoint(into), start: span.lo, end: span.hi });
                        }
                        continue;
                    }
                }
                // From a placeholder of the body's type parameter (blaze-borrow
                // param_outlives.rs): E0310 when every bound on it was read; else not checked,
                // by name (as the nested arm above: findings already made are kept).
                (BorrowFinding::UnprovenOutlives { span, from, .. }, _) => match Map::get(&by_origin, &from).and_then(|&i| params.get(i)) {
                    Some(p) if p.certain => {
                        (span, ("E0310", "the parameter type may not live long enough: the callee needs a bound the caller does not declare"))
                    }
                    Some(p) => {
                        if verdict.refused.is_none() {
                            verdict.refused = Some(BorrowRefused::Lower(Refusal {
                                form: blaze_borrow::lower::Form::ParamOutlivesUnread { param: p.param },
                                range: tc::Range { start: span.lo, end: span.hi },
                            }));
                        }
                        continue;
                    }
                    None => (span, ("outlives", "a lifetime must outlive another and the signature does not say so")),
                },
            };
            let borrowed = parts.flatten().map(|p| (p.issued.lo, p.issued.hi));
            let kept = parts.map(|row| match row.map(|p| p.kept) {
                Some(blaze_flow::Kept::Use { span, .. }) => KeptAt::Use { start: span.lo, end: span.hi },
                Some(blaze_flow::Kept::Signature { .. }) => KeptAt::Signature,
                Some(blaze_flow::Kept::Unfound) | None => KeptAt::Unfound,
            });
            with alloc = verdict.findings.get().1 { verdict.findings.push(BorrowDiagnostic { start: span.lo, end: span.hi, code, text, borrowed, kept }); }
        }
    }
    if verdict.refused.is_some() {
        verdict.within = nested_range(view, of);
        return true;
    }
    false
}

/// One lowered flow in the flow's text form, then what that form leaves out: each statement's
/// item-relative range, the placeholders, which locals mention which origins, the known
/// relations and each loan's statement. For a test that must show why a finding was made.
fn show_flow<A: Allocator>(flow: &Flow<A>, of: FlowOf, out: &mut (dyn core::fmt::Write + '_)) -> core::fmt::Result {
    let mut w = out;
    writeln!(w, "flow of {of:?}: {} locals, {} args, {} origins", flow.locals, flow.args, flow.origins)?;
    flow.print(&mut w)?;
    w.write_str("spans:")?;
    for (s, row) in flow.stmts.iter().enumerate() {
        write!(w, " s{s}={}..{}", row.span.lo, row.span.hi)?;
    }
    w.write_str("\nplaceholders:")?;
    for (o, p) in flow.placeholder.iter().enumerate() {
        if *p {
            write!(w, " 'o{o}")?;
        }
    }
    w.write_str("\nmentions:")?;
    for (l, o) in flow.local_origins.iter() {
        write!(w, " {l}:{o}")?;
    }
    w.write_str("\nknown:")?;
    for (from, into) in flow.known.iter() {
        write!(w, " {from}:{into}")?;
    }
    w.write_str("\nloans:")?;
    for (l, row) in flow.loans.iter().enumerate() {
        write!(w, " L{l}@{}", row.at)?;
    }
    w.write_str("\n")
}

/// What the facts say of each head the body calls: its callee facts, lifetime part, generic
/// shape and declared bounds, or why its lifetime part was not read.
fn show_facts(facts: ReadBy<'_, '_>, out: &mut (dyn core::fmt::Write + '_)) -> core::fmt::Result {
    for &k in facts.facts.items() {
        let key = tc::ItemKey(k);
        writeln!(out, "head {k:x}: {:?}", Facts::callee(&facts, key))?;
        match Facts::sig(&facts, key) {
            Ok(life) => {
                writeln!(out, "  sig {:?} inputs {} bounds {:?} body {:?}", life.slots(), life.inputs(), life.bounds(), life.body())?
            }
            Err(unread) => writeln!(out, "  sig unread {:?}", unread.why)?,
        }
        match Facts::shape(&facts, key) {
            Some(s) => writeln!(out, "  shape {:?} ends {:?}", s.marks, s.ends)?,
            None => writeln!(out, "  no shape")?,
        }
        match Facts::call_bounds(&facts, key) {
            Some(b) => writeln!(out, "  bounds {b:?}")?,
            None => writeln!(out, "  no call bounds")?,
        }
    }
    for &(k, l) in facts.facts.object_traits.iter() {
        writeln!(out, "object trait {k:x}: declares a lifetime {l:?}")?;
    }
    // The owner's implied bounds (RFC 1214; `BorrowFacts::implied`), one line.
    writeln!(out, "implied {:?}", facts.facts.implied())?;
    if !facts.facts.callee_param_views.is_empty() {
        writeln!(out, "param_views {:?}", facts.facts.callee_param_views)?;
    }
    Ok(())
}

impl<'n, S: BodySource<'n>> ProjectWorld<'n, S> {
    /// As [`ProjectWorld::check_borrows`], writing each flow the borrow check ran over to `show`
    /// ([`show_flow`]'s form) before its check: a test's view of why a finding was made.
    pub fn check_borrows_shown<'a>(&mut self, body: BodyRef<'n>, show: &mut (dyn core::fmt::Write + '_), alloc: Alloc<'a>) -> (BodyVerdict<'a>, BorrowVerdict<'a>) {
        self.check_borrows_in(body, Some(show), FactsPlant::None, alloc)
    }

    /// As [`ProjectWorld::check_borrows`] with one fact provider turned off ([`FactsPlant`]):
    /// a test's control only.
    #[doc(hidden)]
    pub fn check_borrows_planted<'a>(&mut self, body: BodyRef<'n>, plant: FactsPlant, alloc: Alloc<'a>) -> (BodyVerdict<'a>, BorrowVerdict<'a>) {
        self.check_borrows_in(body, None, plant, alloc)
    }

    /// Checks one body's types ([`ProjectWorld::check`]: its verdict unchanged) and then, when
    /// they were checked clean, its moves and borrows (as [`ProjectWorld::check_borrows_in`]).
    pub fn check_borrows<'a>(&mut self, body: BodyRef<'n>, alloc: Alloc<'a>) -> (BodyVerdict<'a>, BorrowVerdict<'a>) {
        self.check_borrows_in(body, None, FactsPlant::None, alloc)
    }

    /// Checks safety effects, moves and borrows using an already clean, canonical type record.
    /// The caller must verify that `checked` belongs to this exact body and that its saved
    /// type-read certificate still holds. Lowering still runs to register heads and locals.
    ///
    /// `None` means the caller must use [`Self::check_borrows`]: the record is not clean, the
    /// original lowering needs type-driven rewriting (`inline for`, patched constants), or
    /// a required typing side effect cannot be restored. `Some` can contain errors/refusals.
    /// The returned type verdict holds fresh borrow facts, with `reads: None`: canonical
    /// records omit type reads and lint findings, which the caller must retain separately.
    pub fn check_borrows_from_checked<'a>(&mut self, body: BodyRef<'n>, checked: &tc::Checked<'_>, alloc: Alloc<'a>) -> Option<(BodyVerdict<'a>, BorrowVerdict<'a>)> {
        let mut outcome = None;
        let mut reads = Covariant::new(Vec::new(), alloc);
        let verdict = self.check_from_checked_then(body, checked, alloc, |r, lowered, done| {
            outcome = Some(borrow_and_decide(r, lowered, done, &mut reads, None, FactsPlant::None, alloc));
        })?;
        Some(finish_borrows(verdict, outcome, &reads, alloc))
    }

    /// Checks one body's types ([`ProjectWorld::check`]: its verdict unchanged) and then, when
    /// they were checked clean, its moves and borrows over the same lowered body and `Checked`
    /// record (nothing lowered or checked twice). A body whose types were not checked clean is
    /// [`BorrowRefused::Untyped`]: not checked, never clean.
    fn check_borrows_in<'a>(&mut self, body: BodyRef<'n>, show: Option<&mut (dyn core::fmt::Write + '_)>, plant: FactsPlant, alloc: Alloc<'a>) -> (BodyVerdict<'a>, BorrowVerdict<'a>) {
        let mut outcome = None;
        let mut reads = Covariant::new(Vec::new(), alloc);
        let mut typed = None;
        // The check files an auto-trait goal that fails only on an async block's superset
        // interior as a stalled row; the borrow check lowers each async body once, and the
        // rows are decided on the exact interiors of those lowerings (stalled_goals.rs).
        let then = |r: &mut Records<'_, 'n, S>, lowered: &Body<'n>, done: &tc::Checked<'_>| {
            let (borrows, decided) = borrow_and_decide(r, lowered, done, &mut reads, show, plant, alloc);
            // The checked record (D163 R1), encoded once here where the columns are, AFTER the
            // stalled goals are decided (F18): a check whose stalled goals all held on their exact
            // interiors (`Proved`) keeps the record a clean check keeps; any other decision files
            // a diagnostic, a gap or a refusal, and the record refuses its stalled rows by name
            // (`NotClean { what: "stalled" }`, counted by tables/task.rs).
            if lowered.typeck.fn_mode == tc::FnMode::Exec && done.diags.is_empty() && done.undecided.is_empty() {
                typed = Some(if matches!(decided, Decision::Proved) {
                    blaze_typeck::checked_record::encode_decided(done, alloc)
                } else {
                    blaze_typeck::checked_record::encode(done, alloc)
                });
            }
            outcome = Some((borrows, decided));
        };
        let mut verdict = self.check_then(body, Stalls::Decide, alloc, then);
        verdict.typed = typed;
        finish_borrows(verdict, outcome, &reads, alloc)
    }
}

fn borrow_and_decide<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>, body: &Body<'n>, done: &tc::Checked<'_>, reads: &mut Covariant<'a, Vec<Read>>,
    show: Option<&mut (dyn core::fmt::Write + '_)>, plant: FactsPlant, alloc: Alloc<'a>,
) -> (BorrowVerdict<'a>, Decision<'a>) {
    // Both the fresh and cached check callbacks supply the projected pair
    // for executable owners. Verification owners have no runtime flow.
    if body.typeck.fn_mode != tc::FnMode::Exec {
        return (BorrowVerdict::new_in(alloc), Decision::Nothing);
    }
    let _cost = super::tables::cost::Cost::enter(r.store.cost, super::tables::cost::Part::Borrows);
    // Only the findings and read certificate outlive this body. The flow, its
    // facts and async witnesses must all die before the next local function.
    let mut slot = r.store.borrow_scratch.take();
    let result = super::check::with_round_scratch(&mut slot, |scratch| {
        let mut interiors = AsyncInteriors::new_in(done, scratch);
        let mut rows = Covariant::new(Vec::new(), scratch);
        let checked = with alloc = scratch { borrows_of(r, body, done, &mut rows, &mut interiors, show, plant) };
        let decision = if done.stalled.is_empty() || !done.diags.is_empty() {
            Decision::Nothing
        } else if let Some(exec) = tc::CheckedExecBody::from_published(&body.typeck.view(tc::PTys::EMPTY), done) {
            decide_stalled_goals(r, body, &exec, &interiors, &mut ExtendScratch(&mut rows, scratch), scratch, alloc)
        } else {
            Decision::Refused(super::project::Refused::Check(super::check::CheckFail::Check {
                owner: body.owner,
                error: tc::CheckError::Malformed(tc::Malformed::ExecProjection { owner: body.owner }),
            }))
        };
        let mut verdict = BorrowVerdict::new_in(alloc);
        verdict.refused = checked.refused;
        verdict.within = checked.within;
        with alloc = alloc {
            verdict.findings.extend_from_slice(&checked.findings);
            reads.extend_from_slice(&rows);
        }
        (verdict, decision)
    });
    r.store.borrow_scratch = slot;
    result.unwrap_or_else(|error| {
        let mut verdict = BorrowVerdict::new_in(alloc);
        verdict.refused = Some(BorrowRefused::Untyped(Untyped::TypesNotChecked));
        (verdict, scratch_refusal(body.owner, error))
    })
}

/// File the fresh borrow and stalled-goal facts on both the full and reused type verdicts.
/// A reused verdict keeps `reads: None`: these facts cannot certify omitted type reads.
fn finish_borrows<'a>(mut verdict: BodyVerdict<'a>, outcome: Option<(BorrowVerdict<'a>, Decision<'a>)>, reads: &[Read], alloc: Alloc<'a>) -> (BodyVerdict<'a>, BorrowVerdict<'a>) {
    file_borrow_reads(&mut verdict, reads, alloc);
    let borrows = match outcome {
        Some((borrows, decision)) => {
            decision.file(&mut verdict);
            borrows
        }
        None => {
            let why = if verdict.diagnostics.is_empty() { Untyped::TypesNotChecked } else { Untyped::TypeErrors };
            BorrowVerdict { findings: Covariant::new(Vec::new(), alloc), refused: Some(BorrowRefused::Untyped(why)), within: None }
        }
    };
    (verdict, borrows)
}

/// Lower a checked instance to a verified Stage A body record.
pub fn lower_and_encode_air<'a>(
    view: &tc::BodyView<'_>,
    checked: &tc::Checked<'_>,
    sig: &tc::FnSig<'_>,
    subst: &mut blaze_build::Subst<'_, '_>,
    adts: &dyn blaze_build::Adts,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, Vec<u8>>, blaze_build::BuildError> {
    use tc::typed_body::encode_air_record;
    use blaze_own::{DropWith, LinearGuard};

    let air = blaze_build::lower_checked_to_air(view, checked, sig, subst, adts, alloc)?;
    let air = LinearGuard::new(air, |air| air.drop_with(alloc));
    let body = air.body.verify().map_err(blaze_build::BuildError::AirBody)?;
    Ok(encode_air_record(&body, crate::guarded::RecordAlloc(alloc)))
}

/// A fn's signature regions reach the borrow check from its head record (D148, piece L3), the
/// whole path: the program's text, its heads made and their regions filed (L1a, L2), the body's
/// facts gathered with no signature text read, the lowering reading the column through
/// [`ReadBy`]. The fixture is the held test front2_w1_callee_fn_life.rs's.
#[cfg(test)]
mod region_record_tests {
    use super::{BorrowRefused, FactsPlant};
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    #[test]
    fn owner_copy_array_lengths_are_compared_across_type_tables() {
        use blaze_typeck::{PNode, PortableTys};
        let alloc = blaze_own::testing::heap().alloc();
        let mut owner = PortableTys::new_in(alloc);
        let mut body = PortableTys::new_in(alloc);
        let left = crate::must_ok(owner.intern(PNode::Bool), "intern fixture type");
        let right = crate::must_ok(body.intern(PNode::Bool), "intern fixture type");
        let bound = crate::must_ok(owner.array_n(left, 3), "intern fixture type");
        let other = crate::must_ok(body.array_n(right, 4), "intern fixture type");
        let same = crate::must_ok(body.array_n(right, 3), "intern fixture type");
        assert!(!super::pty_eq_across(owner.view(), bound, body.view(), other));
        assert!(super::pty_eq_across(owner.view(), bound, body.view(), same));
    }

    #[test]
    fn bounded_trait_walk_does_not_mark_pending_roots_as_visited() {
        use blaze_typeck::{PNode, PortableTys};
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = PortableTys::new_in(alloc);
        let a = crate::must_ok(tys.intern(PNode::Bool), "intern fixture type");
        let b = crate::must_ok(tys.intern(PNode::Char), "intern fixture type");
        let mut walk = super::TypeWalk::new(alloc);
        with alloc = alloc {
            walk.push(a);
            walk.push(b);
            assert!(!walk.visit(tys.view(), Some(0), |_| unreachable!()));
            assert!(walk.stack.is_empty());
            walk.push(a);
            walk.push(b);
            let mut visited = 0;
            assert!(walk.visit(tys.view(), Some(2), |_| visited += 1));
            assert_eq!(visited, 2);
        }
    }

    /// Decode into a fresh world's store: a warm producer would hide missing head regions,
    /// local registrations and closure/opaque facts. An effect error still has a clean type
    /// record, so it must be rediscovered; a borrow error likewise must survive reuse.
    #[test]
    fn checked_record_reuse_preserves_checks_and_store_facts() {
        const PRELUDE: &str = include_str!("../../../blaze-cli/tests/ladder/front2/x0-async-01/src/prelude.rs");
        const FUTURE: &str = include_str!("../../../blaze-cli/tests/ladder/front2/x0-async-01/src/future.rs");
        const REUSE: &str = r#"
#![blaze::records]
#![feature(no_core, lang_items, intrinsics, rustc_attrs, unboxed_closures, arbitrary_self_types)]
#![no_core]
mod future;
mod prelude;
static mut COUNTER: u32 = 0;
fn local_owner<'a>(x: &'a u8) -> &'a u8 {
    fn local() {}
    x
}
fn closure_owner() {
    let f = |x: u8| x;
    let _ = f(1u8);
}
async fn future_owner() {}
fn borrow_bad() {
    let r;
    { let x = 1u8; r = &x; }
    let _ = *r;
}
#[blaze::pure]
fn effect_bad() { unsafe { *(&raw mut COUNTER) = 1; } }
fn rewritten() { inline for x in (1u8, 2u8) { let _ = x; } }
struct Holder;
impl Holder {
    fn pass<'a>(x: &'a u8) -> &'a u8 { x }
}
fn main() {}
"#;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let tc = Toolchain::none(alloc);
        let sources = [
            SourceFile { path: "src/main.rs", text: REUSE },
            SourceFile { path: "src/prelude.rs", text: PRELUDE },
            SourceFile { path: "src/future.rs", text: FUTURE },
        ];
        let [main, prelude, future] = &sources;
        let files = [main, prelude, future].map(|source| (std::format!("/reuse/{}", source.path), source.text.into()));
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "reuse", dir: "/reuse/", root: "/reuse/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let mut producer = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "producer");
        let bodies = producer.bodies(alloc);
        for name in ["local_owner", "closure_owner", "future_owner", "borrow_bad", "effect_bad", "rewritten", "pass"] {
            let body = bodies.iter().find_map(|&(body, _)| {
                let found = match body {
                    BodyRef::Free(key) => names.item_text(key).and_then(|item| item.name) == Some(name),
                    BodyRef::Member { name: member, .. } => member == name,
                };
                found.then_some(body)
            }).unwrap_or_else(|| panic!("missing {name}"));
            let (full, full_borrows) = producer.check_borrows(body, alloc);
            let bytes = crate::must_ok(crate::must_some(full.typed.as_ref(), "type check finished").as_ref(), "canonical clean types");
            let mut checked = crate::must_ok(blaze_typeck::checked_record::decode(bytes, alloc), "decoded types");
            let mut consumer = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "fresh consumer");
            if matches!(body, BodyRef::Member { .. }) {
                assert!(consumer.body_key(body).is_none(), "lookup must not make the member head");
            }
            let reused = consumer.check_borrows_from_checked(body, &checked, alloc);
            if name == "rewritten" {
                assert!(reused.is_none(), "inline-for indices belong to the expanded body");
                continue;
            }
            let (types, borrows) = crate::must_some(reused, "ordinary lowering is reusable");
            assert_eq!(types.is_clean(), full.is_clean(), "{name}: {types:?}");
            assert_eq!(borrows.findings.as_slice(), full_borrows.findings.as_slice(), "{name}");
            assert_eq!(borrows.refused, full_borrows.refused, "{name}");
            assert!(types.reads.is_none(), "borrow facts alone cannot certify omitted type reads");
            let encoded = crate::must_ok(crate::must_some(types.typed.as_ref(), "reused record").as_ref(), "canonical record");
            assert_eq!(encoded.as_slice(), bytes.as_slice());
            let owner = crate::must_some(consumer.body_key(body), "lowering files the body's key");
            assert_eq!(Some(owner), producer.body_key(body));
            if name == "local_owner" {
                assert!(crate::must_some(consumer.store.locals.body(owner), "locals registered").rows.iter().any(|row| row.name == "local"));
                assert!(types.is_clean() && borrows.is_clean(), "{types:?} {borrows:?}");
                checked.undecided.push(blaze_typeck::Undecided::TargetFeatureCall { callee: owner, at: blaze_typeck::Range { start: 0, end: 0 } });
                assert!(consumer.check_borrows_from_checked(body, &checked, alloc).is_none(), "undecided safety is not a clean record");
                checked.undecided.clear();
                // A stale shape must request a full check, not index a different body.
                crate::must_some(checked.expr_ty.pop(), "fixture has expressions");
                assert!(consumer.check_borrows_from_checked(body, &checked, alloc).is_none());
            } else if name == "closure_owner" {
                assert!(!checked.closures.is_empty());
                assert!(consumer.store.closures.get(owner, 0).is_ok(), "closure signature restored");
            } else if name == "future_owner" {
                assert!(!checked.hidden.is_empty());
                for &(opaque, _) in checked.hidden.iter() {
                    assert!(matches!(consumer.store.hidden.answer(opaque, opaque, owner, crate::front2::opaque_auto::Reveal::All), crate::front2::opaque_auto::HiddenAnswer::Known(_)), "opaque hidden type restored");
                }
            } else if name == "borrow_bad" {
                assert!(!borrows.findings.is_empty(), "the reuse must actually run borrow checking");
            } else if name == "effect_bad" {
                assert!(types.diagnostics.iter().any(|d| d.code == crate::front2::project::EFFECT_CODE), "effect check must run: {types:?}");
            }
        }
    }

    /// Reproduces #2919 (`take_strings` in `release.yaml` 48006523220): Lane A checks a body that
    /// passes an inherent member fn item (`Poison::into_inner`) as a `PNode::FnDef` argument to an
    /// already-materialized callee (`apply`). When Lane B reuses that `Checked` record in a fresh
    /// `ProjectWorld` whose `r.store` already has `apply` (so `checked.callees` passes) but has
    /// never materialized `impl<T> Poison<T>`, `check_borrows_from_checked` must return `None` (so
    /// completeness falls back to `check_borrows`) instead of leaving `Poison::into_inner` unmade
    /// and refusing borrow checking with `BorrowRefused::Lower`.
    #[test]
    fn issue_2919_checked_record_reuse_handles_unmaterialized_member_fn_item_arg() {
        const PRELUDE: &str = include_str!("../../../blaze-cli/tests/ladder/front2/x0-async-01/src/prelude.rs");
        const SRC: &str = r#"
#![feature(no_core, lang_items, intrinsics, rustc_attrs, unboxed_closures, arbitrary_self_types)]
#![no_core]
mod prelude;
use prelude::*;

struct Poison<T>(T);
impl<T> Poison<T> {
    fn into_inner(self) -> T {
        self.0
    }
}

fn apply<T, F: FnOnce(Poison<T>) -> T>(p: Poison<T>, f: F) -> T {
    f(p)
}

fn warm_apply(x: u8) -> u8 {
    apply(Poison(x), |p: Poison<u8>| p.0)
}

fn take_via_fn_item<'a>(x: &'a u8) -> &'a u8 {
    apply(Poison(x), Poison::into_inner)
}

fn main() {}
"#;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let tc = Toolchain::none(alloc);
        let sources = [
            SourceFile { path: "src/main.rs", text: SRC },
            SourceFile { path: "src/prelude.rs", text: PRELUDE },
        ];
        let [main, prelude] = &sources;
        let files = [main, prelude].map(|source| (std::format!("/reuse_fndef/{}", source.path), source.text.into()));
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "reuse_fndef", dir: "/reuse_fndef/", root: "/reuse_fndef/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let mut producer = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "producer");
        let bodies = producer.bodies(alloc);
        let find_body = |want: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let found = match body {
                        BodyRef::Free(key) => names.item_text(key).and_then(|item| item.name) == Some(want),
                        BodyRef::Member { name: member, .. } => member == want,
                    };
                    found.then_some(body)
                })
                .unwrap_or_else(|| panic!("missing {want}"))
        };

        let warm_body = find_body("warm_apply");
        let target_body = find_body("take_via_fn_item");

        let (full, full_borrows) = producer.check_borrows(target_body, alloc);
        assert!(full.is_clean() && full_borrows.is_clean(), "producer check must be clean: {full:?} {full_borrows:?}");
        let bytes = crate::must_ok(crate::must_some(full.typed.as_ref(), "type check finished").as_ref(), "canonical clean types");
        let checked = crate::must_ok(blaze_typeck::checked_record::decode(bytes, alloc), "decoded types");

        // Fresh consumer world: warm `apply` via `warm_apply` (which never touches `Poison::into_inner`),
        // mirroring Lane B in `completeness.rs` where `Result::unwrap_or_else` is already materialized
        // while `PoisonError::into_inner` is not.
        let mut consumer = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "consumer");
        let (w_types, w_borrows) = consumer.check_borrows(warm_body, alloc);
        assert!(w_types.is_clean() && w_borrows.is_clean(), "warm_apply must be clean: {w_types:?} {w_borrows:?}");

        let reused = consumer.check_borrows_from_checked(target_body, &checked, alloc);
        assert!(
            reused.is_none(),
            "unmaterialized Poison::into_inner FnDef must return None so completeness falls back to check_borrows"
        );
        let (types, borrows) = consumer.check_borrows(target_body, alloc);
        assert!(
            types.is_clean() && borrows.is_clean(),
            "reuse + fallback for unmaterialized FnDef member must be clean (no BorrowRefused::Lower): types={types:?} borrows={borrows:?}"
        );
        let (types2, borrows2) = crate::must_some(consumer
            .check_borrows_from_checked(target_body, &checked, alloc),
            "reuse succeeds once Poison::into_inner is materialized");
        assert!(types2.is_clean() && borrows2.is_clean(), "warm reuse must be clean: {types2:?} {borrows2:?}");
    }

    const SOURCE: &str = r#"
fn f<'a, 'b>(y: &'b u8, x: &'a u8) -> &'a u8 {
    let _ = y;
    x
}

fn h(x: &u8, y: &u8) -> &u8 {
    let _ = y;
    x
}

fn order_clean() {
    let a = 1u8;
    let result;
    {
        let b = 2u8;
        result = f(&b, &a);
    }
    let _used = *result;
}

fn order_control() {
    let b = 1u8;
    let result;
    {
        let a = 2u8;
        result = f(&b, &a);
    }
    let _used = *result;
}

fn mention_control() {
    let b = 1u8;
    let result;
    {
        let a = 2u8;
        result = f(&b, &a);
    }
    let _ = *result;
}

fn mention_no_access() {
    let mut x = 0u8;
    let m = &mut x;
    let _ = x;
    *m = 1;
}

fn mention_of_the_reference() {
    let r;
    {
        let a = 0u8;
        r = &a;
    }
    let _ = r;
}

fn assign_mention_control() {
    let r;
    {
        let a = 0u8;
        r = &a;
    }
    _ = *r;
}

fn statement_read_control() {
    let r;
    {
        let a = 0u8;
        r = &a;
    }
    *r;
}

fn calls_refused() {
    let a = 1u8;
    let r = h(&a, &a);
    let _ = *r;
}

macro_rules! byte {
    () => {
        u8
    };
}

fn m_macro(x: &u8, _y: byte!()) -> &u8 {
    x
}

fn calls_macro_type() {
    let a = 1u8;
    let r = m_macro(&a, 2);
    let _ = *r;
}

fn stub<'a>(a: &'a u8, _b: &'a u8) -> &'a u8 {
    a
}

fn m(x: &u8, _y: fn(&u8, &u8) -> &u8) -> &u8 {
    x
}

fn calls_soft_refused() {
    let a = 1u8;
    let r = m(&a, stub);
    let _ = *r;
}

fn main() {}
"#;

    /// THE FIRST CONTROL of D148 through the record path: `f<'a, 'b>(y: &'b u8, x: &'a u8) ->
    /// &'a u8` ties its result to its SECOND argument. order_clean (`a`, the second, outlives
    /// `result`) is clean; order_control (`a` dies in the inner block) is E0597. PLANTED
    /// (`FactsPlant::NoAliases`: the lowering given no head records' regions): order_control is
    /// no longer a finding but refused `RegionsUnread` naming `f`, so the E0597 came from the
    /// record's column and from nothing else (rule 23).
    ///
    /// A callee whose head is a program error (`h`: two elided lifetimes in, one out, no rule
    /// picks the output's: E0106, reported by `h`'s own check) leaves its caller untyped
    /// (`Untyped(TypesNotChecked)`): no head, no type check, no borrow check, never a pass.
    /// A callee whose erased head is whole but whose REGIONS the producer refused softly (`m`,
    /// a type macro in a parameter: types.rs `regions_made`, "a type macro's expansion", a
    /// `RegionGap` filed refused) is typed, and its call refused by name, `RegionsUnread {
    /// item: m, why: Refused { .. } }`, never checked under a guess. Its control is order_clean:
    /// the same call shape of a head whose regions were made is checked.
    ///
    /// Prints one line per body: its verdict.
    #[test]
    fn signature_regions_come_from_the_head_record() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/l3/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "l3", dir: "/l3/", root: "/l3/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        let (types, borrows) = world.check_borrows(body("order_clean"), alloc);
        std::println!("order_clean: {borrows:?}");
        assert!(types.is_clean(), "order_clean: {types:?}");
        assert!(borrows.is_clean(), "order_clean is clean: {borrows:?}");

        let (types, borrows) = world.check_borrows(body("order_control"), alloc);
        std::println!("order_control: {borrows:?}");
        assert!(types.is_clean(), "order_control: {types:?}");
        assert!(borrows.refused.is_none(), "order_control: {borrows:?}");
        assert!(borrows.findings.iter().any(|d| d.code == "E0597"), "order_control is E0597: {borrows:?}");

        let (_, planted) = world.check_borrows_planted(body("order_control"), FactsPlant::NoAliases, alloc);
        std::println!("order_control with no head regions: {planted:?}");
        assert!(planted.findings.is_empty(), "CONTROL: a finding with no head regions: {planted:?}");
        assert!(matches!(planted.refused, Some(BorrowRefused::RegionsUnread { .. })), "CONTROL: not refused by name: {planted:?}");

        // `let _ = *result;` uses `result` only by MENTIONING `*result` (blaze-flow
        // `StmtKind::Mention`): evaluating the place dereferences `result`, so `result` is live
        // there and `a`'s loan with it: E0597. Lowered as nothing (before the statement) it
        // was accepted with a dangling borrow; that control is blaze-borrow's
        // `a_mention_through_a_dangling_reference_is_e0597` (`Plant::MentionNothing`).
        // `_ = *r;` is the same mention, `*r;` a read (the Reference, "Expression statements").
        for name in ["mention_control", "assign_mention_control", "statement_read_control"] {
            let (types, mention) = world.check_borrows(body(name), alloc);
            std::println!("{name}: {mention:?}");
            assert!(types.is_clean(), "{name}: {types:?}");
            assert!(mention.refused.is_none(), "{name}: {mention:?}");
            assert!(mention.findings.iter().any(|d| d.code == "E0597"), "{name} is E0597: {mention:?}");
        }
        // A mention is no access (the Reference, "Wildcard pattern": it "does not copy, move or
        // borrow the value it matches"): `let _ = x;` under a live `&mut x` invalidates
        // nothing. And naming a reference reads nothing through it: only a `Deref` on the
        // way makes the mention a use, so `let _ = r;` with `r` dangling is clean.
        for name in ["mention_no_access", "mention_of_the_reference"] {
            let (types, clean) = world.check_borrows(body(name), alloc);
            std::println!("{name}: {clean:?}");
            assert!(types.is_clean(), "{name}: {types:?}");
            assert!(clean.is_clean(), "{name} is clean: {clean:?}");
        }

        // A head that is a program error: the caller is untyped, the error is the callee's.
        let (types, refused) = world.check_borrows(body("calls_refused"), alloc);
        std::println!("calls_refused: {types:?} {refused:?}");
        assert!(refused.findings.is_empty(), "calls_refused is checked under a guess: {refused:?}");
        assert!(
            matches!(refused.refused, Some(BorrowRefused::Untyped(super::Untyped::TypesNotChecked))),
            "calls_refused: the caller of a head in error is untyped: {refused:?}"
        );
        // `h`'s E0106 is its own check's (a diagnostic, or the refusal that stopped it: the
        // verdict's text names the code either way).
        let (h_types, _) = world.check_borrows(body("h"), alloc);
        let h_text = std::format!("{h_types:?}");
        std::println!("h: {h_text}");
        assert!(h_text.contains("E0106"), "h's own check reports its E0106: {h_text}");

        // A callee whose signature contains a type macro (`m_macro` takes `byte!()`) has its
        // expanded type's regions laid and its calls borrow-checked cleanly.
        let (types, mac) = world.check_borrows(body("calls_macro_type"), alloc);
        assert!(types.is_clean(), "calls_macro_type is typed: {types:?}");
        assert!(mac.is_clean(), "calls_macro_type is clean: {mac:?}");

        // A head whose regions alone were refused: typed, and the call refused by its name.
        let (types, soft) = world.check_borrows(body("calls_soft_refused"), alloc);
        std::println!("calls_soft_refused: {types:?} {soft:?}");
        assert!(types.is_clean(), "calls_soft_refused is typed: {types:?}");
        assert!(soft.findings.is_empty(), "calls_soft_refused is checked under a guess: {soft:?}");
        match soft.refused {
            Some(refused @ BorrowRefused::RegionsUnread { why, item, unlaid, .. }) => {
                // Its head is filed whole: its regions are refused by their kind's name, never
                // said as a refused head (heads.rs `file_regions`).
                assert!(matches!(why, blaze_typeck::region_facts::UnreadWhy::Refused { .. }), "calls_soft_refused: why: {why:?}");
                let named = item.and_then(|lib| names.item_text(lib)).and_then(|t| t.name);
                assert_eq!(named, Some("m"), "calls_soft_refused names the callee");
                // By its typed cause and part: `m`'s input 1 is `fn(&u8, &u8) -> &u8`, whose
                // elided return lifetime has two input lifetimes (`FnPtrElision`); the class is
                // printed first and short (blaze-cli `first_refusal_class` keeps up to the first
                // `] `).
                use crate::front2::head_record::Unlaid;
                use crate::front2::types::{NotLaidWhy, SigPart};
                assert_eq!(unlaid, Some(Unlaid::NotLaid { why: NotLaidWhy::FnPtrElision, part: SigPart::Input(1) }), "calls_soft_refused: the typed kind");
                let mut said = super::Words::EMPTY;
                crate::must_ok(core::fmt::Write::write_fmt(&mut said, format_args!("{refused}")), "write diagnostic");
                let said = said.as_str();
                assert!(said.starts_with("[NotLaid/FnPtrElision/Input] "), "calls_soft_refused: the class is not first: {said}");
                assert!(said.contains("input 1"), "calls_soft_refused: the input is not named: {said}");
                // CONTROL (rule 23): the same refusal with no typed kind prints the old class,
                // so the bracket above is the kind's, not the text's.
                let BorrowRefused::RegionsUnread { callee, item, head, why, gap, start, end, .. } = refused else { unreachable!() };
                let untyped = BorrowRefused::RegionsUnread { callee, item, head, why, unlaid: None, gap, start, end };
                let mut said = super::Words::EMPTY;
                crate::must_ok(core::fmt::Write::write_fmt(&mut said, format_args!("{untyped}")), "write diagnostic");
                assert!(said.as_str().starts_with("[Refused: "), "CONTROL: an untyped refusal printed a typed class: {}", said.as_str());
            }
            other => panic!("calls_soft_refused is not refused by the callee's name: {other:?}"),
        }
    }
}

/// F18 (D197 root 1): a body whose stalled goals all held on their exact interiors keeps its
/// typed record ([`ProjectWorld::check_borrows`] encodes after `decide_stalled_goals`). tempo's
/// `main` hands async blocks to spawners: each block's `Send` stalls at the check on its
/// superset interior and is proved on its witness, so without this the body has no record and
/// the run checks it again.
#[cfg(test)]
mod stalled_record_tests {
    use super::Stalls;
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;
    use blaze_typeck::checked_record::{self, CheckedRecordError};

    const SOURCE: &str = r#"
use std::rc::Rc;
fn require_send<T: Send>(_: T) {}
fn local_send() {
    require_send(async {
        let b = 1u8;
        async {}.await;
        drop(b);
    });
}
fn local_send_rc() {
    require_send(async {
        let r = Rc::new(1u8);
        async {}.await;
        drop(r);
    });
}
fn main() {}
"#;

    /// `local_send` (rustc accepts it: a `u8` and the awaited `async {}` are `Send`) keeps a
    /// record, and the record round-trips (rule 26). CONTROL, the cause removed (rule 23): the
    /// same check's columns encoded BEFORE the decision, as `check_borrows_in` did, are refused
    /// `NotClean { what: "stalled" }`, so the record comes from deciding first. TWIN:
    /// `local_send_rc` (E0277, an `Rc` held across the `.await`) keeps none (its stalled rows
    /// were not proved), and its verdict is not clean, so tables/task.rs `keeps_typed` drops it.
    ///
    /// Prints: `F18: local_send keeps <n> bytes; control: <refusal>; twin: <typed>`
    #[test]
    fn a_body_whose_stalled_goals_were_proved_keeps_its_typed_record() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/f18/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "f18", dir: "/f18/", root: "/f18/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        let (types, _) = world.check_borrows(body("local_send"), alloc);
        assert!(types.is_clean(), "local_send: {types:?}");
        let bytes = match &types.typed {
            Some(Ok(bytes)) => bytes,
            other => panic!("local_send keeps no typed record: {other:?}"),
        };
        let read = checked_record::decode(bytes, alloc).unwrap_or_else(|e| panic!("local_send's record: {e}"));
        let again = checked_record::encode(&read, alloc).unwrap_or_else(|e| panic!("local_send's record re-encoded: {e}"));
        assert_eq!(again.as_slice(), bytes.as_slice(), "local_send's record round-trips");

        // CONTROL: the columns as the check left them, before the decision.
        let mut stalled = 0;
        let mut before = None;
        let _ = world.check_then(body("local_send"), Stalls::Decide, alloc, |_, _, done| {
            stalled = done.stalled.len();
            before = Some(checked_record::encode(done, alloc).map(|_| ()));
        });
        assert!(stalled > 0, "CONTROL: local_send stalls its `Send` at the check");
        let control = crate::must_some(before, "the check finished");
        assert!(matches!(control, Err(CheckedRecordError::NotClean { what: "stalled", .. })), "CONTROL: encoded before the decision: {control:?}");

        // TWIN: a stalled goal that fails.
        let (twin, _) = world.check_borrows(body("local_send_rc"), alloc);
        assert!(!twin.is_clean() && twin.diagnostics.iter().any(|d| d.code == "E0277"), "local_send_rc: {twin:?}");
        assert!(!matches!(twin.typed, Some(Ok(_))), "local_send_rc keeps a record: {:?}", twin.typed);
        std::println!("F18: local_send keeps {} bytes; control: {control:?}; twin: {:?}", bytes.len(), twin.typed.as_ref().map(|t| t.as_ref().map(|b| b.len())));
    }
}

/// `[External::Env -> External::SigOwner]`: a closure passed directly to an `FnOnce`-only callee
/// (e.g. `Option::and_then(|p| self.ends.get_mut(p))`) consumes its `ByMutRef` capture once, so
/// its `&mut` capture position becomes an owner-enforced `Need::Capture` -> `Need::Sig`
/// requirement; `FnMut` closures and `ByValue` captures still reject escaping env references
/// with `E0521`, and owner-side aliasing/dangling borrows are still caught.
#[cfg(test)]
mod closure_env_tests {
    use super::{BorrowRefused, FactsPlant};
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
struct Slab {
    items: [u8; 4],
}

impl Slab {
    fn get_mut(&mut self, i: usize) -> Option<&mut u8> {
        self.items.get_mut(i)
    }
}

struct Sim {
    ends: Slab,
}

fn fnonce_and_then_mut_capture(slab: &mut Slab, peer: Option<usize>) {
    if let Some(it) = peer.and_then(|p| slab.get_mut(p)) {
        *it = 1;
    }
}

fn fnonce_projected_field_mut_capture(sim: &mut Sim, peer: Option<usize>) {
    if let Some(it) = peer.and_then(|p| sim.ends.get_mut(p)) {
        *it = 2;
    }
}

fn fnonce_aliasing_conflict_rejected(slab: &mut Slab, peer: Option<usize>) {
    let it = peer.and_then(|p| slab.get_mut(p));
    let other = slab.items[0];
    if let Some(m) = it {
        *m = other;
    }
}

fn fnonce_dangling_return_rejected(peer: Option<usize>) -> Option<&'static mut u8> {
    let mut slab = Slab { items: [0; 4] };
    peer.and_then(|p| slab.get_mut(p))
}

fn call_mut_twice<'a, F: FnMut() -> &'a mut u8>(mut f: F) -> (&'a mut u8, &'a mut u8) {
    let a = f();
    let b = f();
    (a, b)
}

fn fn_mut_escape_rejected() {
    let mut x = 0u8;
    let (_a, _b) = call_mut_twice(|| &mut x);
}

fn fnonce_by_value_escape_rejected() {
    let x = 0u8;
    let r = Some(()).map(move |()| &x);
    if let Some(p) = r {
        let _ = *p;
    }
}

fn main() {}
"#;

    #[test]
    fn closure_fnonce_env_and_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/cenv/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "cenv", dir: "/cenv/", root: "/cenv/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        for name in ["fnonce_and_then_mut_capture", "fnonce_projected_field_mut_capture"] {
            let (types, borrows) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // CONTROL (rule 23): without closure requirements, `fnonce_and_then_mut_capture` falls
        // back to `NestedOutlives`.
        let (_, planted) = world.check_borrows_planted(body("fnonce_and_then_mut_capture"), FactsPlant::NoClosureRequirements, alloc);
        assert!(matches!(planted.refused, Some(BorrowRefused::NestedOutlives { .. })), "CONTROL: {planted:?}");

        // NEGATIVE 1: owner still enforces mutable borrow lifetime of the captured place.
        let (types, aliasing) = world.check_borrows(body("fnonce_aliasing_conflict_rejected"), alloc);
        assert!(types.is_clean(), "aliasing types: {types:?}");
        assert!(aliasing.refused.is_none(), "aliasing refused: {aliasing:?}");
        assert!(
            aliasing.findings.iter().any(|d| d.code == "E0503" || d.code == "E0502"),
            "aliasing must be rejected as E0503/E0502: {aliasing:?}"
        );

        // NEGATIVE 2: owner rejects returning a borrow of a local slab through `Option::and_then`.
        let (types, dangling) = world.check_borrows(body("fnonce_dangling_return_rejected"), alloc);
        assert!(types.is_clean(), "dangling types: {types:?}");
        assert!(dangling.refused.is_none(), "dangling refused: {dangling:?}");
        assert!(
            dangling.findings.iter().any(|d| d.code == "E0515" || d.code == "E0597"),
            "dangling must be rejected as E0515/E0597: {dangling:?}"
        );

        // NEGATIVE 3: `FnMut` closure cannot return `&mut` reborrowed from `&mut self`.
        let (types, fn_mut) = world.check_borrows(body("fn_mut_escape_rejected"), alloc);
        assert!(types.is_clean(), "fn_mut types: {types:?}");
        assert!(fn_mut.refused.is_none(), "fn_mut refused: {fn_mut:?}");
        assert!(
            fn_mut.findings.iter().any(|d| d.code == "E0521"),
            "fn_mut escape must be rejected as E0521: {fn_mut:?}"
        );

        // NEGATIVE 4: `ByValue` capture in a `move` `FnOnce` closure cannot return a reference
        // to the closure-owned variable (lowered as `FnOnce::call_once(self)`, so returning `&x`
        // is rustc's exact E0515 dangling local reference error).
        let (types, by_val) = world.check_borrows(body("fnonce_by_value_escape_rejected"), alloc);
        assert!(types.is_clean(), "by_val types: {types:?}");
        assert!(by_val.refused.is_none(), "by_val refused: {by_val:?}");
        assert!(
            by_val.findings.iter().any(|d| d.code == "E0515"),
            "by_val escape must be rejected as E0515: {by_val:?}"
        );
    }
}

/// `[NotLaid/DynRegion/Input]` & `[NotLaid/DynRegion/Output]`: trait objects whose principal
/// trait carries lifetime parameters (`&mut dyn Store<'_>`, `&dyn Store<'m>`,
/// `Box<dyn Store<'m>>`, `&mut dyn StoreAssoc<'m, Out = &'a u8>`) lay both the object's
/// default lifetime bound (RFC 599/1156) and the trait's own lifetime arguments soundly.
#[cfg(test)]
mod dyn_region_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
trait Store<'m> {
    fn get(&self) -> &'m u8;
}

struct MemStore<'m>(&'m u8);

impl<'m> Store<'m> for MemStore<'m> {
    fn get(&self) -> &'m u8 {
        self.0
    }
}

trait StoreAssoc<'m> {
    type Out;
    fn take(&mut self) -> Self::Out;
}

fn tell_public(store: &mut dyn Store<'_>) -> u8 {
    *store.get()
}

fn run_snapshot(store: &dyn Store<'_>) -> u8 {
    *store.get()
}

fn read_store<'m>(store: &dyn Store<'m>) -> &'m u8 {
    store.get()
}

fn take_box<'m>(store: Box<dyn Store<'m>>) -> &'m u8 {
    store.get()
}

fn keep_store<'a, 'm>(store: &'a dyn Store<'m>) -> &'a dyn Store<'m> {
    store
}

fn use_assoc<'m, 'a>(store: &mut dyn StoreAssoc<'m, Out = &'a u8>) -> &'a u8 {
    store.take()
}

fn dyn_store_named_lifetime_ok<'a, 'm>(store: &'a dyn Store<'m>) -> &'m u8 {
    let r = read_store(store);
    r
}

fn dyn_store_dangling_trait_lifetime_rejected<'a, 'm, 'b>(store: &'a dyn Store<'m>) -> &'b u8 {
    read_store(store)
}

fn dyn_store_object_default_dangling_rejected<'a, 'm>(store: &'a dyn Store<'m>) -> &'m dyn Store<'m> {
    keep_store(store)
}

fn main() {}
"#;

    #[test]
    fn dyn_trait_lifetimes_and_defaults_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/dynr/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "dynr", dir: "/dynr/", root: "/dynr/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        for name in [
            "tell_public",
            "run_snapshot",
            "read_store",
            "take_box",
            "keep_store",
            "use_assoc",
            "dyn_store_named_lifetime_ok",
        ] {
            let (types, borrows) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // NEGATIVE 1: trait lifetime `'m` of `&'a dyn Store<'m>` cannot satisfy unrelated `'a`.
        let (types, bad_trait_lt) = world.check_borrows(body("dyn_store_dangling_trait_lifetime_rejected"), alloc);
        assert!(types.is_clean(), "bad_trait_lt types: {types:?}");
        assert!(bad_trait_lt.refused.is_none(), "bad_trait_lt refused: {bad_trait_lt:?}");
        assert!(
            !bad_trait_lt.findings.is_empty(),
            "unrelated trait lifetime `'m` -> `'a` must be rejected: {bad_trait_lt:?}"
        );

        // NEGATIVE 2: default object lifetime `'a` of `&'a dyn Store<'m>` cannot satisfy unrelated `'m`.
        let (types, bad_obj_lt) = world.check_borrows(body("dyn_store_object_default_dangling_rejected"), alloc);
        assert!(types.is_clean(), "bad_obj_lt types: {types:?}");
        assert!(bad_obj_lt.refused.is_none(), "bad_obj_lt refused: {bad_obj_lt:?}");
        assert!(
            !bad_obj_lt.findings.is_empty(),
            "unrelated object lifetime `'a` -> `'m` must be rejected: {bad_obj_lt:?}"
        );
    }
}

/// `[NotLaid/DefaultArg]`: omitted defaulted type arguments whose defaults mention lifetimes
/// (`Records<'r, 'n, S = &'n Names<'n>>`, `Def<T = &'static u8>`, chained defaults, type aliases
/// with lifetime defaults, fn-pointer defaults) lay their exact region slots in `PNode::Adt`
/// order as `Slot::quiet` while preserving Rust soundness and elision rules.
#[cfg(test)]
mod default_arg_region_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
struct Names<'n>(&'n u8);

struct Records<'r, 'n, S = &'n Names<'n>> {
    r: &'r u8,
    s: S,
}

struct Def<T = &'static u8>(T);

struct Chain<'a, A = &'a u8, B = (A, &'a u8)>(A, B);

struct FnDef<F = for<'x> fn(&'x u8) -> &'x u8>(F);

type AliasRec<'r, 'n, S = &'n Names<'n>> = Records<'r, 'n, S>;

fn id<'x>(x: &'x u8) -> &'x u8 {
    x
}

fn records_elided(r: &Records<'_, '_>) -> u8 {
    *r.r + *r.s.0
}

fn records_named<'r, 'n>(r: &'r Records<'r, 'n>) -> &'n u8 {
    r.s.0
}

fn def_static_quiet(x: &u8, _y: Def) -> &u8 {
    x
}

fn def_in_option(x: &u8, _y: Option<Def>) -> &u8 {
    x
}

fn chain_ok<'a>(c: Chain<'a>) -> &'a u8 {
    c.1.1
}

fn alias_rec_ok<'r, 'n>(r: &'r AliasRec<'r, 'n>) -> &'n u8 {
    r.s.0
}

fn fn_def_ok<'a>(f: FnDef, x: &'a u8) -> &'a u8 {
    (f.0)(x)
}

fn calls_all_defaults() {
    let a = 1u8;
    let b = 2u8;
    let names = Names(&b);
    let rec = Records { r: &a, s: &names };
    let _ = records_elided(&rec);
    let n = records_named(&rec);
    let _ = *n;
    let d = def_static_quiet(&a, Def(&0));
    let _ = *d;
    let o = def_in_option(&a, Some(Def(&0)));
    let _ = *o;
    let c = chain_ok(Chain(&a, (&a, &a)));
    let _ = *c;
    let ar = alias_rec_ok(&rec);
    let _ = *ar;
    let fr = fn_def_ok(FnDef(id), &a);
    let _ = *fr;
}

fn records_default_static_rejected<'r, 'n>(r: &'r Records<'r, 'n>) -> &'static u8 {
    r.s.0
}

fn records_default_wrong_lt_rejected<'r, 'n>(r: Records<'r, 'n>) -> &'r u8 {
    r.s.0
}

fn records_local_dangling_rejected<'a>() -> &'a u8 {
    let a = 1u8;
    let b = 2u8;
    let names = Names(&b);
    let rec = Records { r: &a, s: &names };
    records_named(&rec)
}

fn chain_wrong_lt_rejected<'a, 'b>(c: Chain<'a>) -> &'b u8 {
    c.1.1
}

fn def_elision_rejected(d: Def) -> &u8 {
    d.0
}

fn main() {}
"#;

    #[test]
    fn defaulted_type_arg_lifetimes_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/defarg/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "defarg", dir: "/defarg/", root: "/defarg/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        for name in [
            "records_elided",
            "records_named",
            "def_static_quiet",
            "def_in_option",
            "chain_ok",
            "alias_rec_ok",
            "fn_def_ok",
            "calls_all_defaults",
        ] {
            let (types, borrows) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // NEGATIVE 1-4: defaulted lifetime arguments enforce exact outlives and dangling checks.
        for name in [
            "records_default_static_rejected",
            "records_default_wrong_lt_rejected",
            "records_local_dangling_rejected",
            "chain_wrong_lt_rejected",
        ] {
            let (types, bad) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(bad.refused.is_none(), "{name} must not refuse: {bad:?}");
            assert!(!bad.findings.is_empty(), "{name} must be rejected: {bad:?}");
        }

        // NEGATIVE 5: defaulted `'static` in `Def` is `quiet` and does NOT satisfy output elision (E0106).
        let (elision_types, _) = world.check_borrows(body("def_elision_rejected"), alloc);
        let elision_text = std::format!("{elision_types:?}");
        assert!(!elision_types.is_clean(), "def_elision_rejected must fail E0106: {elision_text}");
        assert!(elision_text.contains("E0106"), "def_elision_rejected must report E0106: {elision_text}");
    }

    #[test]
    fn closure_default_arg_regions_soundness() {
        const SRC: &str = r#"
struct Names<'n>(&'n u8);
trait NamesSource<'n> {}
impl<'n> NamesSource<'n> for &'n Names<'n> {}

struct Records<'r, 'n, S = &'n Names<'n>> {
    r: &'r u8,
    idx: &'r mut Names<'n>,
    s: S,
}

fn refused<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>) -> u8 {
    *r.r
}

fn equate_inv<'a>(_a: &mut &'a u8, _b: &mut &'a u8) {}
fn require_static(_x: &'static u8) {}

// POSITIVE: `|r: &Records<'_, '_>|` ties `'n` and defaulted `S = &'n Names<'n>` via shared
// `WrittenRegion::Elided`, so calling `refused<'n, S: NamesSource<'n>>(r)` checks cleanly.
fn closure_records_refused_ok() {
    let refuse = |r: &Records<'_, '_>| refused(r);
    let a = 1u8;
    let b = 2u8;
    let n = Names(&b);
    let mut n2 = Names(&b);
    let rec = Records { r: &a, idx: &mut n2, s: &n };
    let _ = refuse(&rec);
}

// POSITIVE: body never names `Names` directly — only via `Records`'s defaulted `S`.
fn closure_records_no_names_mentioned_ok(r: &Records<'_, '_>) -> u8 {
    let refuse = |x: &Records<'_, '_>| refused(x);
    refuse(r)
}

// NEGATIVE 1: explicitly writing distinct `'_` lifetimes for `'n` and `S = &'_ Names<'_>`
// leaves them independent late regions, so calling `refused` must still be refused `NestedOutlives`.
fn closure_records_distinct_elided_rejected() {
    let refuse = |r: &Records<'_, '_, &'_ Names<'_>>| refused(r);
    let a = 1u8;
    let b = 2u8;
    let n = Names(&b);
    let mut n2 = Names(&b);
    let rec = Records { r: &a, idx: &mut n2, s: &n };
    let _ = refuse(&rec);
}

// NEGATIVE 2: equating two genuinely independent late-bound closure parameters must not pass.
fn closure_independent_late_equated_rejected() {
    let f = |a: &mut &u8, b: &mut &u8| equate_inv(a, b);
    let x = 1u8;
    let y = 2u8;
    let mut rx = &x;
    let mut ry = &y;
    f(&mut rx, &mut ry);
}

// NEGATIVE 3: requiring a closure's defaulted `'n` reference to outlive `'static` must be rejected.
fn closure_records_return_static_rejected() {
    let _f = |r: &Records<'_, '_>| require_static(r.s.0);
}

fn main() {}
"#;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/clrec/src/main.rs".to_string(), SRC.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "clrec", dir: "/clrec/", root: "/clrec/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SRC }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        // POSITIVE tests must type-check and borrow-check cleanly.
        for name in ["closure_records_refused_ok", "closure_records_no_names_mentioned_ok"] {
            let (types, borrows) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // NEGATIVE 1-2: genuinely independent late lifetimes must still fail `NestedOutlives(Late -> Late)`.
        for name in ["closure_records_distinct_elided_rejected", "closure_independent_late_equated_rejected"] {
            let (types, bad) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(
                matches!(
                    bad.refused,
                    Some(super::BorrowRefused::NestedOutlives {
                        from: Some(blaze_typeck::borrow_air::External::Late),
                        into: Some(blaze_typeck::borrow_air::External::Late),
                        ..
                    })
                ),
                "{name} must refuse Late -> Late: {bad:?}"
            );
        }

        // NEGATIVE 3: returning a late-bound defaulted lifetime as `'static` must produce a borrow finding.
        let (types, bad_ret) = world.check_borrows(body("closure_records_return_static_rejected"), alloc);
        assert!(types.is_clean(), "closure_records_return_static_rejected types: {types:?}");
        assert!(bad_ret.refused.is_none(), "closure_records_return_static_rejected must not refuse: {bad_ret:?}");
        assert!(
            !bad_ret.findings.is_empty(),
            "closure_records_return_static_rejected must reject returning `'n` as `'static`: {bad_ret:?}"
        );
    }
}

/// `NestedOutlives { from: Capture | Param, into: Late }`: NLL closure region propagation through
/// late-bound regions (`std::thread::scope`'s `'env: 'scope`, and unbounded `for<'a>` propagating
/// to `'static`), preserving Rust soundness against local-borrow escapes, unbounded type params,
/// and unprovable `Late -> Late` constraints.
#[cfg(test)]
mod nested_late_outlives_tests {
    use super::{BorrowRefused, FactsPlant};
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
struct Bag<A>(A);
fn text_in<A>(a: A, f: impl for<'o> FnOnce(&'o mut Bag<A>) -> &'o mut Bag<A>) -> Bag<A> {
    let mut bag = Bag(a);
    f(&mut bag);
    bag
}
fn nested_writer_ok(frame: &u8, result: Result<(), u8>) -> Result<(), Bag<&u8>> {
    result.map_err(|error| text_in(frame, |out| { let _ = error; out }))
}
fn nested_writer_escape(result: Result<(), u8>) -> Result<(), Bag<&'static u8>> {
    let frame = 1u8;
    result.map_err(|error| text_in(&frame, |out| { let _ = error; out }))
}
fn nested_find_ok(line: &str) -> Option<&str> {
    line.split("by rule:").nth(1).and_then(|rules| rules.split(',').map(str::trim).find(|one| one.starts_with("recursion ")))
}
fn nested_find_escape(line: &str) -> Option<&'static str> {
    line.split("by rule:").nth(1).and_then(|rules| rules.split(',').map(str::trim).find(|one| one.starts_with("recursion ")))
}

fn scope_mut_capture_ok(xs: &mut [u8], tag: &u8) {
    std::thread::scope(|scope| {
        for chunk in xs.chunks_mut(2) {
            scope.spawn(move || {
                for slot in chunk.iter_mut() {
                    *slot = *tag;
                }
            });
        }
    });
}

fn scope_generic_param_ok<A: Send>(first: impl FnOnce() -> A + Send) -> A {
    std::thread::scope(|scope| {
        let handle = scope.spawn(first);
        crate::must_ok(handle.join(), "join checker thread")
    })
}

fn call_with_any<F>(f: F) -> u8
where
    F: for<'a> FnOnce(&'a u8) -> &'a u8,
{
    static X: u8 = 42;
    *f(&X)
}

static GLOBAL_BYTE: u8 = 7;

fn unbounded_late_static_capture_ok() -> u8 {
    let r: &'static u8 = &GLOBAL_BYTE;
    call_with_any(|_x| r)
}

fn unbounded_late_local_capture_rejected() -> u8 {
    let local = 1u8;
    let r = &local;
    call_with_any(|_x| r)
}

fn require_for_all<F>(f: F)
where
    F: for<'a> FnOnce(&mut &'a u8),
{
    static X: u8 = 0;
    let mut r: &u8 = &X;
    f(&mut r);
}

fn need_outlives<'a, T: 'a>(_: &mut &'a u8, _: T) {}

fn unbounded_late_param_rejected<T>(x: T) {
    require_for_all(move |a| {
        need_outlives(a, x);
    });
}

fn call_two_lates<F>(f: F) -> u8
where
    F: for<'a, 'b> FnOnce(&'a u8, &'b u8) -> &'a u8,
{
    static X: u8 = 1;
    let y = 2u8;
    *f(&X, &y)
}

fn late_to_late_rejected() -> u8 {
    call_two_lates(|_x, y| y)
}

struct FakeScope<'scope, 'env: 'scope> {
    _marker: core::marker::PhantomData<(&'scope mut &'scope (), &'env mut &'env ())>,
}

impl<'scope, 'env> FakeScope<'scope, 'env> {
    fn spawn<F: FnOnce() + 'scope>(&'scope self, _f: F) {}
}

fn with_fake_scope<'env, F>(_anchor: &mut &'env u8, f: F)
where
    F: for<'scope> FnOnce(&'scope FakeScope<'scope, 'env>),
{
    let s = FakeScope { _marker: core::marker::PhantomData };
    f(&s);
}

fn fake_scope_short_capture_rejected<'env>(anchor: &mut &'env u8) {
    let local = 1u8;
    let r = &local;
    with_fake_scope(anchor, |scope| {
        scope.spawn(move || {
            let _ = *r;
        });
    });
}

fn main() {}
"#;

    #[test]
    fn nested_outlives_into_late_propagation_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/nlate/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "nlate", dir: "/nlate/", root: "/nlate/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        for name in ["nested_writer_ok", "nested_find_ok", "scope_mut_capture_ok", "scope_generic_param_ok", "unbounded_late_static_capture_ok"] {
            let (types, borrows) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        for name in ["nested_writer_escape", "nested_find_escape"] {
            let (types, borrows) = world.check_borrows(body(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.refused.is_none() && !borrows.findings.is_empty(), "{name} borrows: {borrows:?}");
        }

        // CONTROL (rule 23): without closure requirements, `scope_mut_capture_ok` falls back to `NestedOutlives`.
        let (_, planted) = world.check_borrows_planted(body("scope_mut_capture_ok"), FactsPlant::NoClosureRequirements, alloc);
        assert!(matches!(planted.refused, Some(BorrowRefused::NestedOutlives { .. })), "CONTROL: {planted:?}");

        // NEGATIVE 1: unbounded `for<'a>` with local borrow capture propagates to `'static` and rejects (E0597).
        let (types, bad_local) = world.check_borrows(body("unbounded_late_local_capture_rejected"), alloc);
        assert!(types.is_clean(), "bad_local types: {types:?}");
        assert!(bad_local.refused.is_none(), "bad_local refused: {bad_local:?}");
        assert!(bad_local.findings.iter().any(|d| d.code == "E0597"), "bad_local must be E0597: {bad_local:?}");

        // NEGATIVE 2: unbounded `for<'a>` with generic param `T` propagates to `T: 'static` and rejects (E0310).
        let (types, bad_param) = world.check_borrows(body("unbounded_late_param_rejected"), alloc);
        assert!(types.is_clean(), "bad_param types: {types:?}");
        assert!(bad_param.refused.is_none(), "bad_param refused: {bad_param:?}");
        assert!(bad_param.findings.iter().any(|d| d.code == "E0310"), "bad_param must be E0310: {bad_param:?}");

        // NEGATIVE 3: `Late -> Late` (`'b: 'a`) with no lower bound must never be accepted.
        let (types, bad_late) = world.check_borrows(body("late_to_late_rejected"), alloc);
        assert!(types.is_clean(), "bad_late types: {types:?}");
        assert!(!bad_late.is_clean(), "late_to_late must never be accepted: {bad_late:?}");

        // NEGATIVE 4: explicit outer `'env` longer than local borrow rejects (E0597) after propagation.
        let (types, bad_scope) = world.check_borrows(body("fake_scope_short_capture_rejected"), alloc);
        assert!(types.is_clean(), "bad_scope types: {types:?}");
        assert!(bad_scope.refused.is_none(), "bad_scope refused: {bad_scope:?}");
        assert!(bad_scope.findings.iter().any(|d| d.code == "E0597"), "bad_scope must be E0597: {bad_scope:?}");
    }
}

/// Regression and soundness tests for closures taking `me: &Self` inside `impl<'a> T<'a>` and
/// `impl T<'_>` (`blaze-consteval/src/machine.rs:1996` and `blaze-native/src/layout.rs:1204`
/// shapes): `Self`'s container lifetimes are owner regions (`WrittenRegion::Named`), while the
/// outer `&` on `&Self` remains a per-call late region so returning `&me.tag` is still rejected
/// with E0521 and returning `'a` as `'static` is still rejected.
#[cfg(test)]
mod closure_self_param_region_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
struct Writer<'a> {
    bytes: &'a [u8],
    tag: u8,
}

impl<'a> Writer<'a> {
    fn slice(&self) -> &'a [u8] {
        self.bytes
    }

    fn far_ok(&mut self, opt: Option<&'a [u8]>) -> Result<&'a [u8], &'a [u8]> {
        let far = |me: &Self| -> &'a [u8] { me.slice() };
        opt.ok_or_else(|| far(self))
    }

    fn info_ok(&mut self) -> Result<u8, &'a [u8]> {
        let info = |m: &Self| -> Result<u8, &'a [u8]> {
            if m.tag == 0 { Err(m.slice()) } else { Ok(m.tag) }
        };
        info(self)
    }

    fn bad_escape_self_ref(&mut self) -> &'a u8 {
        let bad = |me: &Self| -> &'a u8 { &me.tag };
        bad(self)
    }

    fn bad_static_self(&mut self) -> &'static [u8] {
        let bad = |me: &Self| -> &'static [u8] { me.slice() };
        bad(self)
    }
}

impl Writer<'_> {
    fn elided_impl_ok(&mut self) -> u8 {
        let far = |me: &Self| me.slice();
        far(self).len() as u8
    }
}

fn main() {}
"#;

    #[test]
    fn closure_self_param_regions_and_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/cself/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "cself", dir: "/cself/", root: "/cself/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let member = |method: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Member { name, .. } = body else { return None };
                    (name == method).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture method {method}"))
        };

        for name in ["far_ok", "info_ok", "elided_impl_ok"] {
            let (types, borrows) = world.check_borrows(member(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // NEGATIVE 1: outer `&` on `me: &Self` is still a per-call late region (E0521).
        let (types, bad_ref) = world.check_borrows(member("bad_escape_self_ref"), alloc);
        assert!(types.is_clean(), "bad_escape_self_ref types: {types:?}");
        assert!(bad_ref.refused.is_none(), "bad_escape_self_ref refused: {bad_ref:?}");
        assert!(
            bad_ref.findings.iter().any(|d| d.code == "E0521"),
            "bad_escape_self_ref must be E0521: {bad_ref:?}",
        );

        // NEGATIVE 2: `'a` inside `Self` must remain an owner lifetime, never `'static`.
        let (types, bad_static) = world.check_borrows(member("bad_static_self"), alloc);
        assert!(types.is_clean(), "bad_static_self types: {types:?}");
        assert!(!bad_static.is_clean(), "bad_static_self must be rejected: {bad_static:?}");
    }
}

/// Regression and soundness tests for:
/// 1. Blanket impls whose associated type projects through an impl parameter's lifetime-carrying
///    bound (`impl<'de, A: ?Sized + SeqAccess<'de>> SeqAccess<'de> for &mut A { type Error =
///    A::Error; }`, `crates/blaze-protocol/src/cbor/de.rs::deserialize_any` shape): `heads.rs`
///    lays `impl_assoc` with `impl_given` (`param_bounds`) so the impl's `HeadRegions` are filed
///    instead of refusing with `HeadUnread`.
/// 2. `FnOnce`-only consumers of `move` closures with `ByValue` `&mut` captures
///    (`crates/blaze-cli/src/store/take.rs:826` `scope.may_overlap` shape): `borrows.rs` classifies
///    closure env usage BEFORE lowering and lowers `FnOnceOnly` closures via
///    `lower_closure_as_fn_once`, while rejecting returning a reference to the owned capture local
///    and rejecting `FnMut` escapes (E0521).
#[cfg(test)]
mod wave4_front2_soundness_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
// --- 1. Blanket impl assoc type projecting through lifetime-carrying param bound (cbor/de.rs) ---
pub trait SeqAccess<'de> {
    type Error;
    fn next_element(&mut self) -> Result<Option<&'de [u8]>, Self::Error>;
}

impl<'de, A> SeqAccess<'de> for &mut A
where
    A: ?Sized + SeqAccess<'de>,
{
    type Error = A::Error;
    fn next_element(&mut self) -> Result<Option<&'de [u8]>, Self::Error> {
        (**self).next_element()
    }
}

pub struct Items<'a, 'de> {
    pub bytes: &'a &'de [u8],
}

impl<'de> SeqAccess<'de> for Items<'_, 'de> {
    type Error = u32;
    fn next_element(&mut self) -> Result<Option<&'de [u8]>, u32> {
        Ok(Some(*self.bytes))
    }
}

pub trait Visitor<'de> {
    type Value;
    fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error>;
}

pub fn cbor_visit_seq_ok<'de, V: Visitor<'de>>(bytes: &'de [u8], visitor: V) -> Result<V::Value, u32> {
    let mut items = Items { bytes: &bytes };
    visitor.visit_seq(&mut items)
}

pub struct BorrowVisitor;
impl<'de> Visitor<'de> for BorrowVisitor {
    type Value = Option<&'de [u8]>;
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        seq.next_element()
    }
}

// NEGATIVE: `'de` flows through `&mut Items<'_, 'de>`'s `SeqAccess<'de>` impl and must NOT unify with `'static`.
pub fn cbor_visit_seq_bad_static<'de>(bytes: &'de [u8]) -> Result<Option<&'static [u8]>, u32> {
    let mut items = Items { bytes: &bytes };
    BorrowVisitor.visit_seq(&mut items)
}

// --- 2. FnOnceOnly + ByValue `&mut` capture (`store/take.rs:826` `may_overlap` shape) ---
pub struct Cx;
pub struct Scope<'a>(core::marker::PhantomData<&'a ()>);
impl<'a> Scope<'a> {
    pub fn may_overlap<T: Send, E>(
        &self,
        _name: &'static str,
        task: impl FnOnce(&Cx) -> Result<T, E> + Send,
    ) -> Result<T, E> {
        let cx = Cx;
        task(&cx)
    }

    pub fn repeat_mut<T, E>(
        &self,
        mut task: impl FnMut(&Cx) -> Result<T, E>,
    ) -> Result<T, E> {
        let cx = Cx;
        task(&cx)
    }
}

fn fetch_chunk<'b>(_cx: &Cx, bufs_chunk: &'b mut [u8]) -> &'b mut [u8] {
    bufs_chunk
}

pub fn may_overlap_by_value_mut_ok<'b>(scope: &Scope<'_>, bufs_chunk: &'b mut [u8]) -> &'b mut [u8] {
    let res = scope.may_overlap("take-lan-segz", move |worker_cx| -> Result<_, core::convert::Infallible> {
        Ok(fetch_chunk(worker_cx, bufs_chunk))
    });
    match res {
        Ok(s) => s,
        Err(e) => match e {},
    }
}

// NEGATIVE 1: returning a reference to the owned `bufs_chunk` capture local itself (not reborrowing
// through `&'b mut [u8]`) MUST still be rejected under `lower_closure_as_fn_once`.
pub fn may_overlap_by_value_local_ref_bad<'b>(scope: &Scope<'_>, bufs_chunk: &'b mut [u8]) -> &'b [u8] {
    let mut owned = [1u8; 4];
    let _ = bufs_chunk;
    let res = scope.may_overlap("bad-local", move |_worker_cx| -> Result<&'b [u8], core::convert::Infallible> {
        owned[0] = 2;
        Ok(&owned[..])
    });
    match res {
        Ok(s) => s,
        Err(e) => match e {},
    }
}

// NEGATIVE 2: under an `FnMut` consumer, escaping a reborrow of a `ByValue` `&mut` capture MUST
// still be rejected with E0521 (cannot reborrow `bufs_chunk` across multiple `FnMut` calls).
pub fn fn_mut_by_value_escape_bad<'b>(scope: &Scope<'_>, bufs_chunk: &'b mut [u8]) -> &'b mut [u8] {
    let res = scope.repeat_mut(move |worker_cx| -> Result<_, core::convert::Infallible> {
        Ok(fetch_chunk(worker_cx, bufs_chunk))
    });
    match res {
        Ok(s) => s,
        Err(e) => match e {},
    }
}

fn main() {}
"#;

    #[test]
    fn impl_assoc_param_bounds_and_fn_once_by_value_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/w4sound/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "w4sound", dir: "/w4sound/", root: "/w4sound/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        // POSITIVE 1: `visitor.visit_seq(&mut items)` selects blanket `&mut A: SeqAccess<'de>` cleanly.
        let (types, borrows) = world.check_borrows(body("cbor_visit_seq_ok"), alloc);
        assert!(types.is_clean(), "cbor_visit_seq_ok types: {types:?}");
        assert!(borrows.is_clean(), "cbor_visit_seq_ok borrows: {borrows:?}");

        // NEGATIVE 1: `'de` through `&mut A: SeqAccess<'de>` must not outlive `'static`.
        let (types, bad_static) = world.check_borrows(body("cbor_visit_seq_bad_static"), alloc);
        assert!(types.is_clean(), "cbor_visit_seq_bad_static types: {types:?}");
        assert!(bad_static.refused.is_none(), "cbor_visit_seq_bad_static refused: {bad_static:?}");
        assert!(!bad_static.findings.is_empty(), "cbor_visit_seq_bad_static must be rejected: {bad_static:?}");

        // POSITIVE 2: `scope.may_overlap(..., move |cx| Ok(fetch_chunk(cx, bufs_chunk)))` passes clean.
        let (types, borrows) = world.check_borrows(body("may_overlap_by_value_mut_ok"), alloc);
        assert!(types.is_clean(), "may_overlap_by_value_mut_ok types: {types:?}");
        assert!(borrows.is_clean(), "may_overlap_by_value_mut_ok borrows: {borrows:?}");

        // NEGATIVE 2: returning a borrow of an owned `move`-captured local MUST still be rejected.
        let (types, bad_local) = world.check_borrows(body("may_overlap_by_value_local_ref_bad"), alloc);
        assert!(types.is_clean(), "may_overlap_by_value_local_ref_bad types: {types:?}");
        assert!(bad_local.refused.is_none(), "may_overlap_by_value_local_ref_bad refused: {bad_local:?}");
        assert!(!bad_local.findings.is_empty(), "may_overlap_by_value_local_ref_bad must be rejected: {bad_local:?}");

        // NEGATIVE 3: under `FnMut`, escaping a reborrow of a `ByValue` `&mut` capture stays E0521.
        let (types, bad_fn_mut) = world.check_borrows(body("fn_mut_by_value_escape_bad"), alloc);
        assert!(types.is_clean(), "fn_mut_by_value_escape_bad types: {types:?}");
        assert!(bad_fn_mut.refused.is_none(), "fn_mut_by_value_escape_bad refused: {bad_fn_mut:?}");
        assert!(
            bad_fn_mut.findings.iter().any(|d| d.code == "E0521"),
            "fn_mut_by_value_escape_bad must be E0521: {bad_fn_mut:?}",
        );
    }
}

/// End-to-end `front2` + `blaze-borrow` soundness tests for Wave 24B:
/// 1. `syn@3.0.10` `src/punctuated.rs::empty_punctuated_iter_mut` (`dyn Sub<'a, T, Item = &'a mut T> + 'a`
///    shadow dedup in `dyn_ty.rs` so `IterMut<'a, T: 'a>` lays its `HeadRegions` and implies `T: 'a`).
/// 2. `toml@1.2.3+spec-1.1.0` `src/de/parser/dearray.rs::index` (lockstep resolved alias matching
///    across bound impl type parameters in `blaze-borrow/src/relate.rs`).
/// 3. Supertrait `U: Any -> U: 'static` and negative soundness controls.
#[cfg(test)]
mod wave24b_front2_param_outlives_soundness_tests {
    use crate::front2::project::BodyRef;

    use super::opaque_output_free_regions_tests::with_single_file_world;

    const SOURCE: &str = r#"
use core::any::Any;
use core::iter;
use core::mem::ManuallyDrop;
use core::ops::Index;

#[repr(transparent)]
pub(crate) struct NoDrop<T: ?Sized>(ManuallyDrop<T>);

impl<T> NoDrop<T> {
    pub(crate) fn new(value: T) -> Self
    where
        T: TrivialDrop,
    {
        NoDrop(ManuallyDrop::new(value))
    }
}

pub(crate) trait TrivialDrop {}
impl<T> TrivialDrop for iter::Empty<T> {}

pub struct IterMut<'a, T: 'a> {
    inner: Box<NoDrop<dyn IterMutTrait<'a, T, Item = &'a mut T> + 'a>>,
}

trait IterMutTrait<'a, T: 'a>:
    DoubleEndedIterator<Item = &'a mut T> + ExactSizeIterator<Item = &'a mut T>
{
}

impl<'a, T, I> IterMutTrait<'a, T> for I
where
    T: 'a,
    I: DoubleEndedIterator<Item = &'a mut T> + ExactSizeIterator<Item = &'a mut T> + 'a,
{
}

pub fn syn_empty_punctuated_iter_mut<'a, T>() -> IterMut<'a, T> {
    IterMut {
        inner: Box::new(NoDrop::new(iter::empty())),
    }
}

fn need_static<X: 'static>(_x: X) {}

pub fn syn_iter_mut_bad_static<'a, T>(t: T) -> IterMut<'a, T> {
    need_static(t);
    IterMut {
        inner: Box::new(NoDrop::new(iter::empty())),
    }
}

pub struct Spanned<T>(pub T);
pub enum DeValue<'i> {
    Str(&'i str),
}
pub struct DeArray<'i> {
    items: Vec<Spanned<DeValue<'i>>>,
}
impl<'i, I: core::slice::SliceIndex<[Spanned<DeValue<'i>>]>> core::ops::Index<I> for DeArray<'i> {
    type Output = I::Output;

    fn index(&self, index: I) -> &Self::Output {
        self.items.index(index)
    }
}

pub fn toml_dearray_bad_lt<'a, 'b, 'i, I: core::slice::SliceIndex<[Spanned<DeValue<'i>>]>>(
    arr: &'a DeArray<'i>,
    index: I,
    _other: &'b u8,
) -> &'b <DeArray<'i> as core::ops::Index<I>>::Output {
    arr.items.index(index)
}

pub fn any_implies_static_ok<U: Any>(u: U) {
    need_static(u);
}

pub fn unbounded_static_bad<U>(u: U) {
    need_static(u);
}

fn main() {}
"#;

    #[test]
    fn syn_toml_and_any_param_outlives_e2e_soundness() {
        with_single_file_world("w24bsound", "/w24bsound/", "/w24bsound/src/main.rs", SOURCE, |names, world, alloc| {
            let bodies = world.bodies(alloc);
            let find = |want: &str| {
                bodies
                    .iter()
                    .find_map(|&(b, _)| match b {
                        BodyRef::Free(k) => (names.item_text(k).and_then(|i| i.name) == Some(want)).then_some(b),
                        BodyRef::Member { name, .. } => (name == want).then_some(b),
                    })
                    .unwrap_or_else(|| panic!("missing fixture body {want}"))
            };

            // POSITIVE 1: `syn::punctuated::empty_punctuated_iter_mut` passes cleanly.
            let (types, borrows) = world.check_borrows(find("syn_empty_punctuated_iter_mut"), alloc);
            assert!(types.is_clean(), "syn_empty_punctuated_iter_mut types: {types:?}");
            assert!(borrows.is_clean(), "syn_empty_punctuated_iter_mut borrows: {borrows:?}");

            // POSITIVE 2: `toml::de::parser::dearray::DeArray::index` passes cleanly.
            let (types, borrows) = world.check_borrows(find("index"), alloc);
            assert!(types.is_clean(), "DeArray::index types: {types:?}");
            assert!(borrows.is_clean(), "DeArray::index borrows: {borrows:?}");

            // POSITIVE 3: `U: Any` implies `U: 'static`.
            let (types, borrows) = world.check_borrows(find("any_implies_static_ok"), alloc);
            assert!(types.is_clean(), "any_implies_static_ok types: {types:?}");
            assert!(borrows.is_clean(), "any_implies_static_ok borrows: {borrows:?}");

            // NEGATIVE 1: `IterMut<'a, T: 'a>` must NOT imply `T: 'static`.
            let (types, bad_syn) = world.check_borrows(find("syn_iter_mut_bad_static"), alloc);
            assert!(types.is_clean(), "syn_iter_mut_bad_static types: {types:?}");
            assert!(bad_syn.refused.is_none(), "syn_iter_mut_bad_static refused: {bad_syn:?}");
            assert!(bad_syn.findings.iter().any(|d| d.code == "E0310"), "syn_iter_mut_bad_static must fail E0310: {bad_syn:?}");

            // NEGATIVE 2: unrelated return lifetime `'b` on `DeArray<'i>::items.index(index)` must fail borrowck.
            let (types, bad_toml) = world.check_borrows(find("toml_dearray_bad_lt"), alloc);
            assert!(types.is_clean(), "toml_dearray_bad_lt types: {types:?}");
            assert!(!bad_toml.is_clean(), "toml_dearray_bad_lt must fail borrowck: {bad_toml:?}");

            // NEGATIVE 3: unbounded `U` passed to `need_static` must fail E0310.
            let (types, bad_u) = world.check_borrows(find("unbounded_static_bad"), alloc);
            assert!(types.is_clean(), "unbounded_static_bad types: {types:?}");
            assert!(bad_u.refused.is_none(), "unbounded_static_bad refused: {bad_u:?}");
            assert!(bad_u.findings.iter().any(|d| d.code == "E0310"), "unbounded_static_bad must fail E0310: {bad_u:?}");
        });
    }
}

/// Regression and soundness tests for Wave 5 `front2` fixes:
/// 1. Instantiated `PNode::Alias` structural drop-glue evaluator (`inst_needs_drop`):
///    - `Split<'_, &str>`, `SplitWhitespace<'_>`, and `Flatten<Take<slice::Iter<'_, Option<&T>>>>`
///      prove `needs_drop == false`.
///    - Negative soundness controls: `Flatten<vec::IntoIter<Vec<DropGuard>>>`, `Flatten<option::IntoIter<DropGuard<'_>>>`,
///      custom `Drop` searcher, and generic `P` MUST still require drop and reject conflicting mutations.
/// 2. `FieldRegionsUnaligned` on ADT fields holding `PNode::Alias` (`run_parent.rs::lowering_counts` shape).
/// 3. Parameterized supertrait outlives propagation (`L: LoadItems<'a>` where `trait LoadItems<'a>: 'a`,
///    `items_record.rs::{read, record}` shape), plus negative controls without `: 'a` or requiring `'static`.
/// 4. Default trait object lifetimes in zero-lifetime type aliases (`type ArcAlias<T> = Arc<T>;
///    ArcAlias<dyn Store>`, `h3/config.rs::client` shape), plus negative controls proving `'static`
///    and refusing lifetime-parameterized aliases.
#[cfg(test)]
mod wave5_front2_soundness_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
#![feature(try_as_dyn, type_info)]
extern crate alloc;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::any::TypeId;
use core::marker::PhantomData;

// --- 1. Instantiated PNode::Alias structural drop-glue (`inst_needs_drop`) ---

pub fn peekable_copied_ok(controls: &mut [(usize, &str)]) {
    let mut escapes = controls.iter().copied().peekable();
    while let Some(&(offset, _)) = escapes.peek() {
        if offset == 0 { break; }
        let _ = escapes.next();
    }
    controls[0].0 = 1;
}

pub struct Bucket {
    endpoint: Option<u32>,
    public_url: Option<u32>,
}

pub fn flat_map_chain_ok(bucket: &mut Option<Bucket>) {
    let mut urls = bucket.iter().flat_map(|it| it.endpoint.iter().chain(it.public_url.iter()));
    let _ = urls.next();
    *bucket = None;
}

pub fn flat_map_capture_bad(bucket: &Option<Bucket>, x: &mut u32) {
    let guard = DropGuard { slot: x };
    let urls = bucket.iter().flat_map(move |it| {
        let _ = &guard;
        it.endpoint.iter().chain(it.public_url.iter())
    });
    *x = 1;
}

pub fn peekable_stored_drop_bad(x: &mut u32) {
    let mut guards = Some(DropGuard { slot: x }).into_iter().peekable();
    let _ = guards.peek();
    *x = 1;
}

pub fn split_str_no_drop_ok(inbox: &mut Vec<u8>) -> usize {
    let head = core::str::from_utf8(&inbox[..]).unwrap_or("");
    let mut lines = head.split("\r\n");
    let first_len = lines.next().unwrap_or("").len();
    // `lines` is still in scope until end of function; mutating `inbox` is valid ONLY because
    // `Split<'_, &str>` has no drop glue (`<&str as Pattern>::Searcher<'_> = StrSearcher`).
    inbox.push(0);
    first_len
}

pub fn split_whitespace_no_drop_ok(inbox: &mut Vec<u8>) -> usize {
    let head = core::str::from_utf8(&inbox[..]).unwrap_or("");
    let mut parts = head.split_whitespace();
    let first_len = parts.next().unwrap_or("").len();
    // `parts` (`SplitWhitespace<'_>`) has no drop glue.
    inbox.push(0);
    first_len
}

pub fn flatten_take_option_ref_no_drop_ok(items: &mut [Option<&u32>; 4], count: usize) {
    let target = 7u32;
    if !items.iter().take(count).flatten().any(|&&x| x == target) {
        if let Some(slot) = items.get_mut(count) {
            *slot = None;
        }
    }
}

pub struct DropGuard<'a> {
    slot: &'a mut u32,
}

impl Drop for DropGuard<'_> {
    fn drop(&mut self) {
        *self.slot += 1;
    }
}

// NEGATIVE 1: `Flatten<option::IntoIter<DropGuard<'_>>>` drops `DropGuard<'_>` at scope exit,
// so mutating `*x` while `flat` is still in scope MUST be rejected.
pub fn flatten_dropping_inner_bad(x: &mut u32) {
    let flat = Some(Some(DropGuard { slot: x })).into_iter().flatten();
    *x = 99;
    let _ = &flat;
}

// NEGATIVE 2: `Flatten<vec::IntoIter<Vec<DropGuard<'_>>>>` drops `Vec` and `DropGuard<'_>` at
// scope exit, so mutating `*x` before `flat` drops MUST be rejected.
pub fn flatten_vec_drop_bad(x: &mut u32) {
    let mut inner = Vec::new();
    inner.push(DropGuard { slot: x });
    let mut outer = Vec::new();
    outer.push(inner);
    let _flat = outer.into_iter().flatten();
    *x = 42;
}

pub trait MyPat<'a> {
    type Searcher;
    fn make(self, x: &'a mut u32) -> Self::Searcher;
}

pub struct MySplit<'a, P: MyPat<'a>> {
    searcher: P::Searcher,
}

fn make_my_split<'a, P: MyPat<'a>>(searcher: P::Searcher) -> MySplit<'a, P> {
    MySplit { searcher }
}

pub struct NoDropPat;
impl<'a> MyPat<'a> for NoDropPat {
    type Searcher = &'a u32;
    fn make(self, x: &'a mut u32) -> &'a u32 {
        &*x
    }
}

pub struct DropPat;
impl<'a> MyPat<'a> for DropPat {
    type Searcher = DropGuard<'a>;
    fn make(self, x: &'a mut u32) -> DropGuard<'a> {
        DropGuard { slot: x }
    }
}

pub fn custom_pat_no_drop_ok(x: &mut u32) {
    let _s = make_my_split::<'_, NoDropPat>(&*x);
    *x = 1;
}

// NEGATIVE 3: `MySplit<DropPat>` normalizes `Searcher` to `DropGuard<'a>` which implements `Drop`,
// so mutating `*x` while `_s` is in scope MUST be rejected.
pub fn custom_pat_drop_bad(x: &mut u32) {
    let _s = make_my_split::<'_, DropPat>(DropGuard { slot: x });
    *x = 1;
}

// NEGATIVE 4: generic `P: MyPat<'a>` cannot prove `needs_drop == false`, so borrowing `x` into
// `MySplit<P>` and mutating `*x` before `_s` drops MUST be rejected.
pub fn custom_pat_generic_bad<P: for<'a> MyPat<'a>>(x: &mut u32, p: P) {
    let _s = make_my_split::<'_, P>(p.make(x));
    *x = 1;
}

// --- 2. FieldRegionsUnaligned for PNode::Alias fields (`run_parent.rs::lowering_counts`) ---

pub trait Front {
    type Maker;
}

pub struct RunMaker<'h> {
    pub data: &'h u8,
}

impl<'h> RunMaker<'h> {
    pub fn count(&self) -> u8 {
        *self.data
    }
}

pub struct Heavy<M> {
    pub maker: M,
}

pub struct Started<'a, M> {
    pub heavy: Option<Heavy<M>>,
    pub _marker: PhantomData<&'a ()>,
}

pub struct Lazy<'a, F: Front> {
    pub started: Option<Started<'a, F::Maker>>,
}

impl<'a, F: Front> Lazy<'a, F> {
    pub fn lowering_counts_ok<'h>(&self) -> u8
    where
        F: Front<Maker = RunMaker<'h>>,
    {
        self.started
            .as_ref()
            .and_then(|s| s.heavy.as_ref())
            .map_or(0, |heavy| heavy.maker.count())
    }

    // NEGATIVE: returning `'h` as `'static` through `heavy.maker.data` MUST be rejected.
    pub fn lowering_counts_bad_static<'h>(&self) -> Option<&'static u8>
    where
        F: Front<Maker = RunMaker<'h>>,
    {
        self.started
            .as_ref()
            .and_then(|s| s.heavy.as_ref())
            .map(|heavy| heavy.maker.data)
    }
}

// --- 3. Parameterized supertrait outlives (`items_record.rs::{read, record}`) ---

pub trait LoadItems<'a>: 'a {
    fn file(&self) -> Option<&'a str>;
}

pub trait SubLoadItems<'a>: LoadItems<'a> {}

pub trait UnboundedLoad<'a> {
    fn file(&self) -> Option<&'a str>;
}

fn take_a<'a, F: Fn() -> Option<&'a str> + 'a>(f: F) -> Option<&'a str> {
    f()
}

fn take_static<F: Fn() -> usize + 'static>(f: F) -> usize {
    f()
}

pub struct RecordItems<'a, L> {
    load: Arc<L>,
    _marker: PhantomData<&'a ()>,
}

impl<'a, L: LoadItems<'a>> RecordItems<'a, L> {
    pub fn record_ok(&self) -> Option<&'a str> {
        let load = Arc::clone(&self.load);
        take_a(move || load.file())
    }

    // NEGATIVE: `L: LoadItems<'a>` implies `L: 'a`, NOT `L: 'static`.
    pub fn record_bad_static(&self) -> usize {
        let load = Arc::clone(&self.load);
        take_static(move || load.file().map_or(0, |s| s.len()))
    }
}

impl<'a, L: SubLoadItems<'a>> RecordItems<'a, L> {
    pub fn record_transitive_ok(&self) -> Option<&'a str> {
        let load = Arc::clone(&self.load);
        take_a(move || load.file())
    }
}

impl<'a, L: UnboundedLoad<'a>> RecordItems<'a, L> {
    // NEGATIVE: `UnboundedLoad<'a>` has NO `: 'a` supertrait, so `L: 'a` MUST NOT be accepted.
    pub fn record_unbounded_bad(&self) -> Option<&'a str> {
        let load = Arc::clone(&self.load);
        take_a(move || load.file())
    }
}

// --- 4. Default trait object lifetimes in zero-lifetime type aliases (`h3/config.rs::client`) ---

pub trait SessionStore: Send + Sync {}
pub struct OwnedStore;
impl SessionStore for OwnedStore {}
pub struct BorrowedStore<'a>(pub &'a u8);
impl SessionStore for BorrowedStore<'_> {}

pub type ArcAlias<T> = Arc<T>;
pub type RefAlias<'a, T> = &'a T;

pub fn store_via_alias(_store: ArcAlias<dyn SessionStore>) {}

pub fn alias_object_default_ok() {
    let s: Arc<OwnedStore> = Arc::new(OwnedStore);
    store_via_alias(s as Arc<dyn SessionStore>);
}

// NEGATIVE 1: `ArcAlias<dyn SessionStore>` defaults to `dyn SessionStore + 'static`, so passing
// a short-lived `Arc<dyn SessionStore + 'a>` into it MUST be rejected with an outlives error.
pub fn alias_object_default_short_bad<'a>(s: Arc<dyn SessionStore + 'a>) {
    store_via_alias(s);
}

// NEGATIVE 2: a type alias declaring a lifetime parameter (`RefAlias<'a, T>`) does NOT blindly
// default `dyn SessionStore` to `'static`.
pub fn alias_with_lifetime_refused<'a>(_r: RefAlias<'a, dyn SessionStore>) {}

// --- 5. `dyn T: TryAsDynCompatible<'a>` (`blaze-text/src/debug.rs::{form, reflect_of}`) ---

pub trait DynForm {
    fn tag(&self) -> u8;
}

pub fn trait_info_of_dyn_ok(id: TypeId) -> bool {
    id.trait_info_of::<dyn DynForm>().is_some()
}

pub fn try_as_dyn_same_lt_ok<'a, T: 'a>(x: &'a T) -> Option<&'a (dyn DynForm + 'a)> {
    core::any::try_as_dyn::<T, dyn DynForm + 'a>(x)
}

// NEGATIVE: `dyn DynForm + 'static: TryAsDynCompatible<'a>` must require `'a == 'static`, so
// turning `&'a u8` into `&'a (dyn DynForm + 'static)` MUST be rejected.
pub fn try_as_dyn_short_as_static_bad<'a>(x: &'a &'a u8) -> Option<&'a (dyn DynForm + 'static)> {
    core::any::try_as_dyn::<&'a u8, dyn DynForm + 'static>(x)
}

fn main() {}
"#;

    #[test]
    fn wave5_front2_blockers_and_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/w5sound/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "w5sound", dir: "/w5sound/", root: "/w5sound/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let free = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };
        let member = |method: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Member { name, .. } = body else { return None };
                    (name == method).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture method {method}"))
        };

        // 1. inst_needs_drop positives
        for name in [
            "peekable_copied_ok",
            "flat_map_chain_ok",
            "split_str_no_drop_ok",
            "split_whitespace_no_drop_ok",
            "flatten_take_option_ref_no_drop_ok",
            "custom_pat_no_drop_ok",
        ] {
            let (types, borrows) = world.check_borrows(free(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // 1. inst_needs_drop negatives (MUST reject!)
        for name in [
            "flat_map_capture_bad",
            "peekable_stored_drop_bad",
            "flatten_dropping_inner_bad",
            "flatten_vec_drop_bad",
            "custom_pat_drop_bad",
            "custom_pat_generic_bad",
        ] {
            let (types, borrows) = world.check_borrows(free(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.refused.is_none(), "{name} refused: {borrows:?}");
            assert!(!borrows.findings.is_empty(), "{name} must report a borrow error: {borrows:?}");
        }

        // 2. FieldRegionsUnaligned on PNode::Alias field
        {
            let (types, borrows) = world.check_borrows(member("lowering_counts_ok"), alloc);
            assert!(types.is_clean(), "lowering_counts_ok types: {types:?}");
            assert!(borrows.is_clean(), "lowering_counts_ok borrows: {borrows:?}");

            let (types, bad) = world.check_borrows(member("lowering_counts_bad_static"), alloc);
            assert!(types.is_clean(), "lowering_counts_bad_static types: {types:?}");
            assert!(!bad.is_clean(), "lowering_counts_bad_static must be rejected: {bad:?}");
        }

        // 3. Parameterized supertrait outlives (`LoadItems<'a>: 'a`)
        for name in ["record_ok", "record_transitive_ok"] {
            let (types, borrows) = world.check_borrows(member(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }
        for name in ["record_bad_static", "record_unbounded_bad"] {
            let (types, bad) = world.check_borrows(member(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(!bad.is_clean(), "{name} must NOT be accepted: {bad:?}");
        }

        // 4. Default trait object lifetimes in zero-lifetime type aliases (`ArcAlias<dyn SessionStore>`)
        {
            let (types, borrows) = world.check_borrows(free("alias_object_default_ok"), alloc);
            assert!(types.is_clean(), "alias_object_default_ok types: {types:?}");
            assert!(borrows.is_clean(), "alias_object_default_ok borrows: {borrows:?}");

            let (types, bad) = world.check_borrows(free("alias_object_default_short_bad"), alloc);
            assert!(types.is_clean(), "alias_object_default_short_bad types: {types:?}");
            assert!(bad.refused.is_none(), "alias_object_default_short_bad refused: {bad:?}");
            assert!(!bad.findings.is_empty(), "alias_object_default_short_bad must reject short borrow: {bad:?}");

            let (types, refused) = world.check_borrows(free("alias_with_lifetime_refused"), alloc);
            assert!(types.is_clean(), "alias_with_lifetime_refused types: {types:?}");
            assert!(!refused.is_clean(), "alias_with_lifetime_refused must NOT silently default to 'static: {refused:?}");
        }

        // 5. `dyn T: TryAsDynCompatible<'a>` (`blaze-text/src/debug.rs`)
        {
            for name in ["trait_info_of_dyn_ok", "try_as_dyn_same_lt_ok"] {
                let (types, borrows) = world.check_borrows(free(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
            }

            let (types, bad) = world.check_borrows(free("try_as_dyn_short_as_static_bad"), alloc);
            assert!(types.is_clean(), "try_as_dyn_short_as_static_bad types: {types:?}");
            assert!(bad.refused.is_none(), "try_as_dyn_short_as_static_bad refused: {bad:?}");
            assert!(!bad.findings.is_empty(), "try_as_dyn_short_as_static_bad must be rejected: {bad:?}");
        }
    }
}

/// Regression and soundness tests for Wave 6 `front2` fixes:
/// 1. `InstDropEval::select_impl` scaling past 64 candidates in large `Shape::Ref(Not)` buckets
///    (`crates/blaze-cli/src/engine_bodies.rs:4005` `to_open.iter().take(count).flatten().any(...)`
///    inside an `if ... && let Some(slot) = to_open.get_mut(count)` chain with 70+ `IntoIterator`
///    impls on `&T`), plus negative soundness controls proving dropping inners still reject.
/// 2. `PNode::Alias` in `field_row` + per-body `FieldAliasGuard`:
///    - Clears `Lazy<'r, 'a, F, D>` methods (`run_parent.rs`) and `Hit<'s, 'b, K>` (`proof.rs`)
///      whose `PNode::Alias` fields stay unnormalized.
///    - Negative soundness controls: swapping lifetimes across `&'r` / `&'a`, returning `&'b K::Root`
///      as `'s` / `'static`, concrete normalized alias swapping lifetimes (`Pair<'a, 'b>` ->
///      `(&'b u8, &'a u8)`), blanket-impl normalized alias, and `where F: Front<Maker = RunMaker<'h>>`
///      returning `'h` as `'static` MUST ALL be rejected!
#[cfg(test)]
mod wave6_front2_soundness_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
extern crate alloc;
use alloc::vec::Vec;
use core::marker::PhantomData;

// --- 1. Exact `engine_bodies.rs:4005` if-let chain with >64 `IntoIterator for &` impls ---
pub struct Unopened {
    pub world_at: u32,
}

macro_rules! dummy_into_iters {
    ($($name:ident),*) => {
        $(
            pub struct $name;
            impl<'a> IntoIterator for &'a $name {
                type Item = &'a u8;
                type IntoIter = core::slice::Iter<'a, u8>;
                fn into_iter(self) -> Self::IntoIter {
                    [].iter()
                }
            }
        )*
    };
}

dummy_into_iters!(
    D00, D01, D02, D03, D04, D05, D06, D07, D08, D09,
    D10, D11, D12, D13, D14, D15, D16, D17, D18, D19,
    D20, D21, D22, D23, D24, D25, D26, D27, D28, D29,
    D30, D31, D32, D33, D34, D35, D36, D37, D38, D39,
    D40, D41, D42, D43, D44, D45, D46, D47, D48, D49,
    D50, D51, D52, D53, D54, D55, D56, D57, D58, D59,
    D60, D61, D62, D63, D64, D65, D66, D67, D68, D69
);

pub fn pre_open_chain_ok(rest: &[Unopened], places: &[usize]) {
    let mut to_open: [Option<&Unopened>; 8] = [None; 8];
    let mut count = 0usize;
    for &place in places {
        if place > 0
            && let Some(unopened) = rest.get(place - 1)
            && !to_open.iter().take(count).flatten().any(|prev| prev.world_at == unopened.world_at)
            && let Some(slot) = to_open.get_mut(count)
        {
            *slot = Some(unopened);
            count += 1;
        }
    }
}

pub struct DropGuard<'a> {
    slot: &'a mut u32,
}

impl Drop for DropGuard<'_> {
    fn drop(&mut self) {
        *self.slot += 1;
    }
}

// NEGATIVE: `Flatten<Take<vec::IntoIter<Option<DropGuard<'_>>>>>` MUST still require drop even
// with 70+ `IntoIterator` impls in scope, rejecting conflicting mutation before scope exit.
pub fn flatten_take_vec_drop_bad(x: &mut u32, count: usize) {
    let mut v = Vec::new();
    v.push(Some(DropGuard { slot: x }));
    let _flat = v.into_iter().take(count).flatten();
    *x = 77;
}

// --- 2. Exact `run_parent.rs` `Lazy<'r, 'a, F, D>` (2 lifetimes + PNode::Alias field) ---
pub trait Front {
    type Start;
    type Ids;
    type Maker;
}

pub struct RunMaker<'h> {
    pub data: &'h u8,
}

impl<'h> RunMaker<'h> {
    pub fn count(&self) -> u8 {
        *self.data
    }
}

pub struct Heavy<I, M> {
    pub ids: I,
    pub maker: M,
}

pub struct Started<'a, S, I, M> {
    pub start: S,
    pub heavy: Option<Heavy<I, M>>,
    pub _marker: PhantomData<&'a ()>,
}

pub struct Lazy<'r, 'a, F: Front, D> {
    pub cx: &'r u8,
    pub front: F,
    pub folder: D,
    pub started: Option<Started<'a, F::Start, F::Ids, F::Maker>>,
}

impl<'r, 'a, F: Front, D> Lazy<'r, 'a, F, D> {
    pub fn is_cold_ok(&self) -> bool {
        self.started.is_none()
    }

    pub fn start_ok(&self) -> Option<&F::Start> {
        self.started.as_ref().map(|s| &s.start)
    }

    pub fn is_heavy_ok(&self) -> bool {
        self.started.as_ref().is_some_and(|s| s.heavy.is_some())
    }

    pub fn cx_ok(&self) -> &'r u8 {
        self.cx
    }

    // NEGATIVE: returning `'r` as `'a` across sibling fields of `Lazy` MUST be rejected.
    pub fn lazy_bad_r_as_a(&self) -> &'a u8 {
        self.cx
    }

    // NEGATIVE: returning `'h` as `'static` through normalized `F::Maker = RunMaker<'h>` MUST
    // be rejected (suppressed by `FieldAliasGuard`).
    pub fn lazy_lowering_bad_static<'h>(&self) -> Option<&'static u8>
    where
        F: Front<Maker = RunMaker<'h>>,
    {
        self.started
            .as_ref()
            .and_then(|s| s.heavy.as_ref())
            .map(|heavy| heavy.maker.data)
    }
}

// --- 3. Exact `proof.rs` `Hit<'s, 'b, K: Kind>` (2 lifetimes + `&'b K::Root`) ---
pub trait Kind {
    type Root;
}

pub trait HasPayload {
    fn payload(&self) -> usize;
}

#[derive(Clone, Copy)]
pub struct Brand<'s>(PhantomData<fn(&'s ()) -> &'s ()>);

#[derive(Clone, Copy)]
pub struct Holds<'s, K> {
    pub brand: Brand<'s>,
    pub _k: PhantomData<K>,
}

pub struct Hit<'s, 'b, K: Kind> {
    holds: Holds<'s, K>,
    root: &'b K::Root,
    bytes: &'b [u8],
}

pub fn make_hit<'s, 'b, K: Kind>(brand: Brand<'s>, root: &'b K::Root, bytes: &'b [u8]) -> Hit<'s, 'b, K> {
    Hit { holds: Holds { brand, _k: PhantomData }, root, bytes }
}

impl<'s, 'b, K: Kind> Hit<'s, 'b, K> {
    pub fn root_ok(&self) -> &'b K::Root {
        self.root
    }

    // NEGATIVE: returning `&'b K::Root` as `&'s K::Root` MUST be rejected.
    pub fn root_bad_s(&self) -> &'s K::Root {
        self.root
    }

    // NEGATIVE: returning `&'b K::Root` as `&'static K::Root` MUST be rejected.
    pub fn root_bad_static(&self) -> &'static K::Root {
        self.root
    }
}

impl<'s, 'b, K: Kind> Hit<'s, 'b, K>
where
    K::Root: HasPayload,
{
    pub fn payload_ok(&self) -> (&'b [u8], usize) {
        (self.bytes, self.root.payload())
    }
}

// --- 4. Soundness controls for normalized `PNode::Alias` fields ---
pub trait SwapTr {
    type Assoc;
}

pub struct Pair<'a, 'b>(pub &'a u8, pub &'b u8);

impl<'a, 'b> SwapTr for Pair<'a, 'b> {
    // Same slot count (2) as `Pair<'a, 'b>`, but SWAPPED order!
    type Assoc = (&'b u8, &'a u8);
}

pub struct AliasBox<T: SwapTr> {
    pub x: T::Assoc,
}

// NEGATIVE: `f.x.0` has type `&'b u8`, NOT `&'a u8`; unnormalized `[Arg(0)]` would map it to `'a`
// if `FieldAliasGuard` did not suppress concrete instantiations!
pub fn alias_swap_bad<'a, 'b>(f: AliasBox<Pair<'a, 'b>>) -> &'a u8 {
    f.x.0
}

pub trait BlanketTr {
    type Assoc;
}

impl<T> BlanketTr for T {
    type Assoc = &'static u8;
}

pub struct BlanketBox<'a, T: BlanketTr> {
    pub r: &'a u8,
    pub x: T::Assoc,
}

// NEGATIVE: `BlanketTr` has a blanket impl, so `FieldAliasGuard` suppresses `x` while keeping
// `r` sound; returning `r` (`&'a u8`) as `&'static u8` MUST be rejected.
pub fn alias_blanket_bad<'a, T: BlanketTr>(b: BlanketBox<'a, T>) -> &'static u8 {
    b.r
}

fn main() {}
"#;

    #[test]
    fn wave6_front2_blockers_and_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let shelf = std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(shelf)), "installed toolchain");
        let files = [("/w6sound/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "w6sound", dir: "/w6sound/", root: "/w6sound/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let free = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };
        let member = |method: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Member { name, .. } = body else { return None };
                    (name == method).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture method {method}"))
        };

        // 1. Positive: `engine_bodies.rs:4005` chain with 70+ `IntoIterator for &` impls + `proof.rs::hit`
        for name in ["pre_open_chain_ok", "make_hit"] {
            let (types, borrows) = world.check_borrows(free(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // 2. Positive: `Lazy<'r, 'a, F, D>` and `Hit<'s, 'b, K>` methods
        for name in ["is_cold_ok", "start_ok", "is_heavy_ok", "cx_ok", "root_ok", "payload_ok"] {
            let (types, borrows) = world.check_borrows(member(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // 3. Negative soundness controls (free functions): MUST be rejected!
        for name in ["flatten_take_vec_drop_bad", "alias_swap_bad", "alias_blanket_bad"] {
            let (types, bad) = world.check_borrows(free(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(!bad.is_clean(), "{name} must NOT be accepted: {bad:?}");
        }
        // Specifically verify `flatten_take_vec_drop_bad` produces a real borrow finding (not refusal).
        {
            let (_, bad) = world.check_borrows(free("flatten_take_vec_drop_bad"), alloc);
            assert!(bad.refused.is_none(), "flatten_take_vec_drop_bad refused: {bad:?}");
            assert!(!bad.findings.is_empty(), "flatten_take_vec_drop_bad must report borrow error: {bad:?}");
        }

        // 4. Negative soundness controls (methods): MUST be rejected!
        for name in ["lazy_bad_r_as_a", "lazy_lowering_bad_static", "root_bad_s", "root_bad_static"] {
            let (types, bad) = world.check_borrows(member(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(!bad.is_clean(), "{name} must NOT be accepted: {bad:?}");
        }
        // Specifically verify `lazy_bad_r_as_a`, `root_bad_s`, `root_bad_static` report exact findings.
        for name in ["lazy_bad_r_as_a", "root_bad_s", "root_bad_static"] {
            let (_, bad) = world.check_borrows(member(name), alloc);
            assert!(bad.refused.is_none(), "{name} refused: {bad:?}");
            assert!(!bad.findings.is_empty(), "{name} must report borrow error: {bad:?}");
        }
    }

    #[test]
    fn branch_operand_temp_scope_and_controls() {
        const SOURCE_2024: &str = r#"
use std::ops::Deref;

pub struct Guard<'a> {
    v: &'a Vec<i32>,
    flag: bool,
}

impl Drop for Guard<'_> {
    fn drop(&mut self) {}
}

impl Deref for Guard<'_> {
    type Target = bool;
    fn deref(&self) -> &bool {
        &self.flag
    }
}

impl Guard<'_> {
    pub fn check(&self) -> bool {
        !self.v.is_empty()
    }
    pub fn try_check(&self) -> Result<bool, ()> {
        Ok(!self.v.is_empty())
    }
}

pub fn guard(v: &Vec<i32>) -> Guard<'_> {
    Guard { v, flag: !v.is_empty() }
}

pub struct Holder<'a>(&'a Vec<i32>);

impl Drop for Holder<'_> {
    fn drop(&mut self) {}
}

impl<'a> Holder<'a> {
    pub fn opt(&self) -> Option<&i32> {
        self.0.first()
    }
}

pub fn make_holder(v: &Vec<i32>) -> Holder<'_> {
    Holder(v)
}

pub fn use_ref(_r: &i32) {}

pub struct Cred {
    pub bindings: Vec<i32>,
    pub additional: Vec<i32>,
}

impl Cred {
    pub fn host_bindings(&self) -> impl Iterator<Item = &i32> {
        self.bindings.iter()
    }
}

// Positive 1: `if let` + `!guard(&v).check()` (Drop temporary in non-`let` boolean operand)
pub fn if_let_and_not_guard_ok(mut v: Vec<i32>, opt: Option<i32>) {
    if let Some(x) = opt && !guard(&v).check() {
        v.push(x);
    }
}

// Positive 2: exact `codex-rs` `credential_broker.rs:515` pattern (opaque `impl Iterator` + `.any`)
pub fn if_let_and_not_opaque_iter_any_ok(mut cred: Cred, opt: Option<i32>) {
    if let Some(x) = opt && !cred.host_bindings().any(|b| *b == x) {
        cred.additional.push(x);
    }
}

// Positive 3: `if guard(&v).check() && let Some(x) = opt`
pub fn if_guard_and_let_ok(mut v: Vec<i32>, opt: Option<i32>) {
    if guard(&v).check() && let Some(x) = opt {
        v.push(x);
    }
}

// Positive 4: `match` arm guard `!guard(&v).check()`
pub fn match_guard_not_ok(mut v: Vec<i32>, opt: Option<i32>) {
    match opt {
        Some(x) if !guard(&v).check() => v.push(x),
        _ => {}
    }
}

// Positive 5: `if let` + `(guard || guard)`
pub fn if_let_and_or_ok(mut v: Vec<i32>, opt: Option<i32>) {
    if let Some(x) = opt && (guard(&v).check() || guard(&v).check()) {
        v.push(x);
    }
}

// Positive 6: `while let Some(x) = opt && !guard(&v).check()`
pub fn while_let_and_not_guard_ok(mut v: Vec<i32>, opt: Option<i32>) {
    while let Some(x) = opt && !guard(&v).check() {
        v.push(x);
        break;
    }
}

// Positive 7: early `?` exit inside boolean operand
pub fn if_let_and_try_ok(mut v: Vec<i32>, opt: Option<i32>) -> Result<(), ()> {
    if let Some(x) = opt && !guard(&v).try_check()? {
        v.push(x);
    }
    Ok(())
}

// Positive 8: place projected from boolean operand temporary (`*guard(&v)` via `Deref`)
pub fn if_let_and_deref_bool_ok(mut v: Vec<i32>, opt: Option<i32>) {
    if let Some(x) = opt && !*guard(&v) {
        v.push(x);
    }
}

// Positive 9: standalone lazy `&&` operand temp scope
pub fn lazy_and_mut_ok(mut v: Vec<i32>) -> bool {
    guard(&v).check() && { v.push(1); true }
}

// Negative control 1: `Expr::Let` scrutinee temporary MUST stay live through `then` (E0502)
pub fn if_let_scrutinee_temp_bad(mut v: Vec<i32>) {
    if let Some(r) = make_holder(&v).opt() {
        v.push(1);
        use_ref(r);
    }
}

// Negative control 2: `Expr::Let` Drop scrutinee temporary stays live through `then` in Edition 2024
pub fn if_let_scrutinee_drop_temp_bad(mut v: Vec<i32>) {
    if let Some(_) = make_holder(&v).opt() {
        v.push(1);
    }
}

// Negative control 3: local binding inside `then` MUST still be rejected
pub fn if_let_local_guard_in_then_bad(mut v: Vec<i32>, opt: Option<&i32>) {
    if let Some(r) = opt {
        let _g = guard(&v);
        v.push(*r);
    }
}

fn main() {}
"#;

        const SOURCE_2021: &str = r#"
pub struct Guard<'a>(&'a Vec<i32>);

impl Drop for Guard<'_> {
    fn drop(&mut self) {}
}

impl Guard<'_> {
    pub fn check(&self) -> bool {
        !self.0.is_empty()
    }
}

pub fn guard(v: &Vec<i32>) -> Guard<'_> {
    Guard(v)
}

pub struct Holder<'a>(&'a Vec<i32>);

impl Drop for Holder<'_> {
    fn drop(&mut self) {}
}

impl<'a> Holder<'a> {
    pub fn opt(&self) -> Option<&i32> {
        self.0.first()
    }
}

pub fn make_holder(v: &Vec<i32>) -> Holder<'_> {
    Holder(v)
}

pub fn use_ref(_r: &i32) {}

pub struct Cred {
    pub bindings: Vec<i32>,
    pub additional: Vec<i32>,
}

impl Cred {
    pub fn host_bindings(&self) -> impl Iterator<Item = &i32> {
        self.bindings.iter()
    }
}

// Positive (Edition 2021): match guard `!guard(&v).check()`
pub fn match_guard_not_ok_2021(mut v: Vec<i32>, opt: Option<i32>) {
    match opt {
        Some(x) if !guard(&v).check() => v.push(x),
        _ => {}
    }
}

// Positive (Edition 2021): match guard with opaque `impl Iterator` + `.any`
pub fn match_guard_opaque_iter_ok_2021(mut cred: Cred, opt: Option<i32>) {
    match opt {
        Some(x) if !cred.host_bindings().any(|b| *b == x) => cred.additional.push(x),
        _ => {}
    }
}

// Positive (Edition 2021): `if !guard(&v).check() && { v.push(1); true }`
pub fn if_and_mut_ok_2021(mut v: Vec<i32>) {
    if !guard(&v).check() && { v.push(1); true } {
        v.push(2);
    }
}

// Positive (Edition 2021): standalone `||` operand temp scope
pub fn lazy_or_mut_ok_2021(mut v: Vec<i32>) -> bool {
    guard(&v).check() || { v.push(1); true }
}

// Negative control (Edition 2021): `if let` scrutinee temporary stays live through `then`
pub fn if_let_scrutinee_temp_bad_2021(mut v: Vec<i32>) {
    if let Some(r) = make_holder(&v).opt() {
        v.push(1);
        use_ref(r);
    }
}

// Negative control (Edition 2021): local guard inside `then` MUST still be rejected
pub fn if_let_local_guard_in_then_bad_2021(mut v: Vec<i32>, opt: Option<&i32>) {
    if let Some(r) = opt {
        let _g = guard(&v);
        v.push(*r);
    }
}

fn main() {}
"#;

        let check_crate = |crate_name: &str, ed_str: &str, source: &str, positives: &[&str], negatives: &[&str]| {
            use crate::guarded::format_scratch;
            let heap = blaze_own::testing::heap();
            let alloc = heap.alloc();
            let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
            let tc_path = format_scratch(alloc, format_args!("{home}/{}", blaze_paths::home::TOOLCHAIN));
            let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(tc_path.0.as_str().into())), "installed toolchain");
            let root_path = format_scratch(alloc, format_args!("/{crate_name}/src/main.rs"));
            let dir_path = format_scratch(alloc, format_args!("/{crate_name}/"));
            let files = [(root_path.0.as_str().into(), source.into())];
            let edition = crate::must_ok(edition::PackageEdition::of_manifest(ed_str), "valid edition");
            let user = UserCrate {
                name: crate_name,
                dir: dir_path.0.as_str(),
                root: root_path.0.as_str(),
                files: &files,
                edition,
                panic: blaze_build::Panic::Unwind,
            };
            let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
            let erased = blaze_own::Erased::new(&frame);
            let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
            let crates = inputs.crates();
            let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
            let sources = [SourceFile { path: "src/main.rs", text: source }];
            let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
            let bodies = world.bodies(alloc);
            let free = |name: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| {
                        let BodyRef::Free(key) = body else { return None };
                        (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                    })
                    .unwrap_or_else(|| panic!("missing fixture body {name}"))
            };

            for &name in positives {
                let (types, borrows) = world.check_borrows(free(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
            }
            for &name in negatives {
                let (types, bad) = world.check_borrows(free(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(bad.refused.is_none(), "{name} refused: {bad:?}");
                assert!(!bad.findings.is_empty(), "{name} must report borrow error: {bad:?}");
            }
        };

        check_crate(
            "branch_temps_2024",
            "2024",
            SOURCE_2024,
            &[
                "if_let_and_not_guard_ok",
                "if_let_and_not_opaque_iter_any_ok",
                "if_guard_and_let_ok",
                "match_guard_not_ok",
                "if_let_and_or_ok",
                "while_let_and_not_guard_ok",
                "if_let_and_try_ok",
                "if_let_and_deref_bool_ok",
                "lazy_and_mut_ok",
            ],
            &[
                "if_let_scrutinee_temp_bad",
                "if_let_scrutinee_drop_temp_bad",
                "if_let_local_guard_in_then_bad",
            ],
        );
        check_crate(
            "branch_temps_2021",
            "2021",
            SOURCE_2021,
            &[
                "match_guard_not_ok_2021",
                "match_guard_opaque_iter_ok_2021",
                "if_and_mut_ok_2021",
                "lazy_or_mut_ok_2021",
            ],
            &[
                "if_let_scrutinee_temp_bad_2021",
                "if_let_local_guard_in_then_bad_2021",
            ],
        );
    }
}

/// End-to-end `front2` + `blaze-borrow` + `blaze-flow::check` regression & soundness tests
/// for the workspace `CalleeValueUnknown` shapes:
/// 1. `scripts/src/bin/ambient/{heap,reach}.rs`: `|pick: fn(&(Vec<u32>, Vec<u32>)) -> &Vec<u32>|`
///    (shared `WrittenRegion::Late(0)` on input 0 & output), with a borrow-conflict negative.
/// 2. `crates/blaze-emit/src/opt/isel.rs`: `|make: fn(&mut Builder<Alloc<'static>, Full>, u32) -> u32|`
///    (`WrittenRegion::Static` on nested ADT lifetime), with a local-borrow negative.
/// 3. `crates/blaze-own/src/tests/shapes.rs`: `written(|put| write_with(&mut |s| put(s)))`
///    (unannotated closure param recovering `&mut dyn FnMut(&str)` from `written`'s `FnOnce` clause).
/// 4. `crates/blaze-ids/src/crc32c.rs`: `for (_name, path) in paths() { path(0, b"123"); }`
///    (desugared `for`-loop tracing `Iterator::next(&mut iter)` -> `IntoIterator::into_iter(paths())`).
#[cfg(test)]
mod callee_value_end_to_end_tests {
    use blaze_id::{ContentId, CrateItemKey};
    use blaze_scope::graph::Sysroot;
    use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
    use blaze_scope::task::Serial;
    use blaze_surface::Edition;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"#![no_core]

#[lang = "sized"]
pub trait Sized {}
#[lang = "copy"]
pub trait Copy {}
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "unsize"]
pub trait Unsize<T: ?Sized> {}
#[lang = "coerce_unsized"]
pub trait CoerceUnsized<T: ?Sized> {}
impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a mut U> for &'a mut T {}
impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'a T {}
#[lang = "fn_once"]
pub trait FnOnce<Args: Tuple> {
    #[lang = "fn_once_output"]
    type Output;
    extern "rust-call" fn call_once(self, args: Args) -> Self::Output;
}
#[lang = "fn_mut"]
pub trait FnMut<Args: Tuple>: FnOnce<Args> {
    extern "rust-call" fn call_mut(&mut self, args: Args) -> Self::Output;
}
#[lang = "fn"]
pub trait Fn<Args: Tuple>: FnMut<Args> {
    extern "rust-call" fn call(&self, args: Args) -> Self::Output;
}
#[lang = "tuple_trait"]
pub trait Tuple {}
#[lang = "Option"]
pub enum Option<T> {
    #[lang = "None"]
    None,
    #[lang = "Some"]
    Some(T),
}
pub trait Iterator {
    type Item;
    #[lang = "next"]
    fn next(&mut self) -> Option<Self::Item>;
}
pub trait IntoIterator {
    type Item;
    type IntoIter: Iterator<Item = Self::Item>;
    #[lang = "into_iter"]
    fn into_iter(self) -> Self::IntoIter;
}
pub struct List<T>(T);
pub struct ListIter<T>(Option<T>);
impl<T> Iterator for ListIter<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        Option::None
    }
}
impl<T> IntoIterator for List<T> {
    type Item = T;
    type IntoIter = ListIter<T>;
    fn into_iter(self) -> ListIter<T> {
        ListIter(Option::Some(self.0))
    }
}

struct Bag(u32);
struct Alloc<'a>(&'a u8);
struct Full;
struct Builder<A, M>(A, M);

fn tally(b: &Bag) -> u32 {
    b.0
}

fn mutate(b: &mut Bag) {
    b.0 = 9;
}

fn ambient_pick_ok(pair: &(Bag, Bag)) -> u32 {
    let totals = |pick: fn(&(Bag, Bag)) -> &Bag| -> u32 {
        tally(pick(pair))
    };
    totals(|p| &p.0)
}

fn ambient_pick_conflict_bad() -> u32 {
    let run = |pick: fn(&(Bag, Bag)) -> &Bag| -> u32 {
        let mut pair = (Bag(1), Bag(2));
        let r = pick(&pair);
        mutate(&mut pair.0);
        tally(r)
    };
    run(|p| &p.0)
}

fn isel_static_arg_ok(b: &mut Builder<Alloc<'static>, Full>) -> u32 {
    let run = |make: fn(&mut Builder<Alloc<'static>, Full>, u32) -> u32| -> u32 {
        make(b, 7)
    };
    run(|_b, v| v)
}

fn isel_static_arg_local_bad() -> u32 {
    let local = 5u8;
    let mut b = Builder(Alloc(&local), Full);
    let run = |make: fn(&mut Builder<Alloc<'static>, Full>, u32) -> u32| -> u32 {
        make(&mut b, 7)
    };
    run(|_b, v| v)
}

fn written(write: impl FnOnce(&mut dyn FnMut(&str))) {
    let _ = write;
}

fn write_with(sink: &mut dyn FnMut(&str)) {
    sink("ok");
}

fn shapes_written_ok() {
    written(|put| write_with(&mut |s| put(s)));
}

fn step_a(acc: u32, _bytes: &[u8]) -> u32 {
    acc
}

fn paths() -> List<(&'static str, fn(u32, &[u8]) -> u32)> {
    List(("a", step_a))
}

fn crc_for_loop_ok() -> u32 {
    let mut total = 0u32;
    for (_name, path) in paths() {
        total = path(total, b"123456789");
    }
    total
}
"#;

    struct OneFile<'a>(&'a str);
    impl<'a> SourceTexts<'a> for OneFile<'a> {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            (krate == 0 && path == "/cval/src/lib.rs").then_some(self.0)
        }
    }

    fn input() -> CrateInput<'static> {
        CrateInput {
            name: "cval",
            key: CrateItemKey(ContentId::of("callee_value_e2e_test", b"cval")),
            root: "/cval/src/lib.rs",
            shown_from: "/cval/",
            edition: Edition::E2024,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2024), proc_macro: false, entry: false },
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        }
    }

    #[test]
    fn independent_record_readers_replay_the_private_method_and_its_array_length() {
        use crate::front2::source::NamesSource;
        use crate::front2::tables::head_tests::{a, cells, world_of};
        use crate::front2::tables::recorder::{Recorder, RecorderOpts, TableRead};
        use crate::front2::tables::view::{Tables, TablesOpts};
        use crate::front2::heads::Want;
        // world_of gives its records the test process's lifetime. Only
        // immutable summaries survive the two independent worlds.
        static VIEWS: std::sync::OnceLock<super::MethodViews> = std::sync::OnceLock::new();
        let views = VIEWS.get_or_init(|| super::MethodViews::new(blaze_own::testing::heap().shared()));
        let worker = || {
            let (records, _, frame) = world_of("#![no_std]
                const WIDTH: usize = 1;
                pub struct Pair { a: u32, b: u32 }
                impl Pair { fn leaf(&self) -> u32 {
                    let _row: [u32; WIDTH] = [0];
                    self.b
                } }");
            records.share_method_views(views);
            let mut world = crate::must_ok(ProjectWorld::from_records(records, frame, &[0, 1], a()), "front");
            let (lib, key) = crate::must_some(cells(records).iter().find_map(|&w| {
                if let Want::MemberFn(lib, key) = w { Some((lib, key)) } else { None }
            }), "leaf");
            let mut member = None;
            assert!(records.each_member(lib, &mut |m| {
                if m.name == Some("leaf") { member = Some(m.key); }
            }));
            let mut width = None;
            assert!(records.each_item(crate::must_some(records.crate_of(lib), "app"), &mut |item, _| {
                if records.name_of(item) == Some("WIDTH") { width = Some(item); }
            }));
            let keys = &mut world.front.keys;
            crate::must_ok(world.store.ensure(records, keys, Want::Impl(lib)), "impl");
            crate::must_ok(world.store.ensure(records, keys, Want::MemberFn(lib, key)), "method");
            let receiver = crate::must_ok(super::inferable_receiver(records, &world.store, key), "receiver eligibility");
            let method = crate::must_some(receiver, "private receiver");
            let reads = Recorder::new(RecorderOpts { alloc: a() });
            let names = Tables::new(TablesOpts { records, impls: None, lang_crates: &[0, 1], reads: &reads });
            let mut consts = crate::front2::consts::Consts::new_in(a());
            let prepared = crate::must_some(world.store.prepared, "prepared macros");
            let mut buckets = None;
            let mut r = super::Records {
                names, keys, index: &world.front.index, store: &mut world.store, buckets: &mut buckets,
                order: crate::front2::check::BuildOrder::AsAsked, consts: Some((&mut consts, prepared)),
            };
            let summary = crate::must_ok(super::method_summary(&mut r, method, a()), "view");
            assert!(!summary.direct.is_whole());
            let inputs = crate::must_ok(reads.finish(), "recorded inputs");
            assert!(inputs.contains(&TableRead::Text { key: crate::must_some(member, "leaf text") }));
            assert!(inputs.contains(&TableRead::Text { key: crate::must_some(width, "array length text") }));
            (summary, inputs)
        };
        let (cold, first) = worker();
        let (warm, second) = worker();
        assert!(blaze_own::Arc::ptr_eq(&cold, &warm));
        assert_eq!(first.as_slice(), second.as_slice());
    }

    #[test]
    fn private_receiver_after_effect_check_preserves_borrows() {
        use super::opaque_output_free_regions_tests::with_single_file_world;
        const APP: &str = r#"
use std::sync::{Arc, atomic::{AtomicBool, Ordering}};
struct Cancel { set: AtomicBool }
struct LocalCancel(Arc<Cancel>);
impl LocalCancel {
    fn arc(&self) -> &Arc<Cancel> { &self.0 }
}
struct Cx { cancel: Option<LocalCancel>, span: &'static str }
impl Cx {
    fn cancellation(&self) -> &Arc<Cancel> {
        match &self.cancel {
            Some(cancel) => cancel.arc(),
            None => panic!("cancelled outside a scope: {}", self.span),
        }
    }
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn cancel(&self) {
        self.cancellation().set.store(true, Ordering::Release);
    }
    fn conflict(&mut self) {
        let held = self.cancellation();
        self.cancel = None;
        held.set.store(true, Ordering::Release);
    }
}
fn main() {}
"#;
        with_single_file_world("receiver", "/receiver/", "/receiver/src/main.rs", APP, |names, world, alloc| {
            let bodies = world.bodies(alloc);
            let member = |method: &str| crate::must_some(bodies.iter().find_map(|&(body, _)| {
                let BodyRef::Member { name, .. } = body else { return None };
                (name == method).then_some(body)
            }), "method");
            let cancel = member("cancel");
            let BodyRef::Member { container, .. } = cancel else { unreachable!() };
            world.store.stretch_facts_crate = Some(crate::must_some(names.crate_of(container), "fixture crate"));
            world.store.stretch_facts = Some(blaze_typeck::infer::FactCache::new_in(alloc));
            let effects = world.check_then(cancel, super::Stalls::Decide, alloc, |_, _, _| {});
            assert!(effects.is_clean(), "{effects:?}");
            let key = crate::must_some(world.body_key(member("cancellation")), "callee");
            let digest = crate::must_some(world.store.reads.get(key), "effect check must visit cancellation");
            assert_eq!(world.store.method_views.checks, 0);
            let (types, borrows) = world.check_borrows(cancel, alloc);
            assert!(types.is_clean(), "{types:?}");
            assert!(borrows.is_clean(), "{borrows:?}");
            assert_eq!(world.store.reads.get(key), Some(digest));
            assert!(world.store.method_views.checks > 0);
            assert!(world.store.stretch_facts.is_some());
            let (types, bad) = world.check_borrows(member("conflict"), alloc);
            assert!(types.is_clean(), "{types:?}");
            assert!(bad.refused.is_none() && !bad.findings.is_empty(), "{bad:?}");
        });
    }

    #[test]
    fn reordered_receiver_inherits_its_formal_view() {
        let source = r#"#![no_core]
#[lang = "pointee_sized"] pub trait PointeeSized {}
#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang = "sized"] pub trait Sized: MetaSized {}
#[lang = "legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
impl<T: PointeeSized> LegacyReceiver for &T {}
pub struct Pair { a: u32, b: u32 }
fn read(enabled: bool, value: &Pair.{b}) -> u32 { if enabled { value.b } else { 0 } }
impl Pair {
    fn relay(&self) -> u32 { read(value: self, enabled: true) }
}
fn inferred(p: &Pair) -> u32 { p.relay() }
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let edition = edition::BlazeEdition::Blaze2026_11;
        let mut krate = input();
        krate.implicit = Implicit { std: StdIs::Bstd(edition), prelude: Prelude::Blaze(edition), proc_macro: false, entry: false };
        let names = crate::must_ok(resolve_crates(&[krate], Sysroot::default(), &OneFile(source), &Serial, erased.bump()), "resolve");
        let sources = [SourceFile { path: "src/lib.rs", text: source }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let inferred = bodies.iter().find_map(|&(body, _)| {
            let BodyRef::Free(key) = body else { return None };
            (names.item_text(key)?.name == Some("inferred")).then_some(body)
        });
        let verdict = world.check_then(crate::must_some(inferred, "private view caller"), super::Stalls::Decide, alloc, |r, lowered, done| {
            let callee = crate::must_some(done.callees.column::<1>().first(), "relay").0;
            let mut views = super::Covariant::new(super::Vec::new(), alloc);
            with alloc = alloc {
                crate::must_ok(super::gather_callee_param_views(r, lowered.owner, &[callee], &mut views), "receiver view");
            }
            let &(key, param, view) = crate::must_some(views.as_slice().first(), "partial receiver view");
            assert_eq!((key, param), (callee, 0));
            assert!(view.readable.contains(1) && !view.readable.contains(0));
        });
        assert!(verdict.is_clean(), "{verdict:?}");
    }

    #[test]
    fn twenty_callers_read_declared_views_and_share_private_receiver_checks() {
        use core::fmt::Write;
        let alloc = blaze_own::testing::heap().alloc();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let mut source = String::from(r#"#![no_core]
#[lang = "pointee_sized"] pub trait PointeeSized {}
#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang = "sized"] pub trait Sized: MetaSized {}
#[lang = "legacy_receiver"] pub trait LegacyReceiver: PointeeSized {}
impl<T: PointeeSized> LegacyReceiver for &T {}
pub struct Pair { a: u32, b: u32 }
fn declared(p: &Pair.{a}) -> u32 { p.a }
impl Pair {
    fn leaf(&self) -> u32 { self.b }
    fn relay(&self) -> u32 { self.leaf() }
}
fn inferred(p: &Pair) -> u32 { p.relay() }
"#);
        for i in 0..20 {
            crate::must_ok(writeln!(source, "fn caller{i}(p: &Pair) -> u32 {{ declared(p) }}"), "write caller");
        }
        let names = crate::must_ok(resolve_crates(&[input()], Sysroot::default(), &OneFile(&source), &Serial, erased.bump()), "resolve");
        let sources = [SourceFile { path: "src/lib.rs", text: &source }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let mut callers = 0;
        let mut inferred = None;
        for &(body, _) in bodies.iter() {
            let BodyRef::Free(key) = body else { continue };
            let Some(name) = names.item_text(key).and_then(|t| t.name) else { continue };
            if name == "inferred" { inferred = Some(body); }
            if !name.starts_with("caller") { continue; }
            let verdict = world.check_then(body, super::Stalls::Decide, alloc, |r, lowered, done| {
                let callee = done.callees.column::<1>()[0];
                let expected = crate::must_some(r.store.fns.get(&callee), "callee head").param_views[0];
                let mut views = super::Covariant::new(super::Vec::new(), alloc);
                with alloc = alloc { crate::must_ok(super::gather_callee_param_views(r, lowered.owner, &[callee.0], &mut views), "gather callee parameter views"); }
                assert_eq!(views.as_slice(), &[(callee.0, expected.0, expected.1)]);
                assert!(r.store.reads.get(callee).is_none());
                callers += 1;
            });
            assert!(verdict.is_clean(), "{name}: {verdict:?}");
        }
        assert_eq!(callers, 20);
        assert_eq!(world.store.method_views.checks, 0);
        let verdict = world.check_then(crate::must_some(inferred, "private view caller"), super::Stalls::Decide, alloc, |r, lowered, done| {
            let items = [done.callees.column::<1>()[0].0];
            let mut expected = super::Covariant::new(super::Vec::new(), alloc);
            crate::must_ok(super::view_infer::gather_callee_param_views(r, lowered.owner, &items, &mut expected, alloc), "receiver oracle");
            assert_eq!(expected.len(), 1);
            for _ in 0..20 {
                let mut views = super::Covariant::new(super::Vec::new(), alloc);
                with alloc = alloc { crate::must_ok(super::gather_callee_param_views(r, lowered.owner, &items, &mut views), "gather callee parameter views"); }
                assert_eq!(views.as_slice(), expected.as_slice());
            }
        });
        assert!(verdict.is_clean(), "{verdict:?}");
        assert_eq!(world.store.method_views.checks, 2, "relay and leaf once each");
    }

    #[test]
    fn callee_value_workspace_patterns_end_to_end() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let names = crate::must_ok(resolve_crates(&[input()], Sysroot::default(), &OneFile(SOURCE), &Serial, erased.bump()), "resolve");
        let sources = [SourceFile { path: "src/lib.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let item = |fn_name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(fn_name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture fn {fn_name}"))
        };

        for name in ["ambient_pick_ok", "isel_static_arg_ok", "shapes_written_ok", "crc_for_loop_ok"] {
            let (types, borrows) = world.check_borrows(item(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        for bad in ["ambient_pick_conflict_bad", "isel_static_arg_local_bad"] {
            let (types, borrows) = world.check_borrows(item(bad), alloc);
            assert!(types.is_clean(), "{bad} types: {types:?}");
            assert!(borrows.refused.is_none(), "{bad} must not refuse: {borrows:?}");
            assert!(!borrows.findings.is_empty(), "{bad} must report a borrow/lifetime error: {borrows:?}");
        }
    }
}

/// RFC 1156 ("Default trait object lifetimes"): parameterized `Self: 'a` superbounds (direct,
/// `where Self: 'a`, and transitive through supertraits) decide `dyn Trait<'a>`'s default object
/// lifetime instead of falling back to `'static` (bare) or the enclosing reference lifetime.
#[cfg(test)]
mod rfc1156_dyn_lifetime_default_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::borrows::BorrowRefused;
    use crate::front2::head_record::Unlaid;
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
#![feature(trait_alias)]

trait AnyLt<'a>: 'a {
    fn tag(&self) -> u8;
}

impl<'a> dyn AnyLt<'a> {
    fn downcast_ref(&self) -> &() {
        &()
    }
    fn as_lt(&self) -> &'a () {
        &()
    }
}

struct S<'a, 'e> {
    extra: &'a dyn AnyLt<'e>,
}

fn pos1_downcast<'a, 'e>(s: &S<'a, 'e>) -> &'a () {
    s.extra.downcast_ref()
}

fn pos1_as_lt<'a, 'e>(s: &S<'a, 'e>) -> &'e () {
    s.extra.as_lt()
}

trait Sub<'x>: AnyLt<'x> {}
impl<'x> dyn Sub<'x> {
    fn probe(&self) -> &'x () {
        &()
    }
}

fn pos2_sub<'a, 'x>(s: &'a dyn Sub<'x>) -> &'x () {
    s.probe()
}

trait Mid<'x, 'y>: AnyLt<'y> {}
trait Leaf<'z>: Mid<'static, 'z> {}
impl<'z> dyn Leaf<'z> {
    fn leaf_probe(&self) -> &'z () {
        &()
    }
}

fn pos2_leaf<'a, 'z>(s: &'a dyn Leaf<'z>) -> &'z () {
    s.leaf_probe()
}

trait WhereLt<'a>
where
    Self: 'a,
{
    fn ping(&self) -> u8;
}

impl<'a> dyn WhereLt<'a> {
    fn check(&self) -> &'a () {
        &()
    }
}

fn pos3_where_self<'a, 'e>(x: &'a dyn WhereLt<'e>) -> &'e () {
    x.check()
}

trait A<'a>: 'a {}
trait B<'a>: 'a {}
trait BothSame<'a>: A<'a> + B<'a> + 'a {}
impl<'a> dyn BothSame<'a> {
    fn ok(&self) -> &'a () {
        &()
    }
}

fn pos4_same_bound<'a, 'e>(x: &'a dyn BothSame<'e>) -> &'e () {
    x.ok()
}

fn pos4_explicit_static<'a>(x: &'a (dyn A<'static> + 'static)) -> &'static () {
    let _ = x;
    &()
}

trait Plain<'a> {}
impl<'a> dyn Plain<'a> {
    fn f(&self) {}
}

fn neg1_plain_requires_static<'a, 'b>(x: &'b dyn Plain<'a>) {
    x.f();
}

trait Two<'a, 'b>: 'a + 'b {}

fn neg2_ambiguous<'a, 'b>(x: &'a dyn Two<'a, 'b>) {
    let _ = x;
}

fn pos5_two_explicit<'a, 'b>(x: &'a (dyn Two<'a, 'b> + 'static)) {
    let _ = x;
}

trait TwoTrans<'a, 'b>: A<'a> + B<'b> {}

fn neg3_transitive_ambiguous<'a, 'b>(x: &'a dyn TwoTrans<'a, 'b>) {
    let _ = x;
}

// Positive 6: Per the Rust Reference, any derived `'static` bound takes precedence over other
// lifetime bounds regardless of order (including absorbing otherwise-ambiguous supertrait bounds).
trait StaticAndLt<'a>: 'static + 'a {}
trait LtAndStatic<'a>: 'a + 'static {}
trait StaticSuper: 'static {}
trait StaticSub<'a, 'b>: A<'a> + B<'b> + 'static {}
trait TransStaticLast<'a, 'b>: A<'a> + B<'b> + StaticSuper {}

fn take_static_and_lt<'a, 'r>(_: &'r (dyn StaticAndLt<'a> + 'static)) {}
fn take_lt_and_static<'a, 'r>(_: &'r (dyn LtAndStatic<'a> + 'static)) {}
fn take_static_sub<'a, 'b, 'r>(_: &'r (dyn StaticSub<'a, 'b> + 'static)) {}
fn take_trans_static_last<'a, 'b, 'r>(_: &'r (dyn TransStaticLast<'a, 'b> + 'static)) {}

fn pos6_static_precedence<'a, 'b, 'r>(
    x: &'r dyn StaticAndLt<'a>,
    y: &'r dyn LtAndStatic<'a>,
    z: &'r dyn StaticSub<'a, 'b>,
    w: &'r dyn TransStaticLast<'a, 'b>,
) {
    take_static_and_lt(x);
    take_lt_and_static(y);
    take_static_sub(z);
    take_trans_static_last(w);
}

// Positive 7: Parameterized trait aliases (direct, swapped params, and chained) preserve lifetime
// substitutions through supertraits.
trait AliasLt<'a> = AnyLt<'a>;
trait SubAlias<'e>: AliasLt<'e> {}
impl<'e> dyn SubAlias<'e> {
    fn alias_probe(&self) -> &'e () {
        &()
    }
}

trait Flip<'x, 'y> = AnyLt<'y>;
trait SubFlip<'a, 'b>: Flip<'a, 'b> {}
impl<'a, 'b> dyn SubFlip<'a, 'b> {
    fn flip_probe(&self) -> &'b () {
        &()
    }
}

trait Chained<'z> = Flip<'static, 'z>;
trait SubChained<'e>: Chained<'e> {}
impl<'e> dyn SubChained<'e> {
    fn chained_probe(&self) -> &'e () {
        &()
    }
}

fn pos7_trait_alias<'a, 'e>(x: &'a dyn SubAlias<'e>) -> &'e () {
    x.alias_probe()
}

fn pos7_trait_alias_flip<'r, 'a, 'b>(x: &'r dyn SubFlip<'a, 'b>) -> &'b () {
    x.flip_probe()
}

fn pos7_trait_alias_chained<'r, 'e>(x: &'r dyn SubChained<'e>) -> &'e () {
    x.chained_probe()
}

// Positive 8: Direct trait alias as the object bound (`&'r dyn AliasLt<'e>`, `&'r dyn Flip<'a, 'b>`,
// `impl<'a> dyn AliasLt<'a>`).
impl<'a> dyn AliasLt<'a> {
    fn direct_alias_method(&self) -> &'a () {
        &()
    }
}

fn pos8_direct_alias<'r, 'e>(x: &'r dyn AliasLt<'e>) -> &'e () {
    let _ = x.as_lt();
    x.direct_alias_method()
}

fn pos8_direct_flip<'r, 'a, 'b>(x: &'r dyn Flip<'a, 'b>) -> &'b () {
    x.as_lt()
}

fn main() {}
"#;

    #[test]
    fn rfc1156_default_trait_object_lifetimes_soundness() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let shelf = std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(shelf)), "installed toolchain");
        let files = [("/rfc1156_dyn/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate {
            name: "rfc1156_dyn",
            dir: "/rfc1156_dyn/",
            root: "/rfc1156_dyn/src/main.rs",
            files: &files,
            edition,
            panic: blaze_build::Panic::Unwind,
        };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let free = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };

        for name in [
            "pos1_downcast",
            "pos1_as_lt",
            "pos2_sub",
            "pos2_leaf",
            "pos3_where_self",
            "pos4_same_bound",
            "pos4_explicit_static",
            "pos5_two_explicit",
            "pos6_static_precedence",
            "pos7_trait_alias",
            "pos7_trait_alias_flip",
            "pos7_trait_alias_chained",
            "pos8_direct_alias",
            "pos8_direct_flip",
        ] {
            let (types, borrows) = world.check_borrows(free(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }

        // Negative 1: `Plain<'a>` has no `: 'a` bound, so `impl<'a> dyn Plain<'a>` still defaults
        // to `+ 'static` and `x: &'b dyn Plain<'a>` fails with a lifetime/borrow error.
        let (types, bad) = world.check_borrows(free("neg1_plain_requires_static"), alloc);
        assert!(types.is_clean(), "neg1_plain_requires_static types: {types:?}");
        assert!(bad.refused.is_none(), "neg1_plain_requires_static refused: {bad:?}");
        assert!(!bad.findings.is_empty(), "neg1_plain_requires_static must fail borrowck: {bad:?}");

        // Negative 2 & 3: multiple distinct `Self: 'a + 'b` bounds without an explicit object
        // lifetime are refused as `Unlaid::ObjectDefault` (ambiguous object lifetime default).
        for name in ["neg2_ambiguous", "neg3_transitive_ambiguous"] {
            let (types, bad) = world.check_borrows(free(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(
                matches!(bad.refused, Some(BorrowRefused::RegionsUnread { unlaid: Some(Unlaid::ObjectDefault), .. })),
                "{name} must refuse with Unlaid::ObjectDefault, got: {bad:?}"
            );
        }
    }
}

/// A body whose output is an opaque type relates its returned value's FREE regions into the
/// opaque's (blaze-borrow lower/mod.rs `signature`, `outlives_slots`), never a `dyn`'s predicate
/// slots, which hold the object's own `for<..>` regions. The real case is blaze-manifest
/// native.rs `NativeInputs::granted` (blaze's self-check: "a lifetime must outlive another and
/// the signature does not say so" at the body, with or without `where 'a: 's`).
#[cfg(test)]
mod opaque_output_free_regions_tests {
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;
    use blaze_own::Alloc;
    use blaze_own::cap::String;

    struct ShowBuffer<'s, 'a>(&'s mut String, Alloc<'a>);

    impl core::fmt::Write for ShowBuffer<'_, '_> {
        fn write_str(&mut self, text: &str) -> core::fmt::Result {
            with alloc = self.1 {
                self.0.push_str(text);
            }
            Ok(())
        }
    }

    const SOURCE: &str = r#"
extern crate alloc;
use alloc::vec::Vec;

pub struct S<'a>(Vec<&'a str>);

pub struct Input<'a> {
    pub name: &'a str,
}

impl<'a> Input<'a> {
    pub fn granted(&self, package: &str, on: impl Fn(&str) -> bool) -> bool {
        on(package) && !self.name.is_empty()
    }
}

pub struct Inputs<'a> {
    pub inputs: Vec<Input<'a>>,
}

impl<'a> S<'a> {
    // The brief's reduction: no closure, no `dyn` (control for the cause: clean before too).
    pub fn plain_iter<'s>(&'s self) -> impl Iterator<Item = &'s &'a str> + 's {
        self.0.iter()
    }

    // A closure capturing a `&'s dyn Fn(&str) -> bool` and calling through it.
    pub fn dyn_capture_iter<'s>(&'s self, on: &'s dyn Fn(&str) -> bool) -> impl Iterator<Item = &'s &'a str> + 's {
        self.0.iter().filter(move |x| on(x))
    }

    // The `dyn` itself returned in the opaque after a call through it.
    pub fn dyn_returned<'s>(&'s self, on: &'s dyn Fn(&str) -> bool) -> impl Fn(&str) -> bool + 's {
        let _ = on("x");
        on
    }

    // NEGATIVE: the hidden type holds `'s` (the slice iterator), the opaque promises `'static`.
    pub fn static_bound_bad<'s>(&'s self) -> impl Iterator<Item = &'s &'a str> + 'static {
        self.0.iter()
    }

    // NEGATIVE: nested opaque inside `Result` promising `'static` over `'s`.
    pub fn nested_static_bound_bad<'s>(&'s self) -> Result<impl Iterator<Item = &'s &'a str> + 'static, u8> {
        Ok(self.0.iter())
    }

    // NEGATIVE: opaque promises `+ 'b` without `'s: 'b`.
    pub fn other_lt_bound_bad<'s, 'b>(&'s self) -> impl Iterator<Item = &'s &'a str> + 'b {
        self.0.iter()
    }

    // NEGATIVE: return-position `impl Future + 'static` capturing `&'s self`.
    pub fn future_static_bound_bad<'s>(&'s self) -> impl core::future::Future<Output = usize> + 'static {
        async move { self.0.len() }
    }

    // NEGATIVE: the hidden type names `'o`, which the opaque does not capture (`use<..>`).
    pub fn uncaptured_bad<'s, 'o>(&'s self, o: &'o u8) -> impl Sized + use<'s, 'a> {
        let _ = self;
        o
    }
}

impl<'a> Inputs<'a> {
    // blaze-manifest native.rs `NativeInputs::granted`, as written there (explicit `'a: 's`).
    pub fn granted_where<'s>(&'s self, package: &'s str, on: &'s dyn Fn(&str) -> bool) -> impl Iterator<Item = &'s Input<'a>> + 's
    where
        'a: 's,
    {
        self.inputs.iter().filter(move |input| input.granted(package, on))
    }

    // The same without the `where` (implied by `&'s Inputs<'a>`).
    pub fn granted_implied<'s>(&'s self, package: &'s str, on: &'s dyn Fn(&str) -> bool) -> impl Iterator<Item = &'s Input<'a>> + 's {
        self.inputs.iter().filter(move |input| input.granted(package, on))
    }
}

fn main() {}
"#;

    pub(super) fn with_single_file_world<F>(name: &'static str, dir: &'static str, root: &'static str, source: &'static str, f: F)
    where
        F: for<'n> FnOnce(&'n crate::front2::Names<'n>, &mut ProjectWorld<'n>, blaze_own::Alloc<'static>),
    {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let shelf = std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(shelf)), "installed toolchain");
        let files = [(root.to_string(), source.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name, dir, root, files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: source }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        f(&names, &mut world, alloc);
    }

    #[test]
    fn an_opaque_output_relates_free_regions_only() {
        with_single_file_world("opaque_free", "/opaque_free/", "/opaque_free/src/main.rs", SOURCE, |_names, world, alloc| {
            let bodies = world.bodies(alloc);
            let member = |method: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| {
                        let BodyRef::Member { name, .. } = body else { return None };
                        (name == method).then_some(body)
                    })
                    .unwrap_or_else(|| panic!("missing fixture method {method}"))
            };
            // Positives: Rust accepts each. A failure prints the flows the check ran over (which
            // origin pair it could not prove: the deciding output if the cause is another).
            for name in ["plain_iter", "dyn_capture_iter", "dyn_returned", "granted_where", "granted_implied"] {
                let mut shown = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
                let (types, borrows) = world.check_borrows_shown(member(name), &mut ShowBuffer(&mut shown.0, alloc), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(borrows.is_clean(), "{name} borrows: {borrows:?}\n{}", shown.0.as_str());
            }
            // Negatives: rustc rejects each (`+ 'static` / `+ 'b` over a `'s` hidden type or future; E0700 for `'o`).
            for name in [
                "static_bound_bad",
                "nested_static_bound_bad",
                "other_lt_bound_bad",
                "future_static_bound_bad",
                "uncaptured_bad",
            ] {
                let (types, bad) = world.check_borrows(member(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(bad.refused.is_none(), "{name} refused: {bad:?}");
                assert!(!bad.findings.is_empty(), "{name} must report a lifetime error: {bad:?}");
            }
        });
    }
}

#[cfg(test)]
#[test]
fn ghost_snapshots_do_not_move_runtime_inputs() {
    use super::project::BodyRef;
    use opaque_output_free_regions_tests::with_single_file_world;

    const SOURCE: &str = r#"#![feature(blaze_verify)]
pub struct Value(pub u32);
pub fn snapshot(v: Value) -> Value {
    ghost let saved = v;
    proof { let seen = saved; }
    ghost { let also_seen = v; }
    v
}
pub fn moved(v: Value) -> Value {
    let saved = v;
    v
}
fn main() {}
"#;
    with_single_file_world("snapshot", "/snapshot/", "/snapshot/src/main.rs", SOURCE, |names, world, alloc| {
        let bodies = world.bodies(alloc);
        let item = |name: &str| {
            bodies.iter().find_map(|&(body, _)| {
                let BodyRef::Free(key) = body else { return None };
                (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
            }).unwrap_or_else(|| panic!("missing fixture fn {name}"))
        };
        let (types, borrows) = world.check_borrows(item("snapshot"), alloc);
        assert!(types.is_clean(), "{types:?}");
        assert!(borrows.is_clean(), "{borrows:?}");
        let record = crate::must_ok(crate::must_some(types.typed, "published snapshot"), "encoded snapshot");
        let checked = crate::must_ok(tc::checked_record::decode(&record, alloc), "executable snapshot");
        assert_eq!(checked.local_ty.len(), 1, "only the input survives");
        let (types, borrows) = crate::must_some(world.check_borrows_from_checked(item("snapshot"), &checked, alloc),
            "replay the projected record");
        assert!(types.is_clean(), "{types:?}");
        assert!(borrows.is_clean(), "{borrows:?}");

        let (types, moved) = world.check_borrows(item("moved"), alloc);
        assert!(types.is_clean(), "{types:?}");
        assert!(moved.refused.is_none() && !moved.findings.is_empty(), "{moved:?}");
    });
}

#[cfg(test)]
#[test]
fn write_lifetime_arguments_follow_the_enum_declaration() {
    use super::head_record::Unlaid;
    use super::project::BodyRef;
    use opaque_output_free_regions_tests::with_single_file_world;

    const SOURCE: &str = r#"
pub struct SegmentRef(pub u8);
pub enum Write {
    Segment { at: SegmentRef, bytes: Vec<u8> },
    Root { bytes: Vec<u8> },
}
pub fn bytes_of<'b>(write: &'b Write) -> &'b [u8] {
    match write {
        Write::Segment { bytes, .. } | Write::Root { bytes } => bytes.as_slice(),
    }
}
pub fn segment<'b>(writes: &'b [Write], one: &SegmentRef) -> Option<&'b [u8]> {
    writes.iter().find_map(|write| match write {
        Write::Segment { at, bytes } if at.0 == one.0 => Some(bytes.as_slice()),
        Write::Segment { .. } | Write::Root { .. } => None,
    })
}
pub fn same_writes<'b>(writes: &'b [Write], one: &SegmentRef) -> Option<&'b [u8]> {
    segment(writes, one)
}
pub struct Borrowed<'a>(pub &'a [u8]);
pub fn borrowed<'b>(write: &'b Borrowed<'_>) -> &'b [u8] { write.0 }
pub fn escape<'b>(writes: &[Write], one: &'b SegmentRef) -> Option<&'b [u8]> {
    segment(writes, one)
}
pub fn stale<'b>(write: &'b Write<'_>) -> &'b [u8] { bytes_of(write) }
fn main() {}
"#;
    with_single_file_world("write_args", "/write_args/", "/write_args/src/main.rs", SOURCE, |names, world, alloc| {
        let bodies = world.bodies(alloc);
        let item = |name: &str| {
            bodies.iter().find_map(|&(body, _)| {
                let BodyRef::Free(key) = body else { return None };
                (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
            }).unwrap_or_else(|| panic!("missing fixture fn {name}"))
        };
        for name in ["bytes_of", "segment", "same_writes", "borrowed"] {
            let (types, borrows) = world.check_borrows(item(name), alloc);
            assert!(types.is_clean(), "{name} types: {types:?}");
            assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
        }
        let (types, bad) = world.check_borrows(item("escape"), alloc);
        assert!(types.is_clean(), "{types:?}");
        assert!(bad.refused.is_none() && !bad.findings.is_empty(), "the result borrows writes, not one: {bad:?}");
        let (_, stale) = world.check_borrows(item("stale"), alloc);
        assert!(matches!(stale.refused, Some(BorrowRefused::RegionsUnread { unlaid: Some(Unlaid::LifetimeArgs), .. })), "{stale:?}");
    });
}

#[cfg(test)]
mod verified_bound_soundness_tests {
    use super::opaque_output_free_regions_tests::with_single_file_world;
    use crate::front2::project::BodyRef;

    const SOURCE: &str = r#"
use core::fmt;
use core::marker::PhantomData;

mod sealed {
    pub trait Sealed {}
}

pub unsafe trait Record: Copy + 'static {}

pub trait Offset: Record + Copy + Eq + fmt::Debug + sealed::Sealed {
    type Len: Record + Copy + Eq + fmt::Debug;
}

impl sealed::Sealed for i32 {}
unsafe impl Record for i32 {}
unsafe impl Record for u32 {}
impl Offset for i32 {
    type Len = u32;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Rel<T, O: Offset = i32> {
    pub offset: O,
    of: PhantomData<fn() -> T>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Slice<T, O: Offset = i32> {
    pub offset: O,
    pub len: O::Len,
    of: PhantomData<fn() -> T>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct Text<O: Offset = i32> {
    pub bytes: Slice<u8, O>,
}

impl<O: Offset> Text<O> {
    pub fn between_as(s: Result<Slice<u8, O>, u8>) -> Result<Text<O>, u8> {
        s.map(|bytes| Text { bytes })
    }
}

pub fn copy_text_ok<O: Offset>(t: Text<O>) -> (Text<O>, Text<O>) {
    (t, t)
}

pub fn copy_slice_ok<O: Offset>(s: Slice<u8, O>) -> (Slice<u8, O>, Slice<u8, O>) {
    (s, s)
}

pub struct NonCopy(u8);

pub trait NonCopyAssocOffset: Copy {
    type Len;
}

pub struct NonCopyAssocSlice<O: NonCopyAssocOffset> {
    pub offset: O,
    pub len: O::Len,
}

impl<O: NonCopyAssocOffset> Clone for NonCopyAssocSlice<O>
where
    O::Len: Clone,
{
    fn clone(&self) -> Self {
        Self { offset: self.offset, len: self.len.clone() }
    }
}

impl<O: NonCopyAssocOffset> Copy for NonCopyAssocSlice<O> where O::Len: Copy {}

pub fn copy_slice_non_copy_bad<O: Offset>(s: Slice<NonCopy, O>) -> (Slice<NonCopy, O>, Slice<NonCopy, O>) {
    (s, s)
}

pub fn copy_generic_t_bad<T, O: Offset>(s: Slice<T, O>) -> (Slice<T, O>, Slice<T, O>) {
    (s, s)
}

// NEGATIVE: `NonCopyAssocOffset::Len` has NO `Copy` bound, so copying `NonCopyAssocSlice<O>`
// MUST still fail with a move error (never silently accept).
pub fn copy_non_copy_assoc_bad<O: NonCopyAssocOffset>(s: NonCopyAssocSlice<O>) -> (NonCopyAssocSlice<O>, NonCopyAssocSlice<O>) {
    (s, s)
}

fn main() {}
"#;

    #[test]
    fn verified_text_and_between_as_do_not_refuse_bound() {
        with_single_file_world("verified_bound", "/verified_bound/", "/verified_bound/src/main.rs", SOURCE, |names, world, alloc| {
            let bodies = world.bodies(alloc);
            let free = |name: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| {
                        let BodyRef::Free(key) = body else { return None };
                        (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                    })
                    .unwrap_or_else(|| panic!("missing fixture body {name}"))
            };
            let member = |method: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| {
                        let BodyRef::Member { name, .. } = body else { return None };
                        (name == method).then_some(body)
                    })
                    .unwrap_or_else(|| panic!("missing fixture method {method}"))
            };

            for body in [member("between_as"), free("copy_text_ok"), free("copy_slice_ok")] {
                let (types, borrows) = world.check_borrows(body, alloc);
                assert!(types.is_clean(), "{body:?} types: {types:?}");
                assert!(borrows.is_clean(), "{body:?} borrows: {borrows:?}");
            }

            // Negative controls: `#[derive(Copy)]` on `Slice<T, O>` requires `T: Copy`, and an
            // associated type without a `Copy` bound (`NonCopyAssocOffset::Len`) is NOT `Copy`!
            for name in ["copy_slice_non_copy_bad", "copy_generic_t_bad", "copy_non_copy_assoc_bad"] {
                let (types, bad) = world.check_borrows(free(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(bad.refused.is_none(), "{name} refused: {bad:?}");
                assert!(!bad.findings.is_empty(), "{name} must report move error: {bad:?}");
            }
        });
    }
}

/// Regression tests for Top-100 stragglers fixed in Wave 19C:
/// 1. `miniz_oxide@0.9.1` (`src/deflate/core.rs:654`): `match *self { Variant(ref mut cb) if ... }`
///    fake shallow guard borrow must not conflict with `ref mut` pattern borrows, while still
///    rejecting guard writes to `*self` and real discriminant matches while mutably borrowed.
/// 2. `typenum@1.20.1` (`src/uint.rs:1591`): `where UInt<Ui, Bi>: Copy` and supertrait bounds
///    `where UInt<Ui, Bi>: Unsigned` (where `Unsigned: Copy`) must make `*i` copyable without
///    unsoundly making unrelated `UInt<Un, Bn>` or `UInt<NonCopy, u8>` copyable.
#[cfg(test)]
mod top100_w19c_borrows_tests {
    use super::opaque_output_free_regions_tests::with_single_file_world;
    use crate::front2::project::BodyRef;

    const SOURCE: &str = r#"
pub struct CallbackBuf<'a> {
    pub out_buf: &'a mut [u8],
}

pub enum CallbackOut<'a> {
    None,
    Buf(CallbackBuf<'a>),
}

// POSITIVE 1 (`miniz_oxide` exact shape): `ref mut cb` in match arm with guard reading `cb`.
pub fn miniz_ref_mut_guard_ok<'a, 'b>(
    out: &'b mut CallbackOut<'a>,
    local_buf: &'b mut [u8],
    ofs: usize,
) -> &'b mut [u8] {
    match *out {
        CallbackOut::Buf(ref mut cb) if cb.out_buf.len() >= ofs + 16 => {
            &mut cb.out_buf[ofs..ofs + 16]
        }
        _ => &mut local_buf[..16],
    }
}

// POSITIVE 2: `ref mut` directly on the whole scrutinee with a guard.
pub fn ref_mut_whole_guard_ok(x: &mut i32) -> i32 {
    match *x {
        ref mut y if *y > 0 => {
            *y += 1;
            *y
        }
        _ => 0,
    }
}

// NEGATIVE 1: mutating `*out` inside a match guard MUST still be rejected by `&shallow (*out)`.
pub fn guard_mutates_scrutinee_bad<'a>(out: &mut CallbackOut<'a>) {
    match *out {
        CallbackOut::Buf(_) if { *out = CallbackOut::None; true } => {}
        _ => {}
    }
}

// NEGATIVE 2: matching on `*out` (real discriminant `Switch`) while a variant payload is mutably
// borrowed MUST still report E0503.
pub fn switch_while_mut_borrowed_bad<'a>(out: &mut CallbackOut<'a>) {
    let r = match *out {
        CallbackOut::Buf(ref mut cb) => cb,
        CallbackOut::None => return,
    };
    let _is_buf = match *out {
        CallbackOut::Buf(_) => true,
        CallbackOut::None => false,
    };
    let _ = r.out_buf.len();
}

pub struct UInt<U, B> {
    pub msb: U,
    pub lsb: B,
}

impl<U: Copy, B: Copy> Copy for UInt<U, B> {}
impl<U: Clone, B: Clone> Clone for UInt<U, B> {
    fn clone(&self) -> Self {
        UInt { msb: self.msb.clone(), lsb: self.lsb.clone() }
    }
}

pub trait Unsigned: Copy {}
pub struct NonCopy(u8);
pub fn take_val<T>(_: T) {}

// POSITIVE 3 (`typenum` exact shape): `where UInt<Ui, Bi>: Copy` makes `*i` copyable.
pub fn typenum_where_adt_copy_ok<Ui, Bi>(i: &UInt<Ui, Bi>)
where
    UInt<Ui, Bi>: Copy,
{
    take_val(*i);
}

// POSITIVE 4: supertrait of `Copy` (`where UInt<Ui, Bi>: Unsigned`) also makes `*i` copyable.
pub fn typenum_where_adt_supertrait_copy_ok<Ui, Bi>(i: &UInt<Ui, Bi>)
where
    UInt<Ui, Bi>: Unsigned,
{
    take_val(*i);
}

// POSITIVE 5: concrete `Copy` instantiation in the same body as a `where` bound still copies.
pub fn typenum_where_plus_concrete_ok<Ui, Bi>(i: &UInt<Ui, Bi>, c: &UInt<u8, u8>)
where
    UInt<Ui, Bi>: Copy,
{
    take_val(*i);
    take_val(*c);
}

// NEGATIVE 3: unrelated generic `UInt<Un, Bn>` in the same function with `where UInt<Ui, Bi>: Copy`
// MUST still fail with E0507!
pub fn typenum_unrelated_generic_bad<Un, Bn, Ui, Bi>(u: &UInt<Un, Bn>, i: &UInt<Ui, Bi>)
where
    UInt<Ui, Bi>: Copy,
{
    take_val(*i);
    take_val(*u);
}

// NEGATIVE 4: concrete non-`Copy` `UInt<NonCopy, u8>` in the same function with `where UInt<Ui, Bi>: Copy`
// MUST still fail with E0507!
pub fn typenum_concrete_non_copy_bad<Ui, Bi>(n: &UInt<NonCopy, u8>, i: &UInt<Ui, Bi>)
where
    UInt<Ui, Bi>: Copy,
{
    take_val(*i);
    take_val(*n);
}

fn main() {}
"#;

    #[test]
    fn miniz_oxide_guard_and_typenum_where_adt_copy() {
        with_single_file_world("top100_w19c", "/top100_w19c/", "/top100_w19c/src/main.rs", SOURCE, |names, world, alloc| {
            let bodies = world.bodies(alloc);
            let free = |name: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| {
                        let BodyRef::Free(key) = body else { return None };
                        (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                    })
                    .unwrap_or_else(|| panic!("missing fixture body {name}"))
            };

            for name in [
                "miniz_ref_mut_guard_ok",
                "ref_mut_whole_guard_ok",
                "typenum_where_adt_copy_ok",
                "typenum_where_adt_supertrait_copy_ok",
                "typenum_where_plus_concrete_ok",
            ] {
                let (types, borrows) = world.check_borrows(free(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(borrows.is_clean(), "{name} borrows: {borrows:?}");
            }

            for (name, expect_code) in [
                ("guard_mutates_scrutinee_bad", "E0506"),
                ("switch_while_mut_borrowed_bad", "E0503"),
                ("typenum_unrelated_generic_bad", "E0507"),
                ("typenum_concrete_non_copy_bad", "E0507"),
            ] {
                let (types, bad) = world.check_borrows(free(name), alloc);
                assert!(types.is_clean(), "{name} types: {types:?}");
                assert!(bad.refused.is_none(), "{name} refused: {bad:?}");
                assert!(
                    bad.findings.iter().any(|f| f.code == expect_code),
                    "{name} must report {expect_code}: {:?}",
                    bad.findings
                );
            }
        });
    }
}

#[cfg(test)]
mod wave22d_inst_drop_tests {
    use crate::front2::project::BodyRef;

    use super::fields::NO_DEFAULT_SCANS;
    use super::opaque_output_free_regions_tests::with_single_file_world;

    const SOURCE: &str = r#"
use core::marker::PhantomData;

#[derive(Copy, Clone)]
pub struct UTerm;
#[derive(Copy, Clone)]
pub struct B0;
#[derive(Copy, Clone)]
pub struct B1;
#[derive(Copy, Clone)]
pub struct UInt<U, B>(PhantomData<(U, B)>);

pub trait ArraySize {
    type ArrayType<T>;
}

pub struct Array<T, N: ArraySize>(pub N::ArrayType<T>);

impl<T: Copy, N: ArraySize> Copy for Array<T, N> where N::ArrayType<T>: Copy {}
impl<T: Clone, N: ArraySize> Clone for Array<T, N>
where
    N::ArrayType<T>: Clone,
{
    fn clone(&self) -> Self {
        Array(self.0.clone())
    }
}

type U0 = UTerm;
type U1 = UInt<UTerm, B1>;
type U2 = UInt<U1, B0>;
type U3 = UInt<U1, B1>;
type U4 = UInt<U2, B0>;
type U5 = UInt<U2, B1>;
type U6 = UInt<U3, B0>;
type U7 = UInt<U3, B1>;
type U8 = UInt<U4, B0>;
type U9 = UInt<U4, B1>;
type U10 = UInt<U5, B0>;
type U11 = UInt<U5, B1>;
type U12 = UInt<U6, B0>;
type U13 = UInt<U6, B1>;
type U14 = UInt<U7, B0>;
type U15 = UInt<U7, B1>;
type U16 = UInt<U8, B0>;
type U17 = UInt<U8, B1>;
type U18 = UInt<U9, B0>;
type U19 = UInt<U9, B1>;
type U20 = UInt<U10, B0>;
type U21 = UInt<U10, B1>;
type U22 = UInt<U11, B0>;
type U23 = UInt<U11, B1>;
type U24 = UInt<U12, B0>;
type U25 = UInt<U12, B1>;
type U26 = UInt<U13, B0>;
type U27 = UInt<U13, B1>;
type U28 = UInt<U14, B0>;
type U29 = UInt<U14, B1>;
type U30 = UInt<U15, B0>;
type U31 = UInt<U15, B1>;

macro_rules! impl_sizes {
    ($($ty:ty => $n:expr),* $(,)?) => {
        $(
            impl ArraySize for $ty {
                type ArrayType<T> = [T; $n];
            }
        )*
    };
}

impl_sizes!(
    U0 => 0, U1 => 1, U2 => 2, U3 => 3, U4 => 4, U5 => 5, U6 => 6, U7 => 7,
    U8 => 8, U9 => 9, U10 => 10, U11 => 11, U12 => 12, U13 => 13, U14 => 14, U15 => 15,
    U16 => 16, U17 => 17, U18 => 18, U19 => 19, U20 => 20, U21 => 21, U22 => 22, U23 => 23,
    U24 => 24, U25 => 25, U26 => 26, U27 => 27, U28 => 28, U29 => 29, U30 => 30, U31 => 31,
);

pub struct NonCopy(u8);

pub fn copy_array_u8_u24_ok(a: &Array<u8, U24>) -> Array<u8, U24> {
    *a
}

pub fn move_non_copy_array_bad(a: &Array<NonCopy, U24>) -> Array<NonCopy, U24> {
    *a
}

fn main() {}
"#;

    #[test]
    fn typenum_array_size_bucket_skips_non_matching_default_scans() {
        with_single_file_world("w22d_inst_drop", "/w22d_inst_drop/", "/w22d_inst_drop/src/main.rs", SOURCE, |names, world, alloc| {
            let bodies = world.bodies(alloc);
            let free = |name: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| {
                        let BodyRef::Free(key) = body else { return None };
                        (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                    })
                    .unwrap_or_else(|| panic!("missing fixture body {name}"))
            };

            NO_DEFAULT_SCANS.set(0);
            let (types, borrows) = world.check_borrows(free("copy_array_u8_u24_ok"), alloc);
            let scans = NO_DEFAULT_SCANS.get();
            assert!(types.is_clean(), "copy_array_u8_u24_ok types: {types:?}");
            assert!(borrows.is_clean(), "copy_array_u8_u24_ok borrows: {borrows:?}");
            // Out of 32 `impl ArraySize for U0..U31` candidates in the `Shape::Adt(UInt)` bucket,
            // only matched impls (`Copy` for `Array` + `ArraySize` for `U24` + array `Copy`) may
            // invoke `compute_impl_has_no_default`; before this fix all 32+ impls were re-parsed.
            assert!(
                scans <= 8,
                "InstDropEval must not re-parse non-matching bucket candidates (got {scans} default scans across 32 ArraySize impls)"
            );

            // Negative soundness control: moving out of `&Array<NonCopy, U24>` MUST still report E0507.
            let (types_bad, bad) = world.check_borrows(free("move_non_copy_array_bad"), alloc);
            assert!(types_bad.is_clean(), "move_non_copy_array_bad types: {types_bad:?}");
            assert!(bad.refused.is_none(), "move_non_copy_array_bad refused: {bad:?}");
            assert!(
                bad.findings.iter().any(|f| f.code == "E0507"),
                "move_non_copy_array_bad must report E0507: {:?}",
                bad.findings
            );
        });
    }
}

#[cfg(test)]
mod wave26c_top1k_borrowck_classes_tests {
    use crate::front2::project::BodyRef;

    use super::opaque_output_free_regions_tests::with_single_file_world;

    const SOURCE: &str = r#"
use core::marker::PhantomData;

// === Fix A: [NoContainer] with higher-ranked fn-ptr impl self types (backon, tracing-subscriber) ===
pub struct Writer<'a>(&'a mut u8);

pub trait Hook {
    fn invoke(&self, w: &mut Writer<'_>);
}

impl Hook for fn(&mut Writer<'_>) {
    fn invoke(&self, w: &mut Writer<'_>) {
        (self)(w);
    }
}

pub struct RetryWithContext<F = fn(&mut Writer<'_>)> {
    pub f: F,
}

impl RetryWithContext {
    pub fn run_ok(&self, w: &mut Writer<'_>) {
        (self.f)(w);
    }
}

pub struct WrapLifetime<'a>(pub &'a u8);

impl<'a> WrapLifetime<'a> {
    pub fn hrtb_arg_bad<'b>(&self, _f: fn(&mut Writer<'_>), _x: &'b u8) -> &'b u8 {
        self.0
    }
}

// === Fix B: [NoContainer] with defaulted trait args in qualified paths (ordered-float) ===
pub trait MyAdd<Rhs = Self> {
    type Output;
    fn my_add(self, rhs: Rhs) -> Self::Output;
}

impl<'a> MyAdd<&'a u8> for &'a u8 {
    type Output = &'a u8;
    fn my_add(self, _rhs: &'a u8) -> &'a u8 {
        self
    }
}

pub fn defaulted_rhs_self_ok<'a>(x: &'a u8) -> <&'a u8 as MyAdd>::Output {
    x
}

pub fn defaulted_rhs_self_bad<'a, 'b>(x: &'a u8, _y: &'b u8) -> <&'b u8 as MyAdd>::Output {
    x
}

pub trait DefaultFromParam<A, B = A> {
    type Out;
}

impl<'a, 'b> DefaultFromParam<&'b u8, &'b u8> for &'a u8 {
    type Out = &'b u8;
}

pub fn defaulted_from_param_ok<'a, 'b>(_a: &'a u8, b: &'b u8) -> <&'a u8 as DefaultFromParam<&'b u8>>::Out {
    b
}

pub fn defaulted_from_param_bad<'a, 'b>(a: &'a u8, _b: &'b u8) -> <&'a u8 as DefaultFromParam<&'b u8>>::Out {
    a
}

// === Fix C: PositionsNotSlots with Self in ADT field (universal-hash, cipher) ===
pub trait BlockSizeUser {
    type BlockSize;
}

pub struct Block<B: BlockSizeUser>(pub PhantomData<B::BlockSize>);

pub struct SelfFieldCtx<'a, BS: BlockSizeUser> {
    pub block: &'a mut Block<Self>,
    pub _m: PhantomData<BS>,
}

impl<'a, BS: BlockSizeUser> BlockSizeUser for SelfFieldCtx<'a, BS> {
    type BlockSize = BS::BlockSize;
}

pub fn adt_self_field_ok<'a, BS: BlockSizeUser>(ctx: SelfFieldCtx<'a, BS>) -> &'a mut Block<SelfFieldCtx<'a, BS>> {
    ctx.block
}

pub fn adt_self_field_bad<'a, 'b, BS: BlockSizeUser>(
    ctx: SelfFieldCtx<'a, BS>,
    _other: &'b u8,
) -> &'b mut Block<SelfFieldCtx<'a, BS>> {
    ctx.block
}

// === Fix E: NoMacro(r#try!) (sha1_smol) ===
macro_rules! r#try {
    ($e:expr) => {
        match $e {
            Ok(v) => v,
            Err(e) => return Err(e),
        }
    };
}

pub fn raw_try_macro_ok(x: Result<u8, u8>) -> Result<u8, u8> {
    Ok(r#try!(x))
}

// === Fix G: Lower(Bound) for conditional Copy with assoc Sized bound (ecdsa, primeorder) ===
pub trait ArraySize {
    type ArrayType<T>;
}

pub struct Array<T, U: ArraySize>(pub U::ArrayType<T>);

impl<T: Copy, U: ArraySize> Copy for Array<T, U> where U::ArrayType<T>: Copy {}
impl<T: Clone, U: ArraySize> Clone for Array<T, U>
where
    U::ArrayType<T>: Clone,
{
    fn clone(&self) -> Self {
        Array(self.0.clone())
    }
}

pub trait Curve {
    type FieldBytesSize: ArraySize<ArrayType<u8>: Copy>;
}

pub fn curve_assoc_copy_ok<C: Curve>(x: &Array<u8, C::FieldBytesSize>) -> Array<u8, C::FieldBytesSize> {
    *x
}

pub trait CurveNoCopy {
    type FieldBytesSize: ArraySize;
}

pub fn curve_assoc_copy_missing_bound_bad<C: CurveNoCopy>(
    x: &Array<u8, C::FieldBytesSize>,
) -> Array<u8, C::FieldBytesSize> {
    *x
}

pub trait ArraySizeUnsized {
    type ArrayType<T>;
}

pub struct ArrayU<T, U: ArraySizeUnsized + ?Sized>(pub PhantomData<(T, fn(&U))>);

impl<T: Copy, U: ArraySizeUnsized> Copy for ArrayU<T, U> where U::ArrayType<T>: Copy {}
impl<T: Clone, U: ArraySizeUnsized> Clone for ArrayU<T, U>
where
    U::ArrayType<T>: Clone,
{
    fn clone(&self) -> Self {
        ArrayU(PhantomData)
    }
}

pub trait CurveUnsized {
    type FieldBytesSize: ArraySizeUnsized<ArrayType<u8>: Copy> + ?Sized;
}

pub fn curve_assoc_copy_unsized_bad<C: CurveUnsized>(
    x: &ArrayU<u8, C::FieldBytesSize>,
) -> ArrayU<u8, C::FieldBytesSize> {
    *x
}

fn main() {}
"#;

    #[test]
    fn wave26c_top1k_front2_borrowck_classes() {
        with_single_file_world("w26c_top1k", "/w26c_top1k/", "/w26c_top1k/src/main.rs", SOURCE, |names, world, alloc| {
            let bodies = world.bodies(alloc);
            let by_name = |name: &str| {
                bodies
                    .iter()
                    .find_map(|&(body, _)| match body {
                        BodyRef::Free(k) => (names.item_text(k).and_then(|item| item.name) == Some(name)).then_some(body),
                        BodyRef::Member { is_trait: false, name: mname, .. } => (mname == name).then_some(body),
                        BodyRef::Member { is_trait: true, .. } => None,
                    })
                    .unwrap_or_else(|| panic!("missing fixture body {name}"))
            };

            // Positive cases across Fixes A, B, C, E, G:
            for name in [
                "invoke",
                "run_ok",
                "defaulted_rhs_self_ok",
                "defaulted_from_param_ok",
                "adt_self_field_ok",
                "raw_try_macro_ok",
                "curve_assoc_copy_ok",
            ] {
                let (types, borrows) = world.check_borrows(by_name(name), alloc);
                assert!(types.is_clean(), "POSITIVE {name} types: {types:?}");
                assert!(borrows.is_clean(), "POSITIVE {name} borrows: {borrows:?}");
            }

            // Negative lifetime soundness controls (Fixes A, B, C):
            for name in ["hrtb_arg_bad", "defaulted_rhs_self_bad", "defaulted_from_param_bad", "adt_self_field_bad"] {
                let (types, bad) = world.check_borrows(by_name(name), alloc);
                assert!(types.is_clean(), "NEGATIVE {name} types: {types:?}");
                assert!(bad.refused.is_none(), "NEGATIVE {name} refused: {bad:?}");
                assert!(
                    !bad.findings.is_empty(),
                    "NEGATIVE {name} must report a borrow/lifetime error, got clean"
                );
            }

            // Negative Copy soundness controls (Fix G):
            for name in ["curve_assoc_copy_missing_bound_bad", "curve_assoc_copy_unsized_bad"] {
                let (types, bad) = world.check_borrows(by_name(name), alloc);
                assert!(types.is_clean(), "NEGATIVE {name} types: {types:?}");
                assert!(bad.refused.is_none(), "NEGATIVE {name} refused: {bad:?}");
                assert!(
                    bad.findings.iter().any(|f| f.code == "E0507"),
                    "NEGATIVE {name} must report E0507, got {:?}",
                    bad.findings
                );
            }
        });
    }
}
