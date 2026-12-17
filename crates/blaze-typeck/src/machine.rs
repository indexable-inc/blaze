//! The driver's machine (typeck.md, "The walk: a work stack in rustc's order").
//!
//! A stack of [`Frame`]s over the body's flat arrays. A rule never calls the checker of a child:
//! it pushes itself back with its next state, then the child, and reads the child's type from
//! `ret` when it resumes. No native recursion follows the expression tree, the type tree or
//! the pattern tree, so depth costs frames in a column sized from the body, not native stack.
//! Every column and queue is plain data, so a run can stop anywhere at `Need`.

#![blaze::sans_io]

use blaze_own::blaze_int::idx as row_index;
use blaze_hash::{FixedState, HashMap, HashSet, Map, MapOpts, Set, SetOpts};
use blaze_own::{Alloc, Soa, Vec};
use blaze_zir::FnMode;
use core::mem::DropGuard;

use crate::body::BodyView;
use crate::columns::{AdjustKind, CaptureKind, UnionPat};
use crate::diag::{About, At, Because, DiagCode, PendingDiag, PendingGoal};
use crate::error::{CheckError, Limit, Malformed, Stop};
use crate::ids::{
    ExprId, FloatTy, IntTy, ItemKey, LangItem, List, Mutbl, Name, PatId, RecordSchema, StmtId, UintTy,
};
use crate::portable::{PNode, PTy, PTys};
use crate::rules::async_fn::Witness;
use crate::ty::{Cause, Goal, Obligation, Ty, TyFlags, TyList, TyView, TypeCtx, Var, VarKind};
use crate::world::{Def, PClause, Reads, Shape, World};

/// rustc's default `recursion_limit`: the autoderef bound (E0055 past it).
pub(crate) const RECURSION_LIMIT: u32 = 128;

#[derive(Clone, Copy)]
enum AliasUse {
    /// Preserve projections but detach inference variables for a logical read.
    Snapshot,
    /// Expose the value so a caller can inspect its type constructor.
    Shape(Cause),
    /// Let lazy relation constrain the term of a projection obligation.
    Equality,
}

/// A planted bug for the read-list property (`tests::read_list_property`): outside tests there is none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    None,
    /// A field access reads its ADT through the unrecorded backdoor.
    #[cfg(test)]
    PeekFields,
    /// Autoderef stops one step early (`suite::control_autoderef_short`).
    #[cfg(test)]
    AutoderefShort,
    /// The owner's where-clauses never reach the param env (`suite::control_where_clause_ignored`).
    #[cfg(test)]
    IgnoreWhereClauses,
    /// An async block's output is its first statement's type, not its tail's
    /// (`suite::async_block::control_output_from_first`).
    #[cfg(test)]
    AsyncOutputFromFirst,
    /// A defining body's output keeps its opaque as written: no hidden-type variable, no bounds
    /// (`suite::opaque::control_opaque_not_opened`).
    #[cfg(test)]
    OpaqueNotOpened,
    /// A method call registers none of its method's own where-clauses, so a `where Self: Sized`
    /// method is callable on a trait object (`suite::dyn_objects::control_sized_method_callable`).
    #[cfg(test)]
    MethodClausesDropped,
    /// An unsizing coercion takes any `Unsize`/`CoerceUnsized` target without asking the solver,
    /// so it can invent an auto trait (`suite::dyn_objects::control_coercion_invents_auto`).
    #[cfg(test)]
    UnsizeUnasked,
    /// `start_body` does not select after lowering the signature, so a body value binds the
    /// output's projection variable first and the projection fails with no place
    /// (`suite::deferred_place::signature_projection_is_settled_before_the_body`).
    #[cfg(test)]
    SignatureUnsettled,
    /// The lub of two fn items is not tried: two fn items of one signature at one coercion site
    /// are E0308 (`suite::fn_item_lub::control_without_the_lub_the_second_arm_is_e0308`).
    #[cfg(test)]
    FnLubOff,
    /// The lub's second direction is not tried: a fn item then a fn pointer at one coercion
    /// site is E0308 (`suite::fn_lub_earlier::control_without_the_second_direction_the_else_is_e0308`).
    #[cfg(test)]
    LubEarlierOff,
    /// A noop reborrow on an earlier source counts as an adjustment: three arms `a, b, d` with
    /// `a, b: &mut [u8; 4]`, `d: &mut [u8]` are E0308 at `d`
    /// (`suite::fn_lub_gates::control_without_the_reborrow_rule_the_last_arm_is_e0308`).
    #[cfg(test)]
    LubReborrowOff,
    /// Every unmet where-clause filed at the whole expression the item was used at, as before
    /// rules/obligation_site.rs (`suite::obligation_range::control_whole_expression_fails_all_four`).
    #[cfg(test)]
    ClauseAtWholeExpr,
    /// The obligations of the signature and the projection goals a relation defers take no
    /// place (`Cause::Body`), as before they were given one
    /// (`suite::deferred_place::a_deferred_projection_is_at_the_relating_expression`).
    #[cfg(test)]
    ObligationsWithoutPlace,
    /// Every trait in a written `dyn` taken as dyn compatible, the state before the rule was
    /// wired (`suite::dyn_objects::control_dyn_incompatible_unreported`), through
    /// `dyn_compat::DynPlant::AllCompatible`.
    #[cfg(test)]
    DynAllCompatible,
}

/// What the context expects of an expression (rustc's `Expectation`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Expectation {
    None,
    HasType(Ty),
    Castable(Ty),
    RvalueLikeUnsized(Ty),
}

impl Expectation {
    /// `ExpectHasType`'s type only (`only_has_type`).
    pub(crate) fn only_has_type(self) -> Option<Ty> {
        match self {
            Expectation::HasType(t) => Some(t),
            Expectation::None | Expectation::Castable(_) | Expectation::RvalueLikeUnsized(_) => None,
        }
    }

    /// Any expectation's type (`to_option`).
    pub(crate) fn to_option(self) -> Option<Ty> {
        match self {
            Expectation::None => None,
            Expectation::HasType(t) | Expectation::Castable(t) | Expectation::RvalueLikeUnsized(t) => {
                Some(t)
            }
        }
    }
}

/// What one source of a coercion site ([`Machine::coerce_many_push`]) is, with its place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Source {
    /// A value: the tail, an arm, a `break`'s or `return`'s operand.
    Expr(ExprId),
    /// The forced `()` of the expression named: a block with no tail that does not diverge, or
    /// a `break` or `return` with no value.
    Unit(ExprId),
}

/// Where a finished expression's result goes, after it is written to its column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Then {
    /// Nowhere: the parent reads it from `ret`.
    Nothing,
    /// Coerced to `to` (`check_expr_coercible_to_type`); `ret` is `to`.
    Coerce { to: Ty, two_phase: bool },
    /// Must have type `to`, `!` allowed (`check_expr_has_type_or_error`); `ret` is `to`.
    Demand(Ty),
    /// Pushed into a coercion site (`CoerceMany::coerce`).
    CoerceMany(u32),
}

/// What a frame checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Node {
    Expr(ExprId),
    Pat(PatId),
    Stmt(StmtId),
}

/// One frame of the walk: the node, the step of its rule, its expectation, where its result
/// goes, the divergence flag rustc saves around each expression, and a rule's own scratch.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Frame {
    pub node: Node,
    /// Saved on continuations so sibling checks always resume in the parent's mode.
    pub mode: FnMode,
    return_boundary: usize,
    clause: bool,
    erased_block: bool,
    pub state: u8,
    pub saved: bool,
    pub expect: Expectation,
    pub then: Then,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub t: Ty,
    pub u: Ty,
    pub l: TyList,
}

/// What a rule's step did.
pub(crate) enum Flow {
    /// It pushed its continuation and a child.
    Wait,
    /// The node's type.
    Done(Ty),
}

/// Threshold above which field/variant name lookups switch from zero-alloc linear scans
/// (faster in L1 cache) to O(1) `blaze_hash::Map` / `Set` lookups.
pub(crate) const NAME_HASH_THRESHOLD: usize = 16;

/// Trait for items carrying a field `Name`, shared by [`FieldNameSet`].
pub(crate) trait HasFieldName {
    fn field_name(&self) -> Name;
}

impl HasFieldName for crate::body::FieldInit {
    #[inline]
    fn field_name(&self) -> Name {
        self.name
    }
}

impl HasFieldName for crate::body::FieldPat {
    #[inline]
    fn field_name(&self) -> Name {
        self.name
    }
}

impl HasFieldName for Name {
    #[inline]
    fn field_name(&self) -> Name {
        *self
    }
}

/// O(1) membership oracle over a field-initializer or field-pattern slice when `len > 16`,
/// keeping a zero-alloc linear scan for small slices (`<= 16`).
pub(crate) enum FieldNameSet<'s, 'a, T> {
    Linear(&'s [T]),
    Hashed(Set<Name, FixedState, Alloc<'a>>),
}

impl<'s, 'a, T: HasFieldName> FieldNameSet<'s, 'a, T> {
    pub(crate) fn new(items: &'s [T], alloc: Alloc<'a>) -> Self {
        if items.len() <= NAME_HASH_THRESHOLD {
            FieldNameSet::Linear(items)
        } else {
            Self::with_duplicate(items, alloc).0
        }
    }

    /// Keep the first repeated name in source order. Membership alone would erase
    /// a second occurrence, including a second mutable binding to the same field.
    pub(crate) fn with_duplicate(items: &'s [T], alloc: Alloc<'a>) -> (Self, Option<Name>) {
        if items.len() <= NAME_HASH_THRESHOLD {
            let duplicate = items.iter().enumerate().find_map(|(i, item)| {
                let name = item.field_name();
                items.iter().take(i).any(|prior| prior.field_name() == name).then_some(name)
            });
            (FieldNameSet::Linear(items), duplicate)
        } else {
            let mut set = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
            let mut duplicate = None;
            for item in items {
                let name = item.field_name();
                if !set.insert(name) && duplicate.is_none() {
                    duplicate = Some(name);
                }
            }
            (FieldNameSet::Hashed(set), duplicate)
        }
    }

    #[inline]
    pub(crate) fn contains(&self, name: Name) -> bool {
        match self {
            FieldNameSet::Linear(items) => items.iter().any(|item| item.field_name() == name),
            FieldNameSet::Hashed(set) => set.contains(&name),
        }
    }
}

/// Key for lazily cached `Name -> first index` maps on [`Machine`] for large ADTs and records.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum NameIndexKey {
    AdtFields(ItemKey, u32),
    AdtVariants(ItemKey),
    Record(RecordSchema),
}

/// Adjustments in the order made, paired with an intrusive per-`ExprId` LIFO linked list
/// (`head`/`prev`) so per-expression queries (`has`, `last_ty`, `rows_rev`) are O(1) while
/// `push` and `truncate` remain O(1) per row.
///
/// Exposes read-only row and column access so mutations also maintain the index.
pub(crate) struct AdjustLog<'a> {
    rows: Soa<(ExprId, AdjustKind, Ty), Alloc<'a>>,
    head: Vec<usize, Alloc<'a>>,
    prev: Vec<usize, Alloc<'a>>,
    expr_count: usize,
}

impl<'a> AdjustLog<'a> {
    pub(crate) fn new_in(expr_count: usize, alloc: Alloc<'a>) -> Self {
        AdjustLog {
            rows: Soa::new_in(alloc),
            head: Vec::new_in(alloc),
            prev: Vec::new_in(alloc),
            expr_count,
        }
    }

    pub(crate) fn push(&mut self, row: (ExprId, AdjustKind, Ty)) {
        let idx = self.rows.len();
        let e = row.0;
        self.rows.push(row);
        if self.head.is_empty() && self.expr_count != 0 {
            self.head.resize(self.expr_count, usize::MAX);
        }
        let prev = if let Some(slot) = self.head.get_mut(e.ix()) {
            let p = *slot;
            *slot = idx;
            p
        } else {
            usize::MAX
        };
        self.prev.push(prev);
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        if len < self.rows.len() {
            let es = self.rows.column::<0>();
            for e in es.iter().skip(len).rev() {
                let prev = self.prev.pop().unwrap_or(usize::MAX);
                if let Some(slot) = self.head.get_mut(e.ix()) {
                    *slot = prev;
                }
            }
            self.rows.truncate(len);
        }
    }

    #[inline]
    pub(crate) fn set_kind(&mut self, i: usize, kind: AdjustKind) {
        if let Some(slot) = self.rows.column_mut::<1>().get_mut(i) {
            *slot = kind;
        }
    }

    #[inline]
    pub(crate) fn set_kind_ty(&mut self, i: usize, kind: AdjustKind, ty: Ty) {
        if let Some(slot) = self.rows.column_mut::<2>().get_mut(i) {
            *slot = ty;
            self.set_kind(i, kind);
        }
    }

    #[inline]
    pub(crate) fn has(&self, e: ExprId) -> bool {
        self.head.get(e.ix()).copied().is_some_and(|h| h != usize::MAX)
    }

    #[inline]
    pub(crate) fn last_ty(&self, e: ExprId) -> Option<Ty> {
        let h = *self.head.get(e.ix())?;
        self.rows.column::<2>().get(h).copied()
    }

    /// Row indices of `e` in reverse chronological order (most recent first).
    #[inline]
    pub(crate) fn rows_rev(&self, e: ExprId) -> AdjustRowsRev<'_> {
        let cur = self.head.get(e.ix()).copied().unwrap_or(usize::MAX);
        AdjustRowsRev { prev: &self.prev, cur }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    pub(crate) fn get(&self, row: usize) -> Option<(&ExprId, &AdjustKind, &Ty)> {
        self.rows.get(row)
    }

    #[inline]
    pub(crate) fn column<const I: usize>(&self) -> &[<(ExprId, AdjustKind, Ty) as blaze_own::soa::ColumnAt<I>>::T]
    where
        (ExprId, AdjustKind, Ty): blaze_own::soa::ColumnAt<I>,
    {
        self.rows.column::<I>()
    }
}

/// Iterator over an expression's adjustment row indices, most recent first.
pub(crate) struct AdjustRowsRev<'r> {
    prev: &'r [usize],
    cur: usize,
}

impl Iterator for AdjustRowsRev<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        let idx = self.cur;
        self.cur = *self.prev.get(idx)?;
        Some(idx)
    }
}

/// A coercion site with several sources (`CoerceMany`): `if`/`else`, `match` arms, a block's
/// tail and its breaks, a loop's breaks, a body's returns.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CoerceMany {
    pub expected: Ty,
    pub final_ty: Option<Ty>,
    pub pushed: u32,
    /// First index into `Machine::coerce_sources` for this site (`u32::MAX` when empty).
    pub first_source: u32,
    /// Last index into `Machine::coerce_sources` for this site (`u32::MAX` when empty).
    pub last_source: u32,
    /// First index into `Machine::coerce_sources` for this site's `!` sources (`u32::MAX` when empty).
    pub first_never: u32,
}

/// An enclosing loop or block that a `break` may leave (`BreakableCtxt`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct BreakCtx {
    pub target: ExprId,
    pub coerce: Option<u32>,
    pub may_break: bool,
}

/// A cast to check after fallback (`deferred_cast_checks`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct CastCheck {
    pub expr: ExprId,
    pub operand: ExprId,
    pub from: Ty,
    pub to: Ty,
}

/// A closure whose captures are analysed after selection (`closure_analyze`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct PendingClosure {
    pub return_site: Option<u32>,
    pub expr: ExprId,
    /// Where its signature's expectation came from (D148; rules/closure.rs `sig_from`).
    pub sig_from: crate::columns::SigFrom,
    /// Callable kind hinted by an enclosing bound (`Fn`, `FnMut`, `FnOnce`, or `dyn Fn*`), if any.
    pub expected_kind: Option<crate::ty::ClosureKind>,
}

/// An async block's (or async closure's) future whose interior is fixed after the walk
/// (`Machine::analyze_futures`): its expression, the body walked for the interior, the interior
/// variable, and how it captures.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PendingFuture {
    pub expr: ExprId,
    pub body: ExprId,
    pub interior: Ty,
    pub capture: crate::body::Capture,
    /// Tuple of values known to be in the unpolled future. Before rules/async_fn.rs
    /// `analyze_coroutine_captures`: the captured places' environment, where rules/closure.rs
    /// `analyze_closures` decided them (capture_places.rs), else `None`.
    pub initial: Option<Ty>,
    pub witness: crate::CoroutineWitness,
}

/// One link per callee row. The previous head restores a probe's caller in O(1),
/// and the first row stays fixed even when a later call shadows it.
struct CalleeLink {
    first: usize,
    prev: usize,
}

/// What `Machine::snapshot` saved: the type context's snapshot and each column's length.
pub(crate) struct MachineSnapshot<S> {
    ty: S,
    diags: usize,
    why_steps: usize,
    dyn_seen: usize,
    errors: u32,
    adjust: usize,
    adj_scratch: usize,
    callees: usize,
    const_try_discharges: usize,
    pending_union_try: Option<(ExprId, PendingTry)>,
    try_adjusts: usize,
    call_sites: usize,
    indirect_calls: usize,
    unresolved_operators: usize,
    bindings: usize,
    defs: usize,
    const_args: usize,
    symbolic_lengths: usize,
    fields: usize,
    captures: usize,
    capture_place_rows: usize,
    capture_proj_rows: usize,
    casts: usize,
    asms: usize,
    numeric: usize,
    var_origins: usize,
    diverging: usize,
    closures: usize,
    projected: usize,
    fru_fields: usize,
    default_fields: usize,
    union_fields: usize,
    union_pats: usize,
    inferred_err_coercions: usize,
    deferred_try_obs: usize,
    tail_calls: usize,
    deferred_dyn_unsizes: usize,
    required_row_lacks: usize,
}

/// Per-match narrowing state for a structural union scrutinee (`rules/control.rs`).
pub(crate) struct MatchNarrow<'a> {
    /// Original union member list of the scrutinee (after optional ref-peeling).
    pub orig_members: TyList,
    /// Uncovered indices into `orig_members`, in original order.
    pub remaining: crate::rules::union_try::UnionRemaining<'a>,
    /// Unguarded payload rows and conservative coverage bounds per member.
    pub payloads: HashMap<u32, (Vec<PatId, Alloc<'a>>, crate::rules::match_exhaust::PayloadCoverage<'a>), Alloc<'a>>,
    /// Matrix work shared by all arms and members of this match.
    pub steps: usize,
    /// Default binding mode accumulated from peeling references off the scrutinee.
    pub peeled_mode: u32,
}

/// Where an overloaded dereference is asked ([`Machine::overloaded_deref_at`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DerefAt {
    /// An autoderef step (method probe, field access, coercion). It needs the target now, as
    /// rustc's `Autoderef` stops at a type it cannot structurally normalize.
    Autoderef,
    /// The operator `*`. Once `t: Deref` may hold, the target may be a variable that is
    /// decided later (rustc's `lookup_derefing`).
    Operator,
}

/// An autoderef step: the type, and whether it was reached by `Deref::deref`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Step {
    pub ty: Ty,
    pub overloaded: bool,
}

/// The steps [`Machine::lower_holes`] takes over one written type that holds a hole (rule 18):
/// two per written node, so a type of 32,768 written nodes.
const HOLE_STEPS: usize = 1 << 16;

/// World headers can supply a parameter count without supplying a backing list.
/// Bound fresh variables before requesting any storage for that count.
const MAX_FRESH_ARGS: u32 = 1 << 16;

/// Shared ceiling for the checker's and borrow lowering's dense body columns.
pub(crate) const MAX_BODY_NODES: usize = 1 << 24;

/// Bound a type walk even when shared subtrees expand once per occurrence.
pub(crate) const MAX_TYPE_STEPS: usize = 1 << 20;

/// What the nodes under the one being lowered were lowered to ([`Machine::lower_at`]).
pub(crate) struct Lowered<'a> {
    /// By node index: a node without a hole in its subtree, lowered once. A map of the nodes
    /// the walk reached, never a vector by index: a body's type sits above the whole records'
    /// table, so a vector would cost the table's length per lowering (runner 2, 2026-11-16).
    memo: blaze_hash::HashMap<u32, Ty, Alloc<'a>>,
    /// A node that holds a hole is lowered once per written occurrence
    /// ([`Machine::lower_holes`]): `(node, type)` for each occurrence its parent has not taken.
    pool: Vec<(u32, Ty), Alloc<'a>>,
}

impl<'a> Lowered<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { memo: HashMap::new_in(alloc), pool: Vec::new_in(alloc) }
    }
}

struct LowerScratch<'a> {
    low: Lowered<'a>,
    holey: HashSet<u32, Alloc<'a>>,
    stack: Vec<(u32, bool), Alloc<'a>>,
    kids: Vec<PTy, Alloc<'a>>,
    reached: Vec<u32, Alloc<'a>>,
}

impl<'a> LowerScratch<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            low: Lowered::new_in(alloc),
            holey: HashSet::new_in(alloc),
            stack: Vec::new_in(alloc),
            kids: Vec::new_in(alloc),
            reached: Vec::new_in(alloc),
        }
    }

    fn clear(&mut self) {
        self.low.memo.clear();
        self.low.pool.clear();
        if !self.holey.is_empty() {
            self.holey.clear();
        }
        self.stack.clear();
        self.kids.clear();
        self.reached.clear();
    }
}

/// How a portable type's generic parameters and holes are lowered.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Lower {
    /// A world's answer: parameter `i` is `args[i]`; a hole is malformed.
    Args(TyList),
    /// Like [`Lower::Args`], for probing an impl's where-clauses (`interior_clauses_of`):
    /// normalizes projections immediately via `ty.normalize` (falling back to the rigid
    /// `TyView::Alias`) rather than emitting unbound fresh variables + pending projection
    /// obligations that are never selected inside a probe.
    NormalizedArgs(TyList),
    /// A defining body's coroutine record. A bare future expression belongs to
    /// that body and cannot be interpreted as an expression of the reader.
    CoroutineArgs { args: TyList, owner: ItemKey, ordinal: u32 },
    /// A type written in the body: parameters are the owner's own; a hole is a fresh variable.
    Body,
    /// The owner's where-clause, assumed in its param env: parameters are the owner's own, an
    /// alias stays the alias (rustc keeps a param env's projections unnormalized: a clause
    /// `U: Inject<S, <U as UnionFrom<S>>::Path>` is assumed as written), a hole is malformed.
    Assumed,
}

/// The types every body uses.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Common {
    pub unit: Ty,
    pub bool_: Ty,
    pub char_: Ty,
    pub str_: Ty,
    pub static_str: Ty,
    pub never: Ty,
    pub err: Ty,
    pub usize_: Ty,
    pub u8_: Ty,
    pub i32_: Ty,
    pub f64_: Ty,
    pub empty: TyList,
}

/// Encodes a [`crate::ty::ClosureKind`] into a compact 1-byte non-zero tag (`1..=3`),
/// reserving `0` for absent entries in dense per-`ExprId` index arrays.
#[inline]
const fn encode_closure_kind(k: crate::ty::ClosureKind) -> u8 {
    match k {
        crate::ty::ClosureKind::Fn => 1,
        crate::ty::ClosureKind::FnMut => 2,
        crate::ty::ClosureKind::FnOnce => 3,
    }
}

#[inline]
const fn decode_closure_kind(tag: u8) -> Option<crate::ty::ClosureKind> {
    match tag {
        1 => Some(crate::ty::ClosureKind::Fn),
        2 => Some(crate::ty::ClosureKind::FnMut),
        3 => Some(crate::ty::ClosureKind::FnOnce),
        0 | 4..=u8::MAX => None,
    }
}

/// Retain the enclosing output even after a closure's return site leaves the stack.
#[derive(Clone, Copy)]
pub(crate) struct PendingTry {
    pub expr: ExprId,
    pub operand: Ty,
    pub output: Ty,
}

/// One grant owns the lists used by deferred checks across inference probes.
#[blaze::linear]
pub(crate) struct DeferredChecks {
    /// The adjustments of the coercion being tried, moved to `adjust` once it commits.
    pub adj_scratch: blaze_own::cap::Vec<(AdjustKind, Ty)>,
    /// Each opaque this body defines and its hidden type's variable (rules/opaque_def.rs).
    pub defining: blaze_own::cap::Vec<(ItemKey, Ty)>,
    /// Coercions into `inferred_err_var` deferred until `finish_body` so multiple distinct error
    /// types unify into a single canonical error union instead of forcing the first error type.
    pub inferred_err_coercions: blaze_own::cap::Vec<(Option<ExprId>, Ty)>,
    /// Defer FromResidual until argument types and any inferred return error settle.
    /// Only generated question marks carry a potential union conversion.
    pub try_obs: blaze_own::cap::Vec<(ItemKey, TyList, Cause, Option<PendingTry>)>,
    /// Each `become`'s callee signature, compared with `own_sig` over the settled types
    /// (rules/tail_call.rs `tail_call_signatures`).
    pub tail_calls: blaze_own::cap::Vec<crate::rules::tail_call::PendingTailCall>,
    /// Unsizing pairs `(source, target)` deferred while `source` held an unresolved variable,
    /// alias, or opaque type facing a `dyn` object (`coerce_unsized` / `coerce_unsized_adt`):
    /// consulted by `resolve_dyn_metadata_unsized` when a pending `<V as Pointee>::Metadata ==
    /// DynMetadata<dyn T>` obligation also constrains the same variable `V`.
    pub dyn_unsizes: blaze_own::cap::Vec<(Ty, Ty)>,
}

impl DeferredChecks {
    fn new() -> Self {
        Self {
            adj_scratch: blaze_own::cap::Vec::new(),
            defining: blaze_own::cap::Vec::new(),
            inferred_err_coercions: blaze_own::cap::Vec::new(),
            try_obs: blaze_own::cap::Vec::new(),
            tail_calls: blaze_own::cap::Vec::new(),
            dyn_unsizes: blaze_own::cap::Vec::new(),
        }
    }
}

impl blaze_own::DropWith<Alloc<'_>> for DeferredChecks {
    fn drop_with(self, alloc: Alloc<'_>) {
        use blaze_own::DropWith;
        self.adj_scratch.drop_with(alloc);
        self.defining.drop_with(alloc);
        self.inferred_err_coercions.drop_with(alloc);
        self.try_obs.drop_with(alloc);
        self.tail_calls.drop_with(alloc);
        self.dyn_unsizes.drop_with(alloc);
    }
}

/// The machine of one run.
pub(crate) struct Machine<'b, 'w, 'c, 'a, W: World, C: TypeCtx> {
    pub body: BodyView<'b>,
    pub mode: FnMode,
    /// Sites open before entering a clause or logical context are outside it.
    /// A closure opened inside that context can still return to its own site.
    return_boundary: usize,
    expr_modes: Vec<FnMode, Alloc<'a>>,
    /// Lexical effect owner for operators resolved after the expression walk.
    pub expr_closures: Vec<Option<ExprId>, Alloc<'a>>,
    ghost_bindings: Vec<bool, Alloc<'a>>,
    /// Runtime variable, independent logical variable, and first read. Only resolved
    /// runtime types may constrain the logical side, never the other way around.
    /// Only committed frames (local reads and the ensures binder) create entries.
    /// Candidate probes can constrain the copies but never allocate or publish them.
    logical_vars: HashMap<Ty, (Ty, At), Alloc<'a>>,
    pub reads: Reads<'w, 'a, W>,
    pub ty: &'c mut C,
    pub alloc: Alloc<'a>,
    pub plant: Plant,
    pub common: Common,
    /// The type a finished child left for its parent.
    pub ret: Ty,
    /// Whether the code checked so far always diverges (rustc's `Diverges::Always`).
    pub diverges: bool,
    /// Whether this body contains any `.do` suspension point (`expr_do`).
    pub suspends: bool,
    /// O(1) gate for GPU `expect(device)` uniformity tracking (`rules/uniformity.rs`): `false`
    /// for every host body so host typechecking pays zero overhead.
    pub in_device_body: bool,
    /// Control-flow and value uniformity tracker (used only when `in_device_body` is `true`).
    pub uniformity: crate::rules::uniformity::UniformityTracker<'a>,
    /// Flow-sensitive `Soa<T>` shared-length & bounds-elision environment.
    pub soa_len_env: crate::zir::Guarded<'a, crate::rules::soa_bounds::SoaLenEnv>,
    /// Locals typed as `Soa<T>` or `#[blaze::soa]` structs, mapping
    /// `PatId -> SoaRowKind`.
    pub soa_locals: Vec<(PatId, crate::rules::soa_bounds::SoaRowKind), Alloc<'a>>,
    /// Synthesized column-slice expressions (`soa.col()` / `soa.col_mut()`), mapping
    /// `ExprId -> (soa_pat, field_name, field_id, is_mut)`.
    pub soa_col_exprs: Vec<(ExprId, PatId, Name, u16, bool), Alloc<'a>>,
    /// Local slice variables bound from a `Soa` column (`let c = soa.col()` / `soa.col_mut()`),
    /// mapping `slice_pat -> (soa_pat, field_name, field_id, is_mut)`.
    pub soa_slice_locals: Vec<(PatId, PatId, Name, u16, bool), Alloc<'a>>,
    /// Simultaneous column borrows live within the current expression/statement, cleared between statements.
    pub soa_stmt_borrows: Vec<(PatId, crate::rules::soa_bounds::SoaColumnAccess), Alloc<'a>>,
    /// Lexical column borrows held by `let`-bound slices/references in enclosing blocks:
    /// `(soa_pat, owner_local, access)`.
    pub soa_let_borrows: Vec<(PatId, Option<PatId>, crate::rules::soa_bounds::SoaColumnAccess), Alloc<'a>>,
    /// Stack of `soa_let_borrows` lengths saved at block entry (`expr_block`).
    pub soa_block_borrow_marks: Vec<usize, Alloc<'a>>,
    /// Stack of `SoaLenEnv` scope marks pushed for `if` branches (`expr_if`).
    pub soa_if_scopes: Vec<crate::rules::soa_bounds::ScopeMark, Alloc<'a>>,
    /// Stack of `SoaLenEnv` scope marks pushed for `for i in col.indices()` loops (`expr_loop`).
    pub soa_loop_scopes: Vec<crate::rules::soa_bounds::ScopeMark, Alloc<'a>>,
    /// Borrowck-safe flow-sensitive smartcast narrowing environment (`rules/smartcast.rs`).
    pub smartcast_env: crate::rules::smartcast::NarrowEnv<'a, 'static>,
    pub frames: Vec<Frame, Alloc<'a>>,
    pub max_frames: usize,
    /// Foreign records whose output, witness, or signature is being instantiated.
    lowering_records: Vec<(crate::world::Question, PTy), Alloc<'a>>,
    record_steps_left: usize,
    lower_scratch: LowerScratch<'a>,
    /// Contiguous ECS-style archetype buckets (`Buckets<ExprId>`) built once per body for
    /// homogeneous batch sweeps and `O(1)` empty-archetype skips.
    pub expr_buckets: crate::zir::Guarded<'a, crate::expr_buckets::ExprBuckets>,
    // Results, by node.
    pub expr_ty: Vec<Ty, Alloc<'a>>,
    /// Whether the walk finished each expression: one no list or parent holds stays `false`,
    /// and the writeback refuses it by name ([`crate::error::Malformed::Unreached`]).
    pub reached: Vec<bool, Alloc<'a>>,
    pub pat_ty: Vec<Ty, Alloc<'a>>,
    pub local_ty: Vec<Ty, Alloc<'a>>,
    // Sparse results, rows read whole.
    /// Adjustments in the order made, indexed by expression via an intrusive LIFO list.
    pub adjust: AdjustLog<'a>,
    /// Generated FromResidual callee and its enclosing question mark.
    pub pending_union_try: Option<(ExprId, PendingTry)>,
    /// Dependent method arguments awaiting their parent substitutions.
    pub(crate) pending_args: Option<crate::rules::lit_path::PendingArgs>,
    /// Conversions on the Err payload only. The match expression itself yields Ok's payload.
    pub try_adjusts: Vec<(ExprId, AdjustKind, Ty), Alloc<'a>>,
    pub callees: Vec<(ExprId, ItemKey, TyList), Alloc<'a>>,
    /// Explicit call arguments and instantiated formals retained through selection.
    pub call_sites: Vec<crate::named_args::CallSite, Alloc<'a>>,
    pub indirect_calls: Vec<crate::effect_row::IndirectCall, Alloc<'a>>,
    /// Provisional overloads awaiting numeric fallback before effect checking.
    pub unresolved_operators: Vec<(ExprId, TyList), Alloc<'a>>,
    pub(super) bindings: crate::zir::Guarded<'a, crate::CallBindings>,
    pub target_ptr_bits: Option<blaze_air::checked_arith::TargetPtrBits>,
    pub arg_specs: &'b [crate::CallArgSpec],
    pub named_fixes: crate::zir::Guarded<'a, blaze_own::cap::Vec<crate::NamedArgFix>>,
    pub arith_policy: crate::CheckedArithPolicy,
    pub arith_report: crate::zir::Guarded<'a, crate::CheckedArithReport>,
    /// Last row per expression, or `usize::MAX` for no row. Allocated on first call.
    callee_head: Vec<usize, Alloc<'a>>,
    callee_links: Vec<CalleeLink, Alloc<'a>>,
    /// What each value or struct path resolved to, at its expression or pattern.
    pub defs: Vec<(At, Def), Alloc<'a>>,
    /// The generic arguments of each constant a value path names whose arguments are not empty
    /// (`<T as Tr>::C`: `[Self, trait args..]`; an inherent impl's constant: the impl's), at its
    /// expression or pattern: written back as `Checked::const_args` and `Checked::pat_const_args`
    /// (rules/lit_path.rs `record_const_args`).
    pub const_args: Vec<(At, TyList), Alloc<'a>>,
    /// PNode represents values and parameters, but has no symbolic sum. Keep
    /// each composite local to this body with its first use for diagnostics.
    /// An open sum still needs substitution before portable writeback.
    symbolic_lengths: crate::zir::Guarded<'a, blaze_hash::cap::OrderMap<blaze_ty::LinearConstExpr<'a>, (Ty, ExprId)>>,
    pub fields: Vec<(ExprId, u32, u32), Alloc<'a>>,
    pub captures: Vec<(ExprId, PatId, CaptureKind), Alloc<'a>>,
    /// Scratch shared by closure coercion probes and final capture analysis.
    /// Every walk starts a new epoch, so snapshots need not save it.
    pub capture_bound: Option<crate::rules::closure::PatEpochSet<'a>>,
    /// The captured places of each closure the place analysis decided, in field order
    /// (capture_places.rs `CapturePlaces::file_places`): the closure, the root binding, the run
    /// of `capture_proj_rows`, how, and the stored type. Written back as
    /// `Checked::capture_places`.
    pub capture_place_rows: Vec<(ExprId, PatId, u32, u32, CaptureKind, Ty), Alloc<'a>>,
    /// Their projections: kind (0 deref, 1 field, 2 index), variant, field, type after.
    pub capture_proj_rows: Vec<(u8, u32, u32, Ty), Alloc<'a>>,
    pub diags: Vec<PendingDiag, Alloc<'a>>,
    /// The steps of every finding's why-chain (`PendingDiag::why` ranges into it), in the
    /// order asked; exported at writeback as the record's `why` column.
    pub why_steps: crate::zir::Guarded<'a, blaze_own::cap::Vec<crate::diag::PendingWhyStep>>,
    alias_work: Vec<(Ty, bool), Alloc<'a>>,
    alias_done: HashMap<Ty, Ty, Alloc<'a>>,
    alias_items: Vec<Ty, Alloc<'a>>,
    /// Resolving an alias while reporting a failed obligation can re-enter selection.
    selection_depth: u32,
    /// Each one-segment value path that did not resolve, and its context's expectation: the
    /// holes `rules::suggest` ranks fixes for at writeback (empty in a body with none).
    pub named_holes: Vec<(ExprId, Expectation), Alloc<'a>>,
    /// The traits whose `dyn` was checked in this body ([`Machine::check_dyn`]: once per trait).
    pub dyn_seen: Vec<ItemKey, Alloc<'a>>,
    /// The number of errors reported: the body is "tainted by errors" when it is not zero.
    pub errors: u32,
    // Queues, processed where rustc processes them.
    pub casts: Vec<CastCheck, Alloc<'a>>,
    /// `asm!` operands to check after fallback (asm.rs).
    pub asms: Vec<crate::asm::AsmCheck, Alloc<'a>>,
    pub numeric: Vec<Ty, Alloc<'a>>,
    /// Where each named inference variable was made, in the order named ([`Machine::fresh_from`],
    /// and an ambiguous projection's answer in `projection_for_use`):
    /// what an E0282 names (rules/writeback.rs `undecided_of`). Rolled back with the variables.
    pub var_origins: Vec<(Ty, crate::diag::VarOrigin), Alloc<'a>>,
    pub diverging: Vec<Ty, Alloc<'a>>,
    pub closures: Vec<PendingClosure, Alloc<'a>>,
    /// Per-`ExprId` rollback-safe index of the FIRST row in `closures` (`usize::MAX` = none),
    /// matching `self.closures.iter().find(|c| c.expr == e).and_then(|c| c.expected_kind)` in `O(1)`.
    closure_first_row: Vec<usize, Alloc<'a>>,
    /// The owner's generic parameter count (parents first), from its signature: a closure of
    /// this body is written back with the arguments `Param(0..own_params)`.
    pub own_params: u32,
    /// Parameter indices and declared const types for this body's nominal closures and futures.
    /// The world owns these rows. Writeback only needs their indices.
    pub own_consts: &'w [(u32, PTy)],
    /// What each capture's use needs of its closure (`analyze_closures`' scratch).
    pub capture_uses: Vec<(ExprId, crate::ty::ClosureKind), Alloc<'a>>,
    /// Each analysed closure's settled kind, for `Checked::closures`.
    pub closure_kinds: Vec<(ExprId, crate::ty::ClosureKind, Option<Ty>), Alloc<'a>>,
    /// Per-`ExprId` settled `ClosureKind` (`0 = None, 1 = Fn, 2 = FnMut, 3 = FnOnce`) for `O(1)`
    /// lookup in `callee_capture_use`.
    closure_kind_by_expr: Vec<u8, Alloc<'a>>,
    pub futures: Vec<PendingFuture, Alloc<'a>>,
    /// Each `.await` in an async context and the future it holds while suspended
    /// (`<T as IntoFuture>::IntoFuture`): part of the enclosing future's interior.
    pub awaited: Vec<(ExprId, Ty), Alloc<'a>>,
    /// Each field a struct update takes from its base (rules/adt.rs `record_fru_fields`): the
    /// struct expression, the field's index in the struct, its type at the struct's arguments.
    /// Written back as `Checked::fru_fields`; rolled back with a probe.
    pub fru_fields: Vec<(ExprId, u32, Ty), Alloc<'a>>,
    /// Each field a base-less struct expression `S { a: 1, .. }` takes from its default
    /// (rules/adt.rs `record_default_fields`): the expression, the field's index in the
    /// variant, the default's key. Written back as `Checked::default_fields`; rolled back with
    /// a probe.
    pub default_fields: Vec<(ExprId, u32, ItemKey), Alloc<'a>>,
    /// Each overloaded index expression that is a mutable place and so calls
    /// `IndexMut::index_mut` (rules/mut_places.rs), in body order. Filled after the walk, so
    /// no probe sees it; written back as `Checked::index_mut`.
    pub index_mut: Vec<ExprId, Alloc<'a>>,
    /// Resolved implicit `using` arguments at call/method sites `(call, ordinal, binding, pass, target_ty)`.
    /// Written back sorted as `Checked::call_using_args`.
    pub call_using_args: Vec<(ExprId, u32, PatId, crate::columns::UsingPassMode, Ty), Alloc<'a>>,
    /// Call/method sites whose callee declared trailing `using` parameters, keyed by call.
    /// Resolved in `rules/using_regions.rs` after `select_all()`.
    pub pending_using_calls: HashMap<ExprId, (ItemKey, TyList), Alloc<'a>>,
    /// Local binding -> owning region/allocator binding `(value_pat, region_pat)` from explicit
    /// `T in r` annotations and unique-region inference. Written back sorted as
    /// `Checked::local_region_owners`.
    pub local_region_owners: Vec<(PatId, PatId), Alloc<'a>>,
    /// The typed lints' findings (rules/args_inline.rs), filed after the end sequence: written
    /// back as `Checked::findings`.
    pub typed_findings: Vec<crate::rules::args_inline::TypedFinding, Alloc<'a>>,
    /// Each field expression whose field is a union's (rules/field.rs), in walk order: read by
    /// the unsafety pass (rules/unsafety.rs), which sorts it.
    pub union_fields: Vec<ExprId, Alloc<'a>>,
    /// Structural union pattern bindings/narrowings (rules/pat.rs, rules/control.rs); rolled back
    /// with a probe and written back sorted as `Checked::union_pats`.
    pub union_pats: Vec<(PatId, UnionPat), Alloc<'a>>,
    /// Per-match narrowing stack for structural union scrutinees (`rules/control.rs`).
    pub match_narrow: Vec<MatchNarrow<'a>, Alloc<'a>>,
    /// Lazily indexed pattern resolutions shared by payload and final coverage checks.
    pub matrix_scratch: Option<blaze_own::Box<crate::rules::match_exhaust::MatrixScratch<'a>, Alloc<'a>>>,
    /// Registered structural record schemas -> ranges into `record_names`.
    pub record_schemas: Vec<(RecordSchema, List), Alloc<'a>>,
    /// Canonical sorted field names referenced by `record_schemas`.
    pub record_names: Vec<Name, Alloc<'a>>,
    /// Owner-assumed `where R: Lacks<field>` row-polymorphism bounds (`rules/row_poly.rs`).
    pub(crate) assumed_row_lacks: Vec<(Ty, Name), Alloc<'a>>,
    /// Required `row: Lacks<field>` obligations from callee bounds or open-record extensions.
    pub(crate) required_row_lacks: Vec<(Ty, Name, Cause), Alloc<'a>>,
    /// Most recent typed row-unification failure (upgrading `DiagCode::Mismatch` in `Machine::diag`).
    pub(crate) last_row_error: Option<(DiagCode, Name)>,
    /// What the unsafety pass could not decide (rules/unsafety.rs): written back as
    /// `Checked::undecided`, never a pass and never an error.
    pub undecided: Vec<crate::rules::unsafety::Undecided, Alloc<'a>>,
    pub coerce_many: Vec<CoerceMany, Alloc<'a>>,
    /// Each coercion site's value sources so far, `(expression, next_idx)`, linked in push order
    /// from `CoerceMany::first_source` (`u32::MAX` terminates); a `!` source is not listed.
    pub coerce_sources: Vec<(ExprId, u32), Alloc<'a>>,
    /// Lazily cached `Name -> first index` maps for ADTs/variants/records with `> 16` entries.
    name_index: Map<NameIndexKey, Map<Name, u32, FixedState, Alloc<'a>>, FixedState, Alloc<'a>>,
    pub breaks: Vec<BreakCtx, Alloc<'a>>,
    /// Async blocks introduce return sites but leave the enclosing closure unchanged.
    pub closure_stack: Vec<ExprId, Alloc<'a>>,
    /// The innermost body's return site (function, closure or async block).
    pub ret_sites: Vec<u32, Alloc<'a>>,
    pub const_block_depth: u32,
    /// Walk-local evidence. Consumers can recover the expansion from the body.
    const_try_discharges: Vec<blaze_air::const_eval_seam::ConstTryDischarge, Alloc<'a>>,
    /// One per open body, as `ret_sites`: whether it is async (where `.await` may be).
    pub async_sites: Vec<bool, Alloc<'a>>,
    /// Arguments whose formal input the call's expected type made unsized (`str`, a slice, a
    /// trait object): the type, an `RvalueLikeUnsized` hint for the argument only
    /// (rules/expect_inputs.rs), taken when the argument is checked.
    pub unsized_arg_hints: Vec<(ExprId, Ty), Alloc<'a>>,
    pub deferred: crate::zir::Guarded<'a, DeferredChecks>,
    /// While set, `lower` makes an opaque its hidden type's variable (rules/opaque_def.rs).
    pub opening: bool,
    /// While a trait fn's signature is instantiated at a CONCRETE `Self` (rules/rpitit_use.rs):
    /// each of its `impl Trait`s that is a synthetic associated type of the trait, as (the
    /// opaque, the trait, the type's name). `lower` makes such an opaque the projection
    /// `<Self as Tr>::{name}`, which the impl's row normalizes. Empty otherwise.
    pub rpitit: crate::zir::Guarded<'a, blaze_own::cap::Vec<(ItemKey, ItemKey, Name)>>,
    /// The promoted borrows (rules/promote.rs `analyze_promotions`), sorted by expression.
    pub promoted: Vec<ExprId, Alloc<'a>>,
    /// Each projection lowered while instantiating a callee's signature at a call: the call,
    /// the trait, the name, `[Self, trait args..]` (src/selected.rs; written back as
    /// `Checked::selected`). Rolled back with a probe.
    /// A trait predicate with erased lifetime arguments has no associated name.
    pub projected: Vec<(ExprId, ItemKey, Option<Name>, TyList), Alloc<'a>>,
    /// Set while the body's OWN signature is lowered (rules/control.rs): each projection in it
    /// is a `projected` row at the body's root, so the borrow check maps it through the
    /// selected impl's associated type (borrow lowering `Lower::lay_through_impl`).
    pub sig_rows: bool,
    /// Only a checked ZIR signature can establish non-public visibility.
    pub(crate) verified_private_sig: bool,
    /// What an auto-trait goal of a future that failed only on the superset interior becomes:
    /// the gap, or under `check_deferring` a stalled row (src/stalled.rs).
    pub interior: crate::stalled::Interior,
    /// Futures needing suspension analysis and their original solver witness variables.
    /// The body check computes their candidate tuples separately for flow's input.
    pub pending_witnesses: Vec<(usize, Ty), Alloc<'a>>,
    /// The stalled auto-trait goals, in the order they failed (src/stalled.rs).
    pub stalled: Vec<crate::stalled::PendingStalled, Alloc<'a>>,
    /// The place of the node the walk is checking (set by `run` for each frame): the cause of
    /// the projection goals [`Machine::unify`] defers, so one that fails later is a finding at
    /// the expression, pattern or statement that related the types (rule 19).
    pub place: Cause,
    /// When the owner's return signature contains any `_` placeholder (`-> _`, `-> Option<_>`,
    /// `-> Result<T, _>`), the lowered output type whose finalized concrete type is exported as
    /// `Checked::inferred_output`.
    pub inferred_output_ty: Option<Ty>,
    /// When the owner's return signature is `Result<T, _>` (or `T ! _`), the inference variable
    /// representing the error slot while collecting error members from `Err(...)` and `?`.
    pub inferred_err_var: Option<Ty>,
    /// The owner's signature as the body sees it (rules/control.rs `start_body`): its inputs
    /// and its output, when the owner is a fn. What a `become`'s callee must match.
    pub own_sig: Option<(TyList, Ty)>,
}

impl<'b, 'w, 'c, 'a, W: World, C: TypeCtx> Machine<'b, 'w, 'c, 'a, W, C> {
    pub(crate) fn new_in(
        body: BodyView<'b>,
        reads: Reads<'w, 'a, W>,
        ty: &'c mut C,
        plant: Plant,
        alloc: Alloc<'a>,
    ) -> Result<Machine<'b, 'w, 'c, 'a, W, C>, CheckError> {
        // All dense ID columns and the expression buckets must fit their u32 offsets.
        let mut nodes = 0u32;
        for len in [body.exprs.len(), body.pats.len(), body.stmts.len()] {
            let len = crate::table_index(len)?;
            nodes = nodes.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
        }
        if row_index(nodes) > MAX_BODY_NODES {
            return Err(CheckError::Limit(Limit::Frames));
        }
        let empty = ty.mk_list(&[])?;
        let unit = ty.mk(TyView::Tuple(empty))?;
        let str_ = ty.mk(TyView::Str)?;
        let common = Common {
            unit,
            bool_: ty.mk(TyView::Bool)?,
            char_: ty.mk(TyView::Char)?,
            str_,
            static_str: ty.mk(TyView::Ref(Mutbl::Not, str_))?,
            never: ty.mk(TyView::Never)?,
            err: ty.mk(TyView::Error)?,
            usize_: ty.mk(TyView::Uint(UintTy::Usize))?,
            u8_: ty.mk(TyView::Uint(UintTy::U8))?,
            i32_: ty.mk(TyView::Int(IntTy::I32))?,
            f64_: ty.mk(TyView::Float(FloatTy::F64))?,
            empty,
        };
        let err = common.err;
        let expr_buckets = crate::expr_buckets::ExprBuckets::build(&body, alloc)?;
        let n_exprs = body.exprs.len();
        let mut expr_ty = Vec::try_with_capacity_in(n_exprs, alloc)
            .map_err(crate::error::table_alloc)?;
        expr_ty.resize(n_exprs, err);
        let mut reached = Vec::try_with_capacity_in(n_exprs, alloc)
            .map_err(crate::error::table_alloc)?;
        reached.resize(n_exprs, false);
        let mut closure_first_row = Vec::try_with_capacity_in(n_exprs, alloc)
            .map_err(crate::error::table_alloc)?;
        closure_first_row.resize(n_exprs, usize::MAX);
        let mut closure_kind_by_expr = Vec::try_with_capacity_in(n_exprs, alloc)
            .map_err(crate::error::table_alloc)?;
        closure_kind_by_expr.resize(n_exprs, 0u8);
        let mut pat_ty = Vec::try_with_capacity_in(body.pats.len(), alloc)
            .map_err(crate::error::table_alloc)?;
        pat_ty.resize(body.pats.len(), err);
        let mut local_ty = Vec::try_with_capacity_in(body.pats.len(), alloc)
            .map_err(crate::error::table_alloc)?;
        local_ty.resize(body.pats.len(), err);
        let mut record_schemas = Vec::new_in(alloc);
        let mut record_names = Vec::new_in(alloc);
        let mut names_len = 0u32;
        let mut seen = HashSet::new_in(alloc);
        for (schema, names) in body.types.record_schemas() {
            if !seen.insert(schema) {
                continue;
            }
            ty.remember_schema(schema, names);
            let len = crate::table_index(names.len())?;
            let list = if len == 0 {
                List::EMPTY
            } else {
                let start = names_len;
                names_len = names_len.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
                record_names.extend_from_slice(names);
                List { start, len }
            };
            record_schemas.push((schema, list));
        }
        let mut expr_modes: Vec<FnMode, Alloc<'a>> = Vec::new_in(alloc);
        let mut expr_closures = Vec::new_in(alloc);
        if body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default) {
            expr_closures = Vec::try_with_capacity_in(n_exprs, alloc).map_err(crate::error::table_alloc)?;
            expr_closures.resize(n_exprs, None);
        }
        let mut ghost_bindings: Vec<bool, Alloc<'a>> = Vec::new_in(alloc);
        if body.fn_mode != FnMode::Exec || body.needs_erasure() {
            expr_modes.resize(n_exprs, body.fn_mode);
            ghost_bindings.resize(body.pats.len(), false);
        }
        Ok(Machine {
            mode: body.fn_mode,
            return_boundary: 0,
            expr_modes,
            expr_closures,
            ghost_bindings,
            logical_vars: HashMap::new_in(alloc),
            body,
            reads,
            ty,
            plant,
            common,
            ret: err,
            diverges: false,
            suspends: false,
            in_device_body: false,
            uniformity: crate::rules::uniformity::UniformityTracker::new_in(alloc),
            soa_len_env: crate::zir::Guarded::new(crate::rules::soa_bounds::SoaLenEnv::new(), alloc),
            soa_locals: Vec::new_in(alloc),
            soa_col_exprs: Vec::new_in(alloc),
            soa_slice_locals: Vec::new_in(alloc),
            soa_stmt_borrows: Vec::new_in(alloc),
            soa_let_borrows: Vec::new_in(alloc),
            soa_block_borrow_marks: Vec::new_in(alloc),
            soa_if_scopes: Vec::new_in(alloc),
            soa_loop_scopes: Vec::new_in(alloc),
            smartcast_env: crate::rules::smartcast::NarrowEnv::new_in(alloc),
            frames: Vec::new_in(alloc),
            lowering_records: Vec::new_in(alloc),
            record_steps_left: MAX_TYPE_STEPS,
            lower_scratch: LowerScratch::new_in(alloc),
            max_frames: body.nodes().saturating_mul(4).saturating_add(64),
            expr_buckets,
            expr_ty,
            reached,
            pat_ty,
            local_ty,
            adjust: AdjustLog::new_in(body.exprs.len(), alloc),
            pending_union_try: None,
            pending_args: None,
            try_adjusts: Vec::new_in(alloc),
            callees: Vec::new_in(alloc),
            call_sites: Vec::new_in(alloc),
            indirect_calls: Vec::new_in(alloc),
            unresolved_operators: Vec::new_in(alloc),
            bindings: crate::zir::Guarded::new(crate::CallBindings::new(), alloc),
            target_ptr_bits: None,
            arg_specs: &[],
            named_fixes: crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc),
            arith_policy: crate::CheckedArithPolicy::RecordAndWitness,
            arith_report: crate::zir::Guarded::new(crate::CheckedArithReport::new(), alloc),
            callee_head: Vec::new_in(alloc),
            callee_links: Vec::new_in(alloc),
            defs: Vec::new_in(alloc),
            const_args: Vec::new_in(alloc),
            symbolic_lengths: crate::zir::Guarded::new(blaze_hash::cap::OrderMap::new(), alloc),
            fields: Vec::new_in(alloc),
            captures: Vec::new_in(alloc),
            capture_bound: None,
            capture_place_rows: Vec::new_in(alloc),
            capture_proj_rows: Vec::new_in(alloc),
            diags: Vec::new_in(alloc),
            why_steps: crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc),
            alias_work: Vec::new_in(alloc),
            alias_done: HashMap::new_in(alloc),
            alias_items: Vec::new_in(alloc),
            selection_depth: 0,
            named_holes: Vec::new_in(alloc),
            dyn_seen: Vec::new_in(alloc),
            errors: 0,
            casts: Vec::new_in(alloc),
            asms: Vec::new_in(alloc),
            numeric: Vec::new_in(alloc),
            var_origins: Vec::new_in(alloc),
            diverging: Vec::new_in(alloc),
            closures: Vec::new_in(alloc),
            closure_first_row,
            own_params: 0,
            own_consts: &[],
            capture_uses: Vec::new_in(alloc),
            closure_kinds: Vec::new_in(alloc),
            closure_kind_by_expr,
            futures: Vec::new_in(alloc),
            awaited: Vec::new_in(alloc),
            fru_fields: Vec::new_in(alloc),
            default_fields: Vec::new_in(alloc),
            index_mut: Vec::new_in(alloc),
            call_using_args: Vec::new_in(alloc),
            pending_using_calls: HashMap::new_in(alloc),
            local_region_owners: Vec::new_in(alloc),
            typed_findings: Vec::new_in(alloc),
            union_fields: Vec::new_in(alloc),
            union_pats: Vec::new_in(alloc),
            match_narrow: Vec::new_in(alloc),
            matrix_scratch: None,
            record_schemas,
            record_names,
            assumed_row_lacks: Vec::new_in(alloc),
            required_row_lacks: Vec::new_in(alloc),
            last_row_error: None,
            undecided: Vec::new_in(alloc),
            coerce_many: Vec::new_in(alloc),
            coerce_sources: Vec::new_in(alloc),
            name_index: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            breaks: Vec::new_in(alloc),
            ret_sites: Vec::new_in(alloc),
            const_block_depth: 0,
            const_try_discharges: Vec::new_in(alloc),
            closure_stack: Vec::new_in(alloc),
            async_sites: Vec::new_in(alloc),
            unsized_arg_hints: Vec::new_in(alloc),
            deferred: crate::zir::Guarded::new(DeferredChecks::new(), alloc),
            opening: false,
            rpitit: crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc),
            promoted: Vec::new_in(alloc),
            projected: Vec::new_in(alloc),
            sig_rows: false,
            verified_private_sig: false,
            interior: crate::stalled::Interior::Gap,
            pending_witnesses: Vec::new_in(alloc),
            stalled: Vec::new_in(alloc),
            place: Cause::Body,
            inferred_output_ty: None,
            inferred_err_var: None,
            own_sig: None,
            alloc,
        })
    }

    /// Calls finish after their arguments, which may themselves have appended rows.
    #[inline]
    pub(crate) fn record_callee(&mut self, e: ExprId, item: ItemKey, args: TyList) {
        if self.callee_head.is_empty() {
            self.callee_head.resize(self.body.exprs.len(), usize::MAX);
        }
        let row = self.callees.len();
        let head = self.callee_head.get_mut(e.ix());
        let prev = head.as_ref().map_or(usize::MAX, |slot| **slot);
        let first = self.callee_links.get(prev).map_or(row, |link| link.first);
        self.callee_links.push(CalleeLink { first, prev });
        self.callees.push((e, item, args));
        // Publish only complete rows. A probe unwinding during either push has no new row to unlink.
        if let Some(slot) = head {
            *slot = row;
        }
    }

    #[inline]
    pub(crate) fn first_callee_row(&self, e: ExprId) -> Option<usize> {
        let &head = self.callee_head.get(e.ix())?;
        self.callee_links.get(head).map(|link| link.first)
    }

    #[inline]
    pub(crate) fn last_callee(&self, e: ExprId) -> Option<(ItemKey, TyList)> {
        let &head = self.callee_head.get(e.ix())?;
        self.callees.get(head).map(|&(_, item, args)| (item, args))
    }

    #[inline]
    pub(crate) fn has_callee(&self, e: ExprId) -> bool {
        self.callee_head.get(e.ix()).is_some_and(|&head| head != usize::MAX)
    }

    /// Appends a pending closure row and records its first-row index in `closure_first_row`.
    #[inline]
    pub(crate) fn record_closure(&mut self, pending: PendingClosure) {
        let row_idx = self.closures.len();
        if let Some(slot) = self.closure_first_row.get_mut(pending.expr.ix()) {
            if *slot == usize::MAX {
                *slot = row_idx;
            }
        }
        self.closures.push(pending);
    }

    /// First recorded closure row, including its return site for effect propagation.
    #[inline]
    pub(crate) fn pending_closure(&self, e: ExprId) -> Option<&PendingClosure> {
        self.closures.get(*self.closure_first_row.get(e.ix())?)
    }

    #[inline]
    pub(crate) fn closure_expected_kind_of(&self, e: ExprId) -> Option<crate::ty::ClosureKind> {
        self.pending_closure(e)?.expected_kind
    }

    /// Appends a settled closure kind row and populates the `O(1)` `closure_kind_by_expr` index.
    #[inline]
    pub(crate) fn record_closure_kind(&mut self, owner: ExprId, kind: crate::ty::ClosureKind, upvars: Option<Ty>) {
        if let Some(slot) = self.closure_kind_by_expr.get_mut(owner.ix()) {
            if *slot == 0 {
                *slot = encode_closure_kind(kind);
            }
        }
        self.closure_kinds.push((owner, kind, upvars));
    }

    /// `O(1)` lookup of the settled `ClosureKind` for closure `e`.
    #[inline]
    pub(crate) fn closure_kind_of(&self, e: ExprId) -> Option<crate::ty::ClosureKind> {
        decode_closure_kind(self.closure_kind_by_expr.get(e.ix()).copied().unwrap_or(0))
    }

    // The stack.

    /// Runs frames until the stack is empty.
    pub(crate) fn run(&mut self) -> Result<(), Stop> {
        let bound = self.body.nodes().saturating_mul(16).saturating_add(1040);
        let mut steps = 0u32;
        while let Some(f) = self.frames.pop() {
            steps = steps.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))?;
            if row_index(steps) > bound {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if self.reads.logging() {
                let bytes = self.state_bytes();
                self.reads.at(steps, bytes);
            }
            // A statement's place is its pattern or expression (statements keep no range); an
            // item statement relates nothing, so the place before it stays.
            self.place = match f.node {
                Node::Expr(e) => Cause::Expr(e),
                Node::Pat(p) => Cause::Pat(p),
                Node::Stmt(s) => match self.body.stmt(s)? {
                    crate::body::Stmt::Let { pat, .. } => Cause::Pat(pat),
                    crate::body::Stmt::Expr { expr, .. } => Cause::Expr(expr),
                    crate::body::Stmt::Item => self.place,
                },
            };
            self.mode = f.mode;
            self.return_boundary = f.return_boundary;
            match f.node {
                Node::Expr(e) => self.step_expr(f, e)?,
                Node::Pat(p) => {
                    if f.mode != FnMode::Exec {
                        let slot = self.ghost_bindings.get_mut(p.ix())
                            .ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                        *slot = true;
                    }
                    self.step_pat(f, p)?;
                }
                Node::Stmt(s) => self.step_stmt(f, s)?,
            }
        }
        self.mode = self.body.fn_mode;
        self.return_boundary = 0;
        // Past the walk no node is being checked: a relation made now (fallback) names its
        // own place through `unify_at`, or has none.
        self.place = Cause::Body;
        // An inference binding does not prove an identity between distinct
        // polynomials. Report the conflicting count at its source.
        if !self.symbolic_lengths.is_empty() {
            let mut seen = crate::zir::Guarded::new(blaze_hash::cap::Set::new(), self.alloc);
            let mut conflict = None;
            for &(length, count) in self.symbolic_lengths.values() {
                let resolved = self.ty.shallow_resolve(length);
                let fresh = matches!(self.ty.view(resolved), TyView::ConstInfer(_))
                    && with alloc = self.alloc { seen.value_mut().try_insert(resolved) }
                        .map_err(|r| crate::error::table_alloc(r.why))?;
                if !fresh {
                    conflict = Some((count, resolved));
                    break;
                }
            }
            if let Some((count, resolved)) = conflict {
                self.diag(DiagCode::Mismatch, At::Expr(count), About::found(resolved));
            }
        }
        if self.own_params != 0 && (!self.closures.is_empty() || !self.futures.is_empty()) {
            self.own_consts = self.reads.const_params(self.body.owner)?.params;
        }
        Ok(())
    }

    /// The checker's live state in bytes, for the ask log: what a saved state would hold (the
    /// frames and the columns written so far; the type context's tables are not counted).
    fn state_bytes(&self) -> u64 {
        let b = core::mem::size_of::<Frame>() * self.frames.len()
            + core::mem::size_of_val(self.diags.as_slice())
            + core::mem::size_of::<(ExprId, AdjustKind, Ty)>() * self.adjust.len()
            + core::mem::size_of_val(self.try_adjusts.as_slice())
            + core::mem::size_of_val(self.callees.as_slice())
            + core::mem::size_of_val(self.const_try_discharges.as_slice())
            + core::mem::size_of_val(self.defs.as_slice())
            + core::mem::size_of_val(self.fields.as_slice())
            + core::mem::size_of_val(self.captures.as_slice())
            + core::mem::size_of_val(self.capture_place_rows.as_slice())
            + core::mem::size_of_val(self.capture_proj_rows.as_slice())
            + core::mem::size_of_val(self.casts.as_slice())
            + core::mem::size_of_val(self.asms.as_slice())
            + core::mem::size_of_val(self.numeric.as_slice())
            + core::mem::size_of_val(self.closures.as_slice());
        blaze_own::blaze_int::Cast::<usize, u64>::widen(b)
    }

    pub(crate) fn push(&mut self, f: Frame) -> Result<(), Stop> {
        if self.frames.len() >= self.max_frames {
            return Err(CheckError::Limit(Limit::Frames).into());
        }
        self.frames.push(f);
        Ok(())
    }

    fn frame(&self, node: Node, expect: Expectation, then: Then) -> Frame {
        let err = self.common.err;
        Frame {
            node,
            mode: self.mode,
            return_boundary: self.return_boundary,
            clause: false,
            erased_block: false,
            state: 0,
            saved: false,
            expect,
            then,
            a: 0,
            b: 0,
            c: 0,
            t: err,
            u: err,
            l: self.common.empty,
        }
    }

    pub(crate) fn has_logical_code(&self) -> bool {
        !self.expr_modes.is_empty()
    }

    pub(crate) fn ghost_binding(&self, p: PatId) -> bool {
        self.ghost_bindings.get(p.ix()).copied().unwrap_or(false)
    }

    pub(crate) fn expr_mode(&self, e: ExprId) -> FnMode {
        self.expr_modes.get(e.ix()).copied().unwrap_or(self.body.fn_mode)
    }

    pub(crate) fn checked_expr_ty(&self, e: ExprId) -> Result<Ty, CheckError> {
        self.expr_ty.get(e.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(e)))
    }

    pub(crate) fn checked_local_ty(&self, p: PatId) -> Result<Ty, CheckError> {
        self.local_ty.get(p.ix()).copied().ok_or(CheckError::Malformed(Malformed::Pat(p)))
    }

    pub(crate) fn checked_pat_ty(&self, p: PatId) -> Result<Ty, CheckError> {
        self.pat_ty.get(p.ix()).copied().ok_or(CheckError::Malformed(Malformed::Pat(p)))
    }

    pub(crate) fn snapshot_local(&mut self, p: PatId) -> Result<Ty, Stop> {
        let t = self.checked_local_ty(p)?;
        if self.mode == FnMode::Exec || self.ghost_binding(p) {
            return Ok(t);
        }
        self.logical_type(t)
    }

    pub(crate) fn logical_type(&mut self, t: Ty) -> Result<Ty, Stop> {
        if !self.ty.ty_flags(t).has(TyFlags::HAS_INFER) {
            return Ok(t);
        }
        self.normalize_aliases(t, AliasUse::Snapshot)
    }

    pub(crate) fn settle_logical_reads(&mut self) -> Result<(), Stop> {
        if self.logical_vars.is_empty() {
            return Ok(());
        }
        let vars = core::mem::replace(&mut self.logical_vars, HashMap::new_in(self.alloc));
        // Equality can bind another runtime variable or emit a diagnostic.
        // Visit in type-ID order, independent of the hash table's bucket layout.
        let mut ordered = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            ordered.try_extend_from_iter(vars.iter().map(|(&runtime, &(logical, at))| (runtime, logical, at)))
                .map_err(crate::error::table_alloc)?;
        }
        ordered.sort_unstable_by_key(|&(runtime, _, _)| runtime.0);
        for &(runtime, logical, at) in ordered.iter() {
            let resolved = self.ty.resolve(runtime)?;
            if self.ty.ty_flags(resolved).has(TyFlags::HAS_INFER) {
                self.logical_vars.insert(runtime, (logical, at));
            } else {
                self.demand_eq(at, resolved, logical)?;
            }
        }
        Ok(())
    }

    pub(crate) fn push_clause(&mut self, e: ExprId, predicate: bool) -> Result<(), Stop> {
        let mut f = self.frame(Node::Expr(e), Expectation::None, Then::Nothing);
        f.mode = FnMode::Spec;
        f.return_boundary = self.ret_sites.len();
        f.clause = true;
        if predicate {
            f.expect = Expectation::HasType(self.common.bool_);
            f.then = Then::Coerce { to: self.common.bool_, two_phase: false };
        }
        self.push(f)
    }

    /// Pushes the check of `e`.
    pub(crate) fn push_expr(&mut self, e: ExprId, expect: Expectation, then: Then) -> Result<(), Stop> {
        let f = self.frame(Node::Expr(e), expect, then);
        self.push(f)
    }

    /// Pushes the check of `e` coerced to `to` (`check_expr_coercible_to_type`).
    pub(crate) fn push_coercible(&mut self, e: ExprId, to: Ty) -> Result<(), Stop> {
        self.push_expr(e, Expectation::HasType(to), Then::Coerce { to, two_phase: false })
    }

    /// Pushes the check of `e` against `to`, `!` allowed (`check_expr_has_type_or_error`).
    pub(crate) fn push_has_type(&mut self, e: ExprId, to: Ty) -> Result<(), Stop> {
        self.push_expr(e, Expectation::HasType(to), Then::Demand(to))
    }

    /// Pushes the check of pattern `p` against `expected` with default binding mode `mode`
    /// (0 move, 1 `ref`, 2 `ref mut`).
    pub(crate) fn push_pat(&mut self, p: PatId, expected: Ty, mode: u32) -> Result<(), Stop> {
        let mut f = self.frame(Node::Pat(p), Expectation::HasType(expected), Then::Nothing);
        f.a = mode;
        self.push(f)
    }

    pub(crate) fn push_stmt(&mut self, s: StmtId) -> Result<(), Stop> {
        let mut f = self.frame(Node::Stmt(s), Expectation::None, Then::Nothing);
        if self.body.ghost_let(s) {
            f.mode = FnMode::Spec;
            f.return_boundary = self.ret_sites.len();
        }
        self.push(f)
    }

    /// Pushes `f` back to resume at `state`.
    pub(crate) fn resume(&mut self, mut f: Frame, state: u8) -> Result<(), Stop> {
        f.state = state;
        self.push(f)
    }

    fn step_expr(&mut self, mut f: Frame, e: ExprId) -> Result<(), Stop> {
        if f.state == 0 {
            // `check_expr_with_expectation_and_args`: the divergence of what came before is
            // saved and the expression starts at "maybe".
            f.saved = self.diverges;
            self.diverges = false;
        }
        let expr = self.body.expr(e)?;
        if f.state == 0 && !self.expr_closures.is_empty() {
            *self.expr_closures.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? =
                self.closure_stack.last().copied();
        }
        if f.state == 0 && !self.expr_modes.is_empty() {
            if self.body.verification_block(e) {
                let proof = self.body.proof_blocks.binary_search(&e).is_ok();
                if proof && f.mode == FnMode::Spec {
                    self.diag(DiagCode::ModeControl, At::Expr(e), About::Rule {
                        rule: "mode.proof", says: "a specification cannot enter a proof block",
                    });
                }
                f.erased_block = f.mode == FnMode::Exec;
                if f.erased_block {
                    f.expect = Expectation::None;
                }
                let inner = if proof { FnMode::Proof } else { FnMode::Spec };
                if f.mode != inner {
                    f.return_boundary = self.ret_sites.len();
                    self.return_boundary = f.return_boundary;
                    f.mode = inner;
                    self.mode = inner;
                }
            }
            *self.expr_modes.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = f.mode;
        }
        if self.mode != FnMode::Exec {
            use crate::body::Expr;
            let exit = matches!(expr, Expr::Return { .. } | Expr::Become { .. })
                && self.return_boundary != 0 && self.ret_sites.len() <= self.return_boundary;
            let jump = matches!(expr, Expr::Break { target, .. } | Expr::Continue { target }
                if self.expr_mode(target) != self.mode);
            if exit || jump || matches!(expr, Expr::Do(_) | Expr::Await(_)) {
                return self.forbidden_control(f, e, expr);
            }
        }
        if let Flow::Done(ty) = self.expr_rule(f, e, expr)? {
            if f.erased_block || f.clause {
                self.diverges = false;
            }
            let value = if f.erased_block {
                self.mode = FnMode::Exec;
                self.return_boundary = 0;
                self.common.unit
            } else {
                ty
            };
            self.finish_expr(f, e, value)?;
            if f.clause {
                self.diverges = f.saved;
            }
        }
        Ok(())
    }

    /// Check the operand without feeding its type into the enclosing return or break site.
    fn forbidden_control(&mut self, f: Frame, e: ExprId, expr: crate::body::Expr) -> Result<(), Stop> {
        use crate::body::Expr;
        if f.state == 0 {
            if matches!(expr, Expr::Await(_)) {
                self.deny_edition_async(At::Expr(e));
            }
            self.diag(DiagCode::ModeControl, At::Expr(e), About::Rule {
                rule: "mode.control", says: "verification code cannot suspend or escape its checking mode",
            });
            if let Expr::Return { value: Some(v) } | Expr::Break { value: Some(v), .. }
                | Expr::Become { value: v } | Expr::Do(v) | Expr::Await(v) = expr
            {
                self.resume(f, 1)?;
                return self.push_expr(v, Expectation::None, Then::Nothing);
            }
        }
        self.finish_expr(f, e, self.common.err)
    }

    pub(crate) fn const_try_discharges(&self) -> &[blaze_air::const_eval_seam::ConstTryDischarge] {
        self.const_try_discharges.as_slice()
    }

    pub(crate) fn record_const_try_discharge(
        &mut self,
        site: blaze_air::const_eval_seam::ConstTryDischarge,
    ) -> Result<(), Stop> {
        self.const_try_discharges.try_push(site).map_err(|r| crate::error::table_alloc(r.why))?;
        Ok(())
    }

    /// Record synthetic const termination for dense writeback without a return site.
    pub(crate) fn finish_const_residual(&mut self, e: ExprId) -> Result<(), Stop> {
        let f = self.frame(Node::Expr(e), Expectation::None, Then::Nothing);
        self.finish_expr(f, e, self.common.never)
    }

    /// Writes `e`'s type, folds divergence, and sends the result where `f.then` says.
    fn finish_expr(&mut self, f: Frame, e: ExprId, ty: Ty) -> Result<(), Stop> {
        *self.expr_ty.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = ty;
        *self.reached.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = true;
        if self.in_device_body {
            self.record_expr_uniformity(e, ty)?;
        }
        if self.is_never(ty) {
            self.diverges = true;
        }
        self.diverges |= f.saved;
        self.ret = match f.then {
            Then::Nothing => ty,
            Then::Coerce { to, two_phase } => {
                // `demand_coerce_diag`: the target with the pending obligations selected first.
                let to = self.resolve_with_obligations(to)?;
                if !self.coerce(Some(e), ty, to, two_phase)? {
                    let code = if self.is_uniformity_narrowing(ty, to)? {
                        DiagCode::UniformityNarrowing
                    } else {
                        DiagCode::Mismatch
                    };
                    self.diag(code, At::Expr(e), About::types(to, ty));
                }
                to
            }
            Then::Demand(to) => {
                self.demand_has_type(e, ty, to)?;
                to
            }
            Then::CoerceMany(site) => {
                self.coerce_many_push(site, Source::Expr(e), ty)?;
                ty
            }
        };
        Ok(())
    }

    /// `check_expr_has_type_or_error`'s demand: `!` becomes any type by `NeverToAny`; otherwise
    /// the types must be equal.
    pub(crate) fn demand_has_type(&mut self, e: ExprId, ty: Ty, to: Ty) -> Result<(), Stop> {
        if self.is_never(ty) && !self.is_never(to) {
            self.adjust.push((e, AdjustKind::NeverToAny, to));
            if self.is_ty_var(to) {
                self.diverging.push(to);
            }
            return Ok(());
        }
        if !self.unify(to, ty)? {
            self.diag(DiagCode::Mismatch, At::Expr(e), About::types(to, ty));
        }
        Ok(())
    }

    // Coercion sites.

    pub(crate) fn checked_coerce_site(&self, site: u32) -> Result<CoerceMany, CheckError> {
        self.coerce_many.get(row_index(site)).copied().ok_or(CheckError::Malformed(Malformed::List {
            column: "coerce_many", start: site, len: 1,
        }))
    }

    pub(crate) fn checked_coerce_source(&self, index: u32) -> Result<(ExprId, u32), CheckError> {
        self.coerce_sources.get(row_index(index)).copied().ok_or(CheckError::Malformed(Malformed::List {
            column: "coerce_sources", start: index, len: 1,
        }))
    }

    pub(crate) fn new_coerce_many(&mut self, expected: Ty) -> Result<u32, Stop> {
        let at = crate::table_index(self.coerce_many.len())?;
        self.coerce_many.push(CoerceMany {
            expected,
            final_ty: None,
            pushed: 0,
            first_source: u32::MAX,
            last_source: u32::MAX,
            first_never: u32::MAX,
        });
        Ok(at)
    }

    /// `CoerceMany::coerce` (and `coerce_forced_unit` for [`Source::Unit`]). A mismatch is
    /// reported at the source's own expression: the forced `()` names the block, `break` or
    /// `return` it stands for, so no finding of a site has an empty place.
    /// The hint a site's next source is checked with (`coerce.expected_ty()` in rustc's
    /// `check_expr_array`, `check_expr_break` and `check_return_or_body_tail`). While the site's
    /// expected type is an unresolved type variable, the merged type so far is the hint: rustc
    /// binds that variable when the first source is coerced to it, but `coerce_many_push` leaves
    /// it unbound on source 0 so later sources may widen the LUB (#2889). Without this a later
    /// tuple `(b"xy", &w)` after `(b"ab" as &[u8], &v)` had no field-wise expectation, kept
    /// `&[u8; 2]`, and was refused (E0308 IncompatibleArms). The hint only guides the source's
    /// own coercions (a tuple's fields, a closure's signature, a literal's type); the source
    /// still joins the site through `coerce_many_push`.
    pub(crate) fn coerce_many_hint(&mut self, site: u32) -> Ty {
        let Ok(cm) = self.checked_coerce_site(site) else { return self.common.err };
        let expected = self.ty.shallow_resolve(cm.expected);
        if !self.is_ty_var(expected) {
            return expected;
        }
        match cm.final_ty {
            Some(t) if !self.is_err(t) => t,
            Some(_) | None => expected,
        }
    }

    fn next_coerce_source(&self) -> Result<u32, CheckError> {
        // MAX terminates both the ordinary and diverging source lists.
        if self.coerce_sources.len() >= row_index(u32::MAX) {
            return Err(CheckError::Limit(Limit::Table));
        }
        crate::table_index(self.coerce_sources.len())
    }

    pub(crate) fn coerce_many_push(&mut self, site: u32, source: Source, ty: Ty) -> Result<(), Stop> {
        let (e, at) = match source {
            Source::Expr(e) => (Some(e), At::Expr(e)),
            Source::Unit(of) => (None, At::Expr(of)),
        };
        let cm = self.checked_coerce_site(site)?;
        let bad_site = CheckError::Malformed(Malformed::List { column: "coerce_many", start: site, len: 1 });
        let ty = self.try_structurally_resolve(ty)?;
        let merged = self.ty.shallow_resolve(cm.final_ty.unwrap_or(cm.expected));
        if self.is_err(ty) || self.is_err(merged) {
            self.coerce_many.get_mut(row_index(site)).ok_or(bad_site)?.final_ty = Some(self.common.err);
            return Ok(());
        }
        // A diverging source (`!`) does not constrain the site's type yet; its `NeverToAny`
        // adjustment is recorded once the site's final merged type is settled in
        // `coerce_many_complete`.
        if let Some(e) = e {
            if self.is_never(ty) {
                let idx = self.next_coerce_source()?;
                self.coerce_sources.push((e, cm.first_never));
                self.coerce_many.get_mut(row_index(site)).ok_or(bad_site)?.first_never = idx;
                return Ok(());
            }
        }
        // When `expected` is an unconstrained general type variable (e.g. `?V` from `&[?V]`),
        // do not eagerly unify it on source 0: later sources may widen the LUB (e.g. `&String`
        // then `&str` -> `&str`) before the outer coercion unifies the finished site with `?V`.
        // Keep eager binding for defining opaque hidden-type vars and `Result<_, _>` inferred
        // error vars, which represent concrete body-level obligations rather than open LUB vars.
        let unconstrained_expected = cm.pushed == 0
            && self.is_ty_var(merged)
            && self.active_inferred_err_var() != Some(merged)
            && !self.is_defining_var(merged);
        let ok = match e {
            None => {
                // A block with no tail, or a `break`/`return` with no value: `()` is unified,
                // not coerced.
                if unconstrained_expected {
                    Some(ty)
                } else if self.unify(merged, ty)? {
                    Some(merged)
                } else {
                    None
                }
            }
            Some(_) if unconstrained_expected => Some(ty),
            Some(e) if cm.pushed == 0 => {
                // The first source is coerced to the concrete expected type.
                if self.coerce(Some(e), ty, merged, false)? { Some(merged) } else { None }
            }
            Some(e) => self.coercion_lub(site, e, merged, ty)?,
        };
        match ok {
            Some(t) => {
                let source = match e {
                    Some(expr) => Some((expr, self.next_coerce_source()?)),
                    None => None,
                };
                let entry = self.coerce_many.get_mut(row_index(site)).ok_or(bad_site)?;
                entry.final_ty = Some(t);
                entry.pushed = entry.pushed.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
                if let Some((e, idx)) = source {
                    self.coerce_sources.push((e, u32::MAX));
                    if entry.first_source == u32::MAX {
                        entry.first_source = idx;
                    } else {
                        let previous = self.coerce_sources.get_mut(row_index(entry.last_source))
                            .ok_or(CheckError::Malformed(Malformed::List {
                                column: "coerce_sources", start: entry.last_source, len: 1,
                            }))?;
                        previous.1 = idx;
                    }
                    entry.last_source = idx;
                }
            }
            None => {
                let code = if cm.pushed == 0 { DiagCode::Mismatch } else { DiagCode::IncompatibleArms };
                self.diag(code, at, About::types(merged, ty));
                self.coerce_many.get_mut(row_index(site)).ok_or(bad_site)?.final_ty = Some(self.common.err);
            }
        }
        Ok(())
    }

    /// `try_find_coercion_lub`: two fn items (or a fn item and a closure that captures nothing)
    /// meet at their fn pointer, every source reified (rules/coerce_lub.rs); else the new source
    /// coerced to the merged type; else every earlier source coerced to the new source's type
    /// when none carries an adjustment (rules/coerce_lub.rs `lub_earlier_to_new`); else the two
    /// unified as their least upper bound (equal, regions being erased).
    fn coercion_lub(&mut self, site: u32, e: ExprId, merged: Ty, ty: Ty) -> Result<Option<Ty>, Stop> {
        #[cfg(test)]
        let fn_lub_on = self.plant != Plant::FnLubOff;
        #[cfg(not(test))]
        let fn_lub_on = true;
        if fn_lub_on {
            match self.fn_lub(site, e, merged, ty)? {
                crate::rules::coerce_lub::FnLub::NotFns => {}
                crate::rules::coerce_lub::FnLub::Merged(t) => return Ok(Some(t)),
                crate::rules::coerce_lub::FnLub::Mismatch => return Ok(None),
            }
        }
        // A fixed integer target constrains every arm. Check literal membership
        // before a type-only join can erase the refinement.
        let expected = self.checked_coerce_site(site)?.expected;
        if merged == self.ty.shallow_resolve(expected)
            && matches!(self.view(merged), TyView::Pat(..) | TyView::Int(_) | TyView::Uint(_))
        {
            return Ok(self.coerce(Some(e), ty, merged, false)?.then_some(merged));
        }
        if let Some(joined) = self.integer_lub(merged, ty) {
            return Ok(Some(joined));
        }
        if let Some(joined) = self.uniformity_lub(site, e, merged, ty)? {
            return Ok(Some(joined));
        }
        if self.coerce(Some(e), ty, merged, false)? {
            return Ok(Some(merged));
        }
        #[cfg(test)]
        let earlier_on = self.plant != Plant::LubEarlierOff;
        #[cfg(not(test))]
        let earlier_on = true;
        if earlier_on {
            if let Some(t) = self.lub_earlier_to_new(site, merged, ty)? {
                return Ok(Some(t));
            }
        }
        if self.unify(merged, ty)? {
            return Ok(Some(merged));
        }
        Ok(None)
    }

    /// Whether `t` (already shallow-resolved) is the hidden-type variable of an opaque this body
    /// defines (`rules/opaque_def.rs`).
    fn is_defining_var(&mut self, t: Ty) -> bool {
        for &(_, v) in self.deferred.defining.iter() {
            if self.ty.shallow_resolve(v) == t {
                return true;
            }
        }
        false
    }

    /// `CoerceMany::complete`: the merged type, or `!` when nothing was pushed.
    pub(crate) fn coerce_many_complete(&mut self, site: u32) -> Result<Ty, Stop> {
        let cm = self.checked_coerce_site(site)?;
        let final_ty = match cm.final_ty {
            Some(t) => t,
            None if cm.first_never != u32::MAX => {
                let expected = self.ty.shallow_resolve(cm.expected);
                if self.is_err(expected) {
                    expected
                } else if self.is_ty_var(expected) && self.active_inferred_err_var() != Some(expected) {
                    // Queue a defining opaque hidden-type var itself for diverging fallback so
                    // `fn f() -> impl Sized { panic!() }` resolves its hidden type to `!`; for
                    // an unconstrained outer var, use a fresh diverging var instead of binding it.
                    let v = if self.is_defining_var(expected) {
                        expected
                    } else {
                        self.fresh()?
                    };
                    self.diverging.push(v);
                    v
                } else {
                    expected
                }
            }
            None => return Ok(self.common.never),
        };
        if !self.is_err(final_ty) {
            let mut cur = cm.first_never;
            while cur != u32::MAX {
                let (e, next) = self.checked_coerce_source(cur)?;
                self.adjust.push((e, AdjustKind::NeverToAny, final_ty));
                cur = next;
            }
        }
        Ok(final_ty)
    }

    // Types.

    pub(crate) fn mk(&mut self, v: TyView) -> Result<Ty, Stop> {
        Ok(self.ty.mk(v)?)
    }

    pub(crate) fn mk_list(&mut self, tys: &[Ty]) -> Result<TyList, Stop> {
        Ok(self.ty.mk_list(tys)?)
    }

    /// A fresh type variable.
    pub(crate) fn fresh(&mut self) -> Result<Ty, Stop> {
        Ok(self.ty.fresh(VarKind::Ty)?)
    }

    /// A fresh type variable made for `origin`, kept in [`Machine::var_origins`]: an E0282
    /// about it names where it was made.
    pub(crate) fn fresh_from(&mut self, origin: crate::diag::VarOrigin) -> Result<Ty, Stop> {
        let v = self.fresh()?;
        self.var_origins.push((v, origin));
        Ok(v)
    }

    /// A fresh integer variable, queued for fallback.
    pub(crate) fn fresh_int(&mut self) -> Result<Ty, Stop> {
        let v = self.ty.fresh(VarKind::Int)?;
        self.numeric.push(v);
        Ok(v)
    }

    /// A fresh float variable, queued for fallback.
    pub(crate) fn fresh_float(&mut self) -> Result<Ty, Stop> {
        let v = self.ty.fresh(VarKind::Float)?;
        self.numeric.push(v);
        Ok(v)
    }

    /// TypeCtx handles are opaque. Use canonical primitive identities when
    /// available, keeping arbitrary arena-specific types on the equality path.
    pub(crate) fn comptime_value_matches(&mut self, declared: Ty, found: Ty, bits: u128) -> bool {
        use crate::rules::comptime_types::ComptimeParam;
        use blaze_ty::{ComptimeArg, ComptimeValue};
        let edition = self.body.package_edition();
        if !edition.unifies_const_comptime_params() {
            return false;
        }
        let mut primitive = |t| {
            let view = self.view(t);
            if matches!(view, TyView::Bool) {
                Some(blaze_ty::Ty::BOOL)
            } else if matches!(view, TyView::Char) {
                Some(blaze_ty::Ty::CHAR)
            } else if matches!(view, TyView::Int(_) | TyView::Uint(_)) {
                self.idx_int_ty_of(t).map(|i| i.to_ty())
            } else {
                None
            }
        };
        let Some(expected) = primitive(declared) else { return false };
        let Some(ty) = primitive(found) else { return false };
        let value = ComptimeArg::Value(ComptimeValue { ty, bits });
        ComptimeParam::Comptime(expected).check(edition, value).is_some()
    }

    /// The `usize` value `n` (an array length) as a const term.
    pub(crate) fn len_value(&mut self, n: u64) -> Result<Ty, Stop> {
        let ty = self.common.usize_;
        self.mk(TyView::ConstValue { ty, bits: u128::from(n) })
    }

    /// Lower an evaluated length directly. For a hole, recover the checked
    /// count expression if present, leaving an actual `_` fresh.
    pub(crate) fn lower_len(&mut self, len: PTy, at: At) -> Result<Ty, Stop> {
        if !matches!(self.body.types.node(len)?, PNode::Infer) {
            return self.lower_body_ty(len, at);
        }
        let count = if let At::Expr(e) = at {
            if let crate::Expr::Repeat { count, .. } = self.body.expr(e)? { count } else { None }
        } else {
            None
        };
        let Some(count) = count else { return self.ty.fresh(VarKind::Const).map_err(Stop::from) };
        let normalize = |root| crate::comptime_types::normalize_array_len_expr(
            &self.body, root,
            |id| {
                let Def::TyParam(index) = self.expr_def(id)? else { return None };
                Some(index)
            },
            self.alloc,
        );
        let fits = |offset| crate::pattern_domain::target_layouts(self.target_ptr_bits).iter().all(|layout| {
            layout.domain_fits_uint(offset, offset, blaze_ty::UintTy::Usize)
        });
        let mut root = count;
        let mut fuel = self.body.exprs.len();
        while let crate::Expr::Paren(inner) = self.body.expr(root)? {
            fuel = fuel.checked_sub(1).ok_or(CheckError::Limit(Limit::Table))?;
            root = inner;
        }
        // Keep each operand's arithmetic checks. Only cancel at a subtraction
        // whose result is nonnegative for every usize parameter assignment.
        let sum = if let crate::Expr::Binary { op: crate::BinOp::Sub, lhs, rhs } = self.body.expr(root)? {
            let (Some(left), Some(right)) = (normalize(lhs)?, normalize(rhs)?) else {
                return self.ty.fresh(VarKind::Const).map_err(Stop::from);
            };
            if !fits(left.offset()) || !fits(right.offset()) {
                self.diag(DiagCode::UnprovedIntArithOverflow, At::Expr(count), About::expected(self.common.usize_));
                return self.ty.fresh(VarKind::Const).map_err(Stop::from);
            }
            left.sub(&right).map_err(|err| match err {
                blaze_ty::LinearConstError::Alloc(why) => crate::error::table_alloc(why),
                blaze_ty::LinearConstError::Overflow => CheckError::Limit(Limit::Table),
            })?
        } else if let Some(sum) = normalize(root)? {
            sum
        } else {
            return self.ty.fresh(VarKind::Const).map_err(Stop::from);
        };
        if !sum.terms().is_empty() && (sum.offset() < 0 || sum.terms().iter().any(|term| term.coeff < 0)) {
            // A bound on the parameters could make this subtraction valid.
            // The positive-sum representation cannot establish that bound.
            return self.ty.fresh(VarKind::Const).map_err(Stop::from);
        }
        if !fits(sum.offset()) {
            self.diag(DiagCode::UnprovedIntArithOverflow, At::Expr(count), About::expected(self.common.usize_));
            return self.ty.fresh(VarKind::Const).map_err(Stop::from);
        }
        if sum.terms().is_empty() {
            let n = u64::try_from(sum.offset()).map_err(|_| CheckError::Limit(Limit::Table))?;
            return self.len_value(n);
        }
        if let [term] = sum.terms() {
            if term.coeff == 1 && sum.offset() == 0 {
                return self.mk(TyView::ConstParam(term.param));
            }
        }
        if let Some(&(var, _)) = self.symbolic_lengths.get(&sum) {
            return Ok(var);
        }
        let var = self.ty.fresh(VarKind::Const)?;
        let _previous = with alloc = self.alloc { self.symbolic_lengths.value_mut().try_insert(sum, (var, count)) }
            .map_err(|r| crate::error::table_alloc(r.why))?;
        Ok(var)
    }

    /// The value of const term `t` once resolved, when it is a value that fits a `u64`.
    pub(crate) fn len_of(&mut self, t: Ty) -> Option<u64> {
        let TyView::ConstValue { bits, .. } = self.view(t) else { return None };
        u64::try_from(bits).ok()
    }

    /// Keep scratch argument storage local even when resolving an element suspends the walk.
    pub(crate) fn map_types<T>(
        &mut self,
        items: impl ExactSizeIterator<Item = T>,
        mut lower: impl FnMut(&mut Self, T) -> Result<Ty, Stop>,
    ) -> Result<TyList, Stop> {
        let mut types = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            types.try_reserve_exact(items.len()).map_err(crate::error::table_alloc)?;
            for item in items {
                types.push(lower(self, item)?);
            }
        }
        self.mk_list(&types)
    }

    pub(crate) fn fresh_args(&mut self, n: u32) -> Result<TyList, Stop> {
        if n > MAX_FRESH_ARGS {
            return Err(CheckError::Limit(Limit::Interner).into());
        }
        self.map_types(0..n, |machine, _| machine.fresh())
    }

    /// Fresh arguments for parameters `from..from + n` of `item`'s generics (the Reference,
    /// "Generic parameters"): a const parameter's is a const variable, a type parameter's a
    /// type variable.
    pub(crate) fn fresh_generic_args(&mut self, item: ItemKey, from: u32, n: u32) -> Result<TyList, Stop> {
        if n == 0 {
            return self.mk_list(&[]);
        }
        let end = from.checked_add(n).ok_or(CheckError::Limit(Limit::Table))?;
        if n > MAX_FRESH_ARGS {
            return Err(CheckError::Limit(Limit::Interner).into());
        }
        let consts = self.reads.const_params(item)?;
        self.map_types(from..end, |machine, i| match consts.type_of(i) {
            Some(_) => Ok(machine.ty.fresh(VarKind::Const)?),
            None => machine.fresh_from(crate::diag::VarOrigin::GenericArg { item, index: i }),
        })
    }

    /// The list's types, copied out.
    pub(crate) fn list(&self, l: TyList) -> Result<crate::zir::Guarded<'a, blaze_own::cap::Vec<Ty>>, Stop> {
        let n = self.ty.list_len(l);
        let mut v = crate::scratch_vec(self.alloc);
        with alloc = self.alloc {
            v.try_reserve_exact(crate::u32_to_usize(n)).map_err(crate::error::table_alloc)?;
            for i in 0..n {
                v.try_push(self.ty.list_get(l, i)).map_err(|r| crate::error::table_alloc(r.why))?;
            }
        }
        Ok(crate::zir::Guarded::new(blaze_own::LinearGuard::dismiss(v), self.alloc))
    }

    /// One level of `t`, resolved at its top.
    pub(crate) fn view(&mut self, t: Ty) -> TyView {
        let t = self.ty.shallow_resolve(t);
        self.ty.view(t)
    }

    pub(crate) fn is_err(&mut self, t: Ty) -> bool {
        matches!(self.view(t), TyView::Error)
    }

    pub(crate) fn is_never(&mut self, t: Ty) -> bool {
        matches!(self.view(t), TyView::Never)
    }

    /// An unresolved general type variable (not an integer or float one).
    pub(crate) fn is_ty_var(&mut self, t: Ty) -> bool {
        matches!(self.view(t), TyView::Infer(Var { kind: VarKind::Ty, .. }))
    }

    /// Unifies; what the relation defers is an obligation of the node being checked
    /// ([`Machine::place`]).
    pub(crate) fn unify(&mut self, a: Ty, b: Ty) -> Result<bool, Stop> {
        let cause = self.place;
        self.unify_at(a, b, cause)
    }

    /// Unifies; what the relation defers is an obligation of `cause` ([`TypeCtx::unify_at`]).
    pub(crate) fn unify_at(&mut self, a: Ty, b: Ty, cause: Cause) -> Result<bool, Stop> {
        #[cfg(test)]
        let cause = if self.plant == Plant::ObligationsWithoutPlace { Cause::Body } else { cause };
        // A pending projection's term takes its constraint from this equality. Selecting it
        // first would lose the obligation's place if its output disagrees with that constraint.
        let a = self.normalize_aliases(a, AliasUse::Equality)?;
        let b = self.normalize_aliases(b, AliasUse::Equality)?;
        if self.ty.unify_at(a, b, cause)? {
            self.last_row_error = None;
            return Ok(true);
        }
        self.unify_rows_after_mismatch(a, b, cause)
    }

    /// Unifies, reporting a mismatch at `at`, and what the relation defers there too.
    pub(crate) fn demand_eq(&mut self, at: At, expected: Ty, found: Ty) -> Result<bool, Stop> {
        self.last_row_error = None;
        let ok = self.unify_at(expected, found, at.cause())?;
        if !ok {
            self.diag(DiagCode::Mismatch, at, About::types(expected, found));
        }
        Ok(ok)
    }

    /// Records a diagnostic about `about` (src/diag/about.rs: no finding says nothing). The body
    /// is tainted by errors from now on.
    pub(crate) fn diag(&mut self, code: DiagCode, at: At, about: About) {
        self.errors = self.errors.saturating_add(1);
        let mut code = code;
        let mut about = about;
        if let (DiagCode::Mismatch, About::Types { expected, found, name }) = (code, about) {
            if expected.is_some_and(|e| self.pattern_over(e, found) || self.pattern_over(found, e)) {
                code = DiagCode::PatternNotBase;
            } else if name.is_none() && self.last_row_error.is_some()
                && (self.ty_involves_record(found) || expected.is_some_and(|e| self.ty_involves_record(e)))
            {
                if let Some((row_code, field_name)) = self.last_row_error.take() {
                    code = row_code;
                    about = About::Types { expected, found, name: Some(field_name) };
                }
            }
        }
        self.diags.push(PendingDiag::new(code, at, about));
    }

    /// Whether `p` is a pattern type over `other` (typeck.md, "Pattern types"): its base is
    /// `other`, or `other` is an integer or float variable (an unsuffixed literal). Such a
    /// mismatch is `DiagCode::PatternNotBase`, which names both types.
    fn pattern_over(&mut self, p: Ty, other: Ty) -> bool {
        let TyView::Pat(base, _) = self.view(p) else { return false };
        let (base, other) = (self.ty.shallow_resolve(base), self.ty.shallow_resolve(other));
        base == other || matches!(self.ty.view(other), TyView::Infer(Var { kind: VarKind::Int | VarKind::Float, .. }))
    }

    // Selection.

    /// Selects all obligations provable now, resolving any type variable uniquely pinned by both
    /// `<V as Pointee>::Metadata == DynMetadata<dyn T>` and a deferred unsizing to `dyn U`.
    fn select_fixed_point(&mut self) -> Result<(), Stop> {
        const MAX_DYN_META_ROUNDS: u32 = 16;
        self.ty.select_where_possible(&mut self.reads)?;
        for round in 0..=MAX_DYN_META_ROUNDS {
            if self.deferred.dyn_unsizes.is_empty() || !self.resolve_dyn_metadata_unsized()? {
                break;
            }
            if round == MAX_DYN_META_ROUNDS {
                return Err(CheckError::Limit(Limit::Solver).into());
            }
            self.ty.select_where_possible(&mut self.reads)?;
        }
        Ok(())
    }

    /// `select_obligations_where_possible`, reporting what failed (E0277).
    pub(crate) fn select(&mut self) -> Result<(), Stop> {
        if self.selection_depth >= RECURSION_LIMIT {
            return Err(CheckError::Limit(Limit::Solver).into());
        }
        self.selection_depth += 1;
        let result = self.select_fixed_point().and_then(|()| self.report_fulfill_errors(false));
        self.selection_depth -= 1;
        result
    }

    /// `select_all_obligations_or_error`: ambiguity is "type annotations needed", reported
    /// only when the body has no other error (rustc's `tainted_by_errors`).
    pub(crate) fn select_all(&mut self) -> Result<(), Stop> {
        // A direct forwarding await may have completed a witness during body analysis.
        self.bind_witnesses(true)?;
        if !self.deferred.dyn_unsizes.is_empty() {
            self.select_fixed_point()?;
        }
        self.ty.select_all(&mut self.reads)?;
        self.report_fulfill_errors(true)?;
        // Every obligation has now been decided, stalled, or reported. Flow consumes
        // the candidate tuple from the checked record, including for a stalled goal.
        self.bind_witnesses(false)
    }

    fn bind_witnesses(&mut self, exact: bool) -> Result<(), Stop> {
        for i in 0..self.pending_witnesses.len() {
            let &(index, solver) = self.pending_witnesses.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let f = *self.futures.get(index).ok_or(CheckError::Malformed(Malformed::List {
                column: "futures", start: u32::try_from(index).unwrap_or(u32::MAX), len: 1,
            }))?;
            if (f.witness == crate::CoroutineWitness::Complete) == exact {
                self.demand_eq(At::Expr(f.expr), solver, f.interior)?;
            }
        }
        Ok(())
    }

    /// Ambiguity follows rustc's `maybe_report_ambiguity`: a trait goal other than `Sized` is
    /// E0283 "cannot satisfy", anything else (a `Sized` goal, a projection, well-formedness)
    /// E0282.
    fn report_fulfill_errors(&mut self, ambiguity: bool) -> Result<(), Stop> {
        let first = self.diags.len();
        self.report_each_fulfill_error(ambiguity)?;
        self.drop_projections_of_unmet_traits(first)
    }

    /// One finding per failed obligation at a place: an E0277 on `<X as Tr<..>>::A == T`
    /// whose trait goal `X: Tr<..>` is reported unmet at the same place is that goal's
    /// consequence, not a second error (rustc's `report_fulfillment_errors` suppresses an
    /// error another implies, a projection's under its trait's). Before (tempo
    /// crates/node/src/executed_state.rs:123, run a0700): one `.await` printed "is not a
    /// future" three times, for `X: IntoFuture`, `<X as IntoFuture>::IntoFuture` and
    /// `::Output`. Only findings of this round (`self.diags[first..]`) are compared; a dropped
    /// one carries no why-chain (an unmet projection asks none), so no row is left behind.
    fn drop_projections_of_unmet_traits(&mut self, first: usize) -> Result<(), Stop> {
        let len = self.diags.len();
        if len.saturating_sub(first) <= 1 {
            return Ok(());
        }
        let mut trait_head = crate::zir::Guarded::new(blaze_hash::cap::Map::new(), self.alloc);
        let mut trait_entries = crate::scratch_vec(self.alloc);
        for o in self.diags.iter().skip(first) {
            if let (DiagCode::Unsatisfied, Some((PendingGoal::Trait { trait_, args }, _))) = (o.code, o.unmet) {
                let idx = trait_entries.len();
                with alloc = self.alloc {
                    let prev = trait_head.value_mut().try_insert((o.at, trait_), idx)
                        .map_err(|r| crate::error::table_alloc(r.why))?.unwrap_or(usize::MAX);
                    trait_entries.try_push((args, prev)).map_err(|r| crate::error::table_alloc(r.why))?;
                }
            }
        }
        if trait_entries.is_empty() {
            return Ok(());
        }
        let mut write = first;
        for read in first..len {
            let d = *self.diags.get(read).ok_or(CheckError::Limit(Limit::Table))?;
            let mut implied = false;
            if let (DiagCode::Unsatisfied, Some((PendingGoal::Projection { trait_, args, .. }, _))) = (d.code, d.unmet) {
                if let Some(&head) = trait_head.get(&(d.at, trait_)) {
                    let mut cur = head;
                    while cur != usize::MAX {
                        let &(a2, next) = trait_entries.get(cur).ok_or(CheckError::Limit(Limit::Table))?;
                        if self.same_args(args, a2)? {
                            implied = true;
                            break;
                        }
                        cur = next;
                    }
                }
            }
            if !implied {
                *self.diags.get_mut(write).ok_or(CheckError::Limit(Limit::Table))? = d;
                write += 1;
            }
        }
        self.diags.truncate(write);
        Ok(())
    }

    /// Whether lists `a` and `b` hold the same types, each resolved.
    fn same_args(&mut self, a: TyList, b: TyList) -> Result<bool, Stop> {
        if a == b {
            return Ok(true);
        }
        let n = self.ty.list_len(a);
        if n != self.ty.list_len(b) {
            return Ok(false);
        }
        for i in 0..n {
            let (x, y) = (self.ty.list_get(a, i), self.ty.list_get(b, i));
            if self.ty.resolve(x)? != self.ty.resolve(y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn report_each_fulfill_error(&mut self, ambiguity: bool) -> Result<(), Stop> {
        // Bounded by the context's error count; each `next_error` removes one.
        while let Some(mut err) = self.ty.next_error() {
            // An unmet (or mismatched) clause goes to the text that introduced it; an ambiguous
            // one stays on the whole use: what it lacks is an annotation, not a bound.
            let at = match (err.kind, err.obligation.cause) {
                (crate::ty::FulfillErrorKind::Ambiguous, cause) => At::of(cause),
                (_, Cause::Clause { expr, nth }) => self.clause_at(expr, nth)?,
                (_, cause) => At::of(cause),
            };
            // Flow lowering can replace this body's provisional witness. Keep both sides
            // of the coercion so its pointer impls and object predicates are checked again.
            let ambiguous = err.kind == crate::ty::FulfillErrorKind::Ambiguous;
            let unsizing = if !ambiguous || ambiguity { self.unsize_interior_gap(err.obligation.goal)? } else { Witness::Fixed };
            // The solver's own cause first: the opaque its evaluation stalled on, at any depth
            // (through a local async block's interior, a closure's capture, an impl's
            // where-clause), so the check loop reveals it and asks again (W3).
            if ambiguity && ambiguous && self.errors == 0 && !matches!(unsizing, Witness::ForeignSuperset(..)) {
                if let Some(gap) = self.hidden_stall(err.obligation.goal)? {
                    return Err(self.remaining_opaque_witness(gap, err.obligation, at)?.into());
                }
                if let Some(gap) = self.opaque_ambiguity_gap(err.obligation.goal)? {
                    // Let the producer supply its hidden type before deciding what
                    // is still waiting on this body's suspension points.
                    return Err(self.remaining_opaque_witness(gap, err.obligation, at)?.into());
                }
            }
            if matches!(unsizing, Witness::LocalFlow | Witness::ForeignSuperset(..)) || (!ambiguous && unsizing == Witness::External) {
                if unsizing == Witness::LocalFlow && self.defer_local_unsizing(err, at) {
                    continue;
                }
                return Err(self.future_witness_gap(crate::INTERIOR_GAP, at).into());
            }
            // An auto trait of an async block's future that failed on the superset interior
            // and is not known to fail on the exact one: a typed gap, never E0277
            // (rules/async_fn.rs, 2).
            let mut witness = if err.kind == crate::ty::FulfillErrorKind::Unsatisfied || (ambiguity && ambiguous) {
                self.coroutine_interior_gap(err.obligation.goal)?
            } else {
                Witness::Fixed
            };
            // A goal that is no auto trait may still fail only by one nested under it: axum's
            // `Handler` impl for an async fn holds exactly when the fn's future is `Send`
            // (tempo crates/zones/rpc/src/server.rs:63, `post(handle_rpc)`). The failure is then
            // classified by that clause, as the auto-trait goal itself would be: a gap, or a
            // stalled row re-asking it on the exact interior, never E0277 on a superset.
            let mut nested: Option<(ItemKey, TyList)> = None;
            if witness == Witness::Fixed
                && (err.kind == crate::ty::FulfillErrorKind::Unsatisfied || (ambiguity && ambiguous))
                && err.because.is_none()
            {
                let candidate = match err.obligation.goal {
                    crate::ty::Goal::Trait { trait_, args } => Some((trait_, args, None)),
                    crate::ty::Goal::Projection { trait_, args, name, term } => {
                        let resolved = self.ty.shallow_resolve(term);
                        (!matches!(self.ty.view(resolved), TyView::Infer(_))).then_some((trait_, args, Some((name, term))))
                    }
                    Goal::WellFormed(_) | Goal::ForFields { .. } | Goal::ConstHolds { .. } => None,
                };
                if let Some((trait_, args, proj)) = candidate {
                    if let Some((w, leaf)) = self.interior_candidate(trait_, args, proj)? {
                        // Several suspect clauses (or one naming the probe's variables): no one clause
                        // can be re-asked on the exact interior, so the gap.
                        let Some(leaf) = leaf else {
                            return Err(self.witness_gap_of(w, at).into());
                        };
                        witness = w;
                        nested = Some(leaf);
                        // The goal now stands or falls by that one clause: an ambiguous goal (the
                        // clause undecided on the superset interior: `async { .. }: Job`, which gave
                        // E0283) is classified as an unmet one is, so an `External` witness is the gap
                        // and a stalled row's finding, should the exact interior fail it, is E0277.
                        err.kind = crate::ty::FulfillErrorKind::Unsatisfied;
                    }
                }
            }
            if witness == Witness::FailedCapture {
                err.kind = crate::ty::FulfillErrorKind::Unsatisfied;
            }
            let unmet = err.kind == crate::ty::FulfillErrorKind::Unsatisfied;
            // Another fn's superset record (`Witness::ForeignSuperset`) leaves an ambiguous goal
            // open as it leaves an unmet one: a type its producer's body names but never stores
            // may be the one the solver could not decide.
            if matches!(witness, Witness::External | Witness::LocalFlow | Witness::ForeignSuperset(..))
                && (unmet || matches!(witness, Witness::LocalFlow | Witness::ForeignSuperset(..)))
            {
                // Under `check_deferring`: a stalled row holding the finding the goal becomes if
                // it fails on the exact interior (src/stalled.rs), made as the unmet-goal finding
                // below is made; otherwise the gap.
                match (self.interior, witness, err.obligation.goal) {
                    (crate::stalled::Interior::Defer, Witness::LocalFlow, crate::ty::Goal::Trait { trait_, args }) => {
                        let ty = self.ty.list_get(args, 0);
                        let leaf = match nested {
                            Some((lt, la)) => Some(PendingGoal::Trait { trait_: lt, args: la }),
                            None if unmet => self.leaf_above_interior(trait_, args)?.map(|(trait_, args)| PendingGoal::Trait { trait_, args }),
                            None => None,
                        };
                        let diag = match err.because {
                            Some(b) => PendingDiag::because(DiagCode::Unsatisfied, at, b, Some(ty), None),
                            None => PendingDiag::unmet(DiagCode::Unsatisfied, at, Some(ty), PendingGoal::Trait { trait_, args }, leaf),
                        };
                        // A stalled row re-asks an auto trait of a future (src/stalled.rs): the
                        // nested leaf's when the goal itself is none; its finding stays the goal's.
                        let (row_trait, row_ty) = match nested {
                            Some((lt, la)) => (lt, self.ty.list_get(la, 0)),
                            None => (trait_, ty),
                        };
                        self.stalled.push(crate::stalled::PendingStalled { trait_: row_trait, ty: row_ty, diag });
                        continue;
                    }
                    (crate::stalled::Interior::Defer, Witness::LocalFlow, crate::ty::Goal::Projection { trait_, args, name, term })
                        if let Some((lt, la)) = nested =>
                    {
                        let ty = self.ty.list_get(args, 0);
                        let leaf = Some(PendingGoal::Trait { trait_: lt, args: la });
                        let diag = PendingDiag::unmet(
                            DiagCode::Unsatisfied,
                            at,
                            Some(ty),
                            PendingGoal::Projection { trait_, args, name, term },
                            leaf,
                        );
                        self.stalled.push(crate::stalled::PendingStalled {
                            trait_: lt,
                            ty: self.ty.list_get(la, 0),
                            diag,
                        });
                        continue;
                    }
                    (_, _, Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_)
                        | Goal::ForFields { .. } | Goal::ConstHolds { .. }) => return Err(self.witness_gap_of(witness, at).into()),
                }
            }
            if witness == Witness::Fixed && err.because.is_none() {
                let maybe_goal = if ambiguity && ambiguous && self.errors == 0 {
                    match err.obligation.goal {
                        crate::ty::Goal::Trait { trait_, args } if self.ty.list_len(args) > 0 => {
                            Some((PendingGoal::Trait { trait_, args }, err.obligation.goal))
                        }
                        crate::ty::Goal::Projection { trait_, args, name, term }
                            if self.ty.list_len(args) > 0 && !matches!(self.view(term), TyView::Infer(_)) =>
                        {
                            Some((PendingGoal::Projection { trait_, args, name, term }, err.obligation.goal))
                        }
                        Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_)
                        | Goal::ForFields { .. } | Goal::ConstHolds { .. } => None,
                    }
                } else if err.kind == crate::ty::FulfillErrorKind::Mismatch {
                    match err.obligation.goal {
                        Goal::Projection { trait_, args, name, term } if self.ty.list_len(args) > 0
                            && !matches!(self.view(term), TyView::Infer(_))
                            && self.projection_found(trait_, args, name)?.is_none() =>
                        {
                            // A projection whose term disagreed before its trait/where-clauses could
                            // decide a local async block's interior: defer to replay so exact interiors
                            // decide between E0271 (`ProjectionMismatch`) and E0277 (`Unsatisfied`).
                            Some((PendingGoal::Projection { trait_, args, name, term }, crate::ty::Goal::Trait { trait_, args }))
                        }
                        Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_)
                        | Goal::ForFields { .. } | Goal::ConstHolds { .. } => None,
                    }
                } else {
                    None
                };
                if let Some((goal, ask)) = maybe_goal {
                    // Multi-level trait/projection/unsizing chains whose solver ambiguity leaf is
                    // a local async block's still-open interior: defer the whole root goal to flow
                    // (or emit the typed interior gap when not deferring), never E0282/E0283.
                    let mut steps = crate::scratch_vec(self.alloc);
                    if let Some(crate::diag::WhyLeaf::InteriorUnknown {
                        coroutine: crate::diag::WhyDef::Expr(block),
                    }) = self.ty.why_maybe_chain(ask, &mut steps, &mut self.reads, self.alloc)? {
                        if self.futures.iter().any(|f| f.expr == block && f.witness != crate::CoroutineWitness::Complete) {
                            match self.interior {
                                crate::stalled::Interior::Gap => return Err(self.witness_gap_of(Witness::LocalFlow, at).into()),
                                crate::stalled::Interior::Defer => {
                                    let (PendingGoal::Trait { trait_, args } | PendingGoal::Projection { trait_, args, .. }) = goal;
                                    let ty = self.ty.list_get(args, 0);
                                    let site = match err.obligation.cause {
                                        Cause::Clause { expr, nth } => self.clause_at(expr, nth)?,
                                        cause @ (Cause::Expr(_) | Cause::Pat(_) | Cause::Body | Cause::Written(_)) => At::of(cause),
                                    };
                                    let diag = PendingDiag::unmet(DiagCode::Unsatisfied, site, Some(ty), goal, None);
                                    self.stalled.push(crate::stalled::PendingStalled { trait_, ty, diag });
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            match err.kind {
                crate::ty::FulfillErrorKind::Ambiguous => {
                    if ambiguity && self.errors == 0 {
                        let code = match err.obligation.goal {
                            crate::ty::Goal::Trait { trait_, .. } if self.lang(LangItem::Sized)? != Some(trait_) => {
                                DiagCode::CannotSatisfy
                            }
                            Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_)
                            | Goal::ForFields { .. } | Goal::ConstHolds { .. } => DiagCode::AnnotationsNeeded,
                        };
                        // The finding names the goal left undecided, entire, as an unmet one
                        // does: "cannot satisfy `T: Tr`" says which goal had two answers.
                        match err.obligation.goal {
                            crate::ty::Goal::Trait { trait_, args } => {
                                self.push_goal_finding(code, at, PendingGoal::Trait { trait_, args }, false)?;
                            }
                            crate::ty::Goal::Projection { trait_, args, name, term } => {
                                self.push_goal_finding(code, at, PendingGoal::Projection { trait_, args, name, term }, false)?;
                            }
                            // `ty` well formed, undecided: the type is what the finding is about.
                            crate::ty::Goal::WellFormed(t) => self.diag(code, at, About::found(t)),
                            // A `where const` condition not decided at these types: the condition,
                            // with the bound's self type.
                            crate::ty::Goal::ConstHolds { cond, args } => {
                                let found = if self.ty.list_len(args) > 0 { Some(self.ty.list_get(args, 0)) } else { None };
                                self.errors = self.errors.saturating_add(1);
                                self.diags.push(PendingDiag::because(code, at, Because::Generic(cond), found, None));
                            }
                            crate::ty::Goal::ForFields { container, .. } => self.diag(code, at, About::found(container)),
                        }
                    }
                }
                crate::ty::FulfillErrorKind::Unsatisfied | crate::ty::FulfillErrorKind::Mismatch => match err.because {
                    // An impl's `where const` condition is the reason: the finding names it,
                    // with the bound's self type.
                    Some(because) => {
                        let found = match err.obligation.goal {
                            crate::ty::Goal::Trait { args, .. } if self.ty.list_len(args) > 0 => {
                                Some(self.ty.list_get(args, 0))
                            }
                            crate::ty::Goal::ForFields { container, .. } => Some(container),
                            Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_) | Goal::ConstHolds { .. } => None,
                        };
                        self.errors = self.errors.saturating_add(1);
                        self.diags.push(PendingDiag::because(DiagCode::Unsatisfied, at, because, found, None));
                    }
                    // The finding carries the goal entire (trait or projection, every
                    // argument, the term) and the leaf where-clause that failed under it;
                    // `found` is the goal's self type.
                    None => match err.obligation.goal {
                        crate::ty::Goal::Trait { trait_, args } => {
                            self.push_goal_finding(DiagCode::Unsatisfied, at, PendingGoal::Trait { trait_, args }, true)?;
                        }
                        // A projection whose trait goal selects and decides the associated type
                        // to another type than its term is E0271, "type mismatch resolving
                        // `<T as Tr>::A == U`", naming the type found (rustc's
                        // `report_projection_error`); one whose trait goal fails, or whose
                        // type is not decided, is the unmet goal (E0277).
                        crate::ty::Goal::Projection { trait_, args, name, term } => {
                            let goal = PendingGoal::Projection { trait_, args, name, term };
                            match self.projection_found(trait_, args, name)? {
                                Some(found) if err.kind == crate::ty::FulfillErrorKind::Mismatch => {
                                    let mut diag = PendingDiag::unmet(DiagCode::ProjectionMismatch, at, Some(found), goal, None);
                                    diag.expected = Some(term);
                                    diag.name = Some(name);
                                    self.errors = self.errors.saturating_add(1);
                                    self.diags.push(diag);
                                }
                                Some(_) | None => self.push_goal_finding(DiagCode::Unsatisfied, at, goal, true)?,
                            }
                        }
                        // `ty` is not well formed: the type is what the finding is about.
                        crate::ty::Goal::WellFormed(t) => self.diag(DiagCode::Unsatisfied, at, About::found(t)),
                        // A `where const` condition false at these types, with no reason given
                        // by the solver: the condition, with the bound's self type.
                        crate::ty::Goal::ConstHolds { cond, args } => {
                            let found = if self.ty.list_len(args) > 0 { Some(self.ty.list_get(args, 0)) } else { None };
                            self.errors = self.errors.saturating_add(1);
                            self.diags.push(PendingDiag::because(DiagCode::Unsatisfied, at, Because::False(cond), found, None));
                        }
                        crate::ty::Goal::ForFields { container, .. } => self.diag(DiagCode::Unsatisfied, at, About::found(container)),
                    },
                },
            }
        }
        Ok(())
    }

    /// The leaf goal under an unmet `args[0]: trait_<args[1..]>`: the goal the solver's chain
    /// of why it has no solution ends at ([`TypeCtx::why_leaf`], blaze-solve why_no.rs), the
    /// one that fails by itself (`None`: the goal itself fails so, or the leaf names a type the
    /// walk left open: the goal itself is what to fix). Asked in a probe: nothing is bound.
    pub(crate) fn failed_leaf(&mut self, trait_: ItemKey, args: TyList) -> Result<Option<(ItemKey, TyList)>, Stop> {
        self.ty.why_leaf(Goal::Trait { trait_, args }, &mut self.reads)
    }

    /// The leaf of a stalled row's finding (src/stalled.rs): the deepest goal of the solver's
    /// chain under `args[0]: trait_<..>` above its first step into a future's interior. The
    /// steps below that one walk the SUPERSET interior (rules/coroutine.rs `analyze_futures`):
    /// a slot there may hold a value the exact interior does not, so its goal is never named;
    /// the value is the exact interior's to say (front2 stalled_goals.rs `describe_storage`).
    /// `None`: the root itself, or no step above the interior's.
    fn leaf_above_interior(&mut self, trait_: ItemKey, args: TyList) -> Result<Option<(ItemKey, TyList)>, Stop> {
        let mut steps = crate::scratch_vec(self.alloc);
        if self.ty.why_chain(Goal::Trait { trait_, args }, &mut steps, &mut self.reads, self.alloc)?.is_none() {
            return Ok(None);
        }
        let into = |s: &crate::diag::PendingWhyStep| matches!(s.reached, crate::diag::WhyReached::CoroutineSlot { .. } | crate::diag::WhyReached::Interior { .. });
        let above = steps.iter().position(into).unwrap_or(steps.len());
        Ok(if above >= 2 { steps.get(above - 1).and_then(|s| s.goal) } else { None })
    }

    /// [`Machine::failed_leaf`] with the whole chain: its steps appended to `why_steps` and the
    /// finding's [`crate::diag::PendingWhy`] (`None`, and no step, when the goal holds under
    /// the walk).
    fn why_chain(&mut self, trait_: ItemKey, args: TyList) -> Result<Option<crate::diag::PendingWhy>, Stop> {
        let start = self.why_steps.len();
        let Some(leaf) = self.ty.why_chain(Goal::Trait { trait_, args }, self.why_steps.value_mut(), &mut self.reads, self.alloc)? else {
            self.why_steps.value_mut().truncate(start);
            return Ok(None);
        };
        let len = self.why_steps.len().checked_sub(start).ok_or(CheckError::Limit(Limit::Steps))?;
        let (Ok(start), Ok(len)) = (u32::try_from(start), u32::try_from(len)) else {
            return Err(CheckError::Limit(crate::error::Limit::Steps).into());
        };
        start.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
        Ok(Some(crate::diag::PendingWhy { start, len, leaf }))
    }

    /// An undecided trait goal's typed cause when the solver stalled on an opaque type whose
    /// hidden type this body is not given (`TypeCtx::hidden_unknown`: one ordinary, cached
    /// evaluation; never the diagnostic walk): the gap `OpaqueHiddenUnknown` the check loop
    /// answers by revealing it (front2 opaque_auto.rs `after_auto_gap`). This body's own
    /// opaques are not asked for. `trait_` is the goal's: the auto trait itself, or the trait
    /// whose impl's where-clause reached it (axum's `Handler`, `Fut: Send`).
    pub(crate) fn hidden_stall(&mut self, goal: Goal) -> Result<Option<CheckError>, Stop> {
        let Goal::Trait { trait_, .. } = goal else { return Ok(None) };
        let defining = &self.deferred.defining;
        let skip = |k: ItemKey| defining.iter().any(|&(d, _)| d == k);
        let found = self.ty.hidden_unknown(goal, &skip, &mut self.reads)?;
        Ok(found.map(|opaque| CheckError::OpaqueHiddenUnknown { opaque, trait_ }))
    }

    pub(crate) fn method_goal_may_hold(&mut self, goal: Goal) -> Result<bool, Stop> {
        let Goal::Trait { trait_, .. } = goal else { return self.ty.may_hold(goal, &mut self.reads) };
        let defining = &self.deferred.defining;
        let skip = |k| defining.iter().any(|&(d, _)| d == k);
        let (answer, opaque) = self.ty.probe_answer(goal, &skip, &mut self.reads)?;
        if let Some(opaque) = opaque {
            return Err(CheckError::OpaqueHiddenUnknown { opaque, trait_ }.into());
        }
        Ok(answer != blaze_solve::Answer::No)
    }

    /// [`Machine::why_chain`] for an undecided goal (`TypeCtx::why_maybe_chain`): the chain to
    /// the first goal under `goal` undecided by itself, its steps appended to `why_steps`;
    /// `None`, and no step, when the goal is decided under the walk.
    fn why_maybe_chain(&mut self, goal: Goal) -> Result<Option<crate::diag::PendingWhy>, Stop> {
        let start = self.why_steps.len();
        let Some(leaf) = self.ty.why_maybe_chain(goal, self.why_steps.value_mut(), &mut self.reads, self.alloc)? else {
            self.why_steps.value_mut().truncate(start);
            return Ok(None);
        };
        let len = self.why_steps.len().checked_sub(start).ok_or(CheckError::Limit(Limit::Steps))?;
        let (Ok(start), Ok(len)) = (u32::try_from(start), u32::try_from(len)) else {
            return Err(CheckError::Limit(crate::error::Limit::Steps).into());
        };
        start.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
        Ok(Some(crate::diag::PendingWhy { start, len, leaf }))
    }

    /// The list `l` of `types` under the impl arguments `iargs`, each projection normalized
    /// immediately and each type resolved (called inside a probe).
    fn lower_resolved(&mut self, types: PTys<'_>, l: crate::ids::List, iargs: TyList) -> Result<TyList, Stop> {
        let parts = types.list(l)?;
        self.map_types(parts.iter(), |machine, &p| {
            let t = machine.lower(types, p, Lower::NormalizedArgs(iargs), Cause::Body)?;
            Ok(machine.ty.resolve(t)?)
        })
    }

    /// Impl `imp` instantiated with fresh variables against `args[0]: trait_<args[1..]>`, in
    /// the caller's probe: `None` when its header does not match; else its arguments, and
    /// whether its projection clauses were bound (`false`: one normalized to a type its term
    /// cannot be, so the impl fails on that clause and no trait clause is its leaf).
    ///
    /// The projection clauses are bound first: a parameter only a where-clause's projection
    /// binds (axum's `impl<F, Fut, ..> Handler<(M, T1, ..), S> for F where F: FnOnce(T1, ..)
    /// -> Fut, Fut: Future<Output = Res> + Send`) is the type the projection normalizes to, as
    /// selection's nested goals bind it. Left a variable, every trait clause on it "may hold",
    /// and a failing `Fut: Send` (tempo crates/zones/rpc/src/server.rs:63) was never seen. A
    /// projection that does not normalize now leaves its term as it was.
    fn instantiate_for_leaf(&mut self, imp: ItemKey, trait_: ItemKey, args: TyList) -> Result<Option<(TyList, bool)>, Stop> {
        let Some(h) = self.reads.impl_header(imp)? else { return Ok(None) };
        if h.trait_ != Some(trait_) || h.polarity != crate::world::ImplPolarity::Positive
            || h.trait_args.list().len.checked_add(1) != Some(self.ty.list_len(args))
        {
            return Ok(None);
        }
        let iargs = self.fresh_generic_args(imp, 0, h.generics)?;
        let impl_self = self.lower(h.types, h.self_ty, Lower::Args(iargs), Cause::Body)?;
        if !self.ty.unify(self.ty.list_get(args, 0), impl_self)? {
            return Ok(None);
        }
        let rest = h.types.list(h.trait_args.list())?;
        for (i, &p) in (1..self.ty.list_len(args)).zip(rest.iter()) {
            let t = self.lower(h.types, p, Lower::Args(iargs), Cause::Body)?;
            if !self.ty.unify(self.ty.list_get(args, i), t)? {
                return Ok(None);
            }
        }
        let wc = self.reads.predicates(imp)?;
        for c in wc.clauses {
            let PClause::Projection { trait_: pt, args: pa, name, term } = *c else { continue };
            let pa = self.lower_resolved(wc.types, pa, iargs)?;
            let term = self.lower(wc.types, term, Lower::Args(iargs), Cause::Body)?;
            let got = match self.ty.normalize(pt, pa, name, &mut self.reads)? {
                Some(crate::ty::Normalized::Certain(t) | crate::ty::Normalized::Ambiguous(t)) => t,
                None => continue,
            };
            if !self.ty.unify(term, got)? {
                return Ok(Some((iargs, false)));
            }
        }
        Ok(Some((iargs, true)))
    }

    /// For an unmet or ambiguous `args[0]: trait_<args[1..]>` that is no auto trait: whether
    /// some impl whose header matches has no clause that is decided and cannot hold, and at
    /// least one auto-trait clause of a future, whose answer on the superset interior is not
    /// the exact one's (rules/async_fn.rs, 2). The goal holds when any impl does, so such an
    /// impl leaves it undecided: `Some` with that clause's witness and, when it is the impl's
    /// one such clause and names no probe variable, the clause (a stalled row can re-ask it);
    /// several give [`Witness::External`] and no clause, so the gap. `None`: every matching
    /// impl fails by a decided clause (or one the initial capture fails), and the goal's
    /// failure is a finding. One level: a clause that is itself no auto trait is not looked
    /// under (rustc reports such a goal with no leaf either).
    fn interior_candidate(
        &mut self,
        trait_: ItemKey,
        args: TyList,
        proj: Option<(Name, Ty)>,
    ) -> Result<Option<(Witness, Option<(ItemKey, TyList)>)>, Stop> {
        if self.ty.list_len(args) == 0 {
            return Ok(None);
        }
        let self_ty = self.ty.list_get(args, 0);
        let self_ty = self.ty.resolve(self_ty)?;
        let Some(shape) = self.shape(self_ty) else { return Ok(None) };
        let impls = self.reads.impls_of(trait_, shape)?;
        for &imp in impls {
            let found = self.probe(|m| m.interior_clauses_of(imp, trait_, args, proj))?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// [`Self::interior_candidate`] for one impl, in the caller's probe.
    fn interior_clauses_of(
        &mut self,
        imp: ItemKey,
        trait_: ItemKey,
        args: TyList,
        proj: Option<(Name, Ty)>,
    ) -> Result<Option<(Witness, Option<(ItemKey, TyList)>)>, Stop> {
        let before_impl = self.ty.var_mark();
        let Some((iargs, true)) = self.instantiate_for_leaf(imp, trait_, args)? else { return Ok(None) };
        if let Some((name, term)) = proj {
            let Some(h) = self.reads.impl_header(imp)? else { return Ok(None) };
            let Some(&(_, assoc_ty)) = h.assoc_types.iter().find(|&&(n, _)| n == name) else {
                return Ok(None);
            };
            let lowered = self.lower(h.types, assoc_ty, Lower::NormalizedArgs(iargs), Cause::Body)?;
            if !self.ty.unify(term, lowered)? {
                return Ok(None);
            }
        }
        let wc = self.reads.predicates(imp)?;
        let mut suspects = 0usize;
        let mut first: Option<(Witness, ItemKey, TyList)> = None;
        for c in wc.clauses {
            let PClause::Trait { trait_: ct, args: ca } = *c else { continue };
            let ca = self.lower_resolved(wc.types, ca, iargs)?;
            let goal = Goal::Trait { trait_: ct, args: ca };
            // An auto-trait clause on a future is a suspect whatever the solver said of it: on
            // the superset interior it fails or stays ambiguous (the goal above it is then
            // `Ambiguous`, E0283's case: `async { .. }: Job` gave `CannotSatisfy`), and either
            // answer is the superset's, not the exact interior's. Any other clause is decided:
            // one that cannot hold fails the impl.
            let w = self.coroutine_interior_gap(goal)?;
            match w {
                Witness::FailedCapture => return Ok(None),
                Witness::Fixed => {
                    if self.ty.may_hold(goal, &mut self.reads)? {
                        continue;
                    }
                    return Ok(None);
                }
                Witness::LocalFlow | Witness::External | Witness::ForeignSuperset(..) => {}
            }
            suspects += 1;
            if first.is_none() {
                first = Some((w, ct, ca));
            }
        }
        match (suspects, first) {
            (1, Some((w, ct, ca))) if !self.ty.list_has_infer_since(ca, before_impl) => Ok(Some((w, Some((ct, ca))))),
            (_, Some((w, _, _))) => Ok(Some((w, None))),
            (_, None) => Ok(None),
        }
    }

    /// `try_structurally_resolve_type`: selects pending obligations first when the top is a
    /// variable, then lazily normalizes projections throughout the type before structural use.
    pub(crate) fn try_structurally_resolve(&mut self, t: Ty) -> Result<Ty, Stop> {
        self.normalize_aliases(t, AliasUse::Shape(self.place))
    }

    fn normalize_aliases(&mut self, raw_root: Ty, usage: AliasUse) -> Result<Ty, Stop> {
        let flags = self.ty.ty_flags(raw_root);
        if flags.is_empty() {
            return Ok(raw_root);
        }
        let mut root = self.ty.shallow_resolve(raw_root);
        if root != raw_root && self.ty.ty_flags(root).is_empty() {
            return Ok(root);
        }
        if !matches!(usage, AliasUse::Snapshot) && flags.has(TyFlags::HAS_INFER) && matches!(self.ty.view(root), TyView::Infer(_) | TyView::ConstInfer(_)) {
            if matches!(usage, AliasUse::Equality) {
                return Ok(root);
            }
            self.select()?;
            let resolved = self.ty.shallow_resolve(root);
            if resolved == root || self.ty.ty_flags(resolved).is_empty() {
                return Ok(resolved);
            }
            root = resolved;
        }

        if let TyView::Alias { trait_, name, args } = self.ty.view(root) {
            if self.ty.list_flags(args).is_empty() {
                return self.projection_for_use(root, trait_, args, name, usage);
            }
        }
        // Check out the buffers so a recursive walk entered by selection has its own state.
        let mut work = core::mem::replace(&mut self.alias_work, Vec::new_in(self.alloc));
        let mut done = core::mem::replace(&mut self.alias_done, HashMap::new_in(self.alloc));
        let mut items = core::mem::replace(&mut self.alias_items, Vec::new_in(self.alloc));
        let result = self.normalize_alias_tree(root, usage, &mut work, &mut done, &mut items);
        work.clear();
        done.clear();
        items.clear();
        self.alias_work = work;
        self.alias_done = done;
        self.alias_items = items;
        result
    }

    fn normalize_alias_tree(
        &mut self,
        root: Ty,
        usage: AliasUse,
        work: &mut Vec<(Ty, bool), Alloc<'a>>,
        done: &mut HashMap<Ty, Ty, Alloc<'a>>,
        items: &mut Vec<Ty, Alloc<'a>>,
    ) -> Result<Ty, Stop> {
        let mut selected_without_progress = false;
        // A cyclic binding cannot finish a postorder entry and populate `done`.
        let mut fuel = MAX_TYPE_STEPS;
        work.push((root, false));
        while let Some((raw, expanded)) = work.pop() {
            fuel = fuel.checked_sub(1).ok_or(CheckError::Limit(Limit::Solver))?;
            let t = self.ty.shallow_resolve(raw);
            // A variable scheduled by its parent may now be bound to a clean subtree.
            if self.ty.ty_flags(t).is_empty() {
                continue;
            }
            let view = self.ty.view(t);
            if !expanded && matches!(view, TyView::Infer(_) | TyView::ConstInfer(_)) {
                if matches!(usage, AliasUse::Snapshot) {
                    if let TyView::Infer(var) | TyView::ConstInfer(var) = view {
                        let fresh = match self.logical_vars.get(&t) {
                            Some(&(copy, _)) => copy,
                            None => {
                                // Numeric fallback belongs to the original. The copy will
                                // receive its resolved type after runtime fallback.
                                let copy = self.ty.fresh(var.kind)?;
                                let at = At::of(self.place);
                                self.logical_vars.insert(t, (copy, at));
                                copy
                            }
                        };
                        done.insert(t, fresh);
                    }
                }
                if matches!(usage, AliasUse::Shape(_)) && !selected_without_progress {
                    self.select()?;
                    let resolved = self.ty.shallow_resolve(t);
                    if resolved != t {
                        work.push((resolved, false));
                    } else {
                        // `select()` reached fixpoint without resolving `t`; subsequent unbound
                        // vars in the same walk cannot make progress until new relations arrive.
                        selected_without_progress = true;
                    }
                }
                // An unbound variable is its own replacement.
                continue;
            }
            if done.contains_key(&t) {
                continue;
            }
            if !expanded {
                work.push((t, true));
                self.push_normalization_children(view, work, fuel)?;
                continue;
            }
            let replacement = match view {
                TyView::Alias { trait_, name, args } => {
                    let args = self.normalized_list(args, done, items)?;
                    self.projection_for_use(t, trait_, args, name, usage)?
                }
                other => self.rebuild_normalized(t, other, done, items)?,
            };
            done.insert(t, replacement);
        }
        Ok(self.normalized_child(root, done))
    }

    fn projection_for_use(&mut self, original: Ty, trait_: ItemKey, args: TyList, name: Name, usage: AliasUse) -> Result<Ty, Stop> {
        use crate::ty::Normalized;

        let projection = TyView::Alias { trait_, args, name };
        match usage {
            AliasUse::Snapshot => self.mk(projection),
            AliasUse::Equality => {
                // Lazy equality emits `projection == term` and relates the other side to
                // `term`. A rigid projection still compares as a constructor if its current
                // arguments give that same projection back (e.g. `T::Item` under `T: Tr`).
                let lazy = self.mk(projection)?;
                if original == lazy {
                    return Ok(lazy);
                }
                self.probe(|m| {
                    // Only the constructor over the existing `args` can leave the probe.
                    // Fulfillment owns any bindings needed to reduce it to another type.
                    Ok(match m.ty.normalize(trait_, args, name, &mut m.reads)? {
                        Some(Normalized::Certain(value)) if m.ty.view(value) == projection => value,
                        Some(_) | None => lazy,
                    })
                })
            }
            AliasUse::Shape(cause) => match self.ty.normalize(trait_, args, name, &mut self.reads)? {
                Some(Normalized::Certain(value)) => Ok(value),
                Some(Normalized::Ambiguous(value)) => {
                    self.ty.register(Obligation { goal: Goal::Projection { trait_, args, name, term: value }, cause })?;
                    // The answer stands in for the projection: an E0282 about it names the
                    // projection (rule 19), not "a type the check made".
                    if self.is_ty_var(value) {
                        self.var_origins.push((value, crate::diag::VarOrigin::Projection { trait_, name }));
                    }
                    Ok(value)
                }
                None => self.mk(projection),
            },
        }
    }

    /// Push in reverse so selection and obligation registration still visit children in order.
    fn push_normalization_children(
        &self, view: TyView, work: &mut Vec<(Ty, bool), Alloc<'a>>, fuel: usize,
    ) -> Result<(), CheckError> {
        let push = |t: Ty, work: &mut Vec<(Ty, bool), Alloc<'a>>| -> Result<(), CheckError> {
            if !self.ty.ty_flags(t).is_empty() {
                if work.len() >= fuel {
                    return Err(CheckError::Limit(Limit::Solver));
                }
                work.push((t, false));
            }
            Ok(())
        };
        let list = |l: TyList, work: &mut Vec<(Ty, bool), Alloc<'a>>| -> Result<(), CheckError> {
            if !self.ty.list_flags(l).is_empty() {
                for i in (0..self.ty.list_len(l)).rev() {
                    push(self.ty.list_get(l, i), work)?;
                }
            }
            Ok(())
        };
        match view {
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
            | TyView::Alias { args: l, .. } => list(l, work)?,
            TyView::ClosureOf { args, sig, upvars, .. } => {
                push(sig, work)?;
                if let Some(upvars) = upvars {
                    push(upvars, work)?;
                }
                list(args, work)?;
            }
            TyView::CoroutineOf { args, output, interior, .. } => {
                list(args, work)?;
                push(interior, work)?;
                push(output, work)?;
            }
            TyView::Ref(_, t) | TyView::OutRef(t) | TyView::Ptr(_, t) | TyView::Slice(t) | TyView::Closure(_, t) | TyView::ConstValue { ty: t, .. } => push(t, work)?,
            TyView::Future(_, output, interior) | TyView::Array(output, interior) => {
                push(interior, work)?;
                push(output, work)?;
            }
            TyView::Pat(base, l) => {
                list(l, work)?;
                push(base, work)?;
            }
            TyView::Bool
            | TyView::Char
            | TyView::Int(_)
            | TyView::Uint(_)
            | TyView::Float(_)
            | TyView::Str
            | TyView::Never
            | TyView::Param(_)
            | TyView::Infer(_)
            | TyView::ConstParam(_)
            | TyView::ConstInfer(_)
            | TyView::ExAuto(_)
            | TyView::Foreign(_)
            | TyView::Error => {}
        }
        Ok(())
    }

    fn normalized_child(&mut self, child: Ty, done: &HashMap<Ty, Ty, Alloc<'a>>) -> Ty {
        if self.ty.ty_flags(child).is_empty() {
            return child;
        }
        let child = self.ty.shallow_resolve(child);
        done.get(&child).copied().unwrap_or(child)
    }

    fn normalized_list(
        &mut self, list: TyList, done: &HashMap<Ty, Ty, Alloc<'a>>, items: &mut Vec<Ty, Alloc<'a>>,
    ) -> Result<TyList, Stop> {
        if self.ty.list_flags(list).is_empty() {
            return Ok(list);
        }
        items.clear();
        let n = self.ty.list_len(list);
        for i in 0..n {
            let old = self.ty.list_get(list, i);
            let new = self.normalized_child(old, done);
            if items.is_empty() {
                if new == old {
                    continue;
                }
                // The prefix needs copying only when the list actually changes.
                items.extend((0..i).map(|j| self.ty.list_get(list, j)));
            }
            items.push(new);
        }
        if items.is_empty() { Ok(list) } else { self.mk_list(items) }
    }

    fn rebuild_normalized(
        &mut self, original: Ty, view: TyView, done: &HashMap<Ty, Ty, Alloc<'a>>, items: &mut Vec<Ty, Alloc<'a>>,
    ) -> Result<Ty, Stop> {
        use TyView::{
            Adt, Alias, Array, Bool, Char, Closure, ClosureOf, ConstInfer, ConstParam, ConstValue,
            CoroutineOf, Dynamic, Error, ExAuto, ExProj, ExTrait, Float, FnDef, FnPtr, Foreign,
            Future, Infer, Int, Never, Opaque, OutRef, Param, Pat, Ptr, Record, Ref, Slice, Str,
            Tuple, Uint, Union,
        };
        let rebuilt = match view {
            Tuple(l) => Tuple(self.normalized_list(l, done, items)?),
            Record(s, l) => Record(s, self.normalized_list(l, done, items)?),
            Union(l) => Union(self.normalized_list(l, done, items)?),
            Ref(m, t) => Ref(m, self.normalized_child(t, done)),
            OutRef(t) => OutRef(self.normalized_child(t, done)),
            Ptr(m, t) => Ptr(m, self.normalized_child(t, done)),
            Array(e, n) => Array(self.normalized_child(e, done), self.normalized_child(n, done)),
            Slice(t) => Slice(self.normalized_child(t, done)),
            Pat(b, l) => Pat(self.normalized_child(b, done), self.normalized_list(l, done, items)?),
            Adt(k, l) => Adt(k, self.normalized_list(l, done, items)?),
            FnDef(k, l) => FnDef(k, self.normalized_list(l, done, items)?),
            FnPtr(l, h) => FnPtr(self.normalized_list(l, done, items)?, h),
            Opaque(k, l) => Opaque(k, self.normalized_list(l, done, items)?),
            Closure(e, t) => Closure(e, self.normalized_child(t, done)),
            // The capture tuple (EB6) is a child like the signature: rebuilt from what the walk
            // normalized, or kept as it is when the walk did not visit it.
            ClosureOf { owner, ordinal, args, sig, kind, upvars } => ClosureOf {
                owner,
                ordinal,
                args: self.normalized_list(args, done, items)?,
                sig: self.normalized_child(sig, done),
                kind,
                upvars: upvars.map(|u| self.normalized_child(u, done)),
            },
            CoroutineOf { owner, ordinal, args, output, interior } => CoroutineOf {
                owner,
                ordinal,
                args: self.normalized_list(args, done, items)?,
                output: self.normalized_child(output, done),
                interior: self.normalized_child(interior, done),
            },
            Future(e, o, i) => Future(e, self.normalized_child(o, done), self.normalized_child(i, done)),
            Dynamic(l) => Dynamic(self.normalized_list(l, done, items)?),
            ExTrait(k, l) => ExTrait(k, self.normalized_list(l, done, items)?),
            ExProj { trait_, name, args_term } => ExProj { trait_, name, args_term: self.normalized_list(args_term, done, items)? },
            ConstValue { ty, bits } => ConstValue { ty: self.normalized_child(ty, done), bits },
            // The caller handles projections through the solver. Leaves have no children to rebuild.
            Alias { .. } | Bool | Char | Int(_) | Uint(_) | Float(_) | Str | Never | Param(_)
            | Infer(_) | ConstParam(_) | ConstInfer(_) | ExAuto(_) | Foreign(_) | Error => return Ok(original),
        };
        if rebuilt == view { Ok(original) } else { Ok(self.ty.rebuild_view(original, rebuilt)?) }
    }

    /// `resolve_vars_with_obligations` (rustc_hir_typeck fn_ctxt/_impl.rs), the one home for the
    /// rule every `check_expr_coercible_to_type` site keeps (`demand_coerce_diag` calls it on
    /// the expected type before `coerce`): a target that still holds a variable ANYWHERE (not
    /// only at the top: `&?R`) has the pending obligations selected first, so a goal that one
    /// candidate decides fixes the variable before the source is coerced to it. This is what
    /// makes `p == &x` with `p: *const T` (the one `impl PartialEq for *const T` fixes the right
    /// operand's variable to `*const T`, then `&T` coerces to it), `(**self).partial_cmp(other)`
    /// with `other: &ArrayVec<T, N>` (`impl PartialOrd for [T]` fixes `Rhs = [T]`, then the
    /// argument deref-coerces) and `Ptr::Target::lt(self, other)` under `Ptr::Target:
    /// PartialOrd<Q::Target>` (the where-clause fixes `Rhs`) type as the pinned nightly types
    /// them; without it the variable is unified with the source's own type and the goal fails
    /// (E0277). Coercion also needs the shape of an already bound target, e.g. to unsize an
    /// array to a projected slice. A target with neither variables nor aliases is returned as is.
    pub(crate) fn resolve_with_obligations(&mut self, t: Ty) -> Result<Ty, Stop> {
        self.try_structurally_resolve(t)
    }

    /// `structurally_resolve_type`: as `try_structurally_resolve`, and a type variable left is
    /// E0282 (unless the body already has errors) and becomes the error type.
    pub(crate) fn structurally_resolve(&mut self, t: Ty, at: At) -> Result<Ty, Stop> {
        let t = self.try_structurally_resolve(t)?;
        if self.is_ty_var(t) {
            if self.errors == 0 {
                // What is undecided, not only where it was needed (rule 19): the variable's
                // origin and the goals pending on it.
                let undecided = self.undecided_of(t)?;
                self.errors = self.errors.saturating_add(1);
                self.diags.push(PendingDiag::new(DiagCode::AnnotationsNeeded, at, About::found(t)).with_undecided(undecided));
            } else {
                self.errors = self.errors.saturating_add(1);
            }
            let err = self.common.err;
            self.unify(t, err)?;
            return Ok(err);
        }
        Ok(t)
    }

    pub(crate) fn retain_binding(
        &mut self, call: ExprId, #[blaze::consumes] plan: crate::ArgBindingPlan,
    ) -> Result<(), Stop> {
        use blaze_own::DropWith;
        let alloc = self.alloc;
        if self.bindings.0.contains_key(&call) {
            plan.drop_with(alloc);
            return Err(CheckError::Malformed(Malformed::Expr(call)).into());
        }
        let old = with alloc = alloc { self.bindings.value_mut().0.try_insert(call, plan) }
            .map_err(|r| {
                r.value.1.drop_with(alloc);
                crate::error::table_alloc(r.why)
            })?;
        if let Some(previous) = old {
            previous.drop_with(alloc);
        }
        Ok(())
    }

    pub(crate) fn source_to_param(&self, call: ExprId, source: usize) -> usize {
        self.bindings.source_to_param(call, source)
    }

    pub(crate) fn param_to_source(&self, call: ExprId, param: usize) -> usize {
        self.bindings.param_to_source(call, param)
    }

    // Snapshots: `DropGuard`s, so any early return rolls back.

    /// A snapshot of the whole run's undoable state (rustc's `InferCtxt` snapshot also covers
    /// the fulfilment context and, through `TypeckResults` being written only on success, the
    /// diagnostics a probe may not leave behind): the type context's (variables and pending
    /// obligations), and the length of every append-only column a rule writes. The read list
    /// is kept on rollback: a probe's failure was decided by what it read.
    pub(crate) fn snapshot(&mut self) -> MachineSnapshot<C::Snapshot> {
        MachineSnapshot {
            ty: self.ty.snapshot(),
            diags: self.diags.len(),
            why_steps: self.why_steps.len(),
            dyn_seen: self.dyn_seen.len(),
            errors: self.errors,
            adjust: self.adjust.len(),
            adj_scratch: self.deferred.adj_scratch.len(),
            callees: self.callees.len(),
            const_try_discharges: self.const_try_discharges.len(),
            pending_union_try: self.pending_union_try,
            try_adjusts: self.try_adjusts.len(),
            call_sites: self.call_sites.len(),
            indirect_calls: self.indirect_calls.len(),
            unresolved_operators: self.unresolved_operators.len(),
            bindings: self.bindings.0.len(),
            defs: self.defs.len(),
            const_args: self.const_args.len(),
            symbolic_lengths: self.symbolic_lengths.len(),
            fields: self.fields.len(),
            captures: self.captures.len(),
            capture_place_rows: self.capture_place_rows.len(),
            capture_proj_rows: self.capture_proj_rows.len(),
            casts: self.casts.len(),
            asms: self.asms.len(),
            numeric: self.numeric.len(),
            var_origins: self.var_origins.len(),
            diverging: self.diverging.len(),
            closures: self.closures.len(),
            projected: self.projected.len(),
            fru_fields: self.fru_fields.len(),
            default_fields: self.default_fields.len(),
            union_fields: self.union_fields.len(),
            union_pats: self.union_pats.len(),
            inferred_err_coercions: self.deferred.inferred_err_coercions.len(),
            deferred_try_obs: self.deferred.try_obs.len(),
            tail_calls: self.deferred.tail_calls.len(),
            deferred_dyn_unsizes: self.deferred.dyn_unsizes.len(),
            required_row_lacks: self.required_row_lacks.len(),
        }
    }

    /// Undoes everything since `s`.
    pub(crate) fn rollback_to(&mut self, s: MachineSnapshot<C::Snapshot>) {
        self.ty.rollback_to(s.ty);
        self.diags.truncate(s.diags);
        self.why_steps.value_mut().truncate(s.why_steps);
        self.dyn_seen.truncate(s.dyn_seen);
        self.errors = s.errors;
        self.adjust.truncate(s.adjust);
        self.deferred.value_mut().adj_scratch.truncate(s.adj_scratch);
        for ((expr, _, _), link) in self.callees.iter().zip(self.callee_links.iter()).skip(s.callees).rev() {
            if let Some(head) = self.callee_head.get_mut(expr.ix()) {
                *head = link.prev;
            }
        }
        self.callee_links.truncate(s.callees);
        self.callees.truncate(s.callees);
        self.const_try_discharges.truncate(s.const_try_discharges);
        self.pending_union_try = s.pending_union_try;
        self.try_adjusts.truncate(s.try_adjusts);
        self.call_sites.truncate(s.call_sites);
        self.indirect_calls.truncate(s.indirect_calls);
        self.unresolved_operators.truncate(s.unresolved_operators);
        self.bindings.value_mut().rollback(s.bindings, self.alloc);
        if self.matrix_scratch.as_ref().is_some_and(|cache| cache.indexed_past([s.defs, s.const_args, s.union_pats])) {
            self.matrix_scratch = None;
        }
        self.defs.truncate(s.defs);
        self.const_args.truncate(s.const_args);
        while self.symbolic_lengths.len() > s.symbolic_lengths {
            let _removed = self.symbolic_lengths.value_mut().pop();
        }
        self.fields.truncate(s.fields);
        self.captures.truncate(s.captures);
        self.capture_place_rows.truncate(s.capture_place_rows);
        self.capture_proj_rows.truncate(s.capture_proj_rows);
        self.casts.truncate(s.casts);
        self.asms.truncate(s.asms);
        self.numeric.truncate(s.numeric);
        self.var_origins.truncate(s.var_origins);
        self.diverging.truncate(s.diverging);
        if s.closures < self.closures.len() {
            for c in self.closures.iter().skip(s.closures) {
                if let Some(slot) = self.closure_first_row.get_mut(c.expr.ix()) {
                    if *slot >= s.closures {
                        *slot = usize::MAX;
                    }
                }
            }
            self.closures.truncate(s.closures);
        }
        self.projected.truncate(s.projected);
        self.fru_fields.truncate(s.fru_fields);
        self.default_fields.truncate(s.default_fields);
        self.union_fields.truncate(s.union_fields);
        self.union_pats.truncate(s.union_pats);
        self.deferred.value_mut().inferred_err_coercions.truncate(s.inferred_err_coercions);
        self.deferred.value_mut().try_obs.truncate(s.deferred_try_obs);
        self.deferred.value_mut().tail_calls.truncate(s.tail_calls);
        self.deferred.value_mut().dyn_unsizes.truncate(s.deferred_dyn_unsizes);
        self.required_row_lacks.truncate(s.required_row_lacks);
    }

    /// Runs `f` in a snapshot that is always rolled back (`probe`).
    pub(crate) fn probe<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let snap = self.snapshot();
        let mut g = DropGuard::new((self, snap), |(m, s)| m.rollback_to(s));
        f(&mut *g.0)
    }

    /// Runs `f` in a snapshot kept only when it returns `Ok(Some(_))` (`commit_if_ok`).
    pub(crate) fn commit_if<T, E>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<Option<T>, E>,
    ) -> Result<Option<T>, E> {
        let snap = self.snapshot();
        let mut g = DropGuard::new((self, snap), |(m, s)| m.rollback_to(s));
        match f(&mut *g.0) {
            Ok(Some(v)) => {
                let (m, s) = DropGuard::dismiss(g);
                m.ty.commit(s.ty);
                Ok(Some(v))
            }
            other => other,
        }
    }

    // Lowering portable types.

    fn in_body_record<T>(
        &mut self, record: crate::world::Question, node: PTy, read: impl FnOnce(&mut Self) -> Result<T, Stop>,
    ) -> Result<T, Stop> {
        if self.lowering_records.contains(&(record, node)) {
            return Err(CheckError::Malformed(Malformed::BodyRecordCycle { record, node: node.0 }).into());
        }
        const MAX_ACTIVE_RECORDS: usize = 256;
        if self.lowering_records.len() >= MAX_ACTIVE_RECORDS {
            return Err(CheckError::Limit(Limit::HiddenBodyNodes { record, node, limit: MAX_ACTIVE_RECORDS }).into());
        }
        // Depth alone permits exponential expansion of a DAG of foreign records.
        if self.lowering_records.is_empty() {
            self.record_steps_left = MAX_TYPE_STEPS;
        }
        self.record_steps_left = self.record_steps_left.checked_sub(1)
            .ok_or(CheckError::Limit(Limit::HiddenBodyNodes { record, node, limit: MAX_TYPE_STEPS }))?;
        self.lowering_records.push((record, node));
        let value = read(self);
        self.lowering_records.pop();
        value
    }

    /// Lowers `root` of a portable table, children first, with an explicit stack. An alias is
    /// normalized by a fresh variable and a projection obligation, as rustc normalizes a
    /// signature when it instantiates it.
    /// `cause` is the place the type is instantiated for (the call whose callee's signature it
    /// is, the path naming the item): a projection in it that fails is reported there.
    /// A parameter past `Lower::Args`'s list is `Malformed::Param` naming this call's caller
    /// (`ParamSite::Lower`).
    #[track_caller]
    pub(crate) fn lower(&mut self, types: PTys<'_>, root: PTy, mode: Lower, cause: Cause) -> Result<Ty, Stop> {
        let by = core::panic::Location::caller();
        self.lower_at(types, root, mode, cause, None).map_err(|e| match e {
            Stop::Error(CheckError::Malformed(Malformed::Param { index, args, site: crate::error::ParamSite::Lower { at: None } })) => {
                let site = crate::error::ParamSite::Lower { at: Some(by) };
                Stop::Error(CheckError::Malformed(Malformed::Param { index, args, site }))
            }
            e => e,
        })
    }

    /// [`Machine::lower`]; with `dyn_at`, each trait object's principal in the type is checked
    /// for dyn compatibility and reported there ([`Machine::check_dyn`]).
    fn lower_at(&mut self, types: PTys<'_>, root: PTy, mode: Lower, cause: Cause, dyn_at: Option<At>) -> Result<Ty, Stop> {
        // `len_now`: a live view's later types are lowered too (portable.rs `PTys`).
        if row_index(root.0) >= types.len_now() {
            return Err(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }).into());
        }
        let node = types.node(root)?;
        // Validate even empty lists. A childless Dynamic has no principal to check.
        if let Err(e) = children(node, types, &mut self.lower_scratch.kids) {
            self.lower_scratch.kids.clear();
            return Err(e.into());
        }
        if self.lower_scratch.kids.is_empty() && !matches!(node, PNode::Infer) {
            return self.lower_node(root, node, types, &mut Lowered::new_in(self.alloc), mode, cause);
        }
        // A foreign record can re-enter lowering. Keep the active walk private and
        // return its buffers empty on success, malformed input and stop-for-facts.
        let mut scratch = core::mem::replace(&mut self.lower_scratch, LowerScratch::new_in(self.alloc));
        let result = self.lower_tree(types, root, mode, cause, dyn_at, &mut scratch);
        scratch.clear();
        self.lower_scratch = scratch;
        result
    }

    fn lower_tree(
        &mut self, types: PTys<'_>, root: PTy, mode: Lower, cause: Cause, dyn_at: Option<At>,
        scratch: &mut LowerScratch<'a>,
    ) -> Result<Ty, Stop> {
        let LowerScratch { low, holey, stack, kids, reached } = scratch;
        let n = row_index(root.0).saturating_add(1);
        // A node is `holey` when a hole (`_`) is in its subtree. The table interns nodes, so
        // two written holes are ONE `Infer` node, and `Vec<_>` written twice is one node too: a
        // holey node is never memoized (one memo entry would make the two holes one
        // variable); it is lowered once per written occurrence, after this loop
        // ([`Machine::lower_holes`]). Filled (and read) only once a hole was met, so a type
        // without holes pays nothing.
        // A set of the walk's nodes, never a vector by index (as `low.memo`).
        stack.push((root.0, false));
        // Each node is expanded once and finished once; each list entry is pushed at most once
        // per expansion of its parent.
        let bound = n.saturating_add(types.lists_len_now()).saturating_mul(2).saturating_add(2).min(MAX_TYPE_STEPS);
        let mut steps = 0usize;
        while let Some((at, expanded)) = stack.pop() {
            steps += 1;
            if steps > bound {
                return Err(CheckError::Limit(Limit::LowerSteps { owner: self.body.owner, node: PTy(at), steps, limit: bound }).into());
            }
            if low.memo.contains_key(&at) || holey.contains(&at) {
                continue;
            }
            let node = types.node(PTy(at))?;
            if !expanded {
                stack.push((at, true));
                // The first expansion already has the root's children from lower_at.
                if at != root.0 {
                    kids.clear();
                    children(node, types, kids)?;
                }
                for &c in kids.iter() {
                    if c.0 >= at {
                        return Err(CheckError::Malformed(Malformed::TypeOrder { node: at, child: c.0 }).into());
                    }
                    if !low.memo.contains_key(&c.0) && !holey.contains(&c.0) {
                        if stack.len() >= bound - steps {
                            return Err(CheckError::Limit(Limit::LowerSteps {
                                owner: self.body.owner, node: c, steps: bound + 1, limit: bound,
                            }).into());
                        }
                        stack.push((c.0, false));
                    }
                }
                continue;
            }
            let mut hole = matches!(node, PNode::Infer);
            if !holey.is_empty() && !hole {
                kids.clear();
                children(node, types, kids)?;
                hole = kids.iter().any(|c| holey.contains(&c.0));
            }
            if hole {
                holey.insert(at);
                continue;
            }
            let ty = self.lower_node(PTy(at), node, types, low, mode, cause)?;
            low.memo.insert(at, ty);
        }
        // The lowered nodes are exactly the type's subtree: checked in node order, so the
        // findings do not follow the maps' order.
        if let Some(at) = dyn_at {
            reached.extend(low.memo.iter().map(|(&i, _)| i));
            reached.extend(holey.iter().copied());
            reached.sort_unstable();
            for &i in reached.iter() {
                if let PNode::Dynamic(l) = types.node(PTy(i))? {
                    if let Some(principal) = crate::portable::object_principal(types, l) {
                        self.check_dyn(principal, at)?;
                    }
                }
            }
        }
        if holey.contains(&root.0) {
            return self.lower_holes(types, root, mode, cause, scratch);
        }
        match low.memo.get(&root.0) {
            Some(&t) => Ok(t),
            None => Err(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }).into()),
        }
    }

    /// Lowers a type that holds a hole, once per WRITTEN OCCURRENCE of each holey node (the
    /// Reference, "Inferred type": "The inferred type asks the compiler to infer the type if
    /// possible based on the surrounding information available": each written `_` asks on its
    /// own, so `(_, _)` is two variables, and `(Vec<_>, Vec<_>)` two too). `low.memo` holds
    /// every node of the subtree without a hole ([`Machine::lower_at`] lowered those once: a
    /// type without a hole means the same wherever it is written); each occurrence of a holey
    /// node goes to `low.pool` when it is lowered, and its parent takes it from there
    /// ([`Machine::lowered`]). The walk is over the written tree, so its steps are the
    /// written type's size; a table whose sharing makes that tree larger than
    /// [`HOLE_STEPS`] is refused ([`Limit::LowerHoleSteps`]).
    fn lower_holes(&mut self, types: PTys<'_>, root: PTy, mode: Lower, cause: Cause, scratch: &mut LowerScratch<'a>) -> Result<Ty, Stop> {
        let LowerScratch { low, holey, stack, kids, .. } = scratch;
        stack.push((root.0, false));
        let mut steps = 0usize;
        while let Some((at, expanded)) = stack.pop() {
            steps += 1;
            if steps > HOLE_STEPS {
                return Err(CheckError::Limit(Limit::LowerHoleSteps { owner: self.body.owner, node: PTy(at), steps, limit: HOLE_STEPS }).into());
            }
            let node = types.node(PTy(at))?;
            if expanded {
                let ty = self.lower_node(PTy(at), node, types, low, mode, cause)?;
                low.pool.push((at, ty));
                continue;
            }
            stack.push((at, true));
            kids.clear();
            children(node, types, kids)?;
            // An array's `_` length is made by the array's own arm (a const variable), which
            // never reads the node: no occurrence is lowered for it.
            // In `[_; _]` both slots share the interned Infer node. Skip only the length slot.
            if let (PNode::Array(_, len), Lower::Body) = (node, mode) {
                if matches!(types.node(len)?, PNode::Infer) {
                    kids.truncate(1);
                }
            }
            for &c in kids.iter() {
                // `lower_at` checked the order of every node reached here.
                if holey.contains(&c.0) {
                    if stack.len() >= HOLE_STEPS - steps {
                        return Err(CheckError::Limit(Limit::LowerHoleSteps {
                            owner: self.body.owner, node: c, steps: HOLE_STEPS + 1, limit: HOLE_STEPS,
                        }).into());
                    }
                    stack.push((c.0, false));
                }
            }
        }
        Self::lowered(low, root)
    }

    /// What the child `t` of the node being lowered was lowered to: the memo's entry, or (a
    /// node that holds a hole) one of its occurrences waiting in the pool: which one does not
    /// matter, each is a lowering of the same node with its own fresh variables.
    fn lowered(low: &mut Lowered<'a>, t: PTy) -> Result<Ty, Stop> {
        if let Some(&t) = low.memo.get(&t.0) {
            return Ok(t);
        }
        match low.pool.iter().rposition(|&(n, _)| n == t.0) {
            Some(i) => Ok(low.pool.remove_swap(i).1),
            None => Err(CheckError::Malformed(Malformed::TypeOrder { node: t.0, child: t.0 }).into()),
        }
    }

    fn lowered_list(&mut self, memo: &mut Lowered<'a>, types: PTys<'_>, l: crate::ids::List) -> Result<TyList, Stop> {
        let src = types.list(l)?;
        self.map_types(src.iter(), |_, &t| Self::lowered(memo, t))
    }

    /// Checks written `ConstValue` generic arguments on an ADT in a body against the ADT's
    /// declared const-parameter types (e.g. `let _: S<N>;` where `S<const B: bool>` and
    /// `const N: u8 = 1` must report E0308). Only reads `const_params(k)` when at least one
    /// argument is a `ConstValue`.
    fn check_adt_const_args(&mut self, k: ItemKey, args: TyList, cause: Cause) -> Result<TyList, Stop> {
        let len = self.ty.list_len(args);
        let mut has_const_val = false;
        for i in 0..len {
            if matches!(self.view(self.ty.list_get(args, i)), TyView::ConstValue { .. }) {
                has_const_val = true;
                break;
            }
        }
        if !has_const_val {
            return Ok(args);
        }
        let consts = self.reads.const_params(k)?;
        let use_site = if matches!(cause, Cause::Body) { At::Expr(self.body.root) } else { At::of(cause) };
        let empty = self.mk_list(&[])?;
        let mut replaced = None;
        for i in 0..len {
            let arg = self.ty.list_get(args, i);
            let TyView::ConstValue { ty: found, bits } = self.view(arg) else { continue };
            let Some(declared) = consts.type_of(i) else { continue };
            let subst = if self.body.package_edition().unifies_const_comptime_params() { args } else { empty };
            let d = self.lower(consts.types, declared, Lower::Args(subst), cause)?;
            if !self.comptime_value_matches(d, found, bits) && !self.demand_eq(use_site, d, found)? {
                let fresh = self.ty.fresh(VarKind::Const)?;
                let list = match &mut replaced {
                    Some(list) => list,
                    None => replaced.insert(self.list(args)?),
                };
                *list.value_mut().get_mut(crate::u32_to_usize(i)).ok_or(CheckError::Limit(Limit::Table))? = fresh;
            }
        }
        match replaced {
            Some(v) => self.mk_list(&v),
            None => Ok(args),
        }
    }

    fn lower_node(&mut self, at: PTy, node: PNode, types: PTys<'_>, memo: &mut Lowered<'a>, mode: Lower, cause: Cause) -> Result<Ty, Stop> {
        // A trait fn's `impl Trait` at a concrete `Self` (rules/rpitit_use.rs): the projection
        // it is in Rust (RFC 3425; the Reference, "Impl trait"), which the impl's row
        // normalizes to the type the impl's fn returns.
        if let PNode::Opaque(k, l) = node {
            if let Some(&(_, trait_, name)) = self.rpitit.iter().find(|r| r.0 == k) {
                let args = self.lowered_list(memo, types, l)?;
                return self.lowered_projection(trait_, name, args, mode, cause);
            }
        }
        let view = match node {
            PNode::Bool => TyView::Bool,
            PNode::Char => TyView::Char,
            PNode::Int(i) => TyView::Int(i),
            PNode::Uint(u) => TyView::Uint(u),
            PNode::Float(f) => TyView::Float(f),
            PNode::Str => TyView::Str,
            PNode::Never => TyView::Never,
            PNode::Tuple(l) => TyView::Tuple(self.lowered_list(memo, types, l)?),
            PNode::Record(s, l) => {
                if let Some(names) = types.record_names(s) {
                    self.register_record_schema(s, names)?;
                }
                let list = self.lowered_list(memo, types, l)?;
                let tag = types.record_defaults_tag(at);
                return self.ty.mk_record_with_defaults(s, tag, list).map_err(Stop::from);
            }
            PNode::Union(l) => {
                let members = self.lowered_list(memo, types, l)?;
                // Substitution can merge even distinct aggregate members, e.g.
                // (T,) | (char,) at T = char. Compare their lowered handles.
                match mode {
                    Lower::Args(_) | Lower::NormalizedArgs(_) | Lower::CoroutineArgs { .. } => {
                        return self.lower_union_members(members);
                    }
                    Lower::Body | Lower::Assumed => TyView::Union(members),
                }
            }
            PNode::Ref(m, t) => TyView::Ref(m, Self::lowered(memo, t)?),
            PNode::OutRef(t) => TyView::OutRef(Self::lowered(memo, t)?),
            PNode::Ptr(m, t) => TyView::Ptr(m, Self::lowered(memo, t)?),
            // A hole for a length (`[u8; _]`) is a const variable, not the type variable the
            // shared `Infer` node lowered to.
            PNode::Array(t, n) => {
                let len = if let (PNode::Infer, Lower::Body) = (types.node(n)?, mode) {
                    self.ty.fresh(VarKind::Const)?
                } else {
                    Self::lowered(memo, n)?
                };
                let array = TyView::Array(Self::lowered(memo, t)?, len);
                return self.mk(array).map_err(|stop| match stop {
                    Stop::Error(CheckError::Malformed(Malformed::Sort { node })) => {
                        CheckError::Malformed(Malformed::ArrayLength { array: at, length: n, node, cause }).into()
                    }
                    other => other,
                });
            }
            PNode::Slice(t) => TyView::Slice(Self::lowered(memo, t)?),
            PNode::Pat(t, l) => TyView::Pat(Self::lowered(memo, t)?, self.lowered_list(memo, types, l)?),
            PNode::Adt(k, l) => {
                let args = self.lowered_list(memo, types, l)?;
                let args = if matches!(mode, Lower::Body) { self.check_adt_const_args(k, args, cause)? } else { args };
                TyView::Adt(k, args)
            }
            PNode::FnDef(k, l) => TyView::FnDef(k, self.lowered_list(memo, types, l)?),
            PNode::FnPtr(l, h) => TyView::FnPtr(self.lowered_list(memo, types, l)?, h),
            // A closure of another body: its identity from the record, its signature and kind
            // from its owner's check (typeck.md, "A closure's identity").
            PNode::Closure { owner, ordinal, args } => {
                let args = self.lowered_list(memo, types, args)?;
                let Some((facts, upvars)) = self.reads.closure(owner, ordinal)? else {
                    return Err(CheckError::Malformed(Malformed::BodyTypeInRecord(crate::world::Question::Closure(owner, ordinal))).into());
                };
                let record = crate::world::Question::Closure(owner, ordinal);
                let sig = self.in_body_record(record, facts.sig, |m| m.lower(facts.types, facts.sig, Lower::Args(args), cause))?;
                let upvars = upvars.map(|p| self.in_body_record(record, p, |m| m.lower(facts.types, p, Lower::Args(args), cause))).transpose()?;
                TyView::ClosureOf { owner, ordinal, args, sig, kind: facts.kind, upvars }
            }
            PNode::Future(block, output, interior) => {
                if let Lower::CoroutineArgs { owner, ordinal, .. } = mode {
                    let use_site = if matches!(cause, Cause::Body) { At::Expr(self.body.root) } else { At::of(cause) };
                    return Err(CheckError::Malformed(Malformed::NestedFutureIdentity {
                        owner, ordinal, block, reader: Some((self.body.owner, self.range_of(use_site))),
                    }).into());
                }
                TyView::Future(block, Self::lowered(memo, output)?, Self::lowered(memo, interior)?)
            }
            // A future of another body: its identity here, its output and interior from its
            // owner's check (`Question::Coroutine`), as a closure's signature is.
            PNode::Coroutine { owner, ordinal, args } => {
                let args = self.lowered_list(memo, types, args)?;
                let Some(facts) = self.reads.coroutine_record(owner, ordinal)? else {
                    let site = match cause {
                        Cause::Body => At::Expr(self.body.root),
                        Cause::Expr(_) | Cause::Pat(_) | Cause::Clause { .. } | Cause::Written(_) => At::of(cause),
                    };
                    return Err(CheckError::Malformed(Malformed::CoroutineFactsMissing {
                        reader: self.body.owner, at: self.range_of(site), owner, ordinal,
                    }).into());
                };
                if facts.is == crate::InteriorIs::Superset {
                    return Err(self.witness_gap_of(Witness::ForeignSuperset(owner, ordinal), At::of(cause)).into());
                }
                let mode = Lower::CoroutineArgs { args, owner, ordinal };
                let record = crate::world::Question::Coroutine(owner, ordinal);
                let output = self.in_body_record(record, facts.output, |m| m.lower(facts.types, facts.output, mode, cause))?;
                let interior = self.in_body_record(record, facts.interior, |m| m.lower(facts.types, facts.interior, mode, cause))?;
                TyView::CoroutineOf { owner, ordinal, args, output, interior }
            }
            PNode::Param(i) => match mode {
                Lower::Args(args) | Lower::NormalizedArgs(args) | Lower::CoroutineArgs { args, .. } => {
                    let len = self.ty.list_len(args);
                    if i >= len {
                        // `Machine::lower` fills in its caller.
                        let site = crate::error::ParamSite::Lower { at: None };
                        return Err(CheckError::Malformed(Malformed::Param { index: i, args: len, site }).into());
                    }
                    return Ok(self.ty.list_get(args, i));
                }
                Lower::Body | Lower::Assumed => TyView::Param(i),
            },
            PNode::ConstParam(i) => match mode {
                Lower::Args(args) | Lower::NormalizedArgs(args) | Lower::CoroutineArgs { args, .. } => {
                    let len = self.ty.list_len(args);
                    if i >= len {
                        let site = crate::error::ParamSite::Lower { at: None };
                        return Err(CheckError::Malformed(Malformed::Param { index: i, args: len, site }).into());
                    }
                    return Ok(self.ty.list_get(args, i));
                }
                Lower::Body | Lower::Assumed => TyView::ConstParam(i),
            },
            PNode::ConstValue { ty, bits } => TyView::ConstValue { ty: Self::lowered(memo, ty)?, bits },
            PNode::Alias { trait_, name, args } if matches!(mode, Lower::Assumed) => {
                TyView::Alias { trait_, name, args: self.lowered_list(memo, types, args)? }
            }
            PNode::Alias { trait_, name, args } if matches!(mode, Lower::NormalizedArgs(_)) => {
                let args = self.lowered_list(memo, types, args)?;
                match self.ty.normalize(trait_, args, name, &mut self.reads)? {
                    Some(crate::ty::Normalized::Certain(t) | crate::ty::Normalized::Ambiguous(t)) => {
                        return Ok(self.ty.resolve(t)?);
                    }
                    None => TyView::Alias { trait_, name, args },
                }
            }
            PNode::Alias { trait_, name, args } => {
                let args = self.lowered_list(memo, types, args)?;
                // A written projection onto a generic associated type with the wrong count
                // of arguments is E0107 and the error type (rules/assoc_args.rs); a world's
                // answer (`Lower::Args`) is not re-checked here.
                if matches!(mode, Lower::Body) {
                    let written = self.ty.list_len(args);
                    if !self.alias_arity(trait_, name, written, cause)? {
                        return self.mk(TyView::Error);
                    }
                }
                return self.lowered_projection(trait_, name, args, mode, cause);
            }
            PNode::Opaque(k, _) if self.opening => return self.defining_var(k),
            PNode::Opaque(k, l) => TyView::Opaque(k, self.lowered_list(memo, types, l)?),
            // The rows are in `PortableTys::dynamic`'s order, which lowering keeps.
            PNode::Dynamic(l) => TyView::Dynamic(self.lowered_list(memo, types, l)?),
            PNode::ExTrait(k, l) => TyView::ExTrait(k, self.lowered_list(memo, types, l)?),
            PNode::ExProj { trait_, name, args, term } => {
                let mut v = crate::scratch_vec(self.alloc);
                with alloc = self.alloc {
                    for a in types.list(args)?.iter().copied().chain(core::iter::once(term)) {
                        v.try_push(Self::lowered(memo, a)?).map_err(|r| crate::error::table_alloc(r.why))?;
                    }
                }
                TyView::ExProj { trait_, name, args_term: self.mk_list(&v)? }
            }
            PNode::ExAuto(k) => TyView::ExAuto(k),
            PNode::Foreign(k) => TyView::Foreign(k),
            PNode::Infer => match mode {
                Lower::Body => return self.fresh(),
                Lower::Args(_) | Lower::NormalizedArgs(_) | Lower::CoroutineArgs { .. } | Lower::Assumed => {
                    return Err(CheckError::Malformed(Malformed::HoleInAnswer).into());
                }
            },
            PNode::Error => TyView::Error,
        };
        self.mk(view)
    }

    /// Registers `schema -> sorted_names` on this machine (idempotent).
    pub(crate) fn register_record_schema(&mut self, schema: RecordSchema, sorted_names: &[Name]) -> Result<(), Stop> {
        if self.record_schemas.iter().any(|&(s, _)| s == schema) {
            return Ok(());
        }
        let len = crate::table_index(sorted_names.len())?;
        let list = if len == 0 {
            List::EMPTY
        } else {
            let start = crate::table_index(self.record_names.len())?;
            start.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
            self.record_names.extend_from_slice(sorted_names);
            List { start, len }
        };
        self.ty.remember_schema(schema, sorted_names);
        self.record_schemas.push((schema, list));
        Ok(())
    }

    /// Canonical sorted field names for `schema`, if known to this machine.
    pub(crate) fn record_names(&self, schema: RecordSchema) -> Option<&[Name]> {
        let &(_, list) = self.record_schemas.iter().find(|&&(s, _)| s == schema)?;
        if list.len == 0 {
            return Some(&[]);
        }
        self.record_names.get(row_index(list.start)..row_index(list.start.checked_add(list.len)?))
    }

    /// Canonical field index of `name` in `schema`, if known. Uses a zero-alloc linear scan for
    /// `<= 16` fields and a lazily cached `Map` for `> 16` fields.
    pub(crate) fn record_field_index(&mut self, schema: RecordSchema, name: Name) -> Option<u32> {
        let &(_, list) = self.record_schemas.iter().find(|&&(s, _)| s == schema)?;
        if list.len == 0 {
            return None;
        }
        let range = row_index(list.start)..row_index(list.start.checked_add(list.len)?);
        if range.len() <= NAME_HASH_THRESHOLD {
            let names = self.record_names.get(range)?;
            return names.iter().position(|&n| n == name).and_then(|i| u32::try_from(i).ok());
        }
        let key = NameIndexKey::Record(schema);
        if let Some(map) = self.name_index.get(&key) {
            return map.get(&name).copied();
        }
        let names = self.record_names.get(range)?;
        let mut map = Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        for (i, &n) in names.iter().enumerate() {
            if let Ok(idx) = u32::try_from(i) {
                map.entry(n).or_insert(idx);
            }
        }
        let out = map.get(&name).copied();
        self.name_index.insert(key, map);
        out
    }

    /// First field index with `name` in `declared` (for `(adt, variant)`): zero-alloc linear scan
    /// for `<= 16` fields, lazily cached `Map` for `> 16` fields.
    pub(crate) fn find_adt_field(
        &mut self,
        adt: ItemKey,
        variant: u32,
        declared: &[crate::world::Field],
        name: Name,
    ) -> Result<Option<u32>, CheckError> {
        if declared.len() <= NAME_HASH_THRESHOLD {
            return declared.iter().position(|d| d.name == name).map(crate::table_index).transpose();
        }
        let key = NameIndexKey::AdtFields(adt, variant);
        if let Some(map) = self.name_index.get(&key) {
            return Ok(map.get(&name).copied());
        }
        let mut map = Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        for (i, d) in declared.iter().enumerate() {
            let index = crate::table_index(i)?;
            map.try_get_or_insert_with(&d.name, |&field| (field, index)).map_err(crate::error::table_alloc)?;
        }
        let out = map.get(&name).copied();
        self.name_index.try_get_or_insert_with(&key, |&k| (k, map)).map_err(crate::error::table_alloc)?;
        Ok(out)
    }

    /// First variant index with `name` in `variants` (for `adt`): zero-alloc linear scan for
    /// `<= 16` variants, lazily cached `Map` for `> 16` variants.
    pub(crate) fn find_adt_variant(
        &mut self,
        adt: ItemKey,
        variants: &[crate::world::Variant],
        name: Name,
    ) -> Option<u32> {
        if variants.len() <= NAME_HASH_THRESHOLD {
            return variants.iter().position(|v| v.name == name).and_then(|i| u32::try_from(i).ok());
        }
        let key = NameIndexKey::AdtVariants(adt);
        if let Some(map) = self.name_index.get(&key) {
            return map.get(&name).copied();
        }
        let mut map = Map::new(MapOpts { hasher: FixedState, alloc: self.alloc, capacity: None });
        for (i, v) in variants.iter().enumerate() {
            if let Ok(idx) = u32::try_from(i) {
                map.entry(v.name).or_insert(idx);
            }
        }
        let out = map.get(&name).copied();
        self.name_index.insert(key, map);
        out
    }

    /// A written type of the body.
    /// A written type of the body, at `at`: a `dyn` in it is checked for dyn compatibility.
    pub(crate) fn lower_body_ty(&mut self, t: PTy, at: At) -> Result<Ty, Stop> {
        let types = self.body.types;
        self.lower_at(types, t, Lower::Body, at.cause(), Some(at))
    }

    /// The owner's signature type `t` of `types`, checked for `dyn` as written in the body; a
    /// projection in it that fails is a finding at `cause` ([`Machine::sig_place`]).
    pub(crate) fn lower_sig_ty(&mut self, types: PTys<'_>, t: PTy, cause: Cause) -> Result<Ty, Stop> {
        #[cfg(test)]
        let cause = if self.plant == Plant::ObligationsWithoutPlace { Cause::Body } else { cause };
        self.lower_at(types, t, Lower::Body, cause, Some(At::Body))
    }

    /// Where an obligation of the owner's signature type `i` is filed: input `i`'s parameter
    /// pattern, and for the output (`i` past the inputs) the body's own expression. The record's
    /// signature keeps no range of its types (world.rs `FnSig`), so the finding is at the
    /// nearest place the body writes: the parameter the type is written beside, the body whose
    /// value the output is. A body with fewer parameter patterns than inputs has no such place
    /// (`Cause::Body`), and a finding there stops the check as `DiagWithoutPlace`.
    pub(crate) fn sig_place(&self, i: usize, inputs: usize) -> Cause {
        if i >= inputs {
            return Cause::Expr(self.body.root);
        }
        match self.body.params.get(i) {
            Some(&p) => Cause::Pat(p),
            None => Cause::Body,
        }
    }

    /// `principal` in a `dyn` written at `at` (the Reference, "Traits", "Dyn compatibility"):
    /// E0038 naming the trait, the member and the rule when it is not dyn compatible, once per
    /// trait per body; a trait the world cannot decide is the typed gap `DynUndecided`.
    pub(crate) fn check_dyn(&mut self, principal: ItemKey, at: At) -> Result<(), Stop> {
        if self.dyn_seen.contains(&principal) {
            return Ok(());
        }
        #[cfg(test)]
        let plant = if self.plant == Plant::DynAllCompatible {
            crate::dyn_compat::DynPlant::AllCompatible
        } else {
            crate::dyn_compat::DynPlant::None
        };
        #[cfg(not(test))]
        let plant = crate::dyn_compat::DynPlant::None;
        match crate::dyn_compat::verdict_planted(&mut self.reads, principal, plant)? {
            crate::dyn_compat::Verdict::Compatible => {}
            crate::dyn_compat::Verdict::Not { trait_, by, member, rule } => {
                self.errors = self.errors.saturating_add(1);
                let because = Because::Dyn { trait_, by, member, rule };
                self.diags.push(PendingDiag::because(DiagCode::DynIncompatible, at, because, None, member));
            }
            crate::dyn_compat::Verdict::Gap { trait_, by, why } => {
                return Err(CheckError::DynUndecided { trait_, by, why }.into());
            }
        }
        self.dyn_seen.push(principal);
        Ok(())
    }

    /// A list of a world's answer, lowered with `args`.
    pub(crate) fn lower_list(&mut self, types: PTys<'_>, l: crate::ids::List, args: TyList, cause: Cause) -> Result<TyList, Stop> {
        let src = types.list(l)?;
        self.map_types(src.iter(), |machine, &t| machine.lower(types, t, Lower::Args(args), cause))
    }

    /// The active unresolved root of `self.inferred_err_var`, if still an inference variable.
    pub(crate) fn active_inferred_err_var(&mut self) -> Option<Ty> {
        if self.return_boundary != 0 || self.mode != self.body.fn_mode {
            return None;
        }
        let ev = self.inferred_err_var?;
        let r = self.ty.shallow_resolve(ev);
        self.is_ty_var(r).then_some(r)
    }

    /// Registers `item`'s where-clauses, instantiated with `args`
    /// (`add_required_obligations_for_hir`).
    pub(crate) fn register_predicates(&mut self, item: ItemKey, args: TyList, cause: Cause) -> Result<(), Stop> {
        let site = self.pending_union_try.filter(|&(callee, _)| cause == Cause::Expr(callee));
        let inferring = self.return_boundary == 0 && self.mode == self.body.fn_mode && self.inferred_err_var.is_some();
        if (site.is_some() || inferring)
            && self.reads.lang_path(LangItem::TryTraitFromResidual)? == Some(Def::Fn(item))
        {
            if site.is_some() {
                self.pending_union_try = None;
            }
            let obligation = (item, args, cause, site.map(|(_, pending)| pending));
            with alloc = self.alloc { self.deferred.value_mut().try_obs.try_push(obligation) }
                .map_err(|r| crate::error::table_alloc(r.why))?;
            return Ok(());
        }
        self.register_item_clauses(item, args, cause)
    }

    /// Register all predicates, including those replayed after error inference.
    pub(crate) fn register_item_clauses(
        &mut self, item: ItemKey, args: TyList, cause: Cause,
    ) -> Result<(), Stop> {
        let preds = self.reads.predicates(item)?;
        for (nth, clause) in preds.clauses.iter().enumerate() {
            if let PClause::RowLacks { row, field } = *clause {
                let row_ty = self.lower(preds.types, row, Lower::Args(args), cause)?;
                self.required_row_lacks.push((row_ty, field, cause));
                continue;
            }
            let Some(goal) = self.clause_goal(preds.types, *clause, args, cause)? else { continue };
            // A use's clause is filed, if unmet, where its text is (rules/obligation_site.rs).
            let ob_cause = match cause {
                Cause::Expr(expr) => Cause::Clause {
                    expr,
                    nth: crate::table_index(nth)?,
                },
                Cause::Body | Cause::Pat(_) | Cause::Written(_) | Cause::Clause { .. } => cause,
            };
            self.ty.register(Obligation { goal, cause: ob_cause })?;
        }
        Ok(())
    }

    /// One where-clause of an item as the goal it is under the item's arguments `args`: a
    /// trait clause, a projection binding (`L: Launch<T, Node = Handle<N, A>>` is the goal
    /// `<L as Launch<T>>::Node == Handle<N, A>`, the one goal that decides an impl parameter
    /// only such a binding names), a `where const` condition. `None` for an outlives clause:
    /// the borrow checker's (D148), the checker takes it as true. The one lowering of a
    /// where-clause into a goal (rule 30): every path that instantiates an item takes its
    /// clauses through it.
    pub(crate) fn clause_goal(&mut self, types: PTys<'_>, clause: PClause, args: TyList, cause: Cause) -> Result<Option<Goal>, Stop> {
        Ok(Some(match clause {
            PClause::Trait { trait_, args: l } => Goal::Trait { trait_, args: self.lower_list(types, l, args, cause)? },
            PClause::Projection { trait_, args: l, name, term } => Goal::Projection {
                trait_,
                args: self.lower_list(types, l, args, cause)?,
                name,
                term: self.lower(types, term, Lower::Args(args), cause)?,
            },
            PClause::Const { cond, args: l } => Goal::ConstHolds { cond, args: self.lower_list(types, l, args, cause)? },
            PClause::ForFields { container, trait_, args: l } => Goal::ForFields {
                container: self.lower(types, container, Lower::Args(args), cause)?,
                trait_,
                args: self.lower_list(types, l, args, cause)?,
            },
            PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } | PClause::RowLacks { .. } => return Ok(None),
        }))
    }

    /// Registers `args[0]: trait_<args[1..]>`.
    pub(crate) fn register_trait(&mut self, trait_: ItemKey, args: TyList, cause: Cause) -> Result<(), Stop> {
        self.ty.register(Obligation { goal: Goal::Trait { trait_, args }, cause })?;
        Ok(())
    }

    /// A projection `lower` meets, `<args[0] as trait_<args[1..]>>::name` with `args` lowered
    /// (a written one past its arity check): a fresh variable and its projection obligation.
    /// A callee's signature instantiated at a call (`Lower::Args`, at an expression): the impl
    /// chosen for it is written back per call (src/selected.rs). The body's own signature
    /// (rules/control.rs): its projection's impl is written back at the body's root, for the
    /// borrow check's design B (borrow lowering `Lower::lay_through_impl`). A fn body's root
    /// is its block (an async fn's, its `async move` block), never a call, so no call's rows
    /// share that expression; every other reader of the rows asks at a call.
    fn lowered_projection(&mut self, trait_: ItemKey, name: Name, args: TyList, mode: Lower, cause: Cause) -> Result<Ty, Stop> {
        let term = self.fresh()?;
        self.ty.register(Obligation { goal: Goal::Projection { trait_, args, name, term }, cause })?;
        if let Lower::Args(_) = mode {
            match cause {
                Cause::Expr(e) => self.projected.push((e, trait_, Some(name), args)),
                Cause::Pat(_) => self.projected.push((self.body.root, trait_, Some(name), args)),
                Cause::Body | Cause::Clause { .. } | Cause::Written(_) => {}
            }
        }
        if self.sig_rows && matches!(mode, Lower::Body) {
            self.projected.push((self.body.root, trait_, Some(name), args));
        }
        Ok(term)
    }

    /// `<args[0] as trait_<args[1..]>>::name` as a fresh variable and a projection obligation.
    pub(crate) fn project(&mut self, trait_: ItemKey, args: TyList, name: Name, cause: Cause) -> Result<Ty, Stop> {
        let term = self.fresh()?;
        self.ty.register(Obligation { goal: Goal::Projection { trait_, args, name, term }, cause })?;
        Ok(term)
    }

    pub(crate) fn lang(&mut self, item: LangItem) -> Result<Option<ItemKey>, Stop> {
        self.reads.lang_item(item)
    }

    /// The lang item `item` that the form at `at` needs; when the world cannot answer it, the
    /// one finding "the lang item `item` is not known to this world" (`missing_lang`).
    pub(crate) fn need_lang(&mut self, item: LangItem, at: At) -> Result<Option<ItemKey>, Stop> {
        let got = self.lang(item)?;
        if got.is_none() {
            self.missing_lang(item, at);
        }
        Ok(got)
    }

    /// What the value path or ctor at expression `x` resolved to, if the walk recorded it
    /// (`defs`, the last row for `x`).
    pub(crate) fn expr_def(&self, x: ExprId) -> Option<Def> {
        self.defs.iter().rev().find(|(at, _)| matches!(at, At::Expr(y) if *y == x)).map(|&(_, d)| d)
    }

    /// Records `DiagCode::MissingLangItem` naming `item` at `at`. The body is tainted.
    pub(crate) fn missing_lang(&mut self, item: LangItem, at: At) {
        self.errors = self.errors.saturating_add(1);
        self.diags.push(PendingDiag::because(DiagCode::MissingLangItem, at, Because::NoLangItem(item), None, None));
    }

    /// A finding of `code` about `goal` entire (undecided, or unmet when `unmet`), with the leaf
    /// where-clause that failed under an unmet one where the checker names one; `found` is the
    /// goal's self type.
    /// The type `<args[0] as trait_<args[1..]>>::name` is when one impl or bound selects it
    /// and decides it with no variable of its own (asked in a probe: nothing stays bound): the
    /// type an E0271 says was found. `None` when the trait goal fails or the type is not decided.
    pub(crate) fn projection_found(&mut self, trait_: ItemKey, args: TyList, name: Name) -> Result<Option<Ty>, Stop> {
        self.probe(|m| -> Result<Option<Ty>, Stop> {
            let mark = m.ty.var_mark();
            let Some(crate::ty::Normalized::Certain(value)) = m.ty.normalize(trait_, args, name, &mut m.reads)? else {
                return Ok(None);
            };
            let value = m.ty.resolve(value)?;
            let one = m.mk_list(&[value])?;
            Ok((!m.ty.list_has_infer_since(one, mark)).then_some(value))
        })
    }

    fn push_goal_finding(&mut self, code: DiagCode, at: At, goal: PendingGoal, unmet: bool) -> Result<(), Stop> {
        let (PendingGoal::Trait { trait_, args } | PendingGoal::Projection { trait_, args, .. }) = goal;
        let found = if self.ty.list_len(args) > 0 { Some(self.ty.list_get(args, 0)) } else { None };
        let (leaf, why) = match (unmet, goal) {
            // An unmet trait goal: one walk of the solver gives the chain and its leaf, the
            // last step's goal under the root (`TypeCtx::why_leaf`'s rule).
            (true, PendingGoal::Trait { .. }) => match self.why_chain(trait_, args)? {
                Some(why) => {
                    let last = if why.len >= 2 { self.why_steps.last().and_then(|s| s.goal) } else { None };
                    (last, Some(why))
                }
                None => (None, None),
            },
            (true, PendingGoal::Projection { .. }) => (self.failed_leaf(trait_, args)?, None),
            // An undecided goal (E0283, E0282): the chain to the goal under it that is
            // undecided by itself (`Solver::why_maybe`). Its leaf is no where-clause to fix:
            // the chain says what is not known.
            (false, PendingGoal::Trait { .. }) => (None, self.why_maybe_chain(Goal::Trait { trait_, args })?),
            (false, PendingGoal::Projection { name, term, .. }) => (None, self.why_maybe_chain(Goal::Projection { trait_, args, name, term })?),
        };
        let leaf = leaf.map(|(trait_, args)| PendingGoal::Trait { trait_, args });
        self.errors = self.errors.saturating_add(1);
        self.diags.push(match why {
            Some(why) => PendingDiag::unmet_why(code, at, found, goal, leaf, why),
            None => PendingDiag::unmet(code, at, found, goal, leaf),
        });
        Ok(())
    }

    /// A trait object's principal trait and its arguments after `Self`, from its rows `l`.
    pub(crate) fn principal_args(&mut self, l: TyList) -> Option<(ItemKey, TyList)> {
        if self.ty.list_len(l) == 0 {
            return None;
        }
        let first = self.ty.list_get(l, 0);
        let TyView::ExTrait(k, args) = self.view(first) else { return None };
        Some((k, args))
    }

    /// The impl-lookup shape of `t`, resolving both the head and a trait object's first row.
    pub(crate) fn shape(&mut self, t: Ty) -> Option<Shape> {
        let head = self.view(t);
        if let TyView::Param(_) = head {
            return Some(Shape::Param);
        }
        if let TyView::Dynamic(l) = head {
            return Some(Shape::Dynamic(self.principal_args(l).map(|(k, _)| k)));
        }
        crate::impl_tree::shape_of(head, self.ty)
    }

    /// The autoderef steps of `base` (rustc's `Autoderef`): `base` first, then each builtin or
    /// overloaded deref, until a type that does not deref, a variable, or the recursion limit
    /// (the second value: E0055 when true).
    pub(crate) fn autoderef(&mut self, base: Ty, raw_ptrs: bool) -> Result<(crate::zir::Guarded<'a, blaze_own::cap::Vec<Step>>, bool), Stop> {
        let out = self.autoderef_all(base, raw_ptrs)?;
        #[cfg(test)]
        let out = {
            let mut out = out;
            if self.plant == Plant::AutoderefShort && out.0.len() > 1 {
                out.0.value_mut().pop();
            }
            out
        };
        Ok(out)
    }

    fn autoderef_all(&mut self, base: Ty, raw_ptrs: bool) -> Result<(crate::zir::Guarded<'a, blaze_own::cap::Vec<Step>>, bool), Stop> {
        let mut steps = crate::zir::Guarded::new(blaze_own::cap::Vec::new(), self.alloc);
        let mut cur = self.try_structurally_resolve(base)?;
        with alloc = self.alloc { steps.value_mut().try_push(Step { ty: cur, overloaded: false }) }
            .map_err(|r| crate::error::table_alloc(r.why))?;
        for _ in 0..RECURSION_LIMIT {
            let (next, overloaded) = match self.view(cur) {
                TyView::Ref(_, t) | TyView::OutRef(t) => (t, false),
                TyView::Ptr(_, t) if raw_ptrs => (t, false),
                // An object or rigid associated type projection can itself implement Deref, e.g.
                // `impl Deref for dyn Inspector` or `type Guard<'a, T>: DerefMut<Target = T>`.
                // Its Target is another receiver step with its own inherent methods and fields.
                TyView::Adt(..) | TyView::Param(_) | TyView::Opaque(..) | TyView::Alias { .. } | TyView::Dynamic(_) => {
                    match self.overloaded_deref_at(cur, DerefAt::Autoderef)? {
                        Some(t) => (t, true),
                        None => return Ok((steps, false)),
                    }
                }
                TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_) | TyView::Str
                | TyView::Never | TyView::Tuple(_) | TyView::Record(..) | TyView::Union(_) | TyView::Ptr(..)
                | TyView::Array(..) | TyView::Slice(_) | TyView::Pat(..) | TyView::FnDef(..) | TyView::FnPtr(..)
                | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::Future(..) | TyView::CoroutineOf { .. }
                | TyView::Foreign(_) | TyView::Infer(_) | TyView::Error | TyView::ConstValue { .. }
                | TyView::ConstParam(_) | TyView::ConstInfer(_) | TyView::ExTrait(..) | TyView::ExProj { .. }
                | TyView::ExAuto(_) => return Ok((steps, false)),
            };
            cur = self.try_structurally_resolve(next)?;
            with alloc = self.alloc { steps.value_mut().try_push(Step { ty: cur, overloaded }) }
                .map_err(|r| crate::error::table_alloc(r.why))?;
        }
        Ok((steps, true))
    }

    /// `<t as Deref>::Target`, if `t: Deref` may hold. Whether the target must also select
    /// now is `at`'s ([`DerefAt`]).
    pub(crate) fn overloaded_deref_at(&mut self, t: Ty, at: DerefAt) -> Result<Option<Ty>, Stop> {
        let Some(deref) = self.lang(LangItem::Deref)? else {
            return Ok(None);
        };
        let args = self.mk_list(&[t])?;
        if !self.ty.may_hold(Goal::Trait { trait_: deref, args }, &mut self.reads)? {
            return Ok(None);
        }
        let target = Name::of("Target");
        match self.ty.normalize(deref, args, target, &mut self.reads)? {
            Some(crate::ty::Normalized::Certain(t)) => Ok(Some(t)),
            // The impl is selected and gives the target; a where-clause of it is undecided now
            // (a closure's kind settles at the end of the body): the target is the step, and
            // the projection stays an obligation at the node being checked, proved or refused
            // with the rest (the Reference, "Type coercions", "Coercion types": `&T` to `&U`
            // when `T: Deref<Target = U>`; the bound must hold).
            Some(crate::ty::Normalized::Ambiguous(t)) => {
                let cause = self.place;
                self.ty.register(Obligation { goal: Goal::Projection { trait_: deref, args, name: target, term: t }, cause })?;
                Ok(Some(t))
            }
            // The operator `*`: `t: Deref` may hold, and the target is not decided yet. One
            // case is turso's `s.iter().map(|e| *e)` on a `SkipSet<?T>`: the impl's implied
            // `?T: Sized` is ambiguous, and the target is `?T` itself. The target is then a
            // fresh variable, and the projection is an obligation proved or refused with the
            // rest. rustc does the same: `lookup_method_for_operator` checks only
            // `predicate_may_hold`, and the method's output is normalized with its
            // obligations registered.
            None if at == DerefAt::Operator => {
                let u = self.fresh()?;
                let cause = self.place;
                self.ty.register(Obligation { goal: Goal::Projection { trait_: deref, args, name: target, term: u }, cause })?;
                Ok(Some(u))
            }
            None => Ok(None),
        }
    }

    /// Records the adjustments of an autoderef to step `n` of `steps` on `e`.
    pub(crate) fn adjust_autoderef(&mut self, e: ExprId, steps: &[Step], n: usize) {
        for s in steps.iter().skip(1).take(n) {
            let kind = AdjustKind::Deref { overloaded: if s.overloaded { Some(Mutbl::Not) } else { None } };
            self.adjust.push((e, kind, s.ty));
        }
    }

    fn future_witness_gap(&self, reason: &'static str, at: At) -> CheckError {
        let at = if matches!(at, At::Body) { At::Expr(self.body.root) } else { at };
        CheckError::FutureWitness { reason, at: self.range_of(at) }
    }

    /// The gap of a goal left open by `witness`: another fn's superset record names that
    /// record (`CheckError::ForeignWitness`, rule 19); any other source is this body's own
    /// interior gap.
    fn witness_gap_of(&self, witness: Witness, at: At) -> CheckError {
        match witness {
            Witness::ForeignSuperset(item, ordinal) => {
                let at = if matches!(at, At::Body) { At::Expr(self.body.root) } else { at };
                CheckError::ForeignWitness { gap: crate::EXTERNAL_WITNESS_GAP, item, ordinal: Some(ordinal), at: self.range_of(at) }
            }
            Witness::Fixed | Witness::FailedCapture | Witness::LocalFlow | Witness::External => {
                self.future_witness_gap(crate::INTERIOR_GAP, at)
            }
        }
    }

    /// The range of an `At`.
    pub(crate) fn range_of(&self, at: At) -> crate::ids::Range {
        match at {
            At::Expr(e) => self.body.expr_range(e),
            At::Pat(p) => self.body.pat_range(p),
            At::Body => crate::ids::Range::default(),
            At::Written(r) => r,
        }
    }
}

/// The children of a node, in order.
pub(crate) fn children(node: PNode, types: PTys<'_>, out: &mut Vec<PTy, Alloc<'_>>) -> Result<(), CheckError> {
    types.children_of(node, out)
}

#[cfg(test)]
#[test]
fn substitution_collapses_identical_tuple_union_members() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let nodes = [
        PNode::Param(0),
        PNode::Char,
        PNode::Tuple(List { start: 0, len: 1 }),
        PNode::Tuple(List { start: 1, len: 1 }),
        PNode::Union(List { start: 2, len: 2 }),
    ];
    let items = [PTy(0), PTy(1), PTy(2), PTy(3)];
    let types = PTys::flat(&nodes, &items);
    let args = m.mk_list(&[m.common.char_])?;
    let expected = m.mk(TyView::Tuple(args))?;
    for mode in [
        Lower::Args(args),
        Lower::NormalizedArgs(args),
        Lower::CoroutineArgs { args, owner: ItemKey(42), ordinal: 0 },
    ] {
        assert_eq!(m.lower(types, PTy(4), mode, Cause::Body)?, expected);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn repeat_lengths_fold_and_share_only_composites() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use crate::BinOp;

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut b = Bb::new();
    let n = b.path(&["N"]);
    let m = b.path(&["M"]);
    let zero = b.int_valued(None, 0);
    let one = b.int_valued(None, 1);
    let two = b.int_valued(None, 2);
    let three = b.int_valued(None, 3);
    let five = b.bin(BinOp::Add, two, three);
    let plus_zero = b.bin(BinOp::Add, n, zero);
    let plus_one = b.bin(BinOp::Add, n, one);
    let cancel = b.bin(BinOp::Sub, plus_one, n);
    let nm = b.bin(BinOp::Add, n, m);
    let mn = b.bin(BinOp::Add, m, n);
    let elem = b.bool();
    let hole = b.ty(PNode::Infer);
    let [constant, parameter, difference, left, right, other] = [five, plus_zero, cancel, nm, mn, plus_one]
        .map(|count| At::Expr(b.repeat_counted(elem, hole, count)));
    let mut body = b.view(ItemKey(42), nm);
    body.blaze_edition = Some(edition::BlazeEdition::LATEST);
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut machine = Machine::new_in(body, reads, &mut cx, Plant::None, alloc)?;
    machine.defs.push((At::Expr(n), Def::TyParam(0)));
    machine.defs.push((At::Expr(m), Def::TyParam(1)));
    for (site, bits) in [(constant, 5), (difference, 1)] {
        let length = machine.lower_len(hole, site)?;
        assert_eq!(machine.view(length), TyView::ConstValue { ty: machine.common.usize_, bits });
    }
    let param = machine.lower_len(hole, parameter)?;
    assert_eq!(machine.view(param), TyView::ConstParam(0));
    assert!(machine.symbolic_lengths.is_empty());
    let sum = machine.lower_len(hole, left)?;
    assert!(matches!(machine.view(sum), TyView::ConstInfer(_)));
    assert_eq!(sum, machine.lower_len(hole, right)?);
    assert_ne!(sum, machine.lower_len(hole, other)?);
    assert_eq!(machine.symbolic_lengths.len(), 2);
    Ok(())
}

#[cfg(test)]
#[test]
fn lowering_reuses_scratch_after_a_rejected_hole() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};

    let alloc = blaze_own::testing::heap().alloc();
    let world = Fx::new();
    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let nodes = [
        PNode::Bool, PNode::Infer, PNode::Tuple(List { start: 0, len: 3 }),
        PNode::Array(PTy(1), PTy(1)), PNode::Pat(PTy(0), List { start: 4, len: 1 }),
    ];
    let items = [PTy(0), PTy(1), PTy(1)];
    let types = PTys::flat(&nodes, &items);
    assert_eq!(m.lower_sig_ty(types, PTy(0), Cause::Body), Ok(m.common.bool_));
    let s = &m.lower_scratch;
    assert_eq!((s.low.memo.capacity(), s.low.pool.capacity()), (0, 0));
    assert_eq!((s.stack.capacity(), s.kids.capacity(), s.reached.capacity()), (0, 0, 0));

    assert_eq!(
        m.lower(types, PTy(2), Lower::Assumed, Cause::Body),
        Err(Stop::Error(CheckError::Malformed(Malformed::HoleInAnswer))),
    );
    let s = &m.lower_scratch;
    assert!(s.low.memo.is_empty() && s.low.pool.is_empty() && s.holey.is_empty());
    assert!(s.stack.is_empty() && s.kids.is_empty() && s.reached.is_empty());
    let capacities = (s.low.memo.capacity(), s.stack.capacity(), s.kids.capacity());
    let tuple = m.lower_sig_ty(types, PTy(2), Cause::Body)?;
    let TyView::Tuple(args) = m.view(tuple) else { panic!("expected a tuple") };
    assert_eq!(m.ty.list_get(args, 0), m.common.bool_);
    assert_ne!(m.ty.list_get(args, 1), m.ty.list_get(args, 2));
    let s = &m.lower_scratch;
    assert_eq!((s.low.memo.capacity(), s.stack.capacity(), s.kids.capacity()), capacities);

    assert_eq!(
        m.lower_sig_ty(types, PTy(u32::MAX), Cause::Body),
        Err(Stop::Error(CheckError::Malformed(Malformed::TypeOrder { node: u32::MAX, child: u32::MAX }))),
    );
    // Pat appends its base before discovering the invalid list. No child may leak out.
    assert_eq!(
        m.lower_sig_ty(types, PTy(4), Cause::Body),
        Err(Stop::Error(CheckError::Malformed(Malformed::List { column: "types.lists", start: 4, len: 1 }))),
    );
    assert!(m.lower_scratch.kids.is_empty());
    let array = m.lower_sig_ty(types, PTy(3), Cause::Body)?;
    let TyView::Array(elem, len) = m.view(array) else { panic!("expected an array") };
    assert!(matches!(m.view(elem), TyView::Infer(_)));
    assert!(matches!(m.view(len), TyView::ConstInfer(_)));
    Ok(())
}

#[cfg(test)]
#[test]
fn normalization_reuses_scratch_after_projection_bindings_change() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use blaze_solve::Tys as _;
    use blaze_solve::term::Ty as SolverTy;
    use blaze_solve::tys::Relate;

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = Fx::new();
    let trait_ = world.tr("HasOutput", 1, Default::default(), &["Output"]);
    let boolean = world.ty(PNode::Bool);
    let byte = world.u8();
    let word = world.u16();
    world.imp("HasOutput for bool", 0, boolean, Some((trait_, &[])), &[("Output", byte)], Default::default());
    world.imp("HasOutput for u8", 0, byte, Some((trait_, &[])), &[("Output", word)], Default::default());
    world.finish();

    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let (boolean, byte) = (m.common.bool_, m.common.u8_);
    let var = m.fresh()?;
    let elements = m.mk_list(&[boolean, var, var])?;
    let tuple = m.mk(TyView::Tuple(elements))?;
    assert!(!m.ty.ty_flags(tuple).has(TyFlags::HAS_ALIAS));

    // Applying a solver response structurally can bind the variable to the projection itself.
    let args = m.mk_list(&[boolean])?;
    let alias = m.mk(TyView::Alias { trait_, name: Name::of("Output"), args })?;
    assert_eq!(m.try_structurally_resolve(alias), Ok(byte));
    assert_eq!(m.alias_done.capacity(), 0, "a root alias with clean arguments needs no map");
    let word = m.mk(TyView::Uint(crate::ids::UintTy::U16))?;
    // Reserve more than these walks need so replacing any buffer changes its capacity.
    m.alias_work.reserve(64);
    m.alias_done.reserve(64);
    m.alias_items.reserve(64);
    let capacity = (m.alias_work.capacity(), m.alias_done.capacity(), m.alias_items.capacity());
    let mut deferred = Vec::new_in(alloc);
    for (input, output) in [(boolean, byte), (byte, word), (boolean, byte)] {
        let snap = m.ty.snapshot();
        let args = m.mk_list(&[input])?;
        let alias = m.mk(TyView::Alias { trait_, name: Name::of("Output"), args })?;
        assert!(m.ty.terms.unify(SolverTy(var.0), SolverTy(alias.0), Relate::Structural, &mut deferred).map_err(CheckError::Solve)?);
        assert!(deferred.is_empty());
        assert_eq!(m.ty.shallow_resolve(var), alias);

        let elements = m.mk_list(&[boolean, output, output])?;
        let expected = m.mk(TyView::Tuple(elements))?;
        assert_eq!(m.try_structurally_resolve(tuple), Ok(expected));
        assert_eq!((m.alias_work.capacity(), m.alias_done.capacity(), m.alias_items.capacity()), capacity);
        assert!(m.alias_work.is_empty() && m.alias_done.is_empty() && m.alias_items.is_empty());
        m.ty.rollback_to(snap);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn projection_equality_keeps_the_term_and_place() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use blaze_solve::Tys as _;
    use blaze_solve::term::{Rigid, Ty as SolverTy, TyKind};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = Fx::new();
    let trait_ = world.tr("HasOutput", 1, Default::default(), &["Output"]);
    let boolean = world.ty(PNode::Bool);
    let receipt = world.strukt("Receipt", 0, &[]);
    // By path: a world trait in scope has an `adt(&self, ..)` that plain method lookup finds first.
    let output = Fx::adt(&mut world, receipt, &[]);
    world.imp("HasOutput for bool", 0, boolean, Some((trait_, &[])), &[("Output", output)], Default::default());
    world.finish();

    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::new_in(alloc);
    let reads = Reads::new_in(&world, alloc);
    let mut m = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, Plant::None, alloc)?;
    let name = Name::of("Output");
    let args = m.mk_list(&[m.common.bool_])?;
    let alias = m.mk(TyView::Alias { trait_, name, args })?;
    let TyKind::Alias(_, kind, def, list) = m.ty.terms.kind(SolverTy(alias.0)) else { panic!("expected a projection") };
    let rigid = Ty(m.ty.terms.mk(TyKind::Alias(Rigid::Yes, kind, def, list)).map_err(CheckError::Solve)?.0);
    let empty = m.mk_list(&[])?;
    let receipt = m.mk(TyView::Adt(receipt, empty))?;
    let cause = Cause::Expr(root);

    // Even a rigid projection instantiated at bool has the impl's concrete output.
    assert_eq!(m.unify_at(receipt, rigid, cause), Ok(true));
    m.select_all()?;
    assert!(m.diags.is_empty(), "{:?}", m.diags);

    // Equality descends through both slices. Its one unmet goal names the element
    // projection and the required element type at the expression that related them.
    // `bool: HasOutput` holds and decides `Output` to `Receipt`, not `u8`: rustc's E0271,
    // "type mismatch resolving `<bool as HasOutput>::Output == u8`" (`report_projection_error`),
    // with the type the impl decided as found and the term as expected.
    let actual = m.mk(TyView::Slice(alias))?;
    let expected = m.mk(TyView::Slice(m.common.u8_))?;
    assert_eq!(m.unify_at(actual, expected, cause), Ok(true));
    m.select_all()?;
    let [diag] = m.diags.as_slice() else { panic!("expected one projection error: {:?}", m.diags) };
    assert_eq!((diag.code, diag.at), (DiagCode::ProjectionMismatch, At::Expr(root)));
    assert_eq!((diag.found, diag.expected.map(|t| m.ty.shallow_resolve(t)), diag.name), (Some(receipt), Some(m.common.u8_), Some(name)));
    let Some((PendingGoal::Projection { trait_: tr, name: assoc, args: substs, term }, None)) = diag.unmet else {
        panic!("expected the failed projection: {diag:?}");
    };
    assert_eq!((tr, assoc, substs, m.ty.shallow_resolve(term)), (trait_, name, args, m.common.u8_));
    Ok(())
}
