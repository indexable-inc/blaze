//! Closure captures as PLACES (the Reference, "Closure types": "Capture modes", "Capture
//! precision"; RFC 2229): what each closure and `async` block of a body captures, as an ordered
//! list of `(place, mode, captured type)`, the captured type `T`, `&T` or `&mut T`.
//!
//! Follows rustc_hir_typeck expr_use_visitor.rs (every use of a place, by consume, borrow or
//! mutate) and upvar.rs (`process_collected_capture_information`, `compute_min_captures`). One
//! walk per owner, children first (rules/closure.rs `capture_order`): a nested closure's places
//! are replayed in its parent as rustc's `walk_captures` does.
//!
//! THE RULES, each applied where rustc applies it:
//! - A use of a `Copy` place by value is a shared borrow (`consume_or_copy`), in any closure.
//! - A borrow through a raw pointer is a shared borrow ("Raw pointers don't inherit mutability").
//! - A place through a raw pointer or a union stops at it (`restrict_precision_for_unsafe`).
//! - An index projection captures the whole indexed place (`restrict_capture_precision`).
//! - A place through a shared reference is captured as that reference, by shared borrow
//!   (`truncate_capture_for_optimization`).
//! - The closure's kind is the strongest of its uses, read before the `move` rule: a by-value
//!   capture makes it `FnOnce`, a mutable or unique borrow `FnMut` (upvar.rs).
//! - A `move` closure (and an `async move` block) captures every place by value, stopped at its
//!   first deref; a by-value capture of any closure stops at its first deref.
//! - A by-value capture of a non-`Copy` place stops at the first ADT with a destructor on its path
//!   (`restrict_precision_for_drop_types`): the whole value moves, so its `Drop` or `DropWith` runs once.
//! - A place captured with one of its ancestors merges into the ancestor, in the stronger mode; a
//!   `&mut` deref cut off a mutable borrow leaves a unique immutable borrow
//!   (`truncate_place_to_len_and_update_capture_kind`).
//! - A multi-variant (or `#[non_exhaustive]`) enum read by a pattern is a shared borrow of the
//!   whole enum, so a binding of one variant's field merges into it; a wildcard reads nothing;
//!   a literal, range or constant pattern reads its place (`walk_pat`).
//! - Before Rust 2021 a closure captures whole bindings: each binding it mentions is merged in
//!   by reference, or by value for a `move` closure (`closure_analyze`, `!enable_precise_capture`,
//!   by the closure expression's own edition).
//!
//! THE ORDER, which is the order of the environment's fields and so of their drops: roots
//! (bindings) in the order a use of each is first met in the walk, which is source order; each
//! root's places stably sorted by their field indices, which is declaration order
//! (`compute_min_captures`'s final sort). Of the rules above, these change WHAT drops and WHEN:
//! the drop-type truncation (a value with `Drop` moves whole), the deref truncations (the
//! pointer is what is moved, its target never), the merge (an ancestor is moved whole), the 2018
//! rule (a binding is moved whole), and the order itself.
//!
//! - A BORROW (a `Copy` read included) of a field of a `repr(packed)` struct captures the struct,
//!   whatever the field's alignment; a by-value use keeps the field
//!   (`restrict_repr_packed_field_ref_capture`; the world's `TypeAttrs::PACKED`).
//!
//! What the walk cannot decide is a [`CaptureGap`] naming the expression or pattern, never a
//! guess: the owner's caller (rules/closure.rs `analyze_closures`) then keeps the whole-binding
//! proof and its gaps.

use blaze_own::blaze_int::idx;
use core::cmp::Ordering;
use core::fmt;
use core::mem::DropGuard;

use blaze_hash::cap::{Map, Set};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;
use crate::error::table_alloc;
use crate::zir::Guarded;

use crate::asm::AsmKind;
use crate::body::{BinOp, Expr, Pat, Stmt, UnOp};
use crate::columns::{AdjustKind, CaptureKind};
use crate::diag::At;
use crate::error::{CheckError, Limit, Malformed, Stop};
use crate::ids::{Edition, ExprId, ItemKey, LangItem, Mutbl, PatId};
use crate::machine::{Lower, MAX_BODY_NODES, Machine, RECURSION_LIMIT};
use crate::ty::{Cause, ClosureKind, FulfillErrorKind, Goal, Obligation, Ty, TyFlags, TyList, TyView, TypeCtx};
use crate::world::{Adt, AdtKind, Def, Field, TypeAttrs, World};

/// How a place is captured, weakest first: a merge of two uses takes the stronger.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum PlaceMode {
    ImmBorrow,
    /// A mutable borrow whose `&mut` deref was cut off: the reference is borrowed uniquely
    /// but not mutably (rustc's `UniqueImmBorrow`). Stored as `&mut`.
    UniqueImmBorrow,
    MutBorrow,
    ByValue,
}

impl PlaceMode {
    fn of(m: Mutbl) -> PlaceMode {
        match m {
            Mutbl::Not => PlaceMode::ImmBorrow,
            Mutbl::Mut => PlaceMode::MutBorrow,
        }
    }

    /// The whole-binding row (`Checked::captures`) able to hold a place captured this way.
    pub(crate) fn row(self) -> CaptureKind {
        match self {
            PlaceMode::ImmBorrow => CaptureKind::ByRef,
            PlaceMode::UniqueImmBorrow | PlaceMode::MutBorrow => CaptureKind::ByMutRef,
            PlaceMode::ByValue => CaptureKind::ByValue,
        }
    }

    /// The closure kind a capture in this mode needs (upvar.rs: before the `move` rule).
    fn kind(self) -> ClosureKind {
        match self {
            PlaceMode::ImmBorrow => ClosureKind::Fn,
            PlaceMode::UniqueImmBorrow | PlaceMode::MutBorrow => ClosureKind::FnMut,
            PlaceMode::ByValue => ClosureKind::FnOnce,
        }
    }
}

/// One projection of a place. A slice pattern's elements and rest are `Index`: both stop the
/// place there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ProjKind {
    Deref,
    Field { variant: u32, field: u32 },
    Index,
}

/// A projection and the type it yields.
#[derive(Clone, Copy, Debug)]
struct Proj {
    kind: ProjKind,
    ty: Ty,
}

/// A place: a binding of an enclosing body and a run of projections in the walk's arena.
#[derive(Clone, Copy, Debug)]
struct PlaceRef {
    base: PatId,
    base_ty: Ty,
    start: u32,
    len: u32,
}

/// One captured place of a finished owner, in capture order.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CapturedPlace {
    /// The captured binding.
    pub base: PatId,
    base_ty: Ty,
    /// Its projections in [`CapturePlaces`]'s finished arena.
    start: u32,
    /// How many projections: 0 is the whole binding.
    pub len: u32,
    pub mode: PlaceMode,
    /// The environment field's type: the place's type `T`, `&T` or `&mut T` by `mode`.
    pub stored: Ty,
}

/// One owner's captures.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Precise {
    first: u32,
    end: u32,
    /// The closure's kind, from its uses (an `async` block's is unused).
    pub kind: ClosureKind,
    /// Whether the owner's own body awaits.
    pub suspends: bool,
}

/// What the walk could not decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CaptureGapKind {
    /// Whether the used place's type is `Copy` is still ambiguous.
    CopyUndecided,
    /// A field expression has no field row.
    FieldRow,
    /// A pattern's own type does not follow from its place's type by peeling references.
    PatternType,
    /// A path, tuple-struct or struct pattern has no resolution this rule reads.
    PatternResolution,
    /// A struct pattern names a field its variant lacks.
    PatternField,
    /// An expression or pattern the lowering could not make.
    Missing,
    /// A destructuring assignment.
    DestructuringAssign,
    /// A call whose callee is no fn, no closure of known kind, and no selected `Fn*` call.
    CallMode,
    /// A nested closure or `async` block whose own captures are a gap.
    Child(ExprId),
}

/// A use the place analysis cannot decide, by where it is.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CaptureGap {
    pub at: At,
    pub kind: CaptureGapKind,
}

impl fmt::Display for CaptureGap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let what = match self.kind {
            CaptureGapKind::CopyUndecided => "whether the used place's type is `Copy` is undecided",
            CaptureGapKind::FieldRow => "a field expression has no field row",
            CaptureGapKind::PatternType => "a pattern's type does not follow from its place's type",
            CaptureGapKind::PatternResolution => "a pattern's path has no resolution the capture rule reads",
            CaptureGapKind::PatternField => "a struct pattern names a field its variant lacks",
            CaptureGapKind::Missing => "an expression or pattern the lowering could not make",
            CaptureGapKind::DestructuringAssign => "a destructuring assignment",
            CaptureGapKind::CallMode => "a call whose callee's capture mode is unknown",
            CaptureGapKind::Child(c) => return write!(f, "the captured places of nested closure or async block #{} are a gap (at {:?})", c.0, self.at),
        };
        write!(f, "the captured places are undecided: {what} (at {:?})", self.at)
    }
}

/// Why one binding's captured places were widened to the whole binding ([`Machine::merge_and_widen`]):
/// a precise place blaze-build does not lower (walk/moves/env_places.rs), captured whole
/// instead, as before RFC 2229. A typed decision, logged per owner and binding
/// ([`CapturePlaces::widened`]), never a refusal: the closure's kind, its environment, the
/// auto-trait witness and every reader of the filed places see the widened capture alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CaptureWiden {
    /// A pattern's scrutinee is a place strictly above a captured place (not the shared reference
    /// whose target it holds): only parts of it are held.
    Above,
    /// A by-value use strictly below a by-value captured place: a move of a part of the field.
    MoveBelow,
    /// A pattern binding moves a by-value captured place out (only a plain `let x = place;`
    /// moves it as a value; a `match` owns a scrutinee that is a local or a temporary).
    PatternMove,
    /// A captured place below an enum variant's field.
    EnumField,
}

/// The walk's stop: the checker's, or a gap of this owner.
enum Halt {
    Stop(Stop),
    Gap(CaptureGap),
}

impl From<Stop> for Halt {
    fn from(s: Stop) -> Halt {
        Halt::Stop(s)
    }
}

impl From<CheckError> for Halt {
    fn from(e: CheckError) -> Halt {
        Halt::Stop(Stop::Error(e))
    }
}

fn gap(at: At, kind: CaptureGapKind) -> Halt {
    Halt::Gap(CaptureGap { at, kind })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Copyness {
    Copy,
    NotCopy,
    Undecided,
}

/// One step of the use walk (expr_use_visitor.rs's recursion, made a bounded stack).
#[derive(Clone, Copy, Debug)]
enum Task {
    /// `consume_expr`: the value is used (copied or moved), then walked.
    Consume(ExprId),
    /// `walk_expr`, with the mutability its place is used with (rustc fixes the overloaded
    /// derefs and indexes up to `DerefMut`/`IndexMut` before this walk; blaze's rules/
    /// mut_places.rs runs after it, so the walk carries the need itself).
    Walk(ExprId, Mutbl),
    /// `borrow_expr` (or `mutate_expr` for `MutBorrow`).
    Borrow(ExprId, PlaceMode),
    /// `walk_pat` of `pat` over the place `init` is; `plain_let`: a `let` statement's.
    Pat { pat: PatId, init: ExprId, guard: bool, plain_let: bool },
    /// The fields a struct update takes from its base (`walk_struct_expr`).
    Fru { expr: ExprId, base: ExprId },
}

/// One capture before and after prefix merging.
#[derive(Clone, Copy, Debug)]
struct Cap {
    place: PlaceRef,
    mode: PlaceMode,
}


/// The analysis's indices and scratch, made once per body, and every owner's finished places.
#[blaze::linear]
pub(crate) struct CapturePlaces<'a> {
    /// `(expression, adjustment row)`, sorted: an expression's rows in order.
    adjust_ix: Vec<(ExprId, u32)>,
    /// `(field expression, variant, field index)`, sorted by expression.
    field_ix: Vec<(ExprId, u32, u32)>,
    /// Each pattern's resolution, sorted.
    pat_defs: Vec<(PatId, Def)>,
    /// Struct updates' taken fields, sorted by expression, each in declaration order.
    fru_ix: Vec<(ExprId, u32, Ty)>,
    /// Calls with a selected `Fn*` method, sorted.
    calls: Vec<ExprId>,
    copy_cache: Map<Ty, Copyness>,
    owned_box: Option<ItemKey>,
    copy_trait: Option<ItemKey>,
    drop_trait: Option<ItemKey>,
    drop_with_trait: Option<ItemKey>,
    destructors: Map<ItemKey, bool>,
    bound: crate::rules::closure::PatEpochSet<'a>,
    mentioned: crate::rules::closure::PatEpochSet<'a>,
    sweep: Vec<(ExprId, bool)>,
    exprs: Vec<ExprId>,
    pats: Vec<PatId>,
    tasks: Vec<Task>,
    needs: Vec<Mutbl>,
    chain: Vec<ExprId>,
    pat_stack: Vec<(PatId, PlaceRef, u32)>,
    arena: Vec<Proj>,
    /// The scrutinee expression currently being matched by [`Machine::walk_pat`], if any.
    pat_ctx: Option<ExprId>,
    uses: Vec<(PlaceRef, PlaceMode, Option<ExprId>)>,
    /// The owner's places a pattern is matched against.
    scrutinees: Vec<PlaceRef>,
    /// The owner's places a pattern binding moves out (not a plain `let x = place;`).
    pat_moves: Vec<PlaceRef>,
    /// The owner's places a pattern binding borrows by `ref`/`ref mut` (could escape the match).
    pat_ref_borrows: Vec<PlaceRef>,
    caps: Vec<Cap>,
    /// Generation-stamped `PatId -> first use` for root order.
    root_slot_epoch: Vec<u32>,
    root_slot: Vec<u32>,
    root_gen: u32,
    /// Every widening of the body's owners, in the order made: owner, binding, why.
    widened: Vec<(ExprId, PatId, CaptureWiden)>,
    done_arena: Vec<Proj>,
    done_places: Vec<CapturedPlace>,
    /// Each analysed owner's result, keyed by owner for `O(1)` lookup and insert.
    done: Map<ExprId, Result<Precise, CaptureGap>>,
}

impl DropWith<Alloc<'_>> for CapturePlaces<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.copy_cache.drop_with(alloc);
        self.destructors.drop_with(alloc);
        self.done.drop_with(alloc);
        self.adjust_ix.drop_with(alloc);
        self.field_ix.drop_with(alloc);
        self.pat_defs.drop_with(alloc);
        self.fru_ix.drop_with(alloc);
        self.calls.drop_with(alloc);
        self.sweep.drop_with(alloc);
        self.exprs.drop_with(alloc);
        self.pats.drop_with(alloc);
        self.tasks.drop_with(alloc);
        self.needs.drop_with(alloc);
        self.chain.drop_with(alloc);
        self.pat_stack.drop_with(alloc);
        self.arena.drop_with(alloc);
        self.uses.drop_with(alloc);
        self.scrutinees.drop_with(alloc);
        self.pat_moves.drop_with(alloc);
        self.pat_ref_borrows.drop_with(alloc);
        self.caps.drop_with(alloc);
        self.root_slot_epoch.drop_with(alloc);
        self.root_slot.drop_with(alloc);
        self.widened.drop_with(alloc);
        self.done_arena.drop_with(alloc);
        self.done_places.drop_with(alloc);
    }
}

fn append<T: Copy>(out: &mut Vec<T>, value: T, alloc: Alloc<'_>) -> Result<(), CheckError> {
    with alloc = alloc { out.try_push(value) }.map_err(|r| table_alloc(r.why))
}

fn projections(arena: &[Proj], start: u32, len: u32) -> Option<&[Proj]> {
    arena.get(idx(start)..)?.get(..idx(len))
}

impl<'a> CapturePlaces<'a> {
    /// The places of a finished owner, in capture order.
    pub(crate) fn places(&self, p: Precise) -> &[CapturedPlace] {
        // Only finish constructs Precise, and done_places is append-only.
        self.done_places.get(idx(p.first)..idx(p.end)).unwrap_or(&[])
    }

    /// Every binding an owner of the body captures whole although its uses name places below
    /// it, and why: owner, binding, reason, in the order the owners were analysed.
    pub(crate) fn widened(&self) -> &[(ExprId, PatId, CaptureWiden)] {
        &self.widened
    }

    #[blaze::max_complexity(O(1))]
    fn result(&self, owner: ExprId) -> Option<Result<Precise, CaptureGap>> {
        self.done.get(&owner).copied()
    }

    fn rows(&self, e: ExprId) -> core::ops::Range<usize> {
        let start = self.adjust_ix.partition_point(|r| r.0 < e);
        let end = self.adjust_ix.partition_point(|r| r.0 <= e);
        start..end
    }

    fn field(&self, e: ExprId) -> Option<(u32, u32)> {
        let i = self.field_ix.partition_point(|r| r.0 < e);
        self.field_ix.get(i).filter(|r| r.0 == e).map(|r| (r.1, r.2))
    }

    fn pat_def(&self, p: PatId) -> Option<Def> {
        let i = self.pat_defs.partition_point(|r| r.0 < p);
        self.pat_defs.get(i).filter(|r| r.0 == p).map(|r| r.1)
    }

    fn proj(&self, place: PlaceRef, i: u32) -> Result<Proj, CheckError> {
        projections(&self.arena, place.start, place.len)
            .and_then(|run| run.get(idx(i))).copied()
            .ok_or(CheckError::Malformed(Malformed::Pat(place.base)))
    }

    /// The type before projection `i` (the base's for 0).
    fn ty_before(&self, place: PlaceRef, i: u32) -> Result<Ty, CheckError> {
        if i == 0 { Ok(place.base_ty) } else { Ok(self.proj(place, i - 1)?.ty) }
    }

    fn place_ty(&self, place: PlaceRef) -> Result<Ty, CheckError> {
        self.ty_before(place, place.len)
    }

    /// `place` with one more projection. The run is copied when another place was made after
    /// it, so every place stays one contiguous run.
    fn extend(&mut self, place: PlaceRef, kind: ProjKind, ty: Ty, limit: usize, alloc: Alloc<'_>) -> Result<PlaceRef, Halt> {
        if self.arena.len().saturating_add(idx(place.len)) >= limit {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        let start = if place.start.checked_add(place.len) == Some(crate::table_index(self.arena.len())?) {
            place.start
        } else {
            let start = crate::table_index(self.arena.len())?;
            for i in 0..place.len {
                let p = self.proj(place, i)?;
                append(&mut self.arena, p, alloc)?;
            }
            start
        };
        append(&mut self.arena, Proj { kind, ty }, alloc)?;
        Ok(PlaceRef { base: place.base, base_ty: place.base_ty, start, len: place.len.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))? })
    }

    fn first(&self, place: PlaceRef, kind: ProjKind) -> Result<Option<u32>, CheckError> {
        for i in 0..place.len {
            if self.proj(place, i)?.kind == kind {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }
}

/// Lexicographic order puts each ancestor immediately before all descendants.
/// Types do not distinguish two projections of the same place.
fn place_order(arena: &[Proj], a: PlaceRef, b: PlaceRef) -> Ordering {
    let kinds = |p: PlaceRef| {
        projections(arena, p.start, p.len).into_iter().flatten().map(|proj| proj.kind)
    };
    a.base.cmp(&b.base).then_with(|| kinds(a).cmp(kinds(b)))
}

/// The contiguous subtree at `prefix` in a place-ordered column.
fn subtree<'s, T>(arena: &[Proj], rows: &'s [T], prefix: PlaceRef, place: impl Fn(&T) -> PlaceRef) -> &'s [T] {
    let start = rows.partition_point(|r| place_order(arena, place(r), prefix) == Ordering::Less);
    let tail = rows.get(start..).unwrap_or(&[]);
    let n = tail.partition_point(|r| {
        let p = place(r);
        p.len >= prefix.len && place_order(arena, PlaceRef { len: prefix.len, ..p }, prefix) == Ordering::Equal
    });
    tail.get(..n).unwrap_or(&[])
}

/// rules/pat.rs `peeled_mode`: the default binding mode after peeling a reference (0 move,
/// 1 `ref`, 2 `ref mut`).
fn peeled_mode(mode: u32, m: Mutbl) -> u32 {
    match (m, mode) {
        (Mutbl::Not, _) => 1,
        (Mutbl::Mut, 0) => 2,
        (Mutbl::Mut, other) => other,
    }
}

/// rules/pat.rs `push_sub_pats`: element `i` of `len` written ones, around a `..` at `rest`, is
/// field `n - (len - i)` past the rest.
fn sub_index(i: usize, len: usize, rest: Option<u32>, n: usize) -> Option<usize> {
    match rest {
        Some(r) if i >= idx(r) => n.checked_sub(len.checked_sub(i)?),
        Some(_) | None => Some(i),
    }
}

impl<'b, 'w, 'c, 'a, W: World, C: TypeCtx> Machine<'b, 'w, 'c, 'a, W, C> {
    /// The indices the analysis reads, once per body, after selection.
    pub(crate) fn capture_places_new(&mut self) -> Result<Guarded<'a, CapturePlaces<'a>>, Stop> {
        let alloc = self.alloc;
        self.call_using_args.sort_unstable_by_key(|&(call, ordinal, ..)| (call, ordinal));
        let owned_box = self.lang(LangItem::OwnedBox)?;
        let copy_trait = self.lang(LangItem::Copy)?;
        let drop_trait = self.lang(LangItem::Drop)?;
        let drop_with_trait = self.lang(LangItem::DropWith)?;
        let rows = self.adjust.column::<0>();
        if [rows.len(), self.fields.len(), self.fru_fields.len(), self.callees.len()]
            .into_iter().any(|n| n > MAX_BODY_NODES)
        {
            return Err(CheckError::Limit(Limit::Table).into());
        }
        let mut owner = Guarded::new(CapturePlaces {
            adjust_ix: Vec::new(),
            field_ix: Vec::new(),
            pat_defs: Vec::new(),
            fru_ix: Vec::new(),
            calls: Vec::new(),
            copy_cache: Map::new(),
            owned_box,
            copy_trait,
            drop_trait,
            drop_with_trait,
            destructors: Map::new(),
            bound: crate::rules::closure::PatEpochSet::new_in(self.body.pats.len(), alloc),
            mentioned: crate::rules::closure::PatEpochSet::new_in(self.body.pats.len(), alloc),
            sweep: Vec::new(),
            exprs: Vec::new(),
            pats: Vec::new(),
            tasks: Vec::new(),
            needs: Vec::new(),
            chain: Vec::new(),
            pat_stack: Vec::new(),
            arena: Vec::new(),
            pat_ctx: None,
            uses: Vec::new(),
            scrutinees: Vec::new(),
            pat_moves: Vec::new(),
            pat_ref_borrows: Vec::new(),
            caps: Vec::new(),
            root_slot_epoch: Vec::new(),
            root_slot: Vec::new(),
            root_gen: 1,
            widened: Vec::new(),
            done_arena: Vec::new(),
            done_places: Vec::new(),
            done: Map::new(),
        }, alloc);
        let cp = owner.value_mut();
        with alloc = alloc {
            cp.adjust_ix.try_reserve_exact(rows.len()).map_err(table_alloc)?;
            for (row, &e) in rows.iter().enumerate() {
                append(&mut cp.adjust_ix, (e, crate::table_index(row)?), alloc)?;
            }
            cp.adjust_ix.sort_unstable();
            cp.field_ix.try_extend_from_slice(&self.fields).map_err(table_alloc)?;
            cp.field_ix.sort_unstable_by_key(|r| r.0);
            for &(at, def) in self.defs.iter() {
                if let At::Pat(p) = at {
                    append(&mut cp.pat_defs, (p, def), alloc)?;
                }
            }
            cp.pat_defs.sort_unstable_by_key(|r| r.0);
            cp.fru_ix.try_extend_from_slice(&self.fru_fields).map_err(table_alloc)?;
            // Within one struct update, by field index in declaration order.
            cp.fru_ix.sort_unstable_by_key(|r| (r.0, r.1));
            cp.calls.try_extend_from_iter(self.callees.iter().map(|r| r.0)).map_err(table_alloc)?;
            cp.calls.sort_unstable();
            cp.root_slot_epoch.try_resize(self.body.pats.len(), 0).map_err(table_alloc)?;
            cp.root_slot.try_resize(self.body.pats.len(), 0).map_err(table_alloc)?;
        }
        Ok(owner)
    }

    /// The captured places of `owner` (a closure or `async` block whose nested owners were
    /// analysed first), filed in `cp` for its parent. `async_fn_root`: the root block of an
    /// `async fn`, which moves every argument in, whole and in order.
    pub(crate) fn capture_places(
        &mut self,
        cp: &mut CapturePlaces<'a>,
        owner: ExprId,
        async_fn_root: bool,
    ) -> Result<Result<Precise, CaptureGap>, Stop> {
        let got = match self.places_of(cp, owner, async_fn_root) {
            Ok(p) => Ok(p),
            Err(Halt::Gap(g)) => Err(g),
            Err(Halt::Stop(s)) => return Err(s),
        };
        let _ = with alloc = self.alloc { cp.done.try_insert(owner, got) }.map_err(|r| table_alloc(r.why))?;
        Ok(got)
    }

    /// Sets `owner`'s whole-binding rows (`self.captures[first..]`, the syntactic walk's, one
    /// per binding mentioned) from its places: a binding with places gets the strongest mode
    /// any of them is captured by. A binding mentioned with no place (`let _ = x;` captures
    /// nothing in Rust 2021) keeps the walk's row: the layout still names it, and the builder
    /// refuses a mentioned binding with no row (blaze-build coroutine.rs); [`Self::places_tuple`]
    /// counts it when that row moves it. Answers whether every row is exactly one whole-binding
    /// place in the row's mode.
    #[blaze::max_complexity(O(N log N))]
    pub(crate) fn rows_from_places(&mut self, cp: &CapturePlaces<'a>, owner: ExprId, first: usize, p: Precise) -> Result<bool, CheckError> {
        let places = cp.places(p);
        let alloc = self.alloc;
        let mut strongest = LinearGuard::new(Map::<PatId, CaptureKind>::new(), |m| m.drop_with(alloc));
        with alloc = alloc { strongest.try_reserve(places.len()) }.map_err(table_alloc)?;
        let mut whole = true;
        for c in places {
            if c.len != 0 {
                whole = false;
            }
            let row_mode = c.mode.row();
            match strongest.get_mut(&c.base) {
                Some(prev) => {
                    if row_mode > *prev {
                        *prev = row_mode;
                    }
                }
                None => {
                    let _ = with alloc = alloc { strongest.try_insert(c.base, row_mode) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        let existing = self.captures.len().saturating_sub(first);
        let mut seen = LinearGuard::new(Set::<PatId>::new(), |s| s.drop_with(alloc));
        with alloc = alloc { seen.try_reserve(existing.saturating_add(strongest.len()).min(MAX_BODY_NODES)) }
            .map_err(table_alloc)?;
        let rows = self.captures.get_mut(first..).ok_or(CheckError::Limit(Limit::Table))?;
        for (_, pat, kind) in rows {
            let pat = *pat;
            let _ = with alloc = alloc { seen.try_insert(pat) }.map_err(|r| table_alloc(r.why))?;
            match strongest.get(&pat).copied() {
                Some(mode) => *kind = mode,
                None => whole = false,
            }
        }
        for c in places {
            let fresh = with alloc = alloc { seen.try_insert(c.base) }.map_err(|r| table_alloc(r.why))?;
            if fresh {
                let mode = strongest.get(&c.base).copied().unwrap_or_else(|| c.mode.row());
                self.captures.try_push((owner, c.base, mode)).map_err(|r| table_alloc(r.why))?;
            }
        }
        let rows = self.captures.get_mut(first..).ok_or(CheckError::Limit(Limit::Table))?;
        rows.sort_unstable_by_key(|r| r.1);
        Ok(whole)
    }

    /// The environment's witness tuple: the places' stored types in capture order (the
    /// Reference's environment), then, for each binding whose row is by value although its
    /// places are not exactly the whole binding by value, that binding's type: a row by value
    /// is laid out as the whole binding moved, which is no superset of its places (a row by
    /// reference is: the reference reaches only the places the body uses). Until the layout holds one field per place (blaze-build layout.rs
    /// `env_holds`), the environment really holds those values, so a `Yes` of an auto trait,
    /// `Copy` or `Clone` over this tuple holds for what the closure carries; a `No` resting
    /// only on such an extra is the layout's, not the Reference's (owed with the layout).
    pub(crate) fn places_tuple(&mut self, cp: &CapturePlaces<'a>, first: usize, p: Precise) -> Result<Ty, Stop> {
        let places = cp.places(p);
        let mut tys = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { tys.try_reserve_exact(places.len()) }.map_err(table_alloc)?;
        let alloc = self.alloc;
        let mut whole_moves = LinearGuard::new(Set::<PatId>::new(), |s| s.drop_with(alloc));
        for c in places {
            append(&mut tys, c.stored, self.alloc)?;
            if c.len == 0 && c.mode == PlaceMode::ByValue {
                let _ = with alloc = alloc { whole_moves.try_insert(c.base) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        for &(_, base, kind) in self.captures.get(first..).ok_or(CheckError::Limit(Limit::Table))? {
            if kind != CaptureKind::ByValue {
                continue;
            }
            if !whole_moves.contains(&base) {
                append(&mut tys, *self.local_ty.get(base.ix()).ok_or(CheckError::Malformed(Malformed::Pat(base)))?, self.alloc)?;
            }
        }
        let list = self.mk_list(&tys)?;
        self.mk(TyView::Tuple(list))
    }

    /// Files `owner`'s decided places as rows beside its whole-binding rows
    /// (`capture_place_rows`, `capture_proj_rows`; written back as `Checked::capture_places` and
    /// `Checked::capture_projs`): one row per place in capture order, the environment's field
    /// order (the Reference, "Closure types": one field per captured place).
    pub(crate) fn file_places(&mut self, cp: &CapturePlaces<'a>, owner: ExprId, p: Precise) -> Result<(), CheckError> {
        for c in cp.places(p) {
            // finish checks the destination offset and copies each run into
            // the append-only arena in the same order that it is filed here.
            for pr in projections(&cp.done_arena, c.start, c.len).into_iter().flatten() {
                let (k, v, f) = match pr.kind {
                    ProjKind::Deref => (0u8, 0, 0),
                    ProjKind::Field { variant, field } => (1u8, variant, field),
                    ProjKind::Index => (2u8, 0, 0),
                };
                self.capture_proj_rows.try_push((k, v, f, pr.ty)).map_err(|r| table_alloc(r.why))?;
            }
            self.capture_place_rows.try_push((owner, c.base, c.start, c.len, c.mode.row(), c.stored)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    fn places_of(&mut self, cp: &mut CapturePlaces<'a>, owner: ExprId, async_fn_root: bool) -> Result<Precise, Halt> {
        let (Expr::Closure { body, .. } | Expr::AsyncBlock { body, .. }) = self.body.expr(owner)? else {
            return Err(CheckError::Malformed(Malformed::Expr(owner)).into());
        };
        let is_move = self.captures_by_move(owner)?;
        let whole = self.body.expr_edition(owner) < Edition::E2021;
        let suspends = self.mark_owner_bound(cp, owner, whole)?;
        cp.arena.clear();
        cp.pat_ctx = None;
        cp.uses.clear();
        cp.scrutinees.clear();
        cp.pat_moves.clear();
        cp.pat_ref_borrows.clear();
        cp.caps.clear();
        if cp.root_gen == u32::MAX {
            cp.root_slot_epoch.fill(0);
            cp.root_gen = 1;
        } else {
            cp.root_gen += 1;
        }
        cp.tasks.clear();
        let mut kind = ClosureKind::Fn;
        if async_fn_root {
            // An async fn's lowering moves each argument into the root block, in order.
            for &p in self.body.params {
                let base_ty = self.ty.resolve(*self.local_ty.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?)?;
                let place = PlaceRef { base: p, base_ty, start: crate::table_index(cp.arena.len())?, len: 0 };
                self.merge(cp, place, PlaceMode::ByValue)?;
            }
        } else {
            // `consume_body`: the parameters are the owner's own; its value is consumed.
            append(&mut cp.tasks, Task::Consume(body), self.alloc)?;
            self.run_tasks(cp)?;
            kind = self.settle_uses(cp, is_move)?;
            if whole {
                self.whole_bindings(cp, owner, is_move)?;
            }
        }
        self.merge_and_widen(cp, owner)?;
        self.finish(cp, kind, suspends)
    }

    /// Only the pre-2021 whole-binding pass walks nested bodies. Precise capture
    /// replays each child's free places, so revisiting its locals here would cost
    /// quadratic work for deeply nested owners.
    fn mark_owner_bound(&mut self, cp: &mut CapturePlaces<'a>, owner: ExprId, whole: bool) -> Result<bool, Halt> {
        cp.bound.clear();
        cp.sweep.clear();
        append(&mut cp.sweep, (owner, false), self.alloc)?;
        let mut suspends = false;
        let mut steps = 0usize;
        while let Some((e, nested)) = cp.sweep.pop() {
            steps += 1;
            if steps > self.body.exprs.len() + 1 || cp.sweep.len() > (self.body.exprs.len() + 1).saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let node = self.body.expr(e)?;
            if !nested && matches!(node, Expr::Await(_) | Expr::Do(_)) {
                suspends = true;
            }
            let inner = nested || (e != owner && matches!(node, Expr::AsyncBlock { .. } | Expr::Closure { .. } | Expr::ConstBlock { .. }));
            if inner && !whole {
                continue;
            }
            cp.exprs.clear();
            cp.pats.clear();
            self.expr_children(e, &mut cp.exprs, &mut cp.pats)?;
            self.mark_bound(&mut cp.pats, &mut cp.bound)?;
            for &c in cp.exprs.iter().rev() {
                append(&mut cp.sweep, (c, inner), self.alloc)?;
            }
        }
        Ok(suspends)
    }

    /// Before Rust 2021: every binding of an enclosing body the owner mentions (nested owners
    /// included), in source order, is captured whole, by value for a `move` owner and by shared
    /// borrow otherwise, merged with what the uses found.
    fn whole_bindings(&mut self, cp: &mut CapturePlaces<'a>, owner: ExprId, is_move: bool) -> Result<(), Halt> {
        cp.mentioned.clear();
        cp.sweep.clear();
        append(&mut cp.sweep, (owner, false), self.alloc)?;
        let mode = if is_move { PlaceMode::ByValue } else { PlaceMode::ImmBorrow };
        let mut steps = 0usize;
        while let Some((e, _)) = cp.sweep.pop() {
            steps += 1;
            if steps > self.body.exprs.len() + 1 || cp.sweep.len() > (self.body.exprs.len() + 1).saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if let Expr::Local(p) = self.body.expr(e)? {
                if !cp.bound.contains(p) && !cp.mentioned.contains(p) {
                    if !cp.mentioned.insert_checked(p) {
                        return Err(CheckError::Malformed(Malformed::Pat(p)).into());
                    }
                    let base_ty = self.ty.resolve(*self.local_ty.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?)?;
                    let place = PlaceRef { base: p, base_ty, start: crate::table_index(cp.arena.len())?, len: 0 };
                    self.merge(cp, place, mode)?;
                }
            }
            cp.exprs.clear();
            cp.pats.clear();
            self.expr_children(e, &mut cp.exprs, &mut cp.pats)?;
            for &c in cp.exprs.iter().rev() {
                append(&mut cp.sweep, (c, false), self.alloc)?;
            }
        }
        Ok(())
    }

    /// The cap on the projections the walk makes: a place is made per use, each as long as its
    /// expression chain, so a chain of `d` adjusted links costs `d * d`; the cap allows that for
    /// any chain a body holds and stops a runaway.
    fn arena_cap(&self) -> usize {
        self.walk_limit().saturating_mul(64).max(1 << 20).min(idx(u32::MAX))
    }

    fn walk_limit(&self) -> usize {
        self.body.exprs.len().saturating_add(self.body.pats.len()).saturating_add(self.body.stmts.len())
            .saturating_mul(8).saturating_add(64)
    }

    fn run_tasks(&mut self, cp: &mut CapturePlaces<'a>) -> Result<(), Halt> {
        let limit = self.walk_limit();
        let mut steps = 0usize;
        while let Some(task) = cp.tasks.pop() {
            steps += 1;
            if steps > limit || cp.tasks.len() > limit.saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            match task {
                Task::Consume(e) => {
                    let place = self.cat(cp, e, true)?;
                    self.consume_or_copy(cp, place, At::Expr(e))?;
                    self.walk(cp, e, Mutbl::Not)?;
                }
                Task::Walk(e, need) => self.walk(cp, e, need)?,
                Task::Borrow(e, mode) => {
                    let place = self.cat(cp, e, true)?;
                    if let Some(place) = place {
                        self.borrow(cp, place, mode)?;
                    }
                    let need = if mode >= PlaceMode::UniqueImmBorrow { Mutbl::Mut } else { Mutbl::Not };
                    self.walk(cp, e, need)?;
                }
                Task::Pat { pat, init, guard, plain_let } => {
                    if let Some(place) = self.cat(cp, init, true)? {
                        append(&mut cp.scrutinees, place, self.alloc)?;
                        cp.pat_ctx = Some(init);
                        let res = self.walk_pat(cp, pat, place, guard, plain_let);
                        cp.pat_ctx = None;
                        res?;
                    }
                }
                Task::Fru { expr, base } => self.fru(cp, expr, base)?,
            }
        }
        Ok(())
    }

    /// `walk_expr`: the adjustments' uses, then the sub-expressions as tasks (pushed last
    /// first, so they run in source order).
    fn walk(&mut self, cp: &mut CapturePlaces<'a>, e: ExprId, need: Mutbl) -> Result<(), Halt> {
        if self.body.verification_block(e) {
            return Ok(());
        }
        let need = self.walk_adjustment(cp, e, need)?;
        let b = self.body;
        match b.expr(e)? {
            Expr::Missing => return Err(gap(At::Expr(e), CaptureGapKind::Missing)),
            Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. } | Expr::Underscore | Expr::OffsetOf { .. } => {}
            // An inline constant sees no local of the body.
            Expr::ConstBlock { .. } => {}
            Expr::Paren(i) => append(&mut cp.tasks, Task::Walk(i, need), self.alloc)?,
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => append(&mut cp.tasks, Task::Walk(base, need), self.alloc)?,
            Expr::Unary { op: UnOp::Deref, operand } => {
                // Writing through a raw pointer only reads the pointer, including
                // when the pointer is itself obtained by overloaded indexing.
                let &operand_ty = self.expr_ty.get(operand.ix()).ok_or(CheckError::Malformed(Malformed::Expr(operand)))?;
                let ty = self.try_structurally_resolve(operand_ty)?;
                let operand_need = if matches!(self.view(ty), TyView::Ptr(..)) { Mutbl::Not } else { need };
                append(&mut cp.tasks, Task::Walk(operand, operand_need), self.alloc)?;
            }
            Expr::Unary { operand, .. } | Expr::Cast { operand, .. } | Expr::Await(operand) | Expr::Do(operand) | Expr::Defer(operand) | Expr::Loop { body: operand } => {
                append(&mut cp.tasks, Task::Consume(operand), self.alloc)?;
            }
            Expr::Repeat { elem, .. } => append(&mut cp.tasks, Task::Consume(elem), self.alloc)?,
            Expr::Break { value, .. } | Expr::Return { value } => with alloc = self.alloc { cp.tasks.try_extend_from_iter(value.map(Task::Consume)) }.map_err(table_alloc)?,
            Expr::Become { value } => append(&mut cp.tasks, Task::Consume(value), self.alloc)?,
            // A comparison takes its operands by reference (rustc's autoref of `PartialEq` and
            // `PartialOrd`, present when the closure is analysed); the others by value.
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    append(&mut cp.tasks, Task::Borrow(rhs, PlaceMode::ImmBorrow), self.alloc)?;
                    append(&mut cp.tasks, Task::Borrow(lhs, PlaceMode::ImmBorrow), self.alloc)?;
                } else {
                    append(&mut cp.tasks, Task::Consume(rhs), self.alloc)?;
                    append(&mut cp.tasks, Task::Consume(lhs), self.alloc)?;
                }
            }
            Expr::Assign { lhs, rhs } => {
                // `_ = rhs` is `let _ = rhs;`: the right side is walked, not consumed.
                let dest = b.expr(lhs)?;
                if matches!(dest, Expr::Underscore) {
                    append(&mut cp.tasks, Task::Walk(rhs, Mutbl::Not), self.alloc)?;
                } else if matches!(dest, Expr::Tuple { .. } | Expr::Array { .. } | Expr::Struct { .. } | Expr::Record { .. } | Expr::Call { .. }) {
                    return Err(gap(At::Expr(e), CaptureGapKind::DestructuringAssign));
                } else {
                    append(&mut cp.tasks, Task::Consume(rhs), self.alloc)?;
                    append(&mut cp.tasks, Task::Borrow(lhs, PlaceMode::MutBorrow), self.alloc)?;
                }
            },
            // Builtin: the place is mutated; overloaded: borrowed `&mut` by the operator's autoref.
            Expr::AssignOp { lhs, rhs, .. } => {
                append(&mut cp.tasks, Task::Consume(rhs), self.alloc)?;
                append(&mut cp.tasks, Task::Borrow(lhs, PlaceMode::MutBorrow), self.alloc)?;
            }
            Expr::Ref { mutbl, operand } | Expr::RawRef { mutbl, operand } => append(&mut cp.tasks, Task::Borrow(operand, PlaceMode::of(mutbl)), self.alloc)?,
            Expr::OutRef { operand } => append(&mut cp.tasks, Task::Borrow(operand, PlaceMode::MutBorrow), self.alloc)?,
            Expr::Tuple { elems } | Expr::Array { elems } => {
                for &x in b.expr_list(elems)?.iter().rev() {
                    append(&mut cp.tasks, Task::Consume(x), self.alloc)?;
                }
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                if let Some(base) = base.expr() {
                    append(&mut cp.tasks, Task::Walk(base, Mutbl::Not), self.alloc)?;
                    append(&mut cp.tasks, Task::Fru { expr: e, base }, self.alloc)?;
                }
                for fi in b.field_init_list(fields)?.iter().rev() {
                    append(&mut cp.tasks, Task::Consume(fi.expr), self.alloc)?;
                }
            }
            Expr::Index { base, index } => {
                append(&mut cp.tasks, Task::Consume(index), self.alloc)?;
                if self.place_index_is_builtin(cp, base, index)? {
                    append(&mut cp.tasks, Task::Walk(base, need), self.alloc)?;
                } else {
                    // `Index::index(&base, i)`: the base is borrowed, mutably where the place is
                    // used mutably (`IndexMut`).
                    append(&mut cp.tasks, Task::Borrow(base, PlaceMode::of(need)), self.alloc)?;
                }
            }
            Expr::Call { callee, args } => {
                self.capture_using_args_places(cp, e)?;
                for &x in b.expr_list(args)?.iter().rev() {
                    append(&mut cp.tasks, Task::Consume(x), self.alloc)?;
                }
                let t = self.ty.resolve(*self.expr_ty.get(callee.ix()).ok_or(CheckError::Malformed(Malformed::Expr(callee)))?)?;
                let task = if cp.calls.binary_search(&e).is_ok() || matches!(self.view(t), TyView::FnDef(..) | TyView::FnPtr(..)) {
                    // A selected `Fn*` call's autoref is the callee's adjustment row.
                    Task::Consume(callee)
                } else {
                    match self.callee_capture_use(e, callee) {
                        Some(0) => Task::Borrow(callee, PlaceMode::ImmBorrow),
                        Some(1) => Task::Borrow(callee, PlaceMode::MutBorrow),
                        Some(_) => Task::Consume(callee),
                        None => return Err(gap(At::Expr(e), CaptureGapKind::CallMode)),
                    }
                };
                append(&mut cp.tasks, task, self.alloc)?;
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.capture_using_args_places(cp, e)?;
                for &x in b.expr_list(args)?.iter().rev() {
                    append(&mut cp.tasks, Task::Consume(x), self.alloc)?;
                }
                append(&mut cp.tasks, Task::Consume(receiver), self.alloc)?;
            }
            Expr::Block { stmts, tail, .. } => {
                with alloc = self.alloc { cp.tasks.try_extend_from_iter(tail.map(Task::Consume)) }.map_err(table_alloc)?;
                for &s in b.stmt_list(stmts)?.iter().rev() {
                    if b.ghost_let(s) {
                        continue;
                    }
                    match b.stmt(s)? {
                        // `walk_local`: the initializer is walked, its place matched, then the
                        // `else` block.
                        Stmt::Let { pat, init: Some(init), else_, .. } => {
                            with alloc = self.alloc { cp.tasks.try_extend_from_iter(else_.map(Task::Consume)) }.map_err(table_alloc)?;
                            append(&mut cp.tasks, Task::Pat { pat, init, guard: false, plain_let: true }, self.alloc)?;
                            let need = if self.binds_ref_mut(pat, &mut cp.pats)? { Mutbl::Mut } else { Mutbl::Not };
                            append(&mut cp.tasks, Task::Walk(init, need), self.alloc)?;
                        }
                        Stmt::Let { init: None, .. } | Stmt::Item => {}
                        Stmt::Expr { expr, .. } => append(&mut cp.tasks, Task::Consume(expr), self.alloc)?,
                    }
                }
            }
            Expr::If { cond, then, else_ } => {
                with alloc = self.alloc { cp.tasks.try_extend_from_iter(else_.map(Task::Consume)) }.map_err(table_alloc)?;
                append(&mut cp.tasks, Task::Consume(then), self.alloc)?;
                append(&mut cp.tasks, Task::Consume(cond), self.alloc)?;
            }
            Expr::Let { pat, init } => {
                append(&mut cp.tasks, Task::Pat { pat, init, guard: false, plain_let: false }, self.alloc)?;
                let need = if self.binds_ref_mut(pat, &mut cp.pats)? { Mutbl::Mut } else { Mutbl::Not };
                append(&mut cp.tasks, Task::Walk(init, need), self.alloc)?;
            }
            Expr::Match { scrutinee, arms } => {
                let mut need = Mutbl::Not;
                for arm in b.arm_list(arms)?.iter().rev() {
                    if need == Mutbl::Not && self.binds_ref_mut(arm.pat, &mut cp.pats)? {
                        need = Mutbl::Mut;
                    }
                    append(&mut cp.tasks, Task::Consume(arm.body), self.alloc)?;
                    with alloc = self.alloc { cp.tasks.try_extend_from_iter(arm.guard.map(Task::Consume)) }.map_err(table_alloc)?;
                    append(&mut cp.tasks, Task::Pat { pat: arm.pat, init: scrutinee, guard: arm.guard.is_some(), plain_let: false }, self.alloc)?;
                }
                append(&mut cp.tasks, Task::Walk(scrutinee, need), self.alloc)?;
            }
            // `format_args!` takes each argument by shared reference.
            Expr::FormatArgs { args, .. } => {
                for &x in b.expr_list(args)?.iter().rev() {
                    append(&mut cp.tasks, Task::Borrow(x, PlaceMode::ImmBorrow), self.alloc)?;
                }
            }
            Expr::Asm { operands, .. } => {
                for o in b.asm_operand_list(operands)?.iter().rev() {
                    match (o.kind, o.out_expr) {
                        (AsmKind::In | AsmKind::Label, _) => append(&mut cp.tasks, Task::Consume(o.expr), self.alloc)?,
                        (AsmKind::InOut | AsmKind::InLateOut, Some(out)) => {
                            append(&mut cp.tasks, Task::Borrow(out, PlaceMode::MutBorrow), self.alloc)?;
                            append(&mut cp.tasks, Task::Consume(o.expr), self.alloc)?;
                        }
                        (AsmKind::Out | AsmKind::LateOut | AsmKind::InOut | AsmKind::InLateOut, _) => {
                            append(&mut cp.tasks, Task::Borrow(o.expr, PlaceMode::MutBorrow), self.alloc)?;
                        }
                        (AsmKind::Sym | AsmKind::Const, _) => {}
                    }
                }
            }
            Expr::Closure { .. } | Expr::AsyncBlock { .. } => self.replay_child(cp, e)?,
        }
        Ok(())
    }

    /// Records RFC 2229 capture places for outer `using` capability bindings implicitly threaded
    /// into call or method-call expression `call`.
    fn capture_using_args_places(&mut self, cp: &mut CapturePlaces<'a>, call: ExprId) -> Result<(), Halt> {
        let first = self.call_using_args.partition_point(|row| row.0 < call);
        for i in first..self.call_using_args.len() {
            let (c, _, binding, pass, _) = *self.call_using_args.get(i).ok_or(CheckError::Malformed(Malformed::Expr(call)))?;
            if c != call {
                break;
            }
            if matches!(pass, crate::columns::UsingPassMode::CanonicalDefault { .. }) {
                continue;
            }
            if cp.bound.contains(binding) {
                continue;
            }
            let base_ty = self.ty.resolve(*self.local_ty.get(binding.ix()).ok_or(CheckError::Malformed(Malformed::Pat(binding)))?)?;
            let place = PlaceRef { base: binding, base_ty, start: crate::table_index(cp.arena.len())?, len: 0 };
            match pass {
                crate::columns::UsingPassMode::CopyLocal => {
                    self.consume_or_copy(cp, Some(place), At::Expr(call))?;
                }
                crate::columns::UsingPassMode::Borrow { mutbl: Mutbl::Mut }
                | crate::columns::UsingPassMode::Reborrow { mutbl: Mutbl::Mut } => {
                    self.borrow(cp, place, PlaceMode::MutBorrow)?;
                }
                crate::columns::UsingPassMode::Borrow { mutbl: Mutbl::Not }
                | crate::columns::UsingPassMode::Reborrow { mutbl: Mutbl::Not }
                | crate::columns::UsingPassMode::Convert { .. }
                | crate::columns::UsingPassMode::Unsize { .. } => {
                    self.borrow(cp, place, PlaceMode::ImmBorrow)?;
                }
                crate::columns::UsingPassMode::CanonicalDefault { .. } => {}
            }
        }
        Ok(())
    }

    /// `walk_captures`: a nested owner's places that are this owner's captures too, each
    /// consumed (by value) or borrowed in its own mode.
    fn replay_child(&mut self, cp: &mut CapturePlaces<'a>, child: ExprId) -> Result<(), Halt> {
        let p = match cp.result(child) {
            Some(Ok(p)) => p,
            Some(Err(_)) => return Err(gap(At::Expr(child), CaptureGapKind::Child(child))),
            None => return Err(CheckError::Malformed(Malformed::Expr(child)).into()),
        };
        let limit = self.arena_cap();
        for i in p.first..p.end {
            let c = *cp.done_places.get(idx(i)).ok_or(CheckError::Malformed(Malformed::Expr(child)))?;
            // A finished child passed merge's root-slot bounds check.
            if cp.bound.contains_or_oob(c.base) {
                continue;
            }
            if cp.arena.len().saturating_add(idx(c.len)) > limit {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let start = crate::table_index(cp.arena.len())?;
            let run = projections(&cp.done_arena, c.start, c.len)
                .ok_or(CheckError::Malformed(Malformed::Expr(child)))?;
            with alloc = self.alloc { cp.arena.try_extend_from_slice(run) }.map_err(table_alloc)?;
            let place = PlaceRef { base: c.base, base_ty: c.base_ty, start, len: c.len };
            match c.mode {
                PlaceMode::ByValue => self.consume_or_copy(cp, Some(place), At::Expr(child))?,
                mode @ (PlaceMode::ImmBorrow | PlaceMode::UniqueImmBorrow | PlaceMode::MutBorrow) => {
                    self.borrow(cp, place, mode)?;
                }
            }
        }
        Ok(())
    }

    fn capture_adjustment(&self, cp: &CapturePlaces<'a>, e: ExprId, r: usize) -> Result<(AdjustKind, Ty), CheckError> {
        let bad = CheckError::Malformed(Malformed::Expr(e));
        let &(_, row) = cp.adjust_ix.get(r).ok_or(bad)?;
        let kind = *self.adjust.column::<1>().get(idx(row)).ok_or(bad)?;
        let target = *self.adjust.column::<2>().get(idx(row)).ok_or(bad)?;
        Ok((kind, target))
    }

    /// Whether `base[index]` is the builtin index of an array or slice by `usize` (rules/
    /// field.rs `builtin_index`), not `Index::index`.
    fn place_index_is_builtin(&mut self, cp: &CapturePlaces<'a>, base: ExprId, index: ExprId) -> Result<bool, Stop> {
        let rows = cp.rows(base);
        let t = match rows.end.checked_sub(1).filter(|&last| last >= rows.start) {
            Some(last) => self.capture_adjustment(cp, base, last)?.1,
            None => *self.expr_ty.get(base.ix()).ok_or(CheckError::Malformed(Malformed::Expr(base)))?,
        };
        let t = self.ty.resolve(t)?;
        let i = self.ty.resolve(*self.expr_ty.get(index.ix()).ok_or(CheckError::Malformed(Malformed::Expr(index)))?)?;
        Ok(matches!(self.view(t), TyView::Array(..) | TyView::Slice(_))
            && matches!(self.view(i), TyView::Uint(crate::ids::UintTy::Usize)))
    }

    /// `cat_expr`: the place `e` is (after its adjustments when `adjusted`), when that place is
    /// a binding of an enclosing body or a projection of one; `None` for every other value.
    fn cat(&mut self, cp: &mut CapturePlaces<'a>, e: ExprId, adjusted: bool) -> Result<Option<PlaceRef>, Halt> {
        cp.chain.clear();
        let mut x = e;
        let p = loop {
            if cp.chain.len() > self.body.exprs.len() {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            append(&mut cp.chain, x, self.alloc)?;
            let node = self.body.expr(x)?;
            if let Expr::Local(p) = node {
                break p;
            }
            let (Expr::Paren(base) | Expr::Field { base, .. } | Expr::TupleField { base, .. }
                | Expr::Index { base, .. } | Expr::Unary { op: UnOp::Deref, operand: base }) = node else {
                return Ok(None);
            };
            x = base;
        };
        if cp.bound.contains(p) {
            return Ok(None);
        }
        let limit = self.arena_cap();
        let base_ty = self.ty.resolve(*self.local_ty.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?)?;
        let mut place = PlaceRef { base: p, base_ty, start: crate::table_index(cp.arena.len())?, len: 0 };
        let n = cp.chain.len();
        for k in (0..n).rev() {
            let x = *cp.chain.get(k).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
            if k + 1 < n {
                let child = *cp.chain.get(k + 1).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
                let node = self.body.expr(x)?;
                if matches!(node, Expr::Field { .. } | Expr::TupleField { .. }) {
                    let Some((variant, field)) = cp.field(x) else {
                        return Err(gap(At::Expr(x), CaptureGapKind::FieldRow));
                    };
                    let ty = self.ty.resolve(*self.expr_ty.get(x.ix()).ok_or(CheckError::Malformed(Malformed::Expr(x)))?)?;
                    place = cp.extend(place, ProjKind::Field { variant, field }, ty, limit, self.alloc)?;
                } else if matches!(node, Expr::Unary { op: UnOp::Deref, .. }) {
                    // An overloaded `*` is already applied as the operand's last row.
                    let rows = cp.rows(child);
                    let overloaded = rows.end > rows.start
                        && matches!(self.capture_adjustment(cp, child, rows.end - 1)?.0, AdjustKind::Deref { overloaded: Some(_) });
                    if !overloaded {
                        let ty = self.ty.resolve(*self.expr_ty.get(x.ix()).ok_or(CheckError::Malformed(Malformed::Expr(x)))?)?;
                        place = cp.extend(place, ProjKind::Deref, ty, limit, self.alloc)?;
                    }
                } else if let Expr::Index { index, .. } = node {
                    if !self.place_index_is_builtin(cp, child, index)? {
                        return Ok(None);
                    }
                    let ty = self.ty.resolve(*self.expr_ty.get(x.ix()).ok_or(CheckError::Malformed(Malformed::Expr(x)))?)?;
                    place = cp.extend(place, ProjKind::Index, ty, limit, self.alloc)?;
                } else if !matches!(node, Expr::Paren(_)) {
                    return Err(CheckError::Malformed(Malformed::Expr(x)).into());
                }
            }
            if k > 0 || adjusted {
                match self.apply_rows(cp, x, place, limit)? {
                    Some(next) => place = next,
                    None => return Ok(None),
                }
            }
        }
        Ok(Some(place))
    }

    /// `cat_expr_adjusted`: `x`'s adjustment rows over `place`; `None` once a row makes an
    /// rvalue (a borrow, an overloaded deref, a coercion).
    fn apply_rows(&mut self, cp: &mut CapturePlaces<'a>, x: ExprId, place: PlaceRef, limit: usize) -> Result<Option<PlaceRef>, Halt> {
        let mut place = place;
        let mut before = self.ty.resolve(*self.expr_ty.get(x.ix()).ok_or(CheckError::Malformed(Malformed::Expr(x)))?)?;
        for r in cp.rows(x) {
            let (kind, target) = self.capture_adjustment(cp, x, r)?;
            let target = self.ty.resolve(target)?;
            match kind {
                AdjustKind::Deref { overloaded } => match (self.view(before), self.view(target), overloaded) {
                    // The slice step of an array (rules/field.rs): the same place, unsized.
                    (TyView::Array(..), TyView::Slice(_), None) => {}
                    (TyView::Ref(..) | TyView::OutRef(_) | TyView::Ptr(..), _, None) => place = cp.extend(place, ProjKind::Deref, target, limit, self.alloc)?,
                    // `Box`'s deref is builtin (the place `*b`), whatever the row says.
                    (TyView::Adt(k, _), _, Some(_)) if Some(k) == cp.owned_box => {
                        place = cp.extend(place, ProjKind::Deref, target, limit, self.alloc)?;
                    }
                    (_, _, Some(_)) => return Ok(None),
                    (_, _, None) => return Err(CheckError::Malformed(Malformed::Expr(x)).into()),
                },
                AdjustKind::Borrow { .. } | AdjustKind::NeverToAny | AdjustKind::ReifyFnPointer
                | AdjustKind::ClosureFnPointer | AdjustKind::UnsafeFnPointer | AdjustKind::MutToConstPointer
                | AdjustKind::Unsize | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden
                | AdjustKind::RecordProject | AdjustKind::UniformityWiden => return Ok(None),
            }
            before = target;
        }
        Ok(Some(place))
    }

    /// `walk_adjustment`: the uses `e`'s adjustment rows make of its place. `need` is how the
    /// adjusted value's place is used; read backwards, a borrow row sets it for the rows before,
    /// a deref passes it on (rustc's `convert_place_derefs_to_mutable`), any other row clears it.
    /// Return the need on the unadjusted place so a method autoref reaches
    /// overloaded projections on the receiver's base, not just this expression.
    fn walk_adjustment(&mut self, cp: &mut CapturePlaces<'a>, e: ExprId, need: Mutbl) -> Result<Mutbl, Halt> {
        let rows = cp.rows(e);
        // Pure built-in derefs have no implicit uses. Re-categorizing every
        // prefix of a field chain here would duplicate the leaf's entire walk.
        let mut all_builtin = true;
        for r in rows.clone() {
            if !matches!(self.capture_adjustment(cp, e, r)?.0, AdjustKind::Deref { overloaded: None }) {
                all_builtin = false;
                break;
            }
        }
        if all_builtin {
            return Ok(need);
        }
        cp.needs.clear();
        let mut cur = need;
        for r in rows.clone().rev() {
            append(&mut cp.needs, cur, self.alloc)?;
            cur = match self.capture_adjustment(cp, e, r)?.0 {
                AdjustKind::Borrow { mutbl, .. } => mutbl,
                AdjustKind::Deref { .. } => cur,
                AdjustKind::NeverToAny | AdjustKind::ReifyFnPointer | AdjustKind::ClosureFnPointer
                | AdjustKind::UnsafeFnPointer | AdjustKind::MutToConstPointer | AdjustKind::Unsize
                | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden | AdjustKind::RecordProject
                | AdjustKind::UniformityWiden => Mutbl::Not,
            };
        }
        cp.needs.reverse();
        let limit = self.arena_cap();
        let mut place = self.cat(cp, e, false)?;
        let mut before = self.ty.resolve(*self.expr_ty.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))?)?;
        for (i, r) in rows.enumerate() {
            let (kind, target) = self.capture_adjustment(cp, e, r)?;
            let target = self.ty.resolve(target)?;
            match kind {
                AdjustKind::NeverToAny
                | AdjustKind::ReifyFnPointer
                | AdjustKind::ClosureFnPointer
                | AdjustKind::UnsafeFnPointer
                | AdjustKind::MutToConstPointer
                | AdjustKind::Unsize
                | AdjustKind::UnionInject { .. }
                | AdjustKind::UnionWiden
                | AdjustKind::RecordProject
                | AdjustKind::UniformityWiden => {
                    // Creating a fn pointer or unsizing consumes the value into an rvalue.
                    self.consume_or_copy(cp, place, At::Expr(e))?;
                    place = None;
                }
                AdjustKind::Deref { overloaded } => {
                    let builtin = match (self.view(before), overloaded) {
                        (TyView::Array(..), None) if matches!(self.view(target), TyView::Slice(_)) => None,
                        (_, None) => Some(true),
                        (TyView::Adt(k, _), Some(_)) if Some(k) == cp.owned_box => Some(true),
                        (_, Some(_)) => Some(false),
                    };
                    match (builtin, place) {
                        (None, _) | (_, None) => {}
                        (Some(true), Some(p)) => place = Some(cp.extend(p, ProjKind::Deref, target, limit, self.alloc)?),
                        (Some(false), Some(p)) => {
                            // `Deref::deref(&place)` (or `deref_mut` where the result is used
                            // mutably): an autoref of the place.
                            let m = overloaded.unwrap_or(Mutbl::Not).max(*cp.needs.get(i).ok_or(CheckError::Malformed(Malformed::Expr(e)))?);
                            self.borrow(cp, p, PlaceMode::of(m))?;
                            place = None;
                        }
                    }
                }
                AdjustKind::Borrow { mutbl, .. } => {
                    if let Some(p) = place {
                        self.borrow(cp, p, PlaceMode::of(mutbl))?;
                    }
                    place = None;
                }
            }
            before = target;
        }
        Ok(cur)
    }

    /// `consume_or_copy`: a `Copy` place is read (a shared borrow), any other moved.
    fn consume_or_copy(&mut self, cp: &mut CapturePlaces<'a>, place: Option<PlaceRef>, at: At) -> Result<(), Halt> {
        let Some(place) = place else { return Ok(()) };
        let t = cp.place_ty(place)?;
        match self.copy_of(cp, t)? {
            Copyness::Copy => self.borrow(cp, place, PlaceMode::ImmBorrow)?,
            Copyness::NotCopy => append(&mut cp.uses, (place, PlaceMode::ByValue, cp.pat_ctx), self.alloc)?,
            Copyness::Undecided => return Err(gap(at, CaptureGapKind::CopyUndecided)),
        }
        Ok(())
    }

    /// A borrow of `place`; through a raw pointer only a shared one (upvar.rs `borrow`: "Raw
    /// pointers don't inherit mutability").
    fn borrow(&mut self, cp: &mut CapturePlaces<'a>, place: PlaceRef, mode: PlaceMode) -> Result<(), Halt> {
        let mut mode = mode;
        for i in 0..place.len {
            if cp.proj(place, i)?.kind == ProjKind::Deref && matches!(self.view(cp.ty_before(place, i)?), TyView::Ptr(..)) {
                mode = PlaceMode::ImmBorrow;
                break;
            }
        }
        append(&mut cp.uses, (place, mode, cp.pat_ctx), self.alloc)?;
        Ok(())
    }

    /// Whether `t` is `Copy`: decided once per type. No `Copy` lang item: nothing is (as
    /// rules/closure.rs `moved_out` decides); an obligation still ambiguous after selection is
    /// [`Copyness::Undecided`].
    fn copy_of(&mut self, cp: &mut CapturePlaces<'a>, t: Ty) -> Result<Copyness, Stop> {
        if let Some(&cached) = cp.copy_cache.get(&t) {
            return Ok(cached);
        }
        let answer = match cp.copy_trait {
            None => Copyness::NotCopy,
            Some(copy) => {
                let resolved = self.ty.resolve(t)?;
                let args = self.mk_list(&[resolved])?;
                let goal = Goal::Trait { trait_: copy, args };
                if !self.ty.may_hold(goal, &mut self.reads)? {
                    Copyness::NotCopy
                } else {
                    match self.probe_copy(goal)? {
                        // A rigid type with no unresolved inference variables (e.g. an
                        // unnormalized generic associated type `T::ExecutionData` or
                        // `SealedHeader<N::BlockHeader>`) whose `Copy` bound is not proven by
                        // the body's param-env is not `Copy` in Rust (`rustc`'s
                        // `type_is_copy_modulo_regions`), even though the new trait solver
                        // reports `Ambiguous` for unnormalized aliases.
                        Copyness::Undecided if !self.ty.ty_flags(resolved).has(TyFlags::HAS_INFER) => Copyness::NotCopy,
                        other => other,
                    }
                }
            }
        };
        let _ = with alloc = self.alloc { cp.copy_cache.try_insert(t, answer) }.map_err(|r| table_alloc(r.why))?;
        Ok(answer)
    }

    /// Selects `goal` in a probe (stalled.rs `ambiguous_interior_goal`'s method): rolling back
    /// restores the obligations and the error cursor.
    fn probe_copy(&mut self, goal: Goal) -> Result<Copyness, Stop> {
        let obligation = Obligation { goal, cause: Cause::Body };
        let snapshot = self.ty.snapshot();
        let mut probe = DropGuard::new((&mut *self.ty, snapshot), |(ty, snap)| ty.rollback_to(snap));
        while probe.0.next_error().is_some() {}
        probe.0.register(obligation)?;
        probe.0.select_all(&mut self.reads)?;
        let mut answer = Copyness::Copy;
        while let Some(error) = probe.0.next_error() {
            if error.obligation == obligation {
                answer = if error.kind == FulfillErrorKind::Ambiguous { Copyness::Undecided } else { Copyness::NotCopy };
            }
        }
        Ok(answer)
    }

    /// The struct update's taken fields, each `base.f` consumed (`walk_struct_expr`).
    ///
    /// Unlike a pattern scrutinee, `base` is NOT pushed onto `cp.scrutinees`: RFC 2229 captures
    /// only the taken fields `base.f` (not `base` or its root binding), and borrow lowering and
    /// `blaze-build` read each taken field directly from the closure's
    /// captured places when `base` itself is `Cover::Above`.
    fn fru(&mut self, cp: &mut CapturePlaces<'a>, expr: ExprId, base: ExprId) -> Result<(), Halt> {
        let Some(place) = self.cat(cp, base, true)? else { return Ok(()) };
        let start = cp.fru_ix.partition_point(|r| r.0 < expr);
        let end = cp.fru_ix.partition_point(|r| r.0 <= expr);
        let limit = self.arena_cap();
        for i in start..end {
            let (_, field, ty) = *cp.fru_ix.get(i).ok_or(CheckError::Malformed(Malformed::Expr(expr)))?;
            let ty = self.ty.resolve(ty)?;
            let p = cp.extend(place, ProjKind::Field { variant: 0, field }, ty, limit, self.alloc)?;
            self.consume_or_copy(cp, Some(p), At::Expr(base))?;
        }
        Ok(())
    }

    /// Whether `t` is an enum whose discriminant a pattern reads: more than one variant, or
    /// `#[non_exhaustive]` in any crate (`is_multivariant_adt`).
    fn multivariant(&mut self, t: Ty, at: At) -> Result<bool, Halt> {
        let TyView::Adt(k, _) = self.view(t) else { return Ok(false) };
        let Some(adt) = self.reads.adt(k)? else { return Err(gap(at, CaptureGapKind::PatternType)) };
        if adt.kind != AdtKind::Enum {
            return Ok(false);
        }
        Ok(adt.variants.len() > 1 || self.reads.attrs(k)?.0 & TypeAttrs::NON_EXHAUSTIVE != 0)
    }

    /// The ADT, variant and arguments a tuple-struct or struct pattern `p` matches at type `t`.
    fn pat_variant(&mut self, cp: &CapturePlaces<'a>, p: PatId, t: Ty) -> Result<(Adt<'w>, u32, &'w [Field], TyList), Halt> {
        let TyView::Adt(k, args) = self.view(t) else { return Err(gap(At::Pat(p), CaptureGapKind::PatternType)) };
        let Some(adt) = self.reads.adt(k)? else { return Err(gap(At::Pat(p), CaptureGapKind::PatternType)) };
        let variant = match cp.pat_def(p) {
            Some(Def::Ctor { variant, .. }) => variant,
            Some(Def::Adt(_)) => 0,
            Some(Def::SelfTy | Def::Alias(_)) if adt.variants.len() == 1 => 0,
            Some(Def::SelfTy | Def::Alias(_) | Def::Fn(_) | Def::Const(_) | Def::Static(..)
                | Def::Trait(_) | Def::TyParam(_) | Def::Prim(_)) | None =>
                return Err(gap(At::Pat(p), CaptureGapKind::PatternResolution)),
        };
        let Some(v) = adt.variants.get(idx(variant)) else {
            return Err(gap(At::Pat(p), CaptureGapKind::PatternResolution));
        };
        Ok((adt, variant, adt.checked_fields(v)?, args))
    }

    /// Field `field` of the selected variant at `args`.
    fn variant_field_ty(&mut self, adt: Adt<'w>, fields: &[Field], field: usize, args: TyList, sub: PatId) -> Result<Ty, Halt> {
        let Some(f) = fields.get(field).copied() else { return Err(gap(At::Pat(sub), CaptureGapKind::PatternType)) };
        let t = self.lower(adt.types, f.ty, Lower::NormalizedArgs(args), Cause::Pat(sub))?;
        Ok(self.ty.resolve(t)?)
    }

    /// `walk_pat` of `pat` over `place` (`cat_pattern`'s pre-order): each pattern's references
    /// peeled as rules/pat.rs `step_pat` peeled them, each binding a borrow or a consume, each
    /// test of the value a shared borrow of the place it tests. A by-value binding that moves
    /// is noted in `pat_moves`, but the one binding a plain `let x = place;` is (`plain_let`).
    fn walk_pat(&mut self, cp: &mut CapturePlaces<'a>, pat: PatId, place: PlaceRef, guard: bool, plain_let: bool) -> Result<(), Halt> {
        let limit = self.arena_cap();
        cp.pat_stack.clear();
        append(&mut cp.pat_stack, (pat, place, 0), self.alloc)?;
        let mut steps = 0usize;
        while let Some((p, mut place, mut mode)) = cp.pat_stack.pop() {
            steps += 1;
            if steps > self.body.pats.len() + 1 || cp.pat_stack.len() > (self.body.pats.len() + 1).saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let node = self.body.pat(p)?;
            let target = self.ty.resolve(*self.pat_ty.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?)?;
            let mut t = cp.place_ty(place)?;
            let mut peels = 0u32;
            while t != target {
                peels += 1;
                let TyView::Ref(m, inner) = self.view(t) else { return Err(gap(At::Pat(p), CaptureGapKind::PatternType)) };
                if peels > RECURSION_LIMIT {
                    return Err(gap(At::Pat(p), CaptureGapKind::PatternType));
                }
                let inner = self.ty.resolve(inner)?;
                place = cp.extend(place, ProjKind::Deref, inner, limit, self.alloc)?;
                mode = peeled_mode(mode, m);
                t = inner;
            }
            match node {
                Pat::Missing => return Err(gap(At::Pat(p), CaptureGapKind::Missing)),
                Pat::Wild => {}
                Pat::Bind { ann, sub, .. } => {
                    // A guard's bindings are shared borrows of the scrutinee first (MIR's).
                    if guard {
                        self.borrow(cp, place, PlaceMode::ImmBorrow)?;
                    }
                    let by_ref = match ann.by_ref {
                        Some(m) => Some(m),
                        None if ann.mutable => None,
                        None => match mode {
                            1 => Some(Mutbl::Not),
                            2 => Some(Mutbl::Mut),
                            0 => None,
                            3..=u32::MAX => return Err(gap(At::Pat(p), CaptureGapKind::PatternType)),
                        },
                    };
                    match by_ref {
                        Some(m) => {
                            append(&mut cp.pat_ref_borrows, place, self.alloc)?;
                            self.borrow(cp, place, PlaceMode::of(m))?;
                        }
                        None => {
                            let before = cp.uses.len();
                            self.consume_or_copy(cp, Some(place), At::Pat(p))?;
                            let moved = cp.uses.len() > before && cp.uses.last().is_some_and(|u| u.1 == PlaceMode::ByValue);
                            if moved && !(plain_let && p == pat && sub.is_none()) {
                                append(&mut cp.pat_moves, place, self.alloc)?;
                            }
                        }
                    }
                    if let Some(s) = sub {
                        append(&mut cp.pat_stack, (s, place, mode), self.alloc)?;
                    }
                }
                Pat::Ref { inner, .. } => {
                    let TyView::Ref(_, it) = self.view(t) else { return Err(gap(At::Pat(p), CaptureGapKind::PatternType)) };
                    let it = self.ty.resolve(it)?;
                    let sub = cp.extend(place, ProjKind::Deref, it, limit, self.alloc)?;
                    append(&mut cp.pat_stack, (inner, sub, 0), self.alloc)?;
                }
                Pat::Tuple { elems, rest } => {
                    let TyView::Tuple(l) = self.view(t) else { return Err(gap(At::Pat(p), CaptureGapKind::PatternType)) };
                    let n = idx(self.ty.list_len(l));
                    let pats = self.body.pat_list(elems)?;
                    for (i, &c) in pats.iter().enumerate().rev() {
                        let Some(at) = sub_index(i, pats.len(), rest, n).filter(|&at| at < n) else {
                            return Err(gap(At::Pat(c), CaptureGapKind::PatternType));
                        };
                        let field = crate::table_index(at)?;
                        let ty = self.ty.resolve(self.ty.list_get(l, field))?;
                        let sub = cp.extend(place, ProjKind::Field { variant: 0, field }, ty, limit, self.alloc)?;
                        append(&mut cp.pat_stack, (c, sub, mode), self.alloc)?;
                    }
                }
                Pat::TupleStruct { elems, rest, .. } => {
                    if self.multivariant(t, At::Pat(p))? {
                        self.borrow(cp, place, PlaceMode::ImmBorrow)?;
                    }
                    let (adt, variant, declared, args) = self.pat_variant(cp, p, t)?;
                    let n = declared.len();
                    let pats = self.body.pat_list(elems)?;
                    for (i, &c) in pats.iter().enumerate().rev() {
                        let Some(at) = sub_index(i, pats.len(), rest, n).filter(|&at| at < n) else {
                            return Err(gap(At::Pat(c), CaptureGapKind::PatternType));
                        };
                        let ty = self.variant_field_ty(adt, declared, at, args, c)?;
                        let sub = cp.extend(place, ProjKind::Field { variant, field: crate::table_index(at)? }, ty, limit, self.alloc)?;
                        append(&mut cp.pat_stack, (c, sub, mode), self.alloc)?;
                    }
                }
                Pat::Struct { fields, .. } => {
                    if self.multivariant(t, At::Pat(p))? {
                        self.borrow(cp, place, PlaceMode::ImmBorrow)?;
                    }
                    let (adt, variant, declared, args) = self.pat_variant(cp, p, t)?;
                    let TyView::Adt(k, _) = self.view(t) else {
                        return Err(gap(At::Pat(p), CaptureGapKind::PatternType));
                    };
                    for fp in self.body.field_pat_list(fields)?.iter().rev() {
                        let Some(field) = self.find_adt_field(k, variant, declared, fp.name)? else {
                            return Err(gap(At::Pat(fp.pat), CaptureGapKind::PatternField));
                        };
                        let ty = self.variant_field_ty(adt, declared, idx(field), args, fp.pat)?;
                        let sub = cp.extend(place, ProjKind::Field { variant, field }, ty, limit, self.alloc)?;
                        append(&mut cp.pat_stack, (fp.pat, sub, mode), self.alloc)?;
                    }
                }
                Pat::Record { fields, .. } => {
                    let TyView::Record(schema, field_tys) = self.view(t) else {
                        return Err(gap(At::Pat(p), CaptureGapKind::PatternType));
                    };
                    let n = self.ty.list_len(field_tys);
                    for fp in self.body.field_pat_list(fields)?.iter().rev() {
                        let Some(at) = self.record_field_index(schema, fp.name).filter(|&i| i < n) else {
                            return Err(gap(At::Pat(fp.pat), CaptureGapKind::PatternField));
                        };
                        let ty = self.ty.resolve(self.ty.list_get(field_tys, at))?;
                        let sub = cp.extend(place, ProjKind::Field { variant: 0, field: at }, ty, limit, self.alloc)?;
                        append(&mut cp.pat_stack, (fp.pat, sub, mode), self.alloc)?;
                    }
                }
                Pat::Or { alts } => {
                    for &a in self.body.pat_list(alts)?.iter().rev() {
                        append(&mut cp.pat_stack, (a, place, mode), self.alloc)?;
                    }
                }
                Pat::Slice { elems, rest } => {
                    let pats = self.body.pat_list(elems)?;
                    let view = self.view(t);
                    let (TyView::Array(elem, _) | TyView::Slice(elem)) = view else {
                        return Err(gap(At::Pat(p), CaptureGapKind::PatternType));
                    };
                    let array = matches!(view, TyView::Array(..));
                    // `[..]` and an array's length need no read.
                    if !(array || (pats.len() == 1 && rest == Some(0))) {
                        self.borrow(cp, place, PlaceMode::ImmBorrow)?;
                    }
                    let elem = self.ty.resolve(elem)?;
                    for (i, &c) in pats.iter().enumerate().rev() {
                        let ty = if rest == Some(crate::table_index(i)?) {
                            let &ty = self.pat_ty.get(c.ix()).ok_or(CheckError::Malformed(Malformed::Pat(c)))?;
                            self.ty.resolve(ty)?
                        } else {
                            elem
                        };
                        let sub = cp.extend(place, ProjKind::Index, ty, limit, self.alloc)?;
                        append(&mut cp.pat_stack, (c, sub, mode), self.alloc)?;
                    }
                }
                // A literal, range, or regex is compared with the place: a read.
                Pat::Lit(_) | Pat::NegLit(_) | Pat::Range { .. } | Pat::Regex { .. } => self.borrow(cp, place, PlaceMode::ImmBorrow)?,
                Pat::Path(_) => match cp.pat_def(p) {
                    Some(Def::Const(_)) => self.borrow(cp, place, PlaceMode::ImmBorrow)?,
                    Some(_) => {
                        if self.multivariant(t, At::Pat(p))? {
                            self.borrow(cp, place, PlaceMode::ImmBorrow)?;
                        }
                    }
                    None => return Err(gap(At::Pat(p), CaptureGapKind::PatternResolution)),
                },
            }
        }
        Ok(())
    }

    /// Stop at raw pointers and unions. A missing ADT cannot prove disjoint fields.
    fn raw_or_union(&mut self, t: Ty) -> Result<bool, Stop> {
        if let TyView::Adt(k, _) = self.view(t) {
            return Ok(self.reads.adt(k)?.map_or(true, |a| a.kind == AdtKind::Union));
        }
        Ok(matches!(self.view(t), TyView::Ptr(..)))
    }

    /// The first projection of `place` that is a field of a `repr(packed)` struct or union
    /// (`TypeAttrs::PACKED`, from the type's repr), if any: the length to truncate a borrow to.
    fn packed_field(&mut self, cp: &CapturePlaces<'a>, place: PlaceRef) -> Result<Option<u32>, Stop> {
        for i in 0..place.len {
            if !matches!(cp.proj(place, i)?.kind, ProjKind::Field { .. }) {
                continue;
            }
            if let TyView::Adt(k, _) = self.view(cp.ty_before(place, i)?) {
                if self.reads.attrs(k)?.0 & TypeAttrs::PACKED != 0 {
                    return Ok(Some(i));
                }
            }
        }
        Ok(None)
    }

    /// A `DropWith<C>` receiver must stay intact even before the elaborator selects C.
    fn has_dtor(&mut self, cp: &mut CapturePlaces<'a>, t: Ty) -> Result<bool, Stop> {
        let TyView::Adt(k, _) = self.view(t) else { return Ok(false) };
        if let Some(&answer) = cp.destructors.get(&k) {
            return Ok(answer);
        }
        let mut answer = false;
        for tr in [cp.drop_trait, cp.drop_with_trait].into_iter().flatten() {
            if crate::rules::has_capture_destructor(&mut self.reads, k, tr)? {
                answer = true;
                break;
            }
        }
        let _ = with alloc = self.alloc { cp.destructors.try_insert(k, answer) }.map_err(|r| table_alloc(r.why))?;
        Ok(answer)
    }

    /// `truncate_place_to_len_and_update_capture_kind`.
    fn truncate(&mut self, cp: &CapturePlaces<'a>, place: PlaceRef, mode: PlaceMode, len: u32) -> Result<(PlaceRef, PlaceMode), CheckError> {
        if len >= place.len {
            return Ok((place, mode));
        }
        let mut mode = mode;
        if mode == PlaceMode::MutBorrow {
            for i in len..place.len {
                if cp.proj(place, i)?.kind == ProjKind::Deref && matches!(self.view(cp.ty_before(place, i)?), TyView::Ref(Mutbl::Mut, _)) {
                    mode = PlaceMode::UniqueImmBorrow;
                    break;
                }
            }
        }
        Ok((PlaceRef { len, ..place }, mode))
    }

    /// `process_collected_capture_information`: each use's place cut by the rules, the kind
    /// from the cut modes, then merged. Answers the closure's kind.
    fn settle_uses(&mut self, cp: &mut CapturePlaces<'a>, is_move: bool) -> Result<ClosureKind, Halt> {
        let mut kind = ClosureKind::Fn;
        for u in 0..cp.uses.len() {
            let (mut place, mut mode, _) = *cp.uses.get(u).ok_or(CheckError::Limit(Limit::Table))?;
            // `restrict_repr_packed_field_ref_capture`, which rustc applies in `borrow` and
            // `fake_read` before anything else (a `Copy` read is a borrow too): a reference into
            // a `repr(packed)` struct may be unaligned, so a BORROW of a field (any alignment)
            // captures the struct; a by-value use keeps the field. Before the raw-pointer rule
            // here as there: `borrow` already made such a use `ImmBorrow`, which truncation
            // keeps.
            if mode != PlaceMode::ByValue {
                if let Some(i) = self.packed_field(cp, place)? {
                    (place, mode) = self.truncate(cp, place, mode, i)?;
                }
            }
            // `restrict_precision_for_unsafe`.
            for i in 0..place.len {
                if self.raw_or_union(cp.ty_before(place, i)?)? {
                    (place, mode) = self.truncate(cp, place, mode, i)?;
                    break;
                }
            }
            // `restrict_capture_precision`: an index captures the whole indexed place.
            if let Some(i) = cp.first(place, ProjKind::Index)? {
                (place, mode) = self.truncate(cp, place, mode, i)?;
            }
            // `truncate_capture_for_optimization`: through a shared reference, the reference.
            for i in (0..place.len).rev() {
                if cp.proj(place, i)?.kind != ProjKind::Deref {
                    continue;
                }
                if matches!(self.view(cp.ty_before(place, i)?), TyView::Ref(Mutbl::Not, _)) {
                    (place, mode) = self.truncate(cp, place, PlaceMode::ImmBorrow, i + 1)?;
                }
                break;
            }
            kind = kind.max(mode.kind());
            if is_move || mode == PlaceMode::ByValue {
                if let Some(i) = cp.first(place, ProjKind::Deref)? {
                    place.len = i;
                }
                mode = PlaceMode::ByValue;
            }
            // `restrict_precision_for_drop_types`.
            if mode == PlaceMode::ByValue && place.len > 0 {
                let t = cp.place_ty(place)?;
                match self.copy_of(cp, t)? {
                    Copyness::Copy => {}
                    Copyness::Undecided => return Err(gap(At::Pat(place.base), CaptureGapKind::CopyUndecided)),
                    Copyness::NotCopy => {
                        for i in 0..place.len {
                            let before = cp.ty_before(place, i)?;
                            if self.has_dtor(cp, before)? {
                                (place, mode) = self.truncate(cp, place, mode, i)?;
                                break;
                            }
                        }
                    }
                }
            }
            self.merge(cp, place, mode)?;
        }
        Ok(kind)
    }

    /// Record source order before sorting: the first use fixes a binding's drop order.
    fn merge(&mut self, cp: &mut CapturePlaces<'a>, place: PlaceRef, mode: PlaceMode) -> Result<(), Halt> {
        let pix = place.base.ix();
        let bad = CheckError::Malformed(Malformed::Pat(place.base));
        let epoch = cp.root_slot_epoch.get_mut(pix).ok_or(bad)?;
        if *epoch != cp.root_gen {
            *epoch = cp.root_gen;
            *cp.root_slot.get_mut(pix).ok_or(bad)? = crate::table_index(cp.caps.len())?;
        }
        append(&mut cp.caps, Cap { place, mode }, self.alloc)?;
        Ok(())
    }

    /// Sort once by first use of the binding, then by projection. Within a binding all
    /// descendants follow their ancestor, so only the last retained place can overlap
    /// the next one. This also gives declaration order without insertion sorting.
    fn merge_and_widen(&mut self, cp: &mut CapturePlaces<'a>, owner: ExprId) -> Result<(), Halt> {
        let slots = &cp.root_slot;
        let arena = &cp.arena;
        cp.caps.sort_unstable_by(|a, b| {
            slots.get(a.place.base.ix()).cmp(&slots.get(b.place.base.ix()))
                .then_with(|| place_order(arena, a.place, b.place))
        });
        cp.uses.sort_unstable_by(|a, b| place_order(arena, a.0, b.0));
        cp.scrutinees.sort_unstable_by(|a, b| place_order(arena, *a, *b));
        cp.pat_moves.sort_unstable_by(|a, b| place_order(arena, *a, *b));
        cp.pat_ref_borrows.sort_unstable_by(|a, b| place_order(arena, *a, *b));

        let mut written = 0usize;
        let mut read = 0usize;
        let bad = CheckError::Malformed(Malformed::Expr(owner));
        while let Some(root) = cp.caps.get(read).map(|c| c.place.base) {
            let first = written;
            while let Some(cap) = cp.caps.get(read).copied().filter(|c| c.place.base == root) {
                read += 1;
                if written > first {
                    let prev = *cp.caps.get(written - 1).ok_or(bad)?;
                    let n = prev.place.len;
                    if n <= cap.place.len && place_order(&cp.arena, prev.place, PlaceRef { len: n, ..cap.place }) == Ordering::Equal {
                        let (_, mode) = self.truncate(cp, cap.place, cap.mode, n)?;
                        cp.caps.get_mut(written - 1).ok_or(bad)?.mode = prev.mode.max(mode);
                        continue;
                    }
                }
                *cp.caps.get_mut(written).ok_or(bad)? = cap;
                written += 1;
            }
            // If lowering cannot represent a projection, fold this root to the binding
            // before replay, environment layout and the auto-trait witness see it.
            for i in first..written {
                let cap = *cp.caps.get(i).ok_or(bad)?;
                if cap.place.len == 0 {
                    break;
                }
                if let Some(why) = self.widen_reason(cp, cap)? {
                    let mut mode = PlaceMode::ImmBorrow;
                    for c in cp.caps.get(first..written).ok_or(bad)? {
                        mode = mode.max(self.truncate(cp, c.place, c.mode, 0)?.1);
                    }
                    *cp.caps.get_mut(first).ok_or(bad)? = Cap { place: PlaceRef { len: 0, ..cap.place }, mode };
                    written = first + 1;
                    append(&mut cp.widened, (owner, root, why), self.alloc)?;
                    break;
                }
            }
        }
        cp.caps.truncate(written);
        Ok(())
    }

    /// The lowering restrictions still applying to a minimal captured place. All
    /// uses and binding moves/borrows lie at or below their capture: settling,
    /// merging and widening only ever truncate. Scrutinees can also be ancestors.
    fn widen_reason(&mut self, cp: &CapturePlaces<'a>, cap: Cap) -> Result<Option<CaptureWiden>, Halt> {
        let mut ancestors = subtree(&cp.arena, &cp.scrutinees, PlaceRef { len: 0, ..cap.place }, |s| *s);
        for i in 0..cap.place.len {
            let p = cp.proj(cap.place, i)?;
            let before = cp.ty_before(cap.place, i)?;
            if matches!(p.kind, ProjKind::Field { .. }) {
                if let TyView::Adt(k, _) = self.view(before) {
                    if self.reads.adt(k)?.is_some_and(|a| a.kind == AdtKind::Enum) {
                        return Ok(Some(CaptureWiden::EnumField));
                    }
                }
            }
            // Narrow the sorted scrutinees one projection at a time. An exact
            // prefix comes first, before all of its extensions.
            if ancestors.first().is_some_and(|s| s.len == i) {
                let ref_of = cap.place.len == i + 1
                    && cap.mode == PlaceMode::ImmBorrow
                    && p.kind == ProjKind::Deref
                    && matches!(self.view(before), TyView::Ref(Mutbl::Not, _));
                if !ref_of {
                    return Ok(Some(CaptureWiden::Above));
                }
            }
            let kind = |s: &PlaceRef| projections(&cp.arena, s.start, s.len)
                .and_then(|run| run.get(idx(i))).map(|proj| proj.kind);
            let lo = ancestors.partition_point(|s| kind(s) < Some(p.kind));
            let bad = CheckError::Malformed(Malformed::Pat(cap.place.base));
            let tail = ancestors.get(lo..).ok_or(bad)?;
            ancestors = tail.get(..tail.partition_point(|s| kind(s) == Some(p.kind))).ok_or(bad)?;
        }
        if cap.mode == PlaceMode::ByValue {
            // A single non-escaping match can move its scrutinee into a temporary
            // exactly once. Multiple matches or a separate use cannot.
            let uses = subtree(&cp.arena, &cp.uses, cap.place, |u| u.0);
            let single_move_match = uses.first().and_then(|u| u.2).is_some_and(|init| {
                uses.iter().all(|u| u.2 == Some(init))
                    && ancestors.iter().all(|s| s.len == cap.place.len)
                    && subtree(&cp.arena, &cp.pat_ref_borrows, cap.place, |r| *r).is_empty()
            });
            if !single_move_match {
                if uses.iter().any(|&(u, m, _)| m == PlaceMode::ByValue && u.len > cap.place.len) {
                    return Ok(Some(CaptureWiden::MoveBelow));
                }
                if !subtree(&cp.arena, &cp.pat_moves, cap.place, |m| *m).is_empty() {
                    return Ok(Some(CaptureWiden::PatternMove));
                }
            }
        }
        Ok(None)
    }

    /// The merged places, filed in capture order with their stored types.
    fn finish(&mut self, cp: &mut CapturePlaces<'a>, kind: ClosureKind, suspends: bool) -> Result<Precise, Halt> {
        if cp.done_arena.len() != self.capture_proj_rows.len() {
            return Err(CheckError::Limit(Limit::Table).into());
        }
        if cp.caps.len() > MAX_BODY_NODES {
            return Err(CheckError::Limit(Limit::Table).into());
        }
        let first = crate::table_index(cp.done_places.len())?;
        for cap in cp.caps.iter() {
            let t = cp.place_ty(cap.place)?;
            let stored = match cap.mode {
                PlaceMode::ByValue => t,
                PlaceMode::ImmBorrow => self.mk(TyView::Ref(Mutbl::Not, t))?,
                PlaceMode::UniqueImmBorrow | PlaceMode::MutBorrow => self.mk(TyView::Ref(Mutbl::Mut, t))?,
            };
            let start = crate::table_index(cp.done_arena.len())?;
            start.checked_add(cap.place.len).ok_or(CheckError::Limit(Limit::Table))?;
            for j in 0..cap.place.len {
                let proj = cp.proj(cap.place, j)?;
                append(&mut cp.done_arena, proj, self.alloc)?;
            }
            append(&mut cp.done_places, CapturedPlace {
                base: cap.place.base,
                base_ty: cap.place.base_ty,
                start,
                len: cap.place.len,
                mode: cap.mode,
                stored,
            }, self.alloc)?;
        }
        Ok(Precise { first, end: crate::table_index(cp.done_places.len())?, kind, suspends })
    }
}
