//! A coroutine's state layout as a pure function of TYPES' sizes (ASYNC.md P8, option (b) as main
//! decided it, 2026-11-16): the upvars first, then one field per saved local of the block's
//! flow (blaze-borrow lower/state_recipe.rs), then one drop flag byte per saved local whose type
//! needs drop, then the tag. Made BEFORE any LIR.
//!
//! Each saved local has its OWN offset ([`Laid::field`], [`Laid::flag`]), keyed by its identity
//! in the flow (`blaze_typeck::borrow_air::identity`) through [`StateName`]: the builder looks a slot it
//! keeps across a suspension up by that key and the LIR split places the slot at that offset
//! (blaze-lir coroutine_region.rs). The flow layer is the one owner of which locals cross a
//! suspension (main's ruling, async-P8-4); nothing here or in the split decides it again.
//!
//! Order: the upvars at offset 0 (the builder's own prefix, as today); the saved fields by
//! falling alignment, then by their index in the recipe (deterministic: rule 25); the flags in
//! recipe order; the tag last, in the narrowest of `i8`, `i16`, `i32` holding `Unresumed` 0,
//! `Returned` 1, `Panicked` 2 and point `k` as `3 + k` (blaze-lir coroutine.rs's numbering). The
//! Reference leaves the layout of coroutines unspecified; only what is held is its ("Async
//! blocks": "one variant per await point, where each variant stores the data needed to
//! resume").
//!
//! With a storage conflict matrix, fields with disjoint lifetimes may share bytes.
//! Their identities and drop flags remain distinct.

use core::alloc::Allocator;

use blaze_lir::Ty;
use blaze_lir::coroutine::FIRST_POINT;
use blaze_own::{Alloc, Vec};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::scratch as scratch_vec;
use blaze_typeck::borrow_air::identity::Identity;

use crate::{BuildError, StateShape};

/// The bytes of a state past the upvars and before the tag: the saved fields and the flags.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StateRegion {
    pub start: u32,
    pub end: u32,
    /// The log2 of the alignment `start` has.
    pub align: u8,
}

/// A state laid out from types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LaidState {
    pub shape: StateShape,
    pub region: StateRegion,
    /// The tag's valid range (`Unresumed` 0 to the last point's `2 + points`): what
    /// `LayoutFacts::coroutine_niche` answers, from the types too.
    pub niche: crate::StateNiche,
}

const REST_WORD_COUNT: u32 = 4;

/// Number of 64-bit words in a partial-move field-flags bitset (`rest` / `Held::Moved`).
/// Shared between `lay_state` and `walk/moves.rs` so coroutine state reservations and stack slots
/// always agree in size.
pub const REST_WORDS: usize = blaze_own::blaze_int::idx(REST_WORD_COUNT);

/// Byte size of one partial-move field-flags bitset (`REST_WORDS * 8` = 32 bytes, 8-byte aligned).
pub const REST_BYTES: u32 = REST_BITS / 8;

/// Total bit capacity of one partial-move field-flags bitset (`REST_WORDS * 64` = 256 bits).
pub const REST_BITS: u32 = REST_WORD_COUNT * 64;

/// [`lay_state`]'s answer: the state, per saved local (the recipe's order) its field's offset,
/// its drop flag's offset (`None`: its type needs no drop), and its [`REST_BYTES`]-byte
/// partial-move field-flags bitset offset (`rest`), plus per by-value upvar needing a drop flag
/// or field-flags bitset its offset(s).
pub struct Laid<A: Allocator> {
    pub state: LaidState,
    pub field: Vec<u32, A>,
    pub flag: Vec<Option<u32>, A>,
    pub rest: Vec<Option<u32>, A>,
    pub upvar_flag: Vec<u32, A>,
    pub upvar_rest: Vec<Option<u32>, A>,
}

/// One saved local as the builder looks it up: its identity in the flow, its field's offset
/// and size, its drop flag's offset, and its optional [`REST_BYTES`]-byte bitset (`rest`, for a
/// partially moved binding). A table of these is sorted by `identity`, each once
/// (state_recipe.rs refuses a saved identity twice).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StateName {
    pub identity: Identity,
    pub offset: u32,
    pub size: u32,
    pub flag: Option<u32>,
    pub rest: Option<u32>,
}

/// What `build_coroutine` builds a coroutine into: the state laid from types and the table of
/// its saved locals by identity ([`StateNames::new`] checked it sorted and unique once).
#[derive(Clone, Copy)]
pub struct StatePlan<'a> {
    pub laid: LaidState,
    pub names: StateNames<'a>,
    /// A planted bug for this crate's tests; it acts only in this crate's test builds.
    pub plant: StatePlant,
}

/// The `what` of `BuildError::Unsupported` for a slot the walk keeps across a suspension that
/// the flow's table does not name, at the expression whose task made the slot (walk/state_names.rs).
pub const UNNAMED_ACROSS: &str = "a slot this expression made is read after a suspension, and the flow saves no local it names (only flow locals cross a suspension: ASYNC.md P8, async-P8-4); the flow body must name the temporary, or the walk end the slot before the `.await`";

/// A planted bug for the tests' controls (blaze-build walk/state_names.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatePlant {
    None,
    /// Each `.await` makes a slot of the walk's own before its loop and reads it after the
    /// resume: a builder-made slot across a suspension, which the split must refuse.
    BuilderSlot,
}

/// A sorted, unique table of [`StateName`]s: the proof that a lookup has one answer.
#[derive(Clone, Copy)]
pub struct StateNames<'a> {
    rows: &'a [StateName],
}

impl<'a> StateNames<'a> {
    /// `rows`, checked sorted by identity with no identity twice and every field and flag
    /// inside `region`. Refused by name otherwise (a caller's bug: the rows come from one
    /// recipe and one [`lay_state`]).
    pub fn new(rows: &'a [StateName], region: StateRegion) -> Result<StateNames<'a>, BuildError> {
        if rows.iter().zip(rows.iter().skip(1)).any(|(a, b)| a.identity >= b.identity) {
            return Err(BuildError::Malformed { what: "a coroutine state's names not sorted by identity, or one identity twice" });
        }
        let inside = |at: u32, len: u32| at >= region.start && u64::from(at) + u64::from(len) <= u64::from(region.end);
        if rows.iter().any(|r| {
            !inside(r.offset, r.size)
                || matches!(r.flag, Some(f) if !inside(f, 1))
                || matches!(r.rest, Some(w) if !inside(w, REST_BYTES) || w % 8 != 0)
        }) {
            return Err(BuildError::Malformed { what: "a coroutine state's saved field or flag outside its region" });
        }
        Ok(StateNames { rows })
    }

    /// The saved local of identity `id`, if the flow saves one.
    pub fn get(self, id: Identity) -> Option<StateName> {
        self.indexed(id).map(|(_, row)| row)
    }

    pub(super) fn len(self) -> usize {
        self.rows.len()
    }

    /// The unique row index identifies a saved local even when its storage is reused.
    pub(super) fn indexed(self, id: Identity) -> Option<(usize, StateName)> {
        match self.rows.binary_search_by_key(&id, |r| r.identity) {
            Ok(i) => Some((i, *self.rows.get(i)?)),
            Err(_) => None,
        }
    }
}

/// The most alignment (log2) a state field may ask (blaze-lir's `CoroutineError::TooLarge` bound).
const MOST_ALIGN: u8 = 31;

fn align_up(at: u64, align: u8) -> Result<u64, BuildError> {
    1u64.checked_shl(u32::from(align))
        .and_then(|a| at.checked_add(a - 1).map(|sum| sum & !(a - 1)))
        .ok_or(BuildError::UnsupportedSig { what: "coroutine state alignment overflow" })
}

/// The state of a coroutine whose upvars' tuple is `env` (size, log2 align), whose saved
/// locals' ground types have the layouts `saved` (size, log2 align; the recipe's order), of
/// which those `needs_flag` marks need drop (one `u8` drop flag each, after the saved fields:
/// main's ruling (ii), blaze-borrow lower/state_recipe.rs), and whose body has `points`
/// suspensions; the offsets in `alloc`. Refused by name: `needs_flag` not one row per saved
/// local, an alignment past 2^31, a state past `u32::MAX` bytes, or a tag count past `u32::MAX`.
pub fn lay_state<A: Allocator + Copy>(
    env: (u64, u8),
    saved: &[(u64, u8)],
    needs_flag: &[bool],
    points: u32,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<Laid<A>, BuildError> {
    lay_state_with_upvar_flags(env, saved, needs_flag, 0, points, scratch, alloc)
}

/// [`lay_state`] with `upvar_flags` extra 1-byte drop-flag slots in the state's saved region
/// for by-value upvars whose ground type needs drop (the unresumed path drops them if never
/// polled, while the body owns them once polled and may move them conditionally across a
/// suspension).
pub fn lay_state_with_upvar_flags<A: Allocator + Copy>(
    env: (u64, u8),
    saved: &[(u64, u8)],
    needs_flag: &[bool],
    upvar_flags: usize,
    points: u32,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<Laid<A>, BuildError> {
    // Check the prefix plus flags before allocating both flag tables. The
    // mandatory tag needs at least one more byte even with no saved fields.
    if !matches!(u32::try_from(upvar_flags), Ok(n) if env.0 < u64::from(u32::MAX - n)) {
        return Err(BuildError::UnsupportedSig { what: "a coroutine state past 4 GiB" });
    }
    let needs_rest = with alloc = scratch { scratch_vec(CapVec::from_elem(false, saved.len()), scratch) };
    let mut upvar_has_flag = scratch_vec(CapVec::<bool>::new(), scratch);
    let mut upvar_has_rest = scratch_vec(CapVec::<bool>::new(), scratch);
    let too_many = |_| BuildError::UnsupportedSig { what: "a coroutine upvar table too large to allocate" };
    with alloc = scratch { upvar_has_flag.try_reserve_exact(upvar_flags) }.map_err(too_many)?;
    with alloc = scratch { upvar_has_rest.try_reserve_exact(upvar_flags) }.map_err(too_many)?;
    with alloc = scratch { upvar_has_flag.resize(upvar_flags, true); }
    with alloc = scratch { upvar_has_rest.resize(upvar_flags, false); }
    lay_state_with_flags(env, saved, needs_flag, &needs_rest, &upvar_has_flag, &upvar_has_rest, points, scratch, alloc)
}

/// [`lay_state`] with drop flags (`needs_flag`, 1 byte each) and [`REST_BYTES`]-byte partial-move
/// bitsets (`needs_rest`) for saved locals, plus extra drop flags (`upvar_has_flag`)
/// and bitsets (`upvar_has_rest`) for by-value upvars not in `saved`.
#[expect(clippy::too_many_arguments, reason = "explicit layout slices keep lay_state_with_flags allocation-free and clear")]
pub fn lay_state_with_flags<A: Allocator + Copy>(
    env: (u64, u8),
    saved: &[(u64, u8)],
    needs_flag: &[bool],
    needs_rest: &[bool],
    upvar_has_flag: &[bool],
    upvar_has_rest: &[bool],
    points: u32,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<Laid<A>, BuildError> {
    lay_state_with_conflicts(env, saved, None, needs_flag, needs_rest, upvar_has_flag, upvar_has_rest, points, scratch, alloc)
}

/// [`lay_state_with_flags`] with an optional pairwise storage-conflict bit matrix (`conflicts`,
/// from `blaze_flow::saved_plan`): non-conflicting saved fields share bytes via deterministic
/// greedy falling-size packing, while drop flags and partial-move field-flags words stay
/// non-overlapping past the saved-field region.
#[expect(clippy::too_many_arguments, reason = "explicit layout slices keep lay_state_with_conflicts allocation-free and clear")]
pub fn lay_state_with_conflicts<A: Allocator + Copy>(
    env: (u64, u8),
    saved: &[(u64, u8)],
    conflicts: Option<&[u64]>,
    needs_flag: &[bool],
    needs_rest: &[bool],
    upvar_has_flag: &[bool],
    upvar_has_rest: &[bool],
    points: u32,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<Laid<A>, BuildError> {
    // Built at each use: `BuildError` is not `Clone`.
    let too_big = || BuildError::UnsupportedSig { what: "a coroutine state past 4 GiB" };
    let too_aligned = BuildError::UnsupportedSig { what: "a coroutine state field aligned past 2^31" };
    if needs_flag.len() != saved.len() || needs_rest.len() != saved.len() || upvar_has_flag.len() != upvar_has_rest.len() {
        return Err(BuildError::Malformed { what: "a coroutine state's drop-flag rows not one per saved local" });
    }
    if env.1 > MOST_ALIGN || saved.iter().any(|f| f.1 > MOST_ALIGN) {
        return Err(too_aligned);
    }
    // Reject oversized components before alignment. Otherwise even adding the
    // mandatory tag to a u64::MAX prefix can wrap to an empty state.
    u32::try_from(saved.len()).map_err(|_| too_big())?;
    if env.0 >= u64::from(u32::MAX) || saved.iter().any(|f| f.0 >= u64::from(u32::MAX)) {
        return Err(too_big());
    }
    let rw = saved.len() / 64 + usize::from(saved.len() % 64 != 0);
    if let Some(matrix) = conflicts {
        if saved.len().checked_mul(rw) != Some(matrix.len()) {
            return Err(BuildError::Malformed { what: "a coroutine storage conflict matrix with the wrong dimensions" });
        }
    }
    let tags = points.checked_add(FIRST_POINT).ok_or(BuildError::UnsupportedSig {
        what: "a coroutine with more tags than fit in the LIR switch count",
    })?;
    // The same widths as blaze-lir coroutine.rs `plan`.
    let (tag_ty, tag_align) = if tags <= 1 << 8 {
        (Ty::I8, 0u8)
    } else if tags <= 1 << 16 {
        (Ty::I16, 1)
    } else {
        (Ty::I32, 2)
    };
    let any_rest = needs_rest.iter().any(|&r| r) || upvar_has_rest.iter().any(|&r| r);
    let region_align = saved.iter().map(|f| f.1).max().unwrap_or(0).max(if any_rest { 3 } else { 0 });
    let start = align_up(env.0, region_align)?;
    let mut at = start;
    let mut field: Vec<u32, A> = Vec::with_capacity_in(saved.len(), alloc);
    field.resize(saved.len(), 0);
    let missing = || BuildError::Malformed { what: "a missing saved coroutine field" };
    let mut order = with alloc = scratch { scratch_vec(CapVec::with_capacity(saved.len()), scratch) };
    with alloc = scratch { order.extend_from_iter(0..saved.len()); }
    if let Some(matrix) = conflicts {
        // Greedy falling-size, falling-align, rising-index placement: each field at the lowest
        // aligned offset >= `start` overlapping no conflicting already-placed field.
        let conflict = |a: usize, b: usize| {
            let word = matrix.get(a * rw + b / 64)
                .ok_or(BuildError::Malformed { what: "a missing coroutine storage conflict word" })?;
            Ok::<bool, BuildError>(*word & (1u64 << (b % 64)) != 0)
        };
        let n = saved.len();
        order.sort_unstable_by_key(|&i| (core::cmp::Reverse(saved.get(i).copied()), i));
        let mut placed = with alloc = scratch { scratch_vec(CapVec::from_elem(false, n), scratch) };
        let mut taken = with alloc = scratch { scratch_vec(CapVec::with_capacity(n), scratch) };
        let mut max_end = start;
        for &idx in order.iter() {
            let &(size, align) = saved.get(idx).ok_or_else(missing)?;
            taken.clear();
            if size > 0 {
                for (j, ((&done, &(other_size, _)), &offset)) in
                    placed.iter().zip(saved.iter()).zip(field.iter()).enumerate()
                {
                    if !done || other_size == 0 {
                        continue;
                    }
                    // Either direction forbids aliasing, regardless of placement order.
                    if conflict(idx, j)? || conflict(j, idx)? {
                        let off = u64::from(offset);
                        let end = off.checked_add(other_size).ok_or_else(too_big)?;
                        with alloc = scratch { taken.push((off, end)); }
                    }
                }
                taken.sort_unstable();
            }
            let mut here = align_up(start, align)?;
            for &(first, end) in taken.iter() {
                if end <= here {
                    continue;
                }
                if first >= here.checked_add(size).ok_or_else(too_big)? {
                    break;
                }
                here = align_up(end, align)?;
            }
            let end = here.checked_add(size).ok_or_else(too_big)?;
            *field.get_mut(idx).ok_or_else(missing)? = u32::try_from(here).map_err(|_| too_big())?;
            *placed.get_mut(idx).ok_or_else(missing)? = true;
            if end > max_end {
                max_end = end;
            }
        }
        at = max_end;
    } else {
        // The saved fields by falling alignment, then recipe index.
        // Keys are unique (the index is in them): an unstable sort is deterministic.
        order.sort_unstable_by_key(|&i| (core::cmp::Reverse(saved.get(i).map(|row| row.1)), i));
        for &i in order.iter() {
            let &(size, align) = saved.get(i).ok_or_else(missing)?;
            let here = align_up(at, align)?;
            *field.get_mut(i).ok_or_else(missing)? = u32::try_from(here).map_err(|_| too_big())?;
            at = here.checked_add(size).ok_or_else(too_big)?;
        }
    }
    // The partial-move field-flags bitsets (`rest`, `REST_BYTES` bytes, align 3), in recipe then upvar order.
    let mut rest: Vec<Option<u32>, A> = Vec::with_capacity_in(saved.len(), alloc);
    for &needs in needs_rest {
        if needs {
            let here = align_up(at, 3)?;
            rest.push(Some(u32::try_from(here).map_err(|_| too_big())?));
            at = here.checked_add(u64::from(REST_BYTES)).ok_or_else(too_big)?;
        } else {
            rest.push(None);
        }
    }
    let mut upvar_rest: Vec<Option<u32>, A> = Vec::with_capacity_in(upvar_has_rest.len(), alloc);
    for &needs in upvar_has_rest {
        if needs {
            let here = align_up(at, 3)?;
            upvar_rest.push(Some(u32::try_from(here).map_err(|_| too_big())?));
            at = here.checked_add(u64::from(REST_BYTES)).ok_or_else(too_big)?;
        } else {
            upvar_rest.push(None);
        }
    }
    // The drop flags, a byte each, in recipe order, followed by upvar drop flags.
    let mut flag: Vec<Option<u32>, A> = Vec::with_capacity_in(saved.len(), alloc);
    for &needs in needs_flag {
        if needs {
            flag.push(Some(u32::try_from(at).map_err(|_| too_big())?));
            at += 1;
        } else {
            flag.push(None);
        }
    }
    let mut upvar_flag: Vec<u32, A> = Vec::with_capacity_in(upvar_has_flag.len(), alloc);
    for &needs in upvar_has_flag {
        if needs {
            upvar_flag.push(u32::try_from(at).map_err(|_| too_big())?);
            at += 1;
        } else {
            upvar_flag.push(u32::MAX);
        }
    }
    let tag_offset = align_up(at, tag_align)?;
    let align = env.1.max(region_align).max(tag_align);
    let tag_end = tag_offset.checked_add(1u64 << tag_align).ok_or_else(too_big)?;
    let size = align_up(tag_end, align)?;
    let size = u32::try_from(size).map_err(|_| too_big())?;
    let tag_offset = u32::try_from(tag_offset).map_err(|_| too_big())?;
    let valid_end = tags - 1;
    let start = u32::try_from(start).map_err(|_| too_big())?;
    let shape = StateShape { size, align, tag_offset, tag_ty };
    let niche = crate::StateNiche { tag_offset, tag_ty, valid_end };
    let region = StateRegion { start, end: tag_offset, align: region_align };
    Ok(Laid { state: LaidState { shape, region, niche }, field, flag, rest, upvar_flag, upvar_rest })
}

/// Conservative syntactic scan over `body` and `checked`: returns a bit per `PatId` that is `true`
/// whenever the walk (`Walk::scan_flags`) may allocate an 8-byte partial-move field-flags word
/// (`rest` / `KeptFlags`) for that binding (field/tuple-field/deref place move, struct update base,
/// match/let destructuring scrutinee, or non-whole closure/async capture).
pub fn may_partial_move_bindings<'a>(body: &blaze_typeck::BodyView<'_>, checked: &blaze_typeck::Checked<'_>, alloc: Alloc<'a>) -> Vec<bool, Alloc<'a>> {
    use blaze_typeck::{Expr, ExprId, Stmt, UnOp};

    let mut out = Vec::with_capacity_in(body.pats.len(), alloc);
    out.resize(body.pats.len(), false);
    let root_local = |mut cur: ExprId| -> Option<blaze_typeck::PatId> {
        for _ in 0..=body.exprs.len() {
            let expr = body.exprs.get(cur.ix())?;
            if let Expr::Local(p) = *expr {
                return Some(p);
            }
            if let Expr::Paren(inner)
                | Expr::Field { base: inner, .. }
                | Expr::TupleField { base: inner, .. }
                | Expr::Unary { op: UnOp::Deref, operand: inner } = *expr
            {
                cur = inner;
            } else {
                return None;
            }
        }
        None
    };
    let mark = |out: &mut Vec<bool, Alloc<'a>>, e: ExprId| {
        if let Some(slot) = root_local(e).and_then(|p| out.get_mut(p.ix())) {
            *slot = true;
        }
    };
    for (i, x) in body.exprs.iter().enumerate() {
        if let Expr::Field { base, .. }
            | Expr::TupleField { base, .. }
            | Expr::Unary { op: UnOp::Deref, operand: base }
            | Expr::Match { scrutinee: base, .. }
            | Expr::Let { init: base, .. }
            | Expr::Struct { base: blaze_typeck::StructBase::Expr(base), .. }
            | Expr::Record { base: blaze_typeck::StructBase::Expr(base), .. } = *x
        {
            mark(&mut out, base);
        } else if let Expr::Closure { .. } | Expr::AsyncBlock { .. } = *x {
            if let Ok(ix) = u32::try_from(i) {
                for f in checked.env_fields_by::<crate::layout::BuildEnv>(ExprId(ix)) {
                    if !f.is_whole() {
                        if let Some(slot) = out.get_mut(f.base.ix()) {
                            *slot = true;
                        }
                    }
                }
            }
        }
    }
    for s in body.stmts.iter() {
        if let Stmt::Let { init: Some(init), .. } = *s {
            mark(&mut out, init);
        }
    }
    for (&e, kind) in checked.adjusts.column::<0>().iter().zip(checked.adjusts.column::<1>().iter()) {
        if matches!(kind, blaze_typeck::AdjustKind::Deref { .. }) {
            mark(&mut out, e);
        }
    }
    out
}

/// Conservative syntactic scan over `body`: returns a bit per `ExprId` that is `true` whenever
/// the walk (`own_scrutinee`, `move_temp_field`, `move_temp_box`, `take_temp_field`) may allocate
/// an 8-byte partial-move field-flags word (`rest` / `Held::Moved`) for a temporary value of that
/// expression.
pub fn may_partial_move_temps<'a>(body: &blaze_typeck::BodyView<'_>, alloc: Alloc<'a>) -> Vec<bool, Alloc<'a>> {
    use blaze_typeck::{Expr, ExprId, Pat, Stmt, UnOp};

    let mut out = Vec::with_capacity_in(body.exprs.len(), alloc);
    out.resize(body.exprs.len(), false);
    let peel_parens = |mut cur: ExprId| -> ExprId {
        for _ in 0..=body.exprs.len() {
            let Some(&Expr::Paren(inner)) = body.exprs.get(cur.ix()) else { break };
            cur = inner;
        }
        cur
    };
    let root_temp = |mut cur: ExprId| -> Option<ExprId> {
        for _ in 0..=body.exprs.len() {
            let expr = body.exprs.get(cur.ix())?;
            if let Expr::Local(_) = *expr {
                return None;
            }
            if let Expr::Paren(inner)
                | Expr::Field { base: inner, .. }
                | Expr::TupleField { base: inner, .. }
                | Expr::Unary { op: UnOp::Deref, operand: inner } = *expr
            {
                cur = inner;
            } else {
                return Some(cur);
            }
        }
        None
    };
    let mark_expr = |out: &mut Vec<bool, Alloc<'a>>, e: ExprId| {
        if let Some(slot) = out.get_mut(e.ix()) {
            *slot = true;
        }
    };
    for x in body.exprs.iter() {
        if let Expr::Match { scrutinee: init, .. } | Expr::Let { init, .. } = *x {
            mark_expr(&mut out, peel_parens(init));
        } else if let Expr::Field { base, .. }
            | Expr::TupleField { base, .. }
            | Expr::Unary { op: UnOp::Deref, operand: base } = *x
        {
            if let Some(root) = root_temp(base) {
                mark_expr(&mut out, root);
            }
        } else if let Expr::Struct { base: blaze_typeck::StructBase::Expr(base), .. }
            | Expr::Record { base: blaze_typeck::StructBase::Expr(base), .. } = *x
        {
            mark_expr(&mut out, peel_parens(base));
            if let Some(root) = root_temp(base) {
                mark_expr(&mut out, root);
            }
        }
    }
    for s in body.stmts.iter() {
        if let Stmt::Let { pat, init: Some(init), else_, .. } = *s {
            let plain = matches!(body.pats.get(pat.ix()), Some(Pat::Bind { sub: None, .. } | Pat::Wild));
            if else_.is_some() || !plain {
                mark_expr(&mut out, peel_parens(init));
            }
        }
    }
    out
}

#[cfg(test)]
mod overlap_tests {
    use super::{BuildError, lay_state, lay_state_with_conflicts, lay_state_with_upvar_flags};

    #[test]
    fn tag_count_uses_the_unsigned_lir_switch_range() {
        let a = blaze_own::testing::heap().alloc();
        let last = u32::MAX - super::FIRST_POINT;
        let plan = |points| lay_state((0, 0), &[], &[], points, a, a);
        assert!(matches!(plan(last), Ok(laid) if laid.state.shape.tag_ty == super::Ty::I32
            && laid.state.niche.valid_end == u32::MAX - 1));
        assert!(matches!(plan(last + 1), Err(BuildError::UnsupportedSig { .. })));
    }

    #[test]
    fn state_must_have_room_for_the_tag_before_rounding() {
        let a = blaze_own::testing::heap().alloc();
        for size in [u64::MAX, u64::from(u32::MAX)] {
            assert!(matches!(lay_state((size, 0), &[], &[], 0, a, a), Err(BuildError::UnsupportedSig { .. })));
            assert!(matches!(lay_state((0, 0), &[(size, 0)], &[false], 0, a, a), Err(BuildError::UnsupportedSig { .. })));
        }
        let last = match lay_state((u64::from(u32::MAX) - 1, 0), &[], &[], 0, a, a) {
            Ok(last) => last,
            Err(err) => panic!("last legal tag: {err:?}"),
        };
        assert_eq!(last.state.shape.size, u32::MAX);
        assert!(lay_state_with_upvar_flags((0, 0), &[], &[], usize::MAX, 0, a, a).is_err());
        assert!(lay_state_with_upvar_flags((1, 0), &[], &[], crate::u32_to_usize(u32::MAX) - 1, 0, a, a).is_err());
    }

    #[test]
    fn state_conflicts_are_undirected_and_dimension_checked() {
        let a = blaze_own::testing::heap().alloc();
        let plan = |matrix: &[u64]| lay_state_with_conflicts(
            (0, 0), &[(8, 3), (4, 2)], Some(matrix), &[false; 2], &[false; 2], &[], &[], 0, a, a,
        );
        assert!(matches!(plan(&[2]), Err(BuildError::Malformed { .. })));
        for matrix in [[2, 0], [0, 1]] {
            let laid = match plan(&matrix) {
                Ok(laid) => laid,
                Err(err) => panic!("one conflict: {err:?}"),
            };
            assert_eq!(laid.field[1], 8);
        }
    }

    #[test]
    fn lay_state_with_conflicts_overlaps_disjoint_fields_and_keeps_flags_separate() {
        let alloc = blaze_own::testing::heap().alloc();
        // Fields 0 and 1 are 1024-byte disjoint sequential sub-futures; field 2 is a 16-byte
        // local conflicting with both 0 and 1.
        let saved = [(1024u64, 3u8), (1024u64, 3u8), (16u64, 3u8)];
        let conflicts = [
            (1u64 << 0) | (1u64 << 2),
            (1u64 << 1) | (1u64 << 2),
            (1u64 << 0) | (1u64 << 1) | (1u64 << 2),
        ];
        let flags = [true, true, true];
        let rests = [false, false, false];
        let laid = match lay_state_with_conflicts(
            (8, 3), &saved, Some(&conflicts), &flags, &rests, &[], &[], 2, alloc, alloc,
        ) {
            Ok(laid) => laid,
            Err(err) => panic!("lay_state_with_conflicts: {err:?}"),
        };
        assert_eq!(laid.field[0], laid.field[1], "disjoint sequential sub-futures must share the same offset");
        assert!(laid.field[2] >= laid.field[0] + 1024 || laid.field[2] + 16 <= laid.field[0], "conflicting local must not overlap sub-futures");
        // Drop flags must be strictly past the saved fields and distinct.
        let max_field_end = (0..3).map(|i| u64::from(laid.field[i]) + saved[i].0).max().unwrap_or(0);
        let Some(f0) = laid.flag[0] else { panic!("flag 0") };
        let Some(f1) = laid.flag[1] else { panic!("flag 1") };
        let Some(f2) = laid.flag[2] else { panic!("flag 2") };
        assert!(u64::from(f0) >= max_field_end && f1 > f0 && f2 > f1, "drop flags must stay non-overlapping past fields");
        assert!(laid.state.shape.size < 1200, "overlapping layout must stay near 1 KiB instead of 2+ KiB, got {}", laid.state.shape.size);
    }
}
