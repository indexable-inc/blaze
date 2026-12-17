//! The borrow check (flow.md sections 3 to 5): accesses and conflicts, liveness, two-phase
//! activation, tier one (location-insensitive) and tier two (the Polonius rules as stated).
//!
//! Tier two implements the point-sensitive rules of the Polonius book (rules/loans).
//! Tier one drops the point and `loan_killed_at`, so every
//! fact of tier two is a fact of tier one, and tier one accepting a body means tier two does.
#![blaze::sans_io]

mod components;
mod filter;
mod points;
mod solver;
#[cfg(test)]
mod solver_tests;

use blaze_own::{DropWith, Erased, LinearGuard, Vec, cap::Soa};
use core::alloc::Allocator;

use crate::ScratchVec;
#[cfg(test)]
use crate::bits::Bits;
use crate::bits::{self, BitWorklist, BlockBits};
use crate::flow::{
    Block, BorrowKind, Bound, Flow, Loan, Local, Operand, Origin, Place, Point, Proj, Span, Stmt,
    StmtKind, Value,
};
use crate::moves::{Inits, OutTargets, for_each_init_effect, for_each_operand};
use crate::record::Plant;
use crate::guarded;
use crate::semiring::{
    BitMatrixMut, BitMatrixView, bit_matrix_words, scratch_words, reflexive_transitive_closure,
    solve_gen_kill_squaring,
};
use crate::view_borrows::FieldMask;

/// An access: a place, read or write, deep or shallow (RFC 2094).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Access {
    pub place: Place,
    pub write: bool,
    pub deep: bool,
    /// `StmtKind::Drop`: does not reach behind a reference `Proj::Deref` unless an enclosing
    /// ancestor implements `Drop` (`of_drop_type`).
    pub drop: bool,
    /// An activation does not conflict with its own loan.
    pub except: Option<Loan>,
}

fn access(place: Place, write: bool, deep: bool) -> Access {
    Access { place, write, deep, drop: false, except: None }
}

/// Calls `f` on every access statement `s` makes, at its Start.
pub fn for_each_access<A: Allocator>(flow: &Flow<A>, s: Stmt, mut f: impl FnMut(Access)) {
    let Some(stmt) = flow.stmts.get(s.index()) else { return };
    let operand = |o: Operand, f: &mut dyn FnMut(Access)| match o {
        Operand::Copy(p) => f(access(p, false, true)),
        Operand::Move(p) => f(access(p, true, true)),
        Operand::Const => {}
    };
    match stmt.kind {
        StmtKind::Assign { dest, value } => {
            if let Some((mut place, _)) = flow.raw_address(s) {
                while let Some(pointer) = flow.next_deref_pointer(&mut place) {
                    f(access(pointer, false, false));
                }
            } else {
                for_each_operand(flow, value, |o| operand(o, &mut f));
            }
            if let Value::Borrow { kind, place, .. } = value {
                match kind {
                    BorrowKind::Shared | BorrowKind::TwoPhase => f(access(place, false, true)),
                    BorrowKind::Mut | BorrowKind::Out => f(access(place, true, true)),
                    // A match guard's fake shallow borrow is erased before runtime (no memory read
                    // at issuance): it must not conflict with live mutable borrows bound by the
                    // pattern (`match *self { Variant(ref mut cb) if cb.len() > 0 => ... }`), while
                    // the `Shallow` loan issued at Mid(s) still blocks writes during the guard.
                    BorrowKind::Shallow => {}
                }
            }
            f(access(dest, true, false));
        }
        StmtKind::Call { args, dest } => {
            for o in flow.ops(args) {
                operand(*o, &mut f);
            }
            f(access(dest, true, false));
        }
        // A back edge can start fresh storage without an intervening
        // StorageDead. References into the previous slot cannot survive it.
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
            if let Some(&place) = flow.local_places.get(l.index()) {
                f(access(place, true, false));
            }
        }
        StmtKind::Drop(p) => f(Access { place: p, write: true, deep: true, drop: true, except: None }),
        StmtKind::Activate(l) => {
            if let Some(loan) = flow.loans.get(l.index()) {
                f(Access { place: loan.place, write: true, deep: true, drop: false, except: Some(l) });
            }
        }
        StmtKind::Switch { on, .. } => f(access(on, false, false)),
        // A `Mention` reads nothing (the Reference, "Wildcard pattern"): no access, so no loan
        // is invalidated by it. Its use of the place's local is liveness's (`uses_and_def`).
        StmtKind::Mention(_) | StmtKind::Goto(_)
        | StmtKind::Return | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
    }
}

/// rustc's `place_projection_conflict` for two constant projections of one array or slice:
/// whether they can never name the same element. Two indices from the same end are disjoint
/// when they differ; one from each end, when the shortest value both match keeps them apart;
/// an index and a subslice, when the index lies outside it. Anything else may overlap.
pub fn constant_disjoint(x: Proj, y: Proj) -> bool {
    use Proj::{ConstantIndex as Ci, Subslice as Sub};
    use Proj::{Deref, DerefBox, Downcast, Field, Fields, Index};
    match (x, y) {
        (Ci { offset: a, from_end: false, .. }, Ci { offset: b, from_end: false, .. })
        | (Ci { offset: a, from_end: true, .. }, Ci { offset: b, from_end: true, .. }) => a != b,
        (Ci { offset: begin, min_length: m1, from_end: false }, Ci { offset: end, min_length: m2, from_end: true })
        | (Ci { offset: end, min_length: m2, from_end: true }, Ci { offset: begin, min_length: m1, from_end: false }) => begin < m1.max(m2).saturating_sub(end),
        (Ci { offset, from_end: false, .. }, Sub { from, to, from_end: false }) | (Sub { from, to, from_end: false }, Ci { offset, from_end: false, .. }) => offset < from || offset >= to,
        (Ci { offset, from_end: false, .. }, Sub { from, from_end: true, .. }) | (Sub { from, from_end: true, .. }, Ci { offset, from_end: false, .. }) => offset < from,
        (Ci { offset, from_end: true, .. }, Sub { to, from_end: true, .. }) | (Sub { to, from_end: true, .. }, Ci { offset, from_end: true, .. }) => offset <= to,
        (Ci { from_end: true, .. }, Sub { from_end: false, .. })
        | (Sub { from_end: false, .. }, Ci { from_end: true, .. })
        | (Sub { .. }, Sub { .. })
        | (Field(_) | Fields(_) | Deref | DerefBox | Index | Downcast(_), _)
        | (_, Field(_) | Fields(_) | Deref | DerefBox | Index | Downcast(_)) => false,
    }
}

/// True if any projection on `p` is an empty `Proj::Fields` (borrows no fields at all, so it
/// cannot conflict with any other place, including prefixes like `*self`).
#[inline]
fn has_empty_field_mask<A: Allocator>(flow: &Flow<A>, p: Place) -> bool {
    if flow.field_masks.is_empty() {
        return false;
    }
    let mut cur = p;
    while let Some(row) = flow.places.get(cur.index()) {
        if matches!(row.proj, Some(Proj::Fields(m)) if flow.field_mask(m).is_empty()) {
            return true;
        }
        let Some(parent) = row.parent else { break };
        if parent.index() >= cur.index() {
            break;
        }
        cur = parent;
    }
    false
}

/// Places `a` (shallow or not) and `b` (shallow or not) overlap: one is a prefix of the other,
/// distinct fields and variants are disjoint, a shallow side does not reach through a `Deref`.
pub fn overlap<A: Allocator>(flow: &Flow<A>, a: Place, a_shallow: bool, b: Place, b_shallow: bool) -> bool {
    let (Some(ra), Some(rb)) = (flow.places.get(a.index()), flow.places.get(b.index())) else {
        return true;
    };
    if crate::wide(ra.depth) > a.index() || crate::wide(rb.depth) > b.index() {
        return true;
    }
    if ra.local != rb.local {
        return false;
    }
    if has_empty_field_mask(flow, a) || has_empty_field_mask(flow, b) {
        return false;
    }
    for d in 1..=ra.depth.min(rb.depth) {
        let (pa, pb) = (flow.ancestor(a, d), flow.ancestor(b, d));
        if pa == pb {
            continue;
        }
        return match (flow.place(pa).proj, flow.place(pb).proj) {
            (Some(Proj::Field(x)), Some(Proj::Field(y))) if x != y => false,
            (Some(Proj::Fields(mx)), Some(Proj::Fields(my)))
                if flow.field_mask(mx).is_disjoint(flow.field_mask(my)) =>
            {
                false
            }
            (Some(Proj::Fields(mx)), Some(Proj::Field(y)))
            | (Some(Proj::Field(y)), Some(Proj::Fields(mx)))
                if FieldMask::try_bit(y).map_or(false, |bit| flow.field_mask(mx).is_disjoint(bit)) =>
            {
                false
            }
            (Some(Proj::Downcast(x)), Some(Proj::Downcast(y))) if x != y => false,
            (Some(x), Some(y)) => !constant_disjoint(x, y),
            (None, _) | (_, None) => true,
        };
    }
    if rb.depth <= ra.depth {
        !b_shallow || !flow.deref_below(a, rb.depth)
    } else {
        !a_shallow || !flow.deref_below(b, ra.depth)
    }
}

/// Access `a` invalidates loan `l` (`loan_invalidated_at`): it writes, or it reads and the loan
/// is mutable or an activated two-phase loan (RFC 2025: reserved "acts exactly like a shared
/// borrow").
pub fn conflicts<A: Allocator>(flow: &Flow<A>, l: Loan, a: Access, activated: bool) -> bool {
    let Some(row) = flow.loans.get(l.index()) else { return true };
    let (Some(ra), Some(rb)) = (flow.places.get(row.place.index()), flow.places.get(a.place.index())) else {
        return true;
    };
    if crate::wide(ra.depth) > row.place.index() || crate::wide(rb.depth) > a.place.index() {
        return true;
    }
    if a.except == Some(l) {
        return false;
    }
    if !a.write
        && !(row.kind == BorrowKind::Mut
            || row.kind == BorrowKind::Out
            || row.kind == BorrowKind::TwoPhase && activated)
    {
        return false;
    }
    // An access can overlap a borrowed prefix through a different index.
    // 1. A loan behind a `Proj::Deref` of a shared reference (`&T`) or raw pointer
    //    (`of_shared_ref`) does not lock prefixes above that deref: `&T` is `Copy` and mutating,
    //    borrowing or dropping an ancestor holding `&T` cannot invalidate its referent (rustc
    //    `places_conflict`: supporting prefixes stop at a shared-ref / raw-ptr deref).
    // 2. Dropping a value without a `Drop` impl (and whose intermediate fields up to the deref
    //    have no `Drop` impl) never accesses behind a `&`/`&mut` `Proj::Deref` (`Proj::DerefBox`
    //    still conflicts because dropping `Box` frees its referent).
    if ra.local == rb.local && rb.depth < ra.depth
        && overlap(flow, flow.ancestor(row.place, rb.depth), false, a.place, false)
    {
        for d in (rb.depth + 1)..=ra.depth {
            let step = flow.place(flow.ancestor(row.place, d));
            if step.of_shared_ref || (!a.write && !a.deep && step.proj == Some(Proj::DerefBox)) {
                return false;
            }
        }
        if a.drop && flow.is_prefix(a.place, row.place) {
            for d in (rb.depth + 1)..=ra.depth {
                let step = flow.place(flow.ancestor(row.place, d));
                if step.of_drop_type {
                    break;
                }
                if step.proj == Some(Proj::Deref) {
                    return false;
                }
            }
        }
    }
    overlap(flow, row.place, row.kind == BorrowKind::Shallow, a.place, !a.deep)
}

/// `loan_killed_at(l, Start(s))`: "a prefix of the path borrowed in loan `loan` is
/// assigned/overwritten at the point".
pub fn kills<A: Allocator>(flow: &Flow<A>, s: Stmt, l: Loan) -> bool {
    let (Some(stmt), Some(loan)) = (flow.stmts.get(s.index()), flow.loans.get(l.index())) else {
        return false;
    };
    if let StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } = stmt.kind {
        flow.is_prefix(dest, loan.place)
    } else {
        false
    }
}

#[inline]
fn stmt_def<A: Allocator>(flow: &Flow<A>, s: Stmt) -> Option<Local> {
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } => {
            (flow.place(dest).depth == 0).then(|| flow.place(dest).local)
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => Some(l),
        StmtKind::Drop(_) | StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
        | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => None,
    }
}

#[inline]
fn for_each_stmt_use_no_drop<A: Allocator>(flow: &Flow<A>, s: Stmt, mut used: impl FnMut(Local)) {
    let local = |p: Place| flow.place(p).local;
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            if let Some(place) = flow.addressed_place(s) {
                used(local(place));
            } else {
                for_each_operand(flow, value, |o| {
                    if let Operand::Copy(p) | Operand::Move(p) = o {
                        used(local(p));
                    }
                });
            }
            if flow.place(dest).depth > 0 {
                used(local(dest));
            }
        }
        StmtKind::Call { args, dest } => {
            for o in flow.ops(args) {
                if let Operand::Copy(p) | Operand::Move(p) = o {
                    used(local(*p));
                }
            }
            if flow.place(dest).depth > 0 {
                used(local(dest));
            }
        }
        StmtKind::Activate(l) => {
            let loan = flow.loan(l);
            used(local(loan.place));
            if let StmtKind::Assign { dest, .. } = flow.stmt(loan.at).kind {
                used(local(dest));
            }
        }
        StmtKind::Switch { on, .. } => used(local(on)),
        // Computing either address reads the pointer, including its non-dropping origins.
        StmtKind::Mention(p) | StmtKind::Drop(p) => {
            if let Some(l) = flow.mention_use(p) {
                used(l);
            }
        }
        StmtKind::Return => used(Local(0)),
        StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
        | StmtKind::Goto(_) | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
    }
}

/// The local whose destructor may run. A dereference reads its pointer separately.
pub(crate) fn drop_local<A: Allocator, B: Allocator>(
    flow: &Flow<A>,
    out_targets: &OutTargets<B>,
    s: Stmt,
    p: Place,
) -> Option<Local> {
    if flow.deref_below(p, 0) {
        match out_targets.alias_target(flow, s, p) {
            Ok(Some(target)) => Some(flow.place(target).local),
            // External memory has no local. Ambiguous aliases are rejected at the drop.
            Ok(None) | Err(()) => None,
        }
    } else {
        Some(flow.place(p).local)
    }
}

fn uses_and_def<A: Allocator>(flow: &Flow<A>, init: &Inits<A>, s: Stmt, include_drops: bool, mut used: impl FnMut(Local)) -> Option<Local> {
    // Drop-liveness: origins in dropping positions of a dropped local are drop-live where
    // the drop may run (`Inits::drop_may_run`, as suspend.rs's liveness has it). Non-dropping
    // positions (`flow.local_no_drop_origins`, e.g. `&mut U` in `Result<&mut U, E>`) are
    // excluded when `include_drops` is false.
    if let StmtKind::Drop(p) = flow.stmt(s).kind {
        if include_drops && init.drop_may_run(flow, s, p) {
            if let Some(l) = drop_local(flow, &init.out_targets, s, p) {
                used(l);
            }
        }
    }
    for_each_stmt_use_no_drop(flow, s, used);
    stmt_def(flow, s)
}

const EVENT_FLAG: u32 = 1u32 << 31;
const EVENT_STMT_MASK: u32 = !EVENT_FLAG;

/// Block-grain origin liveness: stores only cross-block local liveness bitsets (`nb × cross_ol`,
/// `nb × cross_dl`) plus compact intra-block event/interval CSRs. Eliminates the dense
/// `2 * stmts × origins` matrix while answering exact `Start(s)` / `Mid(s)` queries in `O(log k)`.
struct LiveFacts<A: Allocator> {
    /// For each `origin` (`0..o`), the `ol_idx`s whose local mentions `origin`.
    ol_by_origin: Csr<u32, A>,
    /// Maps `ol_idx -> cross_ol` column, or `u32::MAX` if never upward-exposed in any block.
    ol_to_cross: ScratchVec<u32, A>,
    /// Block-exit regular liveness (`nb × cross_ol`).
    block_live_out: BlockBits<A>,
    /// Per `ol_idx`, sorted ascending events (at most one per stmt):
    /// `EVENT_FLAG` = 1 for Use / UseAndDef, 0 for pure Def; low 31 bits = `stmt.0`.
    ol_events: Csr<u32, A>,

    /// For each `origin` (`0..o`), the `dl_idx`s whose drop-live local mentions `origin`.
    dl_by_origin: Csr<u32, A>,
    /// Maps `dl_idx -> cross_dl` column, or `u32::MAX` if never constant-true across any block.
    dl_to_cross: ScratchVec<u32, A>,
    /// `block_d_out & block_drop_trans` (`nb × cross_dl`): when set on a reached block, `dl` is
    /// drop-live at every point in that block.
    block_d_const: BlockBits<A>,
    /// Per `dl_idx`, sorted ascending disjoint half-open `Point` intervals `(p_lo, p_hi)` for
    /// blocks where drop-liveness varies within the block.
    dl_intervals: Csr<(u32, u32), A>,
}

impl<A: Allocator + Copy> LiveFacts<A> {
    fn empty_in(alloc: A) -> Self {
        Self {
            ol_by_origin: Csr::empty_in(alloc),
            ol_to_cross: ScratchVec::new_in(alloc),
            block_live_out: BlockBits::empty_in(alloc),
            ol_events: Csr::empty_in(alloc),
            dl_by_origin: Csr::empty_in(alloc),
            dl_to_cross: ScratchVec::new_in(alloc),
            block_d_const: BlockBits::empty_in(alloc),
            dl_intervals: Csr::empty_in(alloc),
        }
    }
}

impl<A: Allocator> LiveFacts<A> {
    #[inline]
    fn is_ol_live<B: Allocator>(&self, flow: &Flow<B>, p: Point, oi: usize) -> bool {
        let s = p.stmt();
        let Some(&b) = flow.stmt_block.get(s.index()) else { return true };
        let Some(block) = flow.blocks.get(b.index()) else { return true };
        let block_end = block.end;
        let evs = self.ol_events.row(oi);
        let idx = evs.partition_point(|&e| (e & EVENT_STMT_MASK) < s.0);
        let cross_out = || {
            let ci = self.ol_to_cross[oi];
            ci != u32::MAX && self.block_live_out.get(b, crate::wide(ci))
        };
        let in_live = match evs.get(idx) {
            Some(&e) if (e & EVENT_STMT_MASK) < block_end => (e & EVENT_FLAG) != 0,
            Some(_) | None => cross_out(),
        };
        if !p.is_mid() || in_live {
            return in_live;
        }
        // `in(s)` is false and we want `Mid(s)` (`in(s) || out(s)`): `out(s)` can only differ
        // when statement `s` itself had a pure Def event (`evs[idx]` at `s.0`).
        if evs.get(idx).map_or(false, |&e| (e & EVENT_STMT_MASK) == s.0) {
            match evs.get(idx + 1) {
                Some(&e2) if (e2 & EVENT_STMT_MASK) < block_end => (e2 & EVENT_FLAG) != 0,
                Some(_) | None => cross_out(),
            }
        } else {
            false
        }
    }

    #[inline]
    fn is_dl_live<B: Allocator>(&self, flow: &Flow<B>, init: &Inits<A>, p: Point, di: usize) -> bool {
        let Some(&b) = flow.stmt_block.get(p.stmt().index()) else { return true };
        let Some(&reached) = init.reached.get(b.index()) else { return true };
        if !reached {
            return false;
        }
        let ci = self.dl_to_cross[di];
        if ci != u32::MAX && self.block_d_const.get(b, crate::wide(ci)) {
            return true;
        }
        let ivs = self.dl_intervals.row(di);
        let pt = p.0;
        let idx = ivs.partition_point(|&(lo, _)| lo <= pt);
        idx > 0 && pt < ivs[idx - 1].1
    }
}

/// Block-grain two-phase activation: tracks only loans that appear in at least one
/// `StmtKind::Activate`, eliminating the dense `stmts × loans` matrix.
struct ActiveFacts<A: Allocator> {
    /// Maps `loan.index() -> al_idx`, or `u32::MAX` if never activated. Empty when `al == 0`.
    loan_to_al: ScratchVec<u32, A>,
    /// Reachability from entry block (empty when `al == 0`).
    reached: ScratchVec<bool, A>,
    /// Block-entry activation bits (`nb × al`).
    block_active: BlockBits<A>,
    /// Per `al_idx`, sorted ascending events: `EVENT_FLAG` = 1 for Activate, 0 for Borrow;
    /// low 31 bits = `stmt.0`.
    events: Csr<u32, A>,
}

impl<A: Allocator + Copy> ActiveFacts<A> {
    fn empty_in(alloc: A) -> Self {
        Self {
            loan_to_al: ScratchVec::new_in(alloc),
            reached: ScratchVec::new_in(alloc),
            block_active: BlockBits::empty_in(alloc),
            events: Csr::empty_in(alloc),
        }
    }
}

impl<A: Allocator> ActiveFacts<A> {
    #[inline]
    fn is_active<B: Allocator>(&self, flow: &Flow<B>, s: Stmt, loan: Loan) -> bool {
        let Some(&al) = self.loan_to_al.get(loan.index()) else {
            return false;
        };
        if al == u32::MAX {
            return false;
        }
        let Some(&b) = flow.stmt_block.get(s.index()) else { return true };
        let Some(&reached) = self.reached.get(b.index()) else { return true };
        if !reached {
            return false;
        }
        let Some(block) = flow.blocks.get(b.index()) else { return true };
        let start = block.start;
        if s.0 > start {
            let evs = self.events.row(crate::wide(al));
            let end = evs.partition_point(|&e| (e & EVENT_STMT_MASK) < s.0);
            if end > 0 {
                let last = evs[end - 1];
                if (last & EVENT_STMT_MASK) >= start {
                    return (last & EVENT_FLAG) != 0;
                }
            }
        }
        self.block_active.get(b, crate::wide(al))
    }
}

/// What both tiers read: origins live at each point, and two-phase loans activated on entry.
pub struct Facts<A: Allocator> {
    statements: usize,
    live: LiveFacts<A>,
    active: ActiveFacts<A>,
    liveness_squaring_steps: usize,
    activation_squaring_steps: usize,
    /// Where each drop may run (the move check's dataflow, unplanted): drop-liveness read it,
    /// and [`loan_parts`] reads it again to find the use that kept a loan live.
    pub init: Inits<A>,
}

impl<A: Allocator> Facts<A> {
    // Keep disconnected code locally checkable without letting its loans or
    // outlives constraints flow into a join reachable from the function entry.
    #[inline]
    fn same_reachability<B: Allocator>(&self, flow: &Flow<B>, a: Stmt, b: Stmt) -> bool {
        let reached = |s: Stmt| {
            flow.stmt_block.get(s.index()).and_then(|block| self.init.reached.get(block.index()))
        };
        match (reached(a), reached(b)) {
            (Some(x), Some(y)) => x == y,
            // Missing facts cannot prove that a path is impossible.
            (None, _) | (_, None) => true,
        }
    }

    /// Squaring steps in the ordinary liveness and two-phase activation solves, respectively.
    pub fn squaring_steps(&self) -> (usize, usize) {
        (self.liveness_squaring_steps, self.activation_squaring_steps)
    }

    /// Whether `origin` is live at `p`: either a placeholder, or mentioned by a local that is
    /// regular-live or drop-live at `p`.
    #[inline]
    pub fn is_live<B: Allocator>(&self, flow: &Flow<B>, p: Point, origin: Origin) -> bool {
        let oi = origin.index();
        if oi >= flow.placeholder.len() || p.stmt().index() >= flow.stmts.len() {
            return false;
        }
        if self.statements != flow.stmts.len() {
            return true;
        }
        if flow.placeholder[oi] {
            return true;
        }
        for &ol_idx in self.live.ol_by_origin.row(oi) {
            if self.live.is_ol_live(flow, p, crate::wide(ol_idx)) {
                return true;
            }
        }
        for &dl_idx in self.live.dl_by_origin.row(oi) {
            if self.live.is_dl_live(flow, &self.init, p, crate::wide(dl_idx)) {
                return true;
            }
        }
        false
    }

    /// Whether two-phase loan `loan` is activated on entry to statement `s`.
    #[inline]
    pub fn is_active<B: Allocator>(&self, flow: &Flow<B>, s: Stmt, loan: Loan) -> bool {
        if s.index() >= flow.stmts.len() {
            return false;
        }
        self.active.is_active(flow, s, loan)
    }

    /// Sound inclusive statement range `(lo, hi)` bounding every `Start(s)` where `origin` can be
    /// live, when `origin` is purely intra-block (not a placeholder, no drop-live locals, and no
    /// cross-block origin-bearing locals). Returns `Some((1, 0))` if `origin` is never live at any
    /// `Start(s)`, or `None` if it may be live across block boundaries.
    pub(crate) fn origin_start_bounds<B: Allocator>(&self, flow: &Flow<B>, origin: Origin) -> Option<(u32, u32)> {
        let oi = origin.index();
        if self.statements != flow.stmts.len() || oi >= flow.placeholder.len() || flow.placeholder[oi] {
            return None;
        }
        if !self.live.dl_by_origin.row(oi).is_empty() {
            return None;
        }
        let ols = self.live.ol_by_origin.row(oi);
        if ols.is_empty() {
            return Some((1, 0));
        }
        let (mut lo, mut hi) = (u32::MAX, 0u32);
        for &ol_idx in ols {
            let idx = crate::wide(ol_idx);
            if self.live.ol_to_cross[idx] != u32::MAX {
                return None;
            }
            let evs = self.live.ol_events.row(idx);
            let Some(&first) = evs.first() else {
                continue;
            };
            // Because `ol_to_cross[idx] == u32::MAX`, the earliest event in every block is a pure
            // Def, so `Start(s)` cannot be live for `s <= first_stmt` or after the last Use event.
            let Some(&last_use) = evs.iter().rev().find(|&&e| (e & EVENT_FLAG) != 0) else {
                continue;
            };
            let first_stmt = first & EVENT_STMT_MASK;
            let last_stmt = last_use & EVENT_STMT_MASK;
            if first_stmt < last_stmt {
                lo = lo.min(first_stmt + 1);
                hi = hi.max(last_stmt);
            }
        }
        if lo <= hi { Some((lo, hi)) } else { Some((1, 0)) }
    }
}

/// Compact CSR grouping of `(row_key, value)` pairs, built in two linear passes.
struct Csr<T, A: Allocator> {
    // A local can occur at every statement. Total events need not fit in a statement ID.
    offsets: ScratchVec<usize, A>,
    entries: ScratchVec<T, A>,
}

impl<T: Copy, A: Allocator + Copy> Csr<T, A> {
    fn empty_in(alloc: A) -> Self {
        Self { offsets: ScratchVec::new_in(alloc), entries: ScratchVec::new_in(alloc) }
    }

    fn from_iter(
        rows: usize,
        iter: impl ExactSizeIterator<Item = (usize, T)> + Clone,
        alloc: A,
    ) -> Self {
        let mut offsets = ScratchVec::with_capacity_in(rows + 1, alloc);
        offsets.resize(rows + 1, 0usize);
        let mut entries = ScratchVec::with_capacity_in(iter.len(), alloc);
        for (k, v) in iter.clone() {
            offsets[k] += 1;
            entries.push(v);
        }
        let mut end = 0usize;
        for c in offsets[..rows].iter_mut() {
            end += *c;
            *c = end;
        }
        offsets[rows] = end;
        for (k, v) in iter {
            offsets[k] -= 1;
            entries[offsets[k]] = v;
        }
        Self { offsets, entries }
    }
}

impl<T, A: Allocator> Csr<T, A> {
    #[inline]
    fn row(&self, key: usize) -> &[T] {
        if key >= self.offsets.len().saturating_sub(1) {
            return &[];
        }
        &self.entries[self.offsets[key]..self.offsets[key + 1]]
    }
}

/// Word-parallel 64-bit bitset index of long loans grouped by borrowed local:
/// - `active_words` tracks loans eligible to check (incrementally activated as `stmt` advances
///   past `row.at` on acyclic `increasing` CFGs, and cleared 64-at-a-time in Tier 2 once kept);
/// - `mut_words` marks `Mut | Out | TwoPhase` loans so read accesses (`!a.write`) test
///   `(active_words[w] & mut_words[w]) != 0` and skip 64 `Shared` loans per CPU instruction.
pub(super) struct LocalLoanBitTable<A: Allocator> {
    loan_offsets: ScratchVec<usize, A>,
    loans: ScratchVec<Loan, A>,
    word_offsets: ScratchVec<usize, A>,
    active_words: ScratchVec<u64, A>,
    mut_words: ScratchVec<u64, A>,
    issue_events: ScratchVec<(u32, usize, u64), A>,
}

impl<A: Allocator + Copy> LocalLoanBitTable<A> {
    pub(super) fn new_in<F: Allocator>(
        flow: &Flow<F>,
        long_loans: &[(usize, Loan)],
        increasing: bool,
        alloc: A,
    ) -> Self {
        let locals = crate::wide(flow.locals);
        let csr = Csr::from_iter(locals, long_loans.iter().copied(), alloc);
        let mut word_offsets = ScratchVec::with_capacity_in(locals + 1, alloc);
        word_offsets.push(0usize);
        let mut total_words = 0usize;
        for loc in 0..locals {
            let cnt = csr.row(loc).len();
            // Each nonempty word accounts for at least one distinct loan slot.
            total_words += crate::bits::words_for(cnt);
            word_offsets.push(total_words);
        }
        let tw = total_words;
        let mut active_words = ScratchVec::with_capacity_in(tw, alloc);
        active_words.resize(tw, 0u64);
        let mut mut_words = ScratchVec::with_capacity_in(tw, alloc);
        mut_words.resize(tw, 0u64);
        let mut issue_events = ScratchVec::with_capacity_in(if increasing { long_loans.len() } else { 0 }, alloc);
        for loc in 0..locals {
            let row = csr.row(loc);
            if row.is_empty() {
                continue;
            }
            let wbase = word_offsets[loc];
            for (slot, &loan) in row.iter().enumerate() {
                let w = wbase + (slot / 64);
                let bit = 1u64 << (slot % 64);
                let lrow = flow.loan(loan);
                if matches!(lrow.kind, BorrowKind::Mut | BorrowKind::Out | BorrowKind::TwoPhase) {
                    mut_words[w] |= bit;
                }
                if increasing {
                    issue_events.push((lrow.at.0, w, bit));
                } else {
                    active_words[w] |= bit;
                }
            }
        }
        if increasing {
            issue_events.sort_unstable_by_key(|&(stmt, w, _)| (stmt, w));
        }
        Self {
            loan_offsets: csr.offsets,
            loans: csr.entries,
            word_offsets,
            active_words,
            mut_words,
            issue_events,
        }
    }

    #[inline]
    pub(super) fn advance_to(&mut self, stmt_idx: u32, cursor: &mut usize) {
        while let Some(&(at, w, bit)) = self.issue_events.get(*cursor) {
            if at >= stmt_idx {
                break;
            }
            self.active_words[w] |= bit;
            *cursor += 1;
        }
    }

    #[inline]
    pub(super) fn clear_slot(&mut self, local: usize, slot: usize) {
        let w = self.word_offsets[local] + (slot / 64);
        self.active_words[w] &= !(1u64 << (slot % 64));
    }

    #[inline]
    pub(super) fn word_count(&self, local: usize) -> usize {
        if local >= self.word_offsets.len().saturating_sub(1) {
            return 0;
        }
        self.word_offsets[local + 1] - self.word_offsets[local]
    }

    /// Calls `f(slot, loan)` for every candidate loan on `local` whose bit is set in
    /// `active_words` (and `mut_words` when `!write`). Stops early when `f` returns `false`.
    #[inline]
    pub(super) fn for_each_candidate(
        &self,
        local: usize,
        write: bool,
        mut f: impl FnMut(usize, Loan) -> bool,
    ) {
        if local >= self.word_offsets.len().saturating_sub(1) {
            return;
        }
        let wstart = self.word_offsets[local];
        let wend = self.word_offsets[local + 1];
        if wstart == wend {
            return;
        }
        let lbase = self.loan_offsets[local];
        let active = &self.active_words[wstart..wend];
        let muts = &self.mut_words[wstart..wend];
        for (wi, &aw) in active.iter().enumerate() {
            let mut mask = if write { aw } else { aw & muts[wi] };
            let slot_base = wi * 64;
            while mask != 0 {
                let tz = usize::try_from(mask.trailing_zeros()).unwrap_or(0);
                mask &= mask - 1;
                let slot = slot_base + tz;
                if !f(slot, self.loans[lbase + slot]) {
                    return;
                }
            }
        }
    }
}

/// Initializes `(cur_init, init_count, mi_row)` from block `b`'s entry `init` state for the
/// tracked drop-origin locals (`local_to_dl`, `dl_places`).
fn init_tracked_block<A: Allocator>(
    flow: &Flow<A>,
    init: &Inits<A>,
    b: Block,
    local_to_dl: &[u32],
    dl_places: &[u32],
    cur_init: &mut [u64],
    init_count: &mut [u32],
    mi_row: &mut [u64],
) {
    init_count.fill(0);
    mi_row.fill(0);
    for &q in dl_places {
        let qi = crate::wide(q);
        let on = init.block_entry_state(flow, b, Place(q)).0;
        bits::put(cur_init, qi, on);
        if on {
            let dli = crate::wide(local_to_dl[flow.places[qi].local.index()]);
            init_count[dli] += 1;
            if init_count[dli] == 1 {
                bits::put(mi_row, dli, true);
            }
        }
    }
}

/// Advances `(cur_init, init_count, mi_row)` across statement `s` for tracked drop-origin locals,
/// notifying `on_flip(dli)` whenever `mi_row[dli]` toggles between `false` and `true`.
fn step_tracked_init<A: Allocator>(
    flow: &Flow<A>,
    init: &Inits<A>,
    s: Stmt,
    local_to_dl: &[u32],
    cur_init: &mut [u64],
    init_count: &mut [u32],
    mi_row: &mut [u64],
    mut on_flip: impl FnMut(u32),
) {
    for_each_init_effect(flow, &init.out_targets, s, |p, on| {
        let dli = local_to_dl[flow.place(p).local.index()];
        if dli == u32::MAX {
            return;
        }
        let dli_u32 = dli;
        let dli = crate::wide(dli);
        for &q in init.subtrees.value_places(flow, p) {
            let qi = crate::wide(q);
            let was = bits::test(cur_init, qi);
            if was != on {
                bits::put(cur_init, qi, on);
                if on {
                    init_count[dli] += 1;
                    if init_count[dli] == 1 {
                        bits::put(mi_row, dli, true);
                        on_flip(dli_u32);
                    }
                } else {
                    init_count[dli] -= 1;
                    if init_count[dli] == 0 {
                        bits::put(mi_row, dli, false);
                        on_flip(dli_u32);
                    }
                }
            }
        }
    });
}

fn build_block_preds<A: Allocator + Copy>(flow: &Flow<A>, nb: usize, alloc: A) -> Result<Csr<u32, A>, Bound> {
    let mut pred_off = ScratchVec::with_capacity_in(nb + 1, alloc);
    pred_off.resize(nb + 1, 0usize);
    for b in 0..nb {
        flow.for_each_block_succ(Block(crate::low32(b)), |tb| {
            let count = &mut pred_off[tb.index()];
            *count = count.saturating_add(1);
        });
    }
    let mut total_edges = 0usize;
    let limit = usize::MAX / 2 / core::mem::size_of::<u32>();
    for c in pred_off[..nb].iter_mut() {
        total_edges = total_edges.checked_add(*c).filter(|&n| n <= limit)
            .ok_or(Bound::Passes { what: "predecessor entries", limit: crate::count64(limit) })?;
        *c = total_edges;
    }
    pred_off[nb] = total_edges;
    let mut pred_entries = ScratchVec::with_capacity_in(total_edges, alloc);
    pred_entries.resize(total_edges, 0u32);
    for b in 0..nb {
        flow.for_each_block_succ(Block(crate::low32(b)), |tb| {
            let ti = tb.index();
            pred_off[ti] -= 1;
            pred_entries[pred_off[ti]] = crate::low32(b);
        });
    }
    Ok(Csr { offsets: pred_off, entries: pred_entries })
}

/// Backward liveness of cross-block origin-bearing locals, and origin liveness from it (RFC 2094:
/// "a lifetime L is live at a point P if there is some variable `p` which is live at P, and L
/// appears in the type of `p`"), plus forward two-phase activation. Small cyclic CFGs use
/// transfer squaring; postorder and RPO worklists cover the other CFGs.
pub fn facts<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> Result<Facts<A>, Bound> {
    // Where each drop may run: the move check's dataflow, unplanted (a planted move bug is
    // the move check's control, not liveness's).
    let init = crate::moves::inits(flow, Plant::None, alloc)?;
    facts_with_inits(flow, init, Plant::None, alloc)
}

pub(crate) fn facts_with_inits<A: Allocator + Copy>(
    flow: &Flow<A>,
    init: Inits<A>,
    plant: Plant,
    alloc: A,
) -> Result<Facts<A>, Bound> {
    let (nb, n, nl, o) = (flow.blocks.len(), flow.stmts.len(), flow.loans.len(), crate::wide(flow.origins));
    let locals = crate::wide(flow.locals);

    if n == 0 || nb == 0 {
        return Ok(Facts {
            statements: n,
            live: LiveFacts::empty_in(alloc),
            active: ActiveFacts::empty_in(alloc),
            liveness_squaring_steps: 0,
            activation_squaring_steps: 0,
            init,
        });
    }

    let has_activate = nl > 0
        && flow.stmts.iter().any(|row| matches!(row.kind, StmtKind::Activate(_)));

    // Fast exit when there are neither origins nor two-phase activations to solve.
    if o == 0 && !has_activate {
        return Ok(Facts {
            statements: n,
            live: LiveFacts::empty_in(alloc),
            active: ActiveFacts::empty_in(alloc),
            liveness_squaring_steps: 0,
            activation_squaring_steps: 0,
            init,
        });
    }

    // Full-CFG block DFS forest postorder (entry block first, then any disconnected blocks).
    // An edge to a block still on the DFS stack establishes a cycle.
    // Smallest `post_rank` is backward topological order; `(nb - 1) - post_rank` is forward RPO.
    // Single SoA slab holds `(postorder, post_rank, visited)` for all `nb` blocks.
    let erased = Erased::new(alloc);
    let cap = erased.handle();
    let eb = flow.stmt_block[flow.entry().index()].index();
    let mut block_order = LinearGuard::new(
        with alloc = cap { Soa::from_elem((0u32, 0u32, 0u8), nb) },
        move |s| s.drop_with(cap),
    );
    let mut cyclic = false;
    {
        let (postorder, post_rank, visited) = block_order.columns_mut();
        let mut post_len = 0usize;
        let mut dfs = ScratchVec::with_capacity_in(nb, alloc);
        let mut visit_root = |root: usize,
                              visited: &mut [u8],
                              postorder: &mut [u32],
                              post_len: &mut usize,
                              dfs: &mut ScratchVec<(u32, u32), A>| {
            if visited[root] != 0 {
                return;
            }
            visited[root] = 1;
            dfs.push((crate::low32(root), 0u32));
            while let Some((node, next)) = dfs.last_mut() {
                let b = Block(*node);
                if let Some(t) = flow.nth_block_succ(b, *next) {
                    *next += 1;
                    let ti = t.index();
                    if visited[ti] == 0 {
                        visited[ti] = 1;
                        dfs.push((t.0, 0u32));
                    } else if visited[ti] == 1 {
                        cyclic = true;
                    }
                } else {
                    visited[b.index()] = 2;
                    if let Some(slot) = postorder.get_mut(*post_len) {
                        *slot = *node;
                        *post_len += 1;
                    }
                    dfs.pop();
                }
            }
        };
        visit_root(eb, visited, postorder, &mut post_len, &mut dfs);
        for b in 0..nb {
            visit_root(b, visited, postorder, &mut post_len, &mut dfs);
        }
        drop(dfs);
        for (r, &b) in postorder.iter().enumerate() {
            post_rank[crate::wide(b)] = crate::low32(r);
        }
    }
    let (postorder, post_rank, _) = block_order.columns();
    let square = cyclic && plant == Plant::None && (2..=256).contains(&nb);
    let mut cfg_edges = ScratchVec::new_in(alloc);
    if square {
        for b in 0..nb {
            flow.for_each_block_succ(Block(crate::low32(b)), |s| cfg_edges.push((b, s.index())));
        }
    }
    let mut liveness_squaring_steps = 0;
    let mut activation_squaring_steps = 0;

    let mut worklist = BitWorklist::new_in(nb, alloc);
    let mut live = LiveFacts::empty_in(alloc);

    if o > 0 {
        // Single SoA slab for per-local mapping columns: `(local_to_ol, local_to_dl, has_drop_origin)`.
        let mut local_state = LinearGuard::new(
            with alloc = cap { Soa::from_elem((u32::MAX, u32::MAX, 0u8), locals) },
            move |s| s.drop_with(cap),
        );
        let (local_to_ol, local_to_dl, has_drop_origin) = local_state.columns_mut();
        // Project liveness to only locals whose types mention at least one origin.
        let mut ol_count = 0u32;
        for &(l, _) in &flow.local_origins {
            let li = l.index();
            if local_to_ol[li] == u32::MAX {
                local_to_ol[li] = ol_count;
                ol_count += 1;
            }
        }
        let ol = crate::wide(ol_count);

        if ol > 0 {
            live.ol_by_origin = Csr::from_iter(
                o,
                flow.local_origins.iter().map(|&(l, origin)| (origin.index(), local_to_ol[l.index()])),
                alloc,
            );

            // Build per-`ol` sorted statement event CSR (at most one entry per `(oi, stmt)`,
            // with `EVENT_FLAG` set for Use/UseAndDef and clear for pure Def).
            let mut ev_off = ScratchVec::with_capacity_in(ol + 1, alloc);
            ev_off.resize(ol + 1, 0usize);
            let mut seen_stmt = ScratchVec::with_capacity_in(ol, alloc);
            seen_stmt.resize(ol, u32::MAX);
            for s in 0..n {
                let su = crate::low32(s);
                let stmt = Stmt(su);
                for_each_stmt_use_no_drop(flow, stmt, |l| {
                    let oi = local_to_ol[l.index()];
                    if oi != u32::MAX && seen_stmt[crate::wide(oi)] != su {
                        seen_stmt[crate::wide(oi)] = su;
                        ev_off[crate::wide(oi)] += 1;
                    }
                });
                if let Some(d) = stmt_def(flow, stmt) {
                    let oi = local_to_ol[d.index()];
                    if oi != u32::MAX && seen_stmt[crate::wide(oi)] != su {
                        seen_stmt[crate::wide(oi)] = su;
                        ev_off[crate::wide(oi)] += 1;
                    }
                }
            }
            let mut total_ev = 0usize;
            let limit = usize::MAX / 2 / core::mem::size_of::<u32>();
            for c in ev_off[..ol].iter_mut() {
                total_ev = total_ev.checked_add(*c).filter(|&n| n <= limit)
                    .ok_or(Bound::Passes { what: "liveness events", limit: crate::count64(limit) })?;
                *c = total_ev;
            }
            ev_off[ol] = total_ev;
            let mut ev_entries = ScratchVec::with_capacity_in(total_ev, alloc);
            ev_entries.resize(total_ev, 0u32);
            seen_stmt.fill(u32::MAX);
            // Reverse iteration with decrementing offsets keeps each row strictly ascending by `stmt`.
            for s in (0..n).rev() {
                let su = crate::low32(s);
                let stmt = Stmt(su);
                for_each_stmt_use_no_drop(flow, stmt, |l| {
                    let oi = local_to_ol[l.index()];
                    if oi != u32::MAX && seen_stmt[crate::wide(oi)] != su {
                        let oiu = crate::wide(oi);
                        seen_stmt[oiu] = su;
                        ev_off[oiu] -= 1;
                        ev_entries[ev_off[oiu]] = su | EVENT_FLAG;
                    }
                });
                if let Some(d) = stmt_def(flow, stmt) {
                    let oi = local_to_ol[d.index()];
                    if oi != u32::MAX && seen_stmt[crate::wide(oi)] != su {
                        let oiu = crate::wide(oi);
                        seen_stmt[oiu] = su;
                        ev_off[oiu] -= 1;
                        ev_entries[ev_off[oiu]] = su;
                    }
                }
            }
            drop(seen_stmt);
            live.ol_events = Csr { offsets: ev_off, entries: ev_entries };

            // Only locals upward-exposed in at least one basic block can ever be live across a
            // block boundary; purely block-local temporaries need zero columns in `block_live_out`.
            let mut ol_to_cross = ScratchVec::with_capacity_in(ol, alloc);
            ol_to_cross.resize(ol, u32::MAX);
            let mut cross_to_ol = ScratchVec::new_in(alloc);
            for oi in 0..ol {
                let mut last_b = u32::MAX;
                for &e in live.ol_events.row(oi) {
                    let b = flow.stmt_block[crate::wide(e & EVENT_STMT_MASK)].0;
                    if b != last_b {
                        last_b = b;
                        if (e & EVENT_FLAG) != 0 {
                            ol_to_cross[oi] = crate::low32(cross_to_ol.len());
                            cross_to_ol.push(crate::low32(oi));
                            break;
                        }
                    }
                }
            }
            let cross_ol = cross_to_ol.len();
            live.ol_to_cross = ol_to_cross;

            let mut block_preds: Option<Csr<u32, A>> = None;
            if cross_ol > 0 {
                let preds = build_block_preds(flow, nb, alloc)?;
                // Block-grain backward liveness over cross-block origin-bearing locals:
                // `live_in(b) = block_use(b) | (live_out(b) & block_trans(b))`, where
                // `live_out(b)` is the union of the successor blocks' `live_in` rows.
                let mut block_live_in = BlockBits::new_in(flow, cross_ol, alloc);
                let mut block_live_out = BlockBits::new_in(flow, cross_ol, alloc);
                let mut block_trans = BlockBits::new_ones_in(flow, cross_ol, alloc);
                for (ci, &oi) in cross_to_ol.iter().enumerate() {
                    let mut last_b = u32::MAX;
                    for &e in live.ol_events.row(crate::wide(oi)) {
                        let blk = flow.stmt_block[crate::wide(e & EVENT_STMT_MASK)];
                        if blk.0 != last_b {
                            last_b = blk.0;
                            if (e & EVENT_FLAG) != 0 {
                                block_live_in.set(blk, ci);
                            } else {
                                block_trans.clear(blk, ci);
                            }
                        }
                    }
                }
                if square {
                    let words = block_live_in.words();
                    let cells = nb.checked_mul(words)
                        .filter(|&n| n <= usize::MAX / 2 / core::mem::size_of::<u64>())
                        .ok_or(Bound::InvalidFlow { table: "liveness squaring matrix" })?;
                    let mut generated = ScratchVec::from_elem_in(0, cells, alloc);
                    let mut trans = ScratchVec::from_elem_in(0, cells, alloc);
                    for b in 0..nb {
                        let blk = Block(crate::low32(b));
                        block_live_in.copy_row_into(blk, &mut generated[b * words..(b + 1) * words]);
                        block_trans.copy_row_into(blk, &mut trans[b * words..(b + 1) * words]);
                    }
                    let (solved, stats) = with alloc = cap {
                        solve_gen_kill_squaring(nb, &cfg_edges, &generated, &trans, words)
                    }?;
                    let solved = with alloc = cap { guarded(solved) };
                    liveness_squaring_steps = stats.squaring_steps;
                    for &(b, s) in &cfg_edges {
                        block_live_out.union_row_from(
                            Block(crate::low32(b)),
                            &solved[s * words..(s + 1) * words],
                        );
                    }
                } else {
                    for b in 0..nb {
                        let blk = Block(crate::low32(b));
                        if block_live_in.row_is_nonempty(blk) {
                            for &pred in preds.row(b) {
                                let pb = Block(pred);
                                if block_live_out.union_from_other(pb, &block_live_in, blk) {
                                    worklist.push(crate::wide(post_rank[pb.index()]));
                                }
                            }
                        }
                    }

                    let limit = crate::count64(nb)
                        .saturating_mul(crate::count64(cross_ol))
                        .saturating_mul(2)
                        .saturating_add(1);
                    let mut pops = 0u64;
                    while let Some(rank) = worklist.pop_min() {
                        pops += 1;
                        if pops > limit {
                            return Err(Bound::Passes { what: "liveness passes", limit });
                        }
                        let blk = Block(postorder[rank]);
                        if block_live_in.union_and_from(blk, &block_live_out, blk, &block_trans, blk) {
                            for &pred in preds.row(blk.index()) {
                                let pb = Block(pred);
                                if block_live_out.union_from_other(pb, &block_live_in, blk) {
                                    worklist.push(crate::wide(post_rank[pb.index()]));
                                }
                            }
                        }
                    }
                }
                drop(block_trans);
                drop(block_live_in);
                live.block_live_out = block_live_out;
                block_preds = Some(preds);
            }
            drop(cross_to_ol);

            // Second backward liveness pass for drop-only uses: a local is drop-live along paths
            // reaching `StmtKind::Drop(p)` ONLY where the local may be initialized (RFC 2094,
            // "liveness"), so a conditional move in one branch of an `if`/`else` does not leak
            // drop-liveness back from the join block's `Drop(p)`. Solved at block grain over only
            // the locals that both appear in a reachable `Drop` and carry a drop-live origin.
            let split_drop = !flow.local_no_drop_origins.is_empty();
            for &(l, origin) in &flow.local_origins {
                if !split_drop || flow.local_no_drop_origins.binary_search(&(l, origin)).is_err() {
                    has_drop_origin[l.index()] = 1;
                }
            }

            let mut dl_count = 0u32;
            let mut drop_uses: ScratchVec<(Stmt, u32), A> = ScratchVec::new_in(alloc);
            for s in 0..n {
                let stmt = Stmt(crate::low32(s));
                if let StmtKind::Drop(p) = flow.stmt(stmt).kind {
                    if let Some(l) = drop_local(flow, &init.out_targets, stmt, p)
                        .filter(|l| has_drop_origin[l.index()] != 0 && init.drop_may_run(flow, stmt, p))
                    {
                        let dli = if local_to_dl[l.index()] == u32::MAX {
                            let idx = dl_count;
                            local_to_dl[l.index()] = idx;
                            dl_count += 1;
                            idx
                        } else {
                            local_to_dl[l.index()]
                        };
                        drop_uses.push((stmt, dli));
                    }
                }
            }
            let local_to_dl: &[u32] = local_to_dl;
            let dl = crate::wide(dl_count);

            if dl > 0 {
                let mut dl_orig_pairs: ScratchVec<(usize, u32), A> = ScratchVec::new_in(alloc);
                for &(l, origin) in &flow.local_origins {
                    let dli = local_to_dl[l.index()];
                    if dli != u32::MAX
                        && (!split_drop
                            || flow.local_no_drop_origins.binary_search(&(l, origin)).is_err())
                    {
                        dl_orig_pairs.push((origin.index(), dli));
                    }
                }
                live.dl_by_origin = Csr::from_iter(o, dl_orig_pairs.iter().copied(), alloc);
                drop(dl_orig_pairs);

                let preds = match block_preds {
                    Some(preds) => preds,
                    None => build_block_preds(flow, nb, alloc)?,
                };

                let mut block_d_in = BlockBits::new_in(flow, dl, alloc);
                let mut block_d_out = BlockBits::new_in(flow, dl, alloc);
                let mut block_drop_trans = BlockBits::new_ones_in(flow, dl, alloc);
                let mut block_mi_out = BlockBits::new_in(flow, dl, alloc);

                let mut dl_places: ScratchVec<u32, A> = ScratchVec::new_in(alloc);
                for (qi, pr) in flow.places.iter().enumerate() {
                    if local_to_dl[pr.local.index()] != u32::MAX {
                        dl_places.push(crate::low32(qi));
                    }
                }
                let pw = crate::bits::words_for(flow.places.len());
                let mut cur_init = ScratchVec::with_capacity_in(pw, alloc);
                cur_init.resize(pw, 0u64);
                let mut init_count = ScratchVec::with_capacity_in(dl, alloc);
                init_count.resize(dl, 0u32);
                let dlw = block_d_in.words();
                let mut mi_row = ScratchVec::with_capacity_in(dlw, alloc);
                mi_row.resize(dlw, 0u64);
                let mut cur_trans = ScratchVec::with_capacity_in(dlw, alloc);
                cur_trans.resize(dlw, 0u64);
                let last_dl_mask = if dl % 64 == 0 { u64::MAX } else { (1u64 << (dl % 64)) - 1 };

                // Summarize each reached block's drop-liveness transfer in one forward walk:
                // `d_in(b) = block_drop_gen(b) | (d_out(b) & block_drop_trans(b))`.
                // Word-parallel `cur_trans &= mi_row` runs 64 drop-locals per CPU instruction and
                // commits once per block, avoiding sparse `BlockBits` churn inside the stmt loop.
                for b in 0..nb {
                    if !init.reached[b] {
                        continue;
                    }
                    let range = flow.blocks[b];
                    if range.end <= range.start {
                        continue;
                    }
                    let blk = Block(crate::low32(b));
                    cur_trans.fill(u64::MAX);
                    if let Some(last) = cur_trans.last_mut() {
                        *last = last_dl_mask;
                    }
                    init_tracked_block(
                        flow,
                        &init,
                        blk,
                        local_to_dl,
                        &dl_places,
                        &mut cur_init,
                        &mut init_count,
                        &mut mi_row,
                    );
                    let mut du = drop_uses.partition_point(|&(ds, _)| ds.0 < range.start);
                    for s in range.start..range.end {
                        let stmt = Stmt(s);
                        while du < drop_uses.len() && drop_uses[du].0 == stmt {
                            let dli = crate::wide(drop_uses[du].1);
                            du += 1;
                            if bits::test(&cur_trans, dli) {
                                block_d_in.set(blk, dli);
                            }
                        }
                        if let Some(d) = stmt_def(flow, stmt) {
                            let dli = local_to_dl[d.index()];
                            if dli != u32::MAX {
                                bits::put(&mut cur_trans, crate::wide(dli), false);
                            }
                        }
                        for (t, &m) in cur_trans.iter_mut().zip(mi_row.iter()) {
                            *t &= m;
                        }
                        step_tracked_init(
                            flow,
                            &init,
                            stmt,
                            local_to_dl,
                            &mut cur_init,
                            &mut init_count,
                            &mut mi_row,
                            |_| {},
                        );
                        if s + 1 < range.end {
                            for (t, &m) in cur_trans.iter_mut().zip(mi_row.iter()) {
                                *t &= m;
                            }
                        }
                    }
                    block_drop_trans.write_row_from(blk, &cur_trans);
                    block_mi_out.write_row_from(blk, &mi_row);
                }

                // Seed backward worklist from blocks whose `block_d_in` has any upward-exposed drop.
                for b in 0..nb {
                    let blk = Block(crate::low32(b));
                    if !init.reached[b] || !block_d_in.row_is_nonempty(blk) {
                        continue;
                    }
                    for &pred in preds.row(b) {
                        let pb = Block(pred);
                        if block_d_out.union_and_from(pb, &block_d_in, blk, &block_mi_out, pb) {
                            worklist.push(crate::wide(post_rank[pb.index()]));
                        }
                    }
                }
                let dlimit = crate::count64(nb)
                    .saturating_mul(crate::count64(dl))
                    .saturating_mul(2)
                    .saturating_add(1);
                let mut dpops = 0u64;
                while let Some(rank) = worklist.pop_min() {
                    dpops += 1;
                    if dpops > dlimit {
                        return Err(Bound::Passes { what: "drop liveness passes", limit: dlimit });
                    }
                    let blk = Block(postorder[rank]);
                    if block_d_in.union_and_from(blk, &block_d_out, blk, &block_drop_trans, blk) {
                        for &pred in preds.row(blk.index()) {
                            let pb = Block(pred);
                            if block_d_out.union_and_from(pb, &block_d_in, blk, &block_mi_out, pb) {
                                worklist.push(crate::wide(post_rank[pb.index()]));
                            }
                        }
                    }
                }
                drop(block_mi_out);
                drop(block_d_in);

                // Compress constant-true blocks (`block_d_out & block_drop_trans`) into `block_d_const`.
                let mut dl_to_cross = ScratchVec::with_capacity_in(dl, alloc);
                dl_to_cross.resize(dl, u32::MAX);
                let mut cross_to_dl = ScratchVec::new_in(alloc);
                for b in 0..nb {
                    if !init.reached[b] {
                        continue;
                    }
                    let blk = Block(crate::low32(b));
                    block_d_out.for_each_and_word(blk, &block_drop_trans, blk, |w, mut c| {
                        let base = w * 64;
                        while c != 0 {
                            let dli = base + usize::try_from(c.trailing_zeros()).unwrap_or(0);
                            c &= c - 1;
                            if dl_to_cross[dli] == u32::MAX {
                                dl_to_cross[dli] = crate::low32(cross_to_dl.len());
                                cross_to_dl.push(crate::low32(dli));
                            }
                        }
                    });
                }
                let cross_dl = cross_to_dl.len();
                if cross_dl > 0 {
                    let mut block_d_const = BlockBits::new_in(flow, cross_dl, alloc);
                    for b in 0..nb {
                        if !init.reached[b] {
                            continue;
                        }
                        let blk = Block(crate::low32(b));
                        block_d_out.for_each_and_word(blk, &block_drop_trans, blk, |w, mut c| {
                            let base = w * 64;
                            while c != 0 {
                                let dli = base + usize::try_from(c.trailing_zeros()).unwrap_or(0);
                                c &= c - 1;
                                block_d_const.set(blk, crate::wide(dl_to_cross[dli]));
                            }
                        });
                    }
                    live.block_d_const = block_d_const;
                }
                live.dl_to_cross = dl_to_cross;
                drop(cross_to_dl);

                // Record compact half-open `Point` intervals only for `(block, dl)` pairs whose
                // drop-liveness varies within the block (either `d_out && !drop_trans`, or a
                // reachable `Drop` in the block while not `block_d_const`).
                //
                // Event-driven per-`dli` emission (`O(len + |case3_dls| + events)` instead of
                // `O(len * |case3_dls|)`): each `dli` evolves independently, so zero-event spans
                // between its own `(mi_flip | stmt_def | drop_use)` statements collapse in `O(1)`.
                const EV_FLIP: u8 = 1;
                const EV_DEF: u8 = 2;
                const EV_DROP: u8 = 4;
                let mut raw_intervals: ScratchVec<(u32, u32, u32), A> = ScratchVec::new_in(alloc);
                let mut case3_mask = ScratchVec::with_capacity_in(dlw, alloc);
                case3_mask.resize(dlw, 0u64);
                let mut case3_dls: ScratchVec<u32, A> = ScratchVec::new_in(alloc);
                let mut block_events: ScratchVec<(u32, u32, u8), A> = ScratchVec::new_in(alloc);
                let mut cur_out = ScratchVec::with_capacity_in(dlw, alloc);
                cur_out.resize(dlw, 0u64);

                for b in 0..nb {
                    if !init.reached[b] {
                        continue;
                    }
                    let range = flow.blocks[b];
                    if range.end <= range.start {
                        continue;
                    }
                    let blk = Block(crate::low32(b));
                    case3_mask.fill(0);
                    let mut any_case3 = false;
                    block_d_out.for_each_and_not_word(blk, &block_drop_trans, blk, |w, m| {
                        case3_mask[w] = m;
                        any_case3 = true;
                    });
                    let du_start = drop_uses.partition_point(|&(ds, _)| ds.0 < range.start);
                    let mut du_end = du_start;
                    while du_end < drop_uses.len() && drop_uses[du_end].0.0 < range.end {
                        let dli = crate::wide(drop_uses[du_end].1);
                        if !(block_d_out.get(blk, dli) && block_drop_trans.get(blk, dli)) {
                            bits::put(&mut case3_mask, dli, true);
                            any_case3 = true;
                        }
                        du_end += 1;
                    }
                    if !any_case3 {
                        continue;
                    }
                    case3_dls.clear();
                    for w in 0..dlw {
                        let mut m = case3_mask[w];
                        let base = w * 64;
                        while m != 0 {
                            let dli = base + usize::try_from(m.trailing_zeros()).unwrap_or(0);
                            m &= m - 1;
                            case3_dls.push(crate::low32(dli));
                        }
                    }

                    let len = range.end - range.start;
                    block_events.clear();
                    init_tracked_block(
                        flow,
                        &init,
                        blk,
                        local_to_dl,
                        &dl_places,
                        &mut cur_init,
                        &mut init_count,
                        &mut mi_row,
                    );
                    for i in 0..len {
                        let stmt = Stmt(range.start + i);
                        if let Some(d) = stmt_def(flow, stmt) {
                            let dli = local_to_dl[d.index()];
                            if dli != u32::MAX && bits::test(&case3_mask, crate::wide(dli)) {
                                block_events.push((dli, i, EV_DEF));
                            }
                        }
                        step_tracked_init(
                            flow,
                            &init,
                            stmt,
                            local_to_dl,
                            &mut cur_init,
                            &mut init_count,
                            &mut mi_row,
                            |dli| {
                                if bits::test(&case3_mask, crate::wide(dli)) {
                                    block_events.push((dli, i, EV_FLIP));
                                }
                            },
                        );
                    }
                    for &(ds, dli) in &drop_uses[du_start..du_end] {
                        if bits::test(&case3_mask, crate::wide(dli)) {
                            block_events.push((dli, ds.0 - range.start, EV_DROP));
                        }
                    }
                    block_events.sort_unstable_by_key(|&(dli, idx, _)| (dli, idx));

                    block_d_out.copy_row_into(blk, &mut cur_out);
                    let mut ev_cursor = 0usize;
                    let b_start_pt = range.start * 2;
                    for &dli in &case3_dls {
                        while ev_cursor < block_events.len() && block_events[ev_cursor].0 < dli {
                            ev_cursor += 1;
                        }
                        let ev_lo = ev_cursor;
                        while ev_cursor < block_events.len() && block_events[ev_cursor].0 == dli {
                            ev_cursor += 1;
                        }
                        let ev_hi = ev_cursor;

                        let d = crate::wide(dli);
                        let mut out_bit = bits::test(&cur_out, d);
                        let mut mi = bits::test(&mi_row, d);
                        let mut open_hi = u32::MAX;

                        let close_quiet_span = |lo_i: u32,
                                                hi_excl: u32,
                                                out_bit: &mut bool,
                                                mi: bool,
                                                open_hi: &mut u32,
                                                raw: &mut ScratchVec<(u32, u32, u32), A>| {
                            if lo_i >= hi_excl {
                                return;
                            }
                            let hi_i = hi_excl - 1;
                            let p_start = (range.start + hi_i) * 2;
                            let p_mid = p_start + 1;
                            if !*out_bit {
                                if *open_hi != u32::MAX {
                                    raw.push((dli, p_mid + 1, *open_hi));
                                    *open_hi = u32::MAX;
                                }
                            } else if mi {
                                if *open_hi == u32::MAX {
                                    *open_hi = p_mid + 1;
                                }
                            } else {
                                if *open_hi == u32::MAX {
                                    *open_hi = p_mid + 1;
                                }
                                raw.push((dli, p_start + 1, *open_hi));
                                *open_hi = u32::MAX;
                                *out_bit = false;
                            }
                        };

                        let mut k = ev_hi;
                        let mut hi_excl = len;
                        while k > ev_lo {
                            let ev_i = block_events[k - 1].1;
                            let mut flip_parity = false;
                            let mut has_def = false;
                            let mut has_drop = false;
                            while k > ev_lo && block_events[k - 1].1 == ev_i {
                                k -= 1;
                                let flags = block_events[k].2;
                                if (flags & EV_FLIP) != 0 {
                                    flip_parity = !flip_parity;
                                }
                                if (flags & EV_DEF) != 0 {
                                    has_def = true;
                                }
                                if (flags & EV_DROP) != 0 {
                                    has_drop = true;
                                }
                            }
                            close_quiet_span(ev_i + 1, hi_excl, &mut out_bit, mi, &mut open_hi, &mut raw_intervals);
                            if flip_parity {
                                mi = !mi;
                            }
                            let in_bit = (out_bit && !has_def && mi) || has_drop;
                            let mid_bit = in_bit || out_bit;
                            let p_start = (range.start + ev_i) * 2;
                            let p_mid = p_start + 1;
                            if mid_bit {
                                if open_hi == u32::MAX {
                                    open_hi = p_mid + 1;
                                }
                            } else if open_hi != u32::MAX {
                                raw_intervals.push((dli, p_mid + 1, open_hi));
                                open_hi = u32::MAX;
                            }
                            if in_bit {
                                if open_hi == u32::MAX {
                                    open_hi = p_start + 1;
                                }
                            } else if open_hi != u32::MAX {
                                raw_intervals.push((dli, p_start + 1, open_hi));
                                open_hi = u32::MAX;
                            }
                            out_bit = in_bit && mi;
                            hi_excl = ev_i;
                        }
                        close_quiet_span(0, hi_excl, &mut out_bit, mi, &mut open_hi, &mut raw_intervals);
                        if open_hi != u32::MAX {
                            raw_intervals.push((dli, b_start_pt, open_hi));
                        }
                    }
                }
                if !raw_intervals.is_empty() {
                    raw_intervals.sort_unstable();
                    // `Csr::from_iter` fills each row backwards, so iterate in reverse to keep
                    // every `dl`'s disjoint intervals strictly ascending by `p_lo`.
                    live.dl_intervals = Csr::from_iter(
                        dl,
                        raw_intervals.iter().rev().map(|&(d, lo, hi)| (crate::wide(d), (lo, hi))),
                        alloc,
                    );
                }
            }
        }
    }

    let mut active = ActiveFacts::empty_in(alloc);
    if has_activate && nl > 0 {
        // Compress activation tracking to only loans that actually appear in `StmtKind::Activate`.
        let mut loan_to_al = ScratchVec::with_capacity_in(nl, alloc);
        loan_to_al.resize(nl, u32::MAX);
        let mut al_count = 0u32;
        for s in 0..n {
            if let StmtKind::Activate(l) = flow.stmt(Stmt(crate::low32(s))).kind {
                let li = l.index();
                if loan_to_al[li] == u32::MAX {
                    loan_to_al[li] = al_count;
                    al_count += 1;
                }
            }
        }
        let al = crate::wide(al_count);
        if al > 0 {
            let activation_event = |s: Stmt| {
                let (loan, active) = match flow.stmt(s).kind {
                    StmtKind::Activate(l) => (l, true),
                    StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } => (loan, false),
                    StmtKind::Assign { value: Value::Use(_) | Value::Aggregate(_), .. }
                    | StmtKind::Call { .. } | StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
                    | StmtKind::Drop(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
                    | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable
                    | StmtKind::Suspend { .. } => return None,
                };
                let ai = loan_to_al[loan.index()];
                (ai != u32::MAX).then_some((crate::wide(ai), active))
            };
            let mut ev_off = ScratchVec::with_capacity_in(al + 1, alloc);
            ev_off.resize(al + 1, 0usize);
            for s in 0..n {
                if let Some((ai, _)) = activation_event(Stmt(crate::low32(s))) {
                    ev_off[ai] += 1;
                }
            }
            let mut total_ev = 0usize;
            for c in ev_off[..al].iter_mut() {
                total_ev += *c;
                *c = total_ev;
            }
            ev_off[al] = total_ev;
            let mut ev_entries = ScratchVec::with_capacity_in(total_ev, alloc);
            ev_entries.resize(total_ev, 0u32);
            for s in (0..n).rev() {
                let su = crate::low32(s);
                if let Some((ai, active)) = activation_event(Stmt(su)) {
                    ev_off[ai] -= 1;
                    ev_entries[ev_off[ai]] = if active { su | EVENT_FLAG } else { su };
                }
            }
            let events = Csr { offsets: ev_off, entries: ev_entries };

            let mut block_active = BlockBits::new_in(flow, al, alloc);
            let mut reached = ScratchVec::with_capacity_in(nb, alloc);
            reached.resize(nb, false);
            reached[eb] = true;
            if square {
                let words = block_active.words();
                let mut pending = ScratchVec::new_in(alloc);
                pending.push(Block(crate::low32(eb)));
                while let Some(blk) = pending.pop() {
                    flow.for_each_block_succ(blk, |next| {
                        if !reached[next.index()] {
                            reached[next.index()] = true;
                            pending.push(next);
                        }
                    });
                }

                // Solve for block exits using predecessor edges. Unreachable block generators
                // must stay zero because the ordinary activation solver starts at entry.
                let cells = nb.checked_mul(words)
                    .filter(|&n| n <= usize::MAX / 2 / core::mem::size_of::<u64>())
                    .ok_or(Bound::InvalidFlow { table: "activation squaring matrix" })?;
                let mut generated = ScratchVec::from_elem_in(0, cells, alloc);
                let mut trans = ScratchVec::from_elem_in(u64::MAX, cells, alloc);
                for ai in 0..al {
                    for &event in events.row(ai) {
                        let b = flow.stmt_block[crate::wide(event & EVENT_STMT_MASK)].index();
                        if reached[b] {
                            let word = b * words + ai / 64;
                            let mask = 1u64 << (ai % 64);
                            trans[word] &= !mask;
                            generated[word] &= !mask;
                            if event & EVENT_FLAG != 0 {
                                generated[word] |= mask;
                            }
                        }
                    }
                }
                let mut dependencies = ScratchVec::new_in(alloc);
                dependencies.extend(cfg_edges.iter().filter_map(|&(b, s)| {
                    reached[b].then_some((s, b))
                }));
                let (solved, stats) = with alloc = cap {
                    solve_gen_kill_squaring(nb, &dependencies, &generated, &trans, words)
                }?;
                let solved = with alloc = cap { guarded(solved) };
                activation_squaring_steps = stats.squaring_steps;
                for &(s, b) in &dependencies {
                    block_active.union_row_from(
                        Block(crate::low32(s)),
                        &solved[b * words..(b + 1) * words],
                    );
                }
            } else {
                let mut scratch = ScratchVec::with_capacity_in(block_active.words(), alloc);
                scratch.resize(block_active.words(), 0u64);
                // Reuse the now-empty `worklist` in forward block RPO (`(nb - 1) - post_rank`).
                worklist.push(nb - 1 - crate::wide(post_rank[eb]));
                let limit = crate::count64(nb)
                    .saturating_mul(crate::count64(al))
                    .saturating_add(crate::count64(nb))
                    .saturating_add(1);
                let mut pops = 0u64;
                while let Some(rpo_r) = worklist.pop_min() {
                    pops += 1;
                    if pops > limit {
                        return Err(Bound::Passes { what: "activation passes", limit });
                    }
                    let blk = Block(postorder[nb - 1 - rpo_r]);
                    let range = flow.blocks[blk.index()];
                    scratch.fill(0);
                    block_active.copy_row_into(blk, &mut scratch);
                    for s in range.start..range.end {
                        if let Some((ai, active)) = activation_event(Stmt(s)) {
                            bits::put(&mut scratch, ai, active);
                        }
                    }
                    flow.for_each_block_succ(blk, |tb| {
                        let t = tb.index();
                        let first = !reached[t];
                        if first {
                            reached[t] = true;
                        }
                        let grew = block_active.union_row_from(tb, &scratch);
                        if first || grew {
                            worklist.push(nb - 1 - crate::wide(post_rank[t]));
                        }
                    });
                }
            }
            active = ActiveFacts { loan_to_al, reached, block_active, events };
        }
    }
    Ok(Facts { statements: n, live, active, liveness_squaring_steps, activation_squaring_steps, init })
}

#[cfg(test)]
#[test]
fn out_initialized_guard_keeps_a_borrow_live_until_drop() {
    let alloc = crate::test_alloc();
    let span = Span { lo: 0, hi: 1 };
    let mut b = crate::flow::FlowBuilder::new_in(5, 1, alloc);
    let (x, guard, out, reference) = (Place(1), Place(2), Place(3), Place(4));
    let held = b.origin(false);
    let output = b.origin(false);
    b.mentions(2, held);
    b.mentions(3, output);
    b.mentions(4, held);
    let entry = b.block();
    b.start(entry);
    b.borrow(out, BorrowKind::Out, guard, output, span);
    let loan = b.borrow(reference, BorrowKind::Shared, x, held, span);
    b.call(&[Operand::Move(out), Operand::Move(reference)], Place(0), span);
    let write = b.assign(x, Operand::Const, span);
    b.stmt(StmtKind::Drop(guard), span);
    b.ret(span);
    let flow = crate::must_ok(b.finish(), "terminated block");
    let record = crate::must_ok(crate::check(&flow, alloc), "borrow analysis");
    assert!(record.moves.is_empty());
    assert!(record.borrows.iter().any(|finding| matches!(
        *finding,
        BorrowFinding::Invalidated { at, loan: borrowed, .. }
            if at == Point::start(write) && borrowed == loan
    )));
}

#[cfg(test)]
#[test]
fn cyclic_facts_match_worklist_at_every_point() {
    use crate::flow::FlowBuilder;

    let alloc = crate::test_alloc();
    let span = Span { lo: 0, hi: 1 };
    let mut builder = FlowBuilder::new_in(3, 1, alloc);
    let issued = builder.origin(false);
    let alias = builder.origin(false);
    let bridge = builder.origin(false);
    builder.mentions(2, alias);
    let entry = builder.block();
    let header = builder.block();
    let reserve = builder.block();
    let activate = builder.block();
    let use_block = builder.block();
    let detached = builder.block();

    builder.start(entry);
    let enter = builder.goto(header, span);
    builder.start(header);
    let loop_head = builder.goto(reserve, span);
    builder.start(reserve);
    let loan = builder.borrow(Place(2), BorrowKind::TwoPhase, Place(1), issued, span);
    builder.subset(issued, bridge);
    builder.subset(bridge, alias);
    builder.subset(alias, issued);
    let after_reservation = builder.goto(activate, span);
    builder.start(activate);
    builder.stmt(StmtKind::Activate(loan), span);
    builder.goto(use_block, span);
    builder.start(use_block);
    builder.assign(Place(1), Operand::Const, span);
    let use_stmt = builder.call(&[Operand::Copy(Place(2))], Place(0), span);
    builder.goto(header, span);
    builder.start(detached);
    let detached_activate = builder.stmt(StmtKind::Activate(loan), span);
    builder.goto(header, span);
    let flow = crate::must_ok(builder.finish(), "terminated blocks");

    let clean = crate::must_ok(facts(&flow, alloc), "cyclic facts");
    // Keep unplanted init data and use a non-clean dispatch to select both worklists.
    let init = crate::must_ok(crate::moves::inits(&flow, Plant::None, alloc), "unplanted initialization");
    let reference = crate::must_ok(facts_with_inits(&flow, init, Plant::KnownIgnored, alloc), "worklist facts");
    let (live_steps, active_steps) = clean.squaring_steps();
    assert!(live_steps > 0 && active_steps > 0, "liveness={live_steps}, activation={active_steps}");
    assert_eq!(reference.squaring_steps(), (0, 0));
    for s in 0..flow.stmts.len() {
        let stmt = Stmt(crate::low32(s));
        assert_eq!(clean.is_active(&flow, stmt, loan), reference.is_active(&flow, stmt, loan));
        for point in [Point::start(stmt), Point::mid(stmt)] {
            for origin in [issued, alias, bridge] {
                assert_eq!(
                    clean.is_live(&flow, point, origin),
                    reference.is_live(&flow, point, origin),
                    "point {point:?}, origin {origin:?}",
                );
            }
        }
    }
    assert!(!clean.is_active(&flow, enter, loan));
    assert!(clean.is_active(&flow, loop_head, loan));
    assert!(!clean.is_active(&flow, after_reservation, loan));
    assert!(clean.is_active(&flow, use_stmt, loan));
    assert!(!clean.is_active(&flow, detached_activate, loan));
    assert!(clean.is_live(&flow, Point::start(after_reservation), alias));
    assert!(!clean.is_live(&flow, Point::start(loop_head), alias));

    let mut subset_steps = 0;
    let actual = tier_one_with_squaring_steps(&flow, &clean, Plant::None, alloc, &mut subset_steps);
    assert!(subset_steps > 0, "subset closure steps={subset_steps}");
    let expected = tier_one(&flow, &reference, Plant::KnownIgnored, alloc);
    assert_eq!(actual, expected);
    assert_eq!(actual, Ok(TierOne::Refused));
}

/// Statement `s` invalidates loan `l` at its Start.
pub fn invalidated<A: Allocator>(flow: &Flow<A>, facts: &Facts<A>, s: Stmt, l: Loan) -> bool {
    if s.index() >= flow.stmts.len() || l.index() >= flow.loans.len() {
        return true;
    }
    let activated = facts.is_active(flow, s, l);
    let mut hit = false;
    for_each_access(flow, s, |a| hit |= conflicts(flow, l, a, activated));
    hit
}

/// A borrow finding: what, where, and the statement's item-relative range.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum BorrowFinding {
    /// `errors(L, P)`: a live loan is invalidated. `returned`: an origin of the return place
    /// (local 0) holds the loan at some point, so the value returned borrows what ends (a
    /// returned reference must outlive the call; rustc words it E0515, "cannot return
    /// reference to local variable").
    Invalidated { at: Point, loan: Loan, span: Span, returned: bool },
    /// `subset_errors`: two placeholders related without the signature saying so.
    UnprovenOutlives { at: Point, from: Origin, into: Origin, span: Span },
}

impl BorrowFinding {
    pub fn at(&self) -> Point {
        match *self {
            BorrowFinding::Invalidated { at, .. } | BorrowFinding::UnprovenOutlives { at, .. } => at,
        }
    }
}

/// The three parts of an `Invalidated` finding a reader needs (rule 19; rustc's E0502/E0505/
/// E0597 say the same three): the borrow (its place and the statement that took it), the
/// conflicting action (the finding's own statement, `at`), and the later use that keeps the
/// loan live there. One row per `Invalidated` finding, sorted by `(at, loan)` as the findings
/// are: a column of the body's record beside `borrows` (rule 81).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LoanParts {
    pub at: Point,
    pub loan: Loan,
    /// The borrowed place (`LoanRow::place`).
    pub place: Place,
    /// The item-relative range of the statement that took the borrow (`LoanRow::at`).
    pub issued: Span,
    pub kept: Kept,
}

/// What keeps a loan live where it is invalidated.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kept {
    /// A statement at or after the conflict uses a local whose type mentions an origin that
    /// holds the loan and is live there, reached with no redefinition of that local between:
    /// the nearest such statement (fewest edges, then lowest index). rustc: "borrow later used
    /// here".
    Use { stmt: Stmt, local: Local, span: Span },
    /// No local's use keeps it: a lifetime of the signature holds it, live at every point (the
    /// borrow must outlive the call).
    Signature { origin: Origin },
    /// Neither was found: liveness said an origin holding the loan is live at the conflict, so
    /// one of the two must exist. Named, never dropped: the note says the invariant broke.
    Unfound,
}

/// Active borrow state of a lexical local at `Point::start(s)`, for contextual `DropWith<C>`
/// unique-binding resolution.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LocalBorrowState {
    /// No active loan overlaps `local` at `s`.
    Unborrowed,
    /// At least one active shared loan overlaps `local` at `s` (and no active mutable loan).
    SharedBorrowed,
    /// At least one active exclusive (`Mut` or activated `TwoPhase`) loan overlaps `local` at `s`.
    MutablyBorrowed,
}

/// One index per DropWith flow. Origin reachability and CFG reachability
/// run consecutively, so they can share a queue and generation marks.
pub struct LocalBorrowQueries<'f, A: Allocator> {
    flow: Option<&'f Flow<A>>,
    by_local: Csr<Loan, A>,
    subsets: Csr<(Stmt, Origin), A>,
    walk: LinearGuard<WalkStorage<A>, fn(WalkStorage<A>)>,
    generation: u32,
}

type WalkStorage<A> = (Soa<(u32, u32)>, A);

impl<'f, A: Allocator + Copy> LocalBorrowQueries<'f, A> {
    /// Index the immutable flow once. Repeated edges need no sorting or
    /// deduplication because the walk only queues an unseen vertex.
    pub fn new(flow: &'f Flow<A>, alloc: A) -> Self {
        let (flow, by_local, subsets, len) = match flow.validate() {
            Ok(()) => {
                let by_local = Csr::from_iter(crate::wide(flow.locals), flow.loans.iter().enumerate().map(|(i, row)| {
                    (flow.place(row.place).local.index(), Loan(crate::low32(i)))
                }), alloc);
                let subsets = Csr::from_iter(crate::wide(flow.origins),
                    flow.subsets.iter().map(|&(at, a, b)| (a.index(), (at, b))), alloc);
                (Some(flow), by_local, subsets, flow.stmts.len().max(crate::wide(flow.origins)))
            }
            Err(_) => (None, Csr::empty_in(alloc), Csr::empty_in(alloc), 0),
        };
        let erased = Erased::new(alloc);
        let storage = with alloc = erased.handle() { Soa::from_elem((0u32, 0u32), len) };
        let release: fn(WalkStorage<A>) = |(storage, alloc)| {
            storage.drop_with(Erased::new(alloc).handle());
        };
        let walk = LinearGuard::new((storage, alloc), release);
        Self { flow, by_local, subsets, walk, generation: 0 }
    }

    /// A loan must both reach a live origin and reach the statement without
    /// being killed. Neither walk allocates or retains answers across points.
    pub fn local_borrow_state(&mut self, facts: &Facts<A>, s: Stmt, local: Local) -> LocalBorrowState {
        // A malformed query cannot establish unique access for a DropWith binding.
        let Some(flow) = self.flow else { return LocalBorrowState::MutablyBorrowed };
        if s.index() >= flow.stmts.len() || local.0 >= flow.locals || facts.statements != flow.stmts.len() {
            return LocalBorrowState::MutablyBorrowed;
        }
        let at = Point::start(s);
        let mut state = LocalBorrowState::Unborrowed;
        let (seen, queue) = self.walk.0.columns_mut();
        for &loan in self.by_local.row(local.index()) {
            let row = flow.loan(loan);
            let loan_state = match row.kind {
                BorrowKind::Mut | BorrowKind::Out => LocalBorrowState::MutablyBorrowed,
                BorrowKind::TwoPhase if facts.is_active(flow, s, loan) => LocalBorrowState::MutablyBorrowed,
                BorrowKind::Shared | BorrowKind::TwoPhase => LocalBorrowState::SharedBorrowed,
                BorrowKind::Shallow => continue,
            };
            if loan_state <= state {
                continue;
            }
            // Start precedes issuance at Mid, but an earlier iteration can
            // carry this very loan back to Start. The successor walk below
            // already requires at least one edge.
            if !facts.same_reachability(flow, row.at, s) {
                continue;
            }
            if !facts.is_live(flow, at, row.origin) {
                let outgoing = self.subsets.row(row.origin.index());
                if outgoing.is_empty() {
                    continue;
                }
                let mut walk = Walk::new(seen, queue, &mut self.generation);
                for &(site, next) in outgoing {
                    if facts.same_reachability(flow, site, s) {
                        walk.push(next.0);
                    }
                }
                let mut live = false;
                while let Some(i) = walk.pop() {
                    let origin = Origin(i);
                    if facts.is_live(flow, at, origin) {
                        live = true;
                        break;
                    }
                    for &(site, next) in self.subsets.row(origin.index()) {
                        if facts.same_reachability(flow, site, s) {
                            walk.push(next.0);
                        }
                    }
                }
                if !live {
                    continue;
                }
            }
            let mut walk = Walk::new(seen, queue, &mut self.generation);
            flow.for_each_succ(row.at, |next| walk.push(next.0));
            let mut active = false;
            while let Some(i) = walk.pop() {
                let cur = Stmt(i);
                if cur == s {
                    active = true;
                    break;
                }
                if !kills(flow, cur, loan) {
                    flow.for_each_succ(cur, |next| walk.push(next.0));
                }
            }
            if active {
                state = loan_state;
                if state == LocalBorrowState::MutablyBorrowed {
                    break;
                }
            }
        }
        state
    }
}

/// Enqueue each vertex at most once, including on cyclic subset graphs and loop backedges.
struct Walk<'a> {
    seen: &'a mut [u32],
    queue: &'a mut [u32],
    generation: u32,
    head: usize,
    tail: usize,
}

impl<'a> Walk<'a> {
    fn new(seen: &'a mut [u32], queue: &'a mut [u32], generation: &mut u32) -> Self {
        if *generation == u32::MAX {
            seen.fill(0);
            *generation = 0;
        }
        *generation += 1;
        Self { seen, queue, generation: *generation, head: 0, tail: 0 }
    }

    fn push(&mut self, next: u32) {
        let mark = &mut self.seen[crate::wide(next)];
        if *mark != self.generation {
            *mark = self.generation;
            self.queue[self.tail] = next;
            self.tail += 1;
        }
    }

    fn pop(&mut self) -> Option<u32> {
        if self.head == self.tail {
            return None;
        }
        let cur = self.queue[self.head];
        self.head += 1;
        Some(cur)
    }
}

/// The parts of each `Invalidated` finding in `borrows`, in their order ([`LoanParts`]).
///
/// Which origins hold the loan at the conflict is the solver's point-sensitive answer, which
/// the two tiers compute in different forms (dense rows, closed components); the holders here
/// are taken location-insensitively instead (every origin the loan's own reaches over the
/// subset relation at any point, intersected with the origins live at the conflict), from the
/// flow and facts alone, so both tiers' findings get equal parts. The superset can name the
/// nearer use of a second holder; it never misses the true one, which is among them. Work: per
/// finding, one sort of the subset edges' endpoints and one forward walk of the statements per
/// holding local: findings are few, and nothing is computed for a body without one.
pub fn loan_parts<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    borrows: &[BorrowFinding],
    alloc: A,
) -> Vec<LoanParts, A> {
    // Diagnostic enrichment only. Keep the original findings intact when foreign
    // IDs cannot be resolved to places or spans in this body.
    if flow.validate().is_err() || facts.statements != flow.stmts.len()
        || borrows.iter().any(|finding| match finding {
            BorrowFinding::Invalidated { at, loan, .. } => {
                at.stmt().index() >= flow.stmts.len() || loan.index() >= flow.loans.len()
            }
            BorrowFinding::UnprovenOutlives { .. } => false,
        })
    {
        return Vec::new_in(alloc);
    }
    loan_parts_validated(flow, facts, borrows, alloc)
}

pub(crate) fn loan_parts_validated<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    borrows: &[BorrowFinding],
    alloc: A,
) -> Vec<LoanParts, A> {
    let mut out = Vec::new_in(alloc);
    if !borrows.iter().any(|f| matches!(f, BorrowFinding::Invalidated { .. })) {
        return out;
    }
    let o = crate::wide(flow.origins);
    let n = flow.stmts.len();
    // The subset relation as rows by `from`, points dropped.
    let mut edges = ScratchVec::with_capacity_in(flow.subsets.len(), alloc);
    edges.extend(flow.subsets.iter().map(|&(_, a, b)| (a, b)));
    edges.sort_unstable();
    edges.dedup();
    let mut holds = ScratchVec::with_capacity_in(o, alloc);
    let mut stack = ScratchVec::new_in(alloc);
    let mut seen = ScratchVec::with_capacity_in(crate::wide(flow.locals), alloc);
    let mut dist = ScratchVec::with_capacity_in(n, alloc);
    let mut queue = ScratchVec::new_in(alloc);
    for f in borrows {
        let BorrowFinding::Invalidated { at, loan, .. } = *f else { continue };
        let row = flow.loan(loan);
        holds.clear();
        holds.resize(o, false);
        holds[row.origin.index()] = true;
        stack.clear();
        stack.push(row.origin);
        while let Some(x) = stack.pop() {
            let from = edges.partition_point(|&(a, _)| a < x);
            for &(a, b) in &edges[from..] {
                if a != x {
                    break;
                }
                if !holds[b.index()] {
                    holds[b.index()] = true;
                    stack.push(b);
                }
            }
        }
        let s = at.stmt();
        let mut best: Option<(u32, Stmt, Local)> = None;
        seen.clear();
        seen.resize(crate::wide(flow.locals), false);
        for &(local, origin) in flow.local_origins.iter() {
            if !holds[origin.index()] || !facts.is_live(flow, at, origin) || seen[local.index()] {
                continue;
            }
            seen[local.index()] = true;
            // The nearest statement from `s` on that uses `local`, along paths that do not
            // define it first (a use and a def in one statement is a use: liveness's order).
            dist.clear();
            dist.resize(n, u32::MAX);
            queue.clear();
            dist[s.index()] = 0;
            queue.push(s);
            let mut head = 0;
            while head < queue.len() {
                let t = queue[head];
                head += 1;
                let d = dist[t.index()];
                if best.map_or(false, |(bd, _, _)| d > bd) {
                    break;
                }
                let mut used = false;
                let drop_live = flow.local_no_drop_origins.binary_search(&(local, origin)).is_err()
                    && facts.init.drop_may_run(flow, s, flow.local_place(local));
                let def = uses_and_def(flow, &facts.init, t, drop_live, |l| used |= l == local);
                if used {
                    if best.map_or(true, |(bd, bs, _)| (d, t) < (bd, bs)) {
                        best = Some((d, t, local));
                    }
                    continue;
                }
                if def == Some(local) {
                    continue;
                }
                flow.for_each_succ(t, |u| {
                    if dist[u.index()] == u32::MAX {
                        dist[u.index()] = d + 1;
                        queue.push(u);
                    }
                });
            }
        }
        let kept = match best {
            Some((_, stmt, local)) => Kept::Use { stmt, local, span: flow.stmt(stmt).span },
            None => match (0..o).find(|&x| holds[x] && flow.placeholder[x]) {
                Some(x) => Kept::Signature { origin: Origin(crate::low32(x)) },
                None => Kept::Unfound,
            },
        };
        out.push(LoanParts { at, loan, place: row.place, issued: flow.stmt(row.at).span, kept });
    }
    out
}

/// Tier one's answer: it accepts, or it cannot and tier two decides.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TierOne {
    Accepted,
    Refused,
}

/// Closes `rows` over CSR outgoing edges (`from -> into`: row `into` |= row `from`) with a
/// bounded FIFO ring buffer. Bound: pops are at most `origins + origins * columns`.
#[cfg(test)]
fn close_csr<A: Allocator + Copy>(
    outgoing: &Csr<Origin, A>,
    rows: &mut Bits<A>,
    origins: usize,
    cols: usize,
    alloc: A,
) -> Result<(), Bound> {
    if origins == 0 || cols == 0 || outgoing.entries.is_empty() {
        return Ok(());
    }
    let mut queue = ScratchVec::with_capacity_in(origins, alloc);
    queue.resize(origins, Origin(0));
    let mut queued = ScratchVec::with_capacity_in(origins, alloc);
    queued.resize(origins, false);
    let (mut head, mut tail, mut len) = (0usize, 0usize, 0usize);
    for x in 0..origins {
        if !outgoing.row(x).is_empty() && rows.row(x).iter().any(|&w| w != 0) {
            queue[tail] = Origin(crate::low32(x));
            tail += 1;
            if tail == origins {
                tail = 0;
            }
            len += 1;
            queued[x] = true;
        }
    }
    let limit = crate::count64(origins + origins * cols);
    let mut pops = 0u64;
    while len > 0 {
        if pops >= limit {
            return Err(Bound::Passes { what: "tier one work list pops", limit });
        }
        let from = queue[head];
        head += 1;
        if head == origins {
            head = 0;
        }
        len -= 1;
        pops += 1;
        queued[from.index()] = false;
        for &into in outgoing.row(from.index()) {
            if rows.union_rows(into.index(), from.index()) && !queued[into.index()] {
                queued[into.index()] = true;
                queue[tail] = into;
                tail += 1;
                if tail == origins {
                    tail = 0;
                }
                len += 1;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
fn close<A: Allocator + Copy>(
    edges: &[(Origin, Origin)],
    rows: &mut Bits<A>,
    origins: usize,
    cols: usize,
    alloc: A,
) -> Result<(), Bound> {
    if origins == 0 || cols == 0 || edges.is_empty() {
        return Ok(());
    }
    let outgoing = Csr::from_iter(origins, edges.iter().map(|&(a, b)| (a.index(), b)), alloc);
    close_csr(&outgoing, rows, origins, cols, alloc)
}

fn subset_edges<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> ScratchVec<(Origin, Origin), A> {
    let mut edges = ScratchVec::with_capacity_in(flow.subsets.len(), alloc);
    edges.extend(flow.subsets.iter().map(|&(_, from, into)| (from, into)));
    edges.sort_unstable();
    edges.dedup();
    edges
}

/// Topologically removes vertices from a small subset graph. Any remainder has a cycle.
fn subset_is_cyclic<A: Allocator>(out: &Csr<Origin, A>, origins: usize) -> bool {
    let mut incoming = [0usize; 256];
    let incoming = &mut incoming[..origins];
    for &to in &out.entries {
        incoming[to.index()] += 1;
    }
    let mut ready = [0usize; 256];
    let mut tail = 0;
    for (origin, &count) in incoming.iter().enumerate() {
        if count == 0 {
            ready[tail] = origin;
            tail += 1;
        }
    }
    let mut head = 0;
    while head < tail {
        for &to in out.row(ready[head]) {
            let count = &mut incoming[to.index()];
            *count -= 1;
            if *count == 0 {
                ready[tail] = to.index();
                tail += 1;
            }
        }
        head += 1;
    }
    head < origins
}

/// The signature's known relations among placeholders, closed: row `into` holds every `from`.
///
/// The origins are re-related (flow.md section 3): what the signature states is the only thing a
/// body may assume among its placeholders, so a `subset` between two of them that this closure
/// does not hold is `UnprovenOutlives`. The two planted controls bend exactly this table.
#[cfg(test)]
fn known_closure<A: Allocator + Copy>(flow: &Flow<A>, plant: Plant, alloc: A) -> Result<Bits<A>, Bound> {
    let o = crate::wide(flow.origins);
    let mut known = Bits::new_in(o, o, alloc);
    for x in 0..o {
        known.set(x, x);
    }
    if plant == Plant::AllKnown {
        for into in 0..o {
            for from in 0..o {
                known.set(into, from);
            }
        }
    }
    if plant != Plant::KnownIgnored {
        close(&flow.known, &mut known, o, o, alloc)?;
    }
    Ok(known)
}

/// Tier one: one global subset graph, contained loans per origin closed over it, kills ignored,
/// liveness kept. Accepts only when no invalidated loan may be in an origin live there and no
/// two placeholders are related beyond the signature.
pub fn tier_one<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
) -> Result<TierOne, Bound> {
    flow.validate()?;
    if facts.statements != flow.stmts.len() {
        return Err(Bound::InvalidFlow { table: "tier one liveness" });
    }
    tier_one_with_squaring_steps(flow, facts, plant, alloc, &mut 0)
}

pub(crate) fn tier_one_with_squaring_steps<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
    squaring_steps: &mut usize,
) -> Result<TierOne, Bound> {
    *squaring_steps = 0;
    let (o, nl) = (crate::wide(flow.origins), flow.loans.len());
    if o == 0 {
        return Ok(TierOne::Accepted);
    }
    let erased = Erased::new(alloc);
    let cap = erased.handle();
    let mut outgoing: Option<Csr<Origin, A>> = None;

    if nl > 0 {
        const SHORT_SPAN_MAX: u32 = 64;
        const SHORT_REACH_MAX: usize = 16;
        // The planted control keeps each loan in the origin it was issued into only (as does an
        // empty subset table).
        if plant == Plant::TierOneUnclosed || flow.subsets.is_empty() {
            let mut long_loans: ScratchVec<(usize, Loan), A> = ScratchVec::new_in(alloc);
            for (i, row) in flow.loans.iter().enumerate() {
                let loan = Loan(crate::low32(i));
                if let Some((lo, hi)) = facts.origin_start_bounds(flow, row.origin) {
                    if lo > hi {
                        continue;
                    }
                    if hi - lo <= SHORT_SPAN_MAX {
                        let mut refused = false;
                        for s in lo..=hi {
                            let stmt = Stmt(s);
                            let p = Point::start(stmt);
                            if !facts.is_live(flow, p, row.origin) {
                                continue;
                            }
                            let act = facts.is_active(flow, stmt, loan);
                            for_each_access(flow, stmt, |a| {
                                if !refused && conflicts(flow, loan, a, act) {
                                    refused = true;
                                }
                            });
                            if refused {
                                return Ok(TierOne::Refused);
                            }
                        }
                        continue;
                    }
                }
                long_loans.push((flow.place(row.place).local.index(), loan));
            }
            if !long_loans.is_empty() {
                // Keep Tier 1 issuance-independent (consistent with the short-loan cutoff above);
                // 64-bit `mut_words` still skips all `Shared` loans on every read access in O(1) word ops.
                let loan_bits = LocalLoanBitTable::new_in(flow, &long_loans, false, alloc);
                for s in 0..flow.stmts.len() {
                    let stmt = Stmt(crate::low32(s));
                    let p = Point::start(stmt);
                    let mut refused = false;
                    for_each_access(flow, stmt, |a| {
                        if refused {
                            return;
                        }
                        let local = flow.place(a.place).local.index();
                        loan_bits.for_each_candidate(local, a.write, |_, loan| {
                            if conflicts(flow, loan, a, facts.is_active(flow, stmt, loan))
                                && facts.is_live(flow, p, flow.loan(loan).origin)
                            {
                                refused = true;
                                return false;
                            }
                            true
                        });
                    });
                    if refused {
                        return Ok(TierOne::Refused);
                    }
                }
            }
        } else {
            let edges = subset_edges(flow, alloc);
            let out = Csr::from_iter(o, edges.iter().map(|&(a, b)| (a.index(), b)), alloc);
            // Any origin that can globally reach a placeholder is live at every point; precompute
            // that set once in `O(O + E)` without allocating `O × L` matrices.
            // Single SoA slab holds `(visit_epoch, dead_at, reaches_placeholder)` for all `o` origins.
            let mut origin_state = LinearGuard::new(
                with alloc = cap { Soa::from_elem((0u64, u32::MAX, 0u8), o) },
                move |s| s.drop_with(cap),
            );
            let (visit_epoch, dead_at, reaches_placeholder) = origin_state.columns_mut();
            let mut dfs_stack = ScratchVec::new_in(alloc);
            let mut has_ph = false;
            for (i, &is_ph) in flow.placeholder.iter().enumerate() {
                if is_ph {
                    reaches_placeholder[i] = 1;
                    dfs_stack.push(Origin(crate::low32(i)));
                    has_ph = true;
                }
            }
            if has_ph {
                let inc = Csr::from_iter(o, edges.iter().map(|&(a, b)| (b.index(), a)), alloc);
                while let Some(u) = dfs_stack.pop() {
                    for &v in inc.row(u.index()) {
                        if reaches_placeholder[v.index()] == 0 {
                            reaches_placeholder[v.index()] = 1;
                            dfs_stack.push(v);
                        }
                    }
                }
            }
            drop(edges);

            let mut epoch = 0u64;
            let mut visited_buf = ScratchVec::new_in(alloc);
            let mut long_loans: ScratchVec<(usize, Loan), A> = ScratchVec::new_in(alloc);

            // Check short-lived intra-block loans directly over their exact live statement window,
            // avoiding `O(K^2)` scans on hot locals with thousands of temporary borrows.
            for (i, row) in flow.loans.iter().enumerate() {
                let loan = Loan(crate::low32(i));
                let orig = row.origin;
                if reaches_placeholder[orig.index()] == 0 {
                    epoch += 1;
                    visited_buf.clear();
                    dfs_stack.clear();
                    let mut bounded = true;
                    let (mut lo, mut hi) = (u32::MAX, 0u32);
                    visit_epoch[orig.index()] = epoch;
                    visited_buf.push(orig);
                    dfs_stack.push(orig);
                    while let Some(u) = dfs_stack.pop() {
                        match facts.origin_start_bounds(flow, u) {
                            Some((u_lo, u_hi)) => {
                                if u_lo <= u_hi {
                                    lo = lo.min(u_lo);
                                    hi = hi.max(u_hi);
                                    if hi - lo > SHORT_SPAN_MAX {
                                        bounded = false;
                                        break;
                                    }
                                }
                            }
                            None => {
                                bounded = false;
                                break;
                            }
                        }
                        for &v in out.row(u.index()) {
                            let vi = v.index();
                            if visit_epoch[vi] != epoch {
                                if visited_buf.len() >= SHORT_REACH_MAX {
                                    bounded = false;
                                    break;
                                }
                                visit_epoch[vi] = epoch;
                                visited_buf.push(v);
                                dfs_stack.push(v);
                            }
                        }
                        if !bounded {
                            break;
                        }
                    }
                    if bounded {
                        if lo <= hi {
                            let mut refused = false;
                            for s in lo..=hi {
                                let stmt = Stmt(s);
                                let p = Point::start(stmt);
                                if !visited_buf.iter().any(|&v| facts.is_live(flow, p, v)) {
                                    continue;
                                }
                                let act = facts.is_active(flow, stmt, loan);
                                for_each_access(flow, stmt, |a| {
                                    if !refused && conflicts(flow, loan, a, act) {
                                        refused = true;
                                    }
                                });
                                if refused {
                                    return Ok(TierOne::Refused);
                                }
                            }
                        }
                        continue;
                    }
                }
                long_loans.push((flow.place(row.place).local.index(), loan));
            }

            if !long_loans.is_empty() {
                let loan_bits = LocalLoanBitTable::new_in(flow, &long_loans, false, alloc);
                let closure_data = if plant == Plant::None && (2..=256).contains(&o)
                    && subset_is_cyclic(&out, o)
                {
                    let data = with alloc = cap { scratch_words(bit_matrix_words(o, o)) }?;
                    let mut adjacency_data = with alloc = cap { guarded(data) };
                    let mut adjacency = BitMatrixMut::new(o, o, &mut adjacency_data)?;
                    for from in 0..o {
                        for &to in out.row(from) {
                            adjacency.set(from, to.index())?;
                        }
                    }
                    let (closed, stats) = with alloc = cap { reflexive_transitive_closure(adjacency.as_view()) }?;
                    *squaring_steps = stats.squaring_steps;
                    Some(with alloc = cap { guarded(closed) })
                } else {
                    None
                };
                let closure = closure_data.as_ref().map(|data| BitMatrixView::new(o, o, data)).transpose()?;
                let mut placeholders = [0u64; 4];
                if closure.is_some() {
                    for (origin, &placeholder) in flow.placeholder.iter().enumerate() {
                        bits::put(&mut placeholders, origin, placeholder);
                    }
                }

                for s in 0..flow.stmts.len() {
                    let su = crate::low32(s);
                    let stmt = Stmt(su);
                    let p = Point::start(stmt);
                    let mut refused = Ok(false);
                    let mut live_origins = None;
                    for_each_access(flow, stmt, |a| {
                        if !matches!(refused, Ok(false)) {
                            return;
                        }
                        let local = flow.place(a.place).local.index();
                        loan_bits.for_each_candidate(local, a.write, |_, loan| {
                            if !conflicts(flow, loan, a, facts.is_active(flow, stmt, loan)) {
                                return true;
                            }
                            let orig = flow.loan(loan).origin;
                            let oi = orig.index();
                            if let Some(matrix) = &closure {
                                let row = match matrix.row(oi) {
                                    Ok(row) => row,
                                    Err(cause) => {
                                        refused = Err(cause);
                                        return false;
                                    }
                                };
                                if row.iter().zip(placeholders.iter()).any(|(&a, &b)| a & b != 0) {
                                    refused = Ok(true);
                                    return false;
                                }
                                let live = live_origins.get_or_insert_with(|| {
                                    let mut live = [0u64; 4];
                                    for v in 0..o {
                                        if facts.is_live(flow, p, Origin(crate::low32(v))) {
                                            bits::put(&mut live, v, true);
                                        }
                                    }
                                    live
                                });
                                if row.iter().zip(live.iter()).any(|(&a, &b)| a & b != 0) {
                                    refused = Ok(true);
                                    return false;
                                }
                                return true;
                            }
                            if reaches_placeholder[oi] != 0 || facts.is_live(flow, p, orig) {
                                refused = Ok(true);
                                return false;
                            }
                            // Memoize the dead result so each origin is visited at most once
                            // per conflicting statement when using the sparse graph.
                            if out.row(oi).is_empty() || dead_at[oi] == su {
                                return true;
                            }
                            epoch += 1;
                            visited_buf.clear();
                            dfs_stack.clear();
                            visit_epoch[oi] = epoch;
                            visited_buf.push(orig);
                            dfs_stack.push(orig);
                            let mut hit = false;
                            while let Some(u) = dfs_stack.pop() {
                                for &v in out.row(u.index()) {
                                    let vi = v.index();
                                    if visit_epoch[vi] == epoch || dead_at[vi] == su {
                                        continue;
                                    }
                                    if facts.is_live(flow, p, v) {
                                        hit = true;
                                        break;
                                    }
                                    visit_epoch[vi] = epoch;
                                    visited_buf.push(v);
                                    dfs_stack.push(v);
                                }
                                if hit {
                                    break;
                                }
                            }
                            if hit {
                                refused = Ok(true);
                                return false;
                            }
                            for &v in &visited_buf {
                                dead_at[v.index()] = su;
                            }
                            true
                        });
                    });
                    if refused? {
                        return Ok(TierOne::Refused);
                    }
                }
            }
            outgoing = Some(out);
        }
    }

    // Placeholder outlives check: only possible when at least two distinct placeholders exist,
    // `AllKnown` is not planted, and there is at least one subset edge. Runs `O(P * (O + E + K))`
    // DFS from the `P` placeholder origins without allocating `O × O` matrices.
    if plant != Plant::AllKnown && !flow.subsets.is_empty() {
        let mut placeholders = ScratchVec::new_in(alloc);
        for (i, &is_ph) in flow.placeholder.iter().enumerate() {
            if is_ph {
                placeholders.push(Origin(crate::low32(i)));
            }
        }
        if placeholders.len() >= 2 {
            let out = match outgoing {
                Some(out) => out,
                None => {
                    let edges = subset_edges(flow, alloc);
                    Csr::from_iter(o, edges.iter().map(|&(a, b)| (a.index(), b)), alloc)
                }
            };
            let known_out = (plant != Plant::KnownIgnored && !flow.known.is_empty()).then(|| {
                Csr::from_iter(o, flow.known.iter().map(|&(a, b)| (a.index(), b)), alloc)
            });
            let mut ph_seen = LinearGuard::new(
                with alloc = cap { Soa::from_elem((u32::MAX, u32::MAX), o) },
                move |s| s.drop_with(cap),
            );
            let (seen_reach, seen_known) = ph_seen.columns_mut();
            let mut stack = ScratchVec::with_capacity_in(o, alloc);
            let mut reached_ph = ScratchVec::with_capacity_in(placeholders.len(), alloc);
            for (epoch, &from) in placeholders.iter().enumerate() {
                let epoch = crate::low32(epoch);
                reached_ph.clear();
                stack.clear();
                seen_reach[from.index()] = epoch;
                stack.push(from);
                while let Some(u) = stack.pop() {
                    for &v in out.row(u.index()) {
                        let vi = v.index();
                        if seen_reach[vi] != epoch {
                            seen_reach[vi] = epoch;
                            if flow.placeholder[vi] {
                                reached_ph.push(v);
                            }
                            stack.push(v);
                        }
                    }
                }
                if reached_ph.is_empty() {
                    continue;
                }
                let Some(ref known_out) = known_out else {
                    return Ok(TierOne::Refused);
                };
                stack.clear();
                seen_known[from.index()] = epoch;
                stack.push(from);
                while let Some(u) = stack.pop() {
                    for &v in known_out.row(u.index()) {
                        let vi = v.index();
                        if seen_known[vi] != epoch {
                            seen_known[vi] = epoch;
                            stack.push(v);
                        }
                    }
                }
                if reached_ph.iter().any(|&into| seen_known[into.index()] != epoch) {
                    return Ok(TierOne::Refused);
                }
            }
        }
    }
    Ok(TierOne::Accepted)
}

/// Location-sensitive loan and placeholder findings, in diagnostic order.
pub fn tier_two<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
) -> Result<Vec<BorrowFinding, A>, Bound> {
    flow.validate()?;
    if facts.statements != flow.stmts.len() {
        return Err(Bound::InvalidFlow { table: "tier two liveness" });
    }
    tier_two_validated(flow, facts, plant, alloc)
}

pub(crate) fn tier_two_validated<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
) -> Result<Vec<BorrowFinding, A>, Bound> {
    let result = solver::solve((), flow, facts, plant, alloc, &mut solver::Meter::new(solver::LIMIT));
    #[cfg(test)]
    if let Ok(found) = &result {
        let points = 2usize.saturating_mul(flow.stmts.len());
        let o = crate::wide(flow.origins);
        let nl = flow.loans.len();
        // Cross-check against the dense `O(P * O * (O + L))` pointwise oracle whenever its dense
        // tables fit comfortably in memory (covers all unit and `blaze-sim` property tests).
        if points.saturating_mul(o).saturating_mul(o.saturating_add(nl)) <= 16_000_000 {
            let expected = tier_two_oracle(flow, facts, plant, alloc)?;
            assert_eq!(found.as_slice(), expected.as_slice(), "tier two disagrees with the pointwise rules");
        }
    }
    result
}

#[cfg(test)]
fn tier_two_oracle<A: Allocator + Copy>(
    flow: &Flow<A>, facts: &Facts<A>, plant: Plant, alloc: A,
) -> Result<Vec<BorrowFinding, A>, Bound> {
    tier_two_oracle_counted(flow, facts, plant, alloc, &mut 0)
}

#[cfg(test)]
pub(crate) fn assert_tiers_equal_for_fixture<A: Allocator + Copy>(flow: &Flow<A>) {
    let alloc = *flow.stmts.allocator();
    let facts = crate::must_ok(facts(flow, alloc), "fixture liveness converges");
    crate::must_ok(tier_two(flow, &facts, Plant::None, alloc), "fixture loan analysis converges");
}

/// The original pointwise rules, kept as a test oracle.
/// `subset` is one bit per (point, origin, origin), `contains` one per (point, origin, loan).
/// Bound: passes in point order, each but the last adding a fact, so at most
/// `points * (origins^2 + origins * loans) + 1`.
#[cfg(test)]
fn tier_two_oracle_counted<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
    cells: &mut u64,
) -> Result<Vec<BorrowFinding, A>, Bound> {
    let (n, o, nl) = (flow.stmts.len(), crate::wide(flow.origins), flow.loans.len());
    let points = 2 * n;
    let mut subset = Bits::new_in(points, o * o, alloc);
    let mut contains = Bits::new_in(points, o * nl, alloc);
    let live = |p: usize, x: usize| facts.is_live(flow, Point(crate::low32(p)), Origin(crate::low32(x)));
    // subset(O1, O2, P) :- subset_base(O1, O2, P).
    for &(s, from, into) in flow.subsets.iter() {
        subset.set(Point::mid(s).index(), from.index() * o + into.index());
    }
    // origin_contains_loan_on_entry(O, L, P) :- loan_issued_at(O, L, P).
    for (l, row) in flow.loans.iter().enumerate() {
        contains.set(Point::mid(row.at).index(), row.origin.index() * nl + l);
    }
    let limit = crate::count64(points * (o * o + o * nl) + 1);
    let mut passes = 0u64;
    loop {
        passes += 1;
        if passes > limit {
            return Err(Bound::Passes { what: "tier two passes", limit });
        }
        let mut changed = false;
        for p in 0..points {
            // subset(O1, O3, P) :- subset(O1, O2, P), subset(O2, O3, P).
            // Each round adds a fact or ends: at most o^2 + 1 rounds.
            loop {
                let mut grew = false;
                for a in 0..o {
                    *cells += crate::count64(o);
                    for b in 0..o {
                        if subset.get(p, a * o + b) {
                            *cells += crate::count64(o);
                            for c in 0..o {
                                if subset.get(p, b * o + c) {
                                    grew |= subset.set(p, a * o + c);
                                }
                            }
                        }
                    }
                }
                changed |= grew;
                if !grew {
                    break;
                }
            }
            // origin_contains_loan_on_entry(O2, L, P) :- ..(O1, L, P), subset(O1, O2, P).
            // subset is closed at P, so one round suffices.
            for a in 0..o {
                *cells += crate::count64(o);
                for b in 0..o {
                    if subset.get(p, a * o + b) {
                        let (from, into) = if plant == Plant::TierTwoReversed { (b, a) } else { (a, b) };
                        *cells += crate::count64(nl);
                        for l in 0..nl {
                            if contains.get(p, from * nl + l) {
                                changed |= contains.set(p, into * nl + l);
                            }
                        }
                    }
                }
            }
            // The cfg_edge rules: Start(s) -> Mid(s); Mid(s) -> Start of each successor.
            let s = Stmt(crate::low32(p / 2));
            let is_start = p % 2 == 0;
            let mut edge = |q: usize| {
                // subset(O1, O2, Q) :- subset(O1, O2, P), cfg_edge(P, Q), live(O1, Q), live(O2, Q).
                for a in 0..o {
                    *cells += crate::count64(o);
                    for b in 0..o {
                        if subset.get(p, a * o + b) && live(q, a) && live(q, b) {
                            changed |= subset.set(q, a * o + b);
                        }
                    }
                }
                // ..(O, L, Q) :- ..(O, L, P), !loan_killed_at(L, P), cfg_edge(P, Q), live(O, Q).
                for a in 0..o {
                    *cells += crate::count64(nl);
                    for l in 0..nl {
                        if contains.get(p, a * nl + l)
                            && !(is_start && kills(flow, s, Loan(crate::low32(l))))
                            && live(q, a)
                        {
                            changed |= contains.set(q, a * nl + l);
                        }
                    }
                }
            };
            if is_start {
                edge(p + 1);
            } else {
                flow.for_each_succ(s, |t| {
                    if facts.same_reachability(flow, s, t) {
                        edge(Point::start(t).index());
                    }
                });
            }
        }
        if !changed {
            break;
        }
    }
    let mut out = Vec::new_in(alloc);
    for s in 0..n {
        let stmt = Stmt(crate::low32(s));
        let p = Point::start(stmt);
        for l in 0..nl {
            // loan_live_at(L, P) :- origin_contains_loan_on_entry(O, L, P), live(O, P).
            // errors(L, P) :- loan_invalidated_at(L, P), loan_live_at(L, P).
            let live_at = (0..o).any(|x| {
                contains.get(p.index(), x * nl + l) && live(p.index(), x)
            });
            if live_at && invalidated(flow, facts, stmt, Loan(crate::low32(l))) {
                // The loan reaches the return place: at some point an origin of local 0 holds
                // it (the value returned borrows it, wherever the loan's end falls; a block's
                // value is often moved into local 0 after its locals' storage ended).
                let returned = flow.local_origins.iter().any(|&(local, x)| {
                    local == Local(0) && (0..points).any(|q| contains.get(q, x.index() * nl + l))
                });
                out.push(BorrowFinding::Invalidated {
                    at: p,
                    loan: Loan(crate::low32(l)),
                    span: flow.stmts[s].span,
                    returned,
                });
            }
        }
    }
    // subset_errors(O1, O2, P) :- subset(O1, O2, P), placeholder(O1), placeholder(O2),
    //   !known_placeholder_subset(O1, O2). Reported once per pair, at its first point.
    let known = known_closure(flow, plant, alloc)?;
    let mut reported = Bits::new_in(o, o, alloc);
    for p in 0..points {
        for a in 0..o {
            for b in 0..o {
                if a != b
                    && flow.placeholder[a]
                    && flow.placeholder[b]
                    && subset.get(p, a * o + b)
                    && !known.get(b, a)
                    && reported.set(a, b)
                {
                    out.push(BorrowFinding::UnprovenOutlives {
                        at: Point(crate::low32(p)),
                        from: Origin(crate::low32(a)),
                        into: Origin(crate::low32(b)),
                        span: flow.stmts[p / 2].span,
                    });
                }
            }
        }
    }
    // `core`'s sort (the stable one is `alloc`'s): the whole finding breaks ties, so the order
    // is total and the same on every run.
    out.sort_unstable_by_key(|f| (f.at(), *f));
    Ok(out)
}
