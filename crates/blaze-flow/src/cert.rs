//! Proof-carrying borrow, move, and linear safety certificate checker
//! over [`Flow`](crate::flow::Flow).
//!
//! Architecture:
//! - **Untrusted witness emitter** ([`emit_safety_witness`], [`emit_safety_witness_with_linear`]):
//!   runs bounded dataflow fixed-points over a [`Flow`] to synthesize a flat, canonical
//!   [`FlowSafetyWitness`] containing per-point initialization, live-loan, origin-containment,
//!   local-liveness, activation, and linear-handle invariants.
//! - **Tiny independent TCB verifier** ([`verify_safety_witness`],
//!   [`verify_safety_witness_with_linear`]): a single-pass checker over the raw [`Flow`] and
//!   untrusted [`FlowSafetyWitness`]. For bodies with `&out`, it first recomputes call targets
//!   from the CFG using [`OutTargets`], which needs scratch space. It mints a [`FlowSafetyProof`] token
//!   (rule 74) if and only if every entry invariant, statement safety obligation, and CFG edge
//!   preservation inequality holds.
#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use core::alloc::Allocator;
use core::fmt;

use crate::bits::BitWorklist;
use crate::guarded;
use crate::flow::{
    BorrowKind, Flow, Loan, Local, Operand, Origin, Place, Proj, Stmt, StmtKind, Value,
};
use crate::moves::{OutTargets, for_each_init_effect};
use crate::semiring::{
    BitMatrixMut, BitMatrixView, bit_matrix_words, scratch_words, apply_closure_to_rows,
    reflexive_transitive_closure,
};

/// Flat, canonical, self-contained safety certificate for a [`Flow`].
///
/// Every bitmatrix is row-major over CFG statement entry points (`0..num_points`, where row `s`
/// describes the invariant holding immediately before statement `Stmt(s)` executes).
#[blaze::linear]
pub struct FlowSafetyWitness {
    pub num_points: usize,
    pub num_locals: usize,
    pub num_places: usize,
    pub num_loans: usize,
    pub num_origins: usize,
    /// Possibly-uninitialized places before each statement (`num_points * words(num_places)`).
    pub uninit_bits: Vec<u64>,
    /// Live loans before each statement (`num_points * words(num_loans)`).
    pub live_loans_at_point: Vec<u64>,
    /// Live unconsumed linear locals before each statement (`num_points * words(num_locals)`).
    pub linear_live_at_point: Vec<u64>,
    /// Bitset of locals declared linear (`words(num_locals)`).
    pub linear_mask: Vec<u64>,
    /// Backward local-liveness invariant before each statement (`num_points * words(num_locals)`).
    pub live_locals_at_point: Vec<u64>,
    /// Activated two-phase loans before each statement (`num_points * words(num_loans)`).
    pub active_loans_at_point: Vec<u64>,
    /// Loans contained in each origin before each statement
    /// (`num_points * num_origins * words(num_loans)`).
    pub origin_loans_at_point: Vec<u64>,
    /// Statements reachable from `flow.entry()` (`words(num_points)`).
    pub reachable_at_point: Vec<u64>,
}

impl DropWith<Alloc<'_>> for FlowSafetyWitness {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self {
            uninit_bits,
            live_loans_at_point,
            linear_live_at_point,
            linear_mask,
            live_locals_at_point,
            active_loans_at_point,
            origin_loans_at_point,
            reachable_at_point,
            ..
        } = self;
        // Arm every column before the first deallocation, including on unwind.
        with alloc = alloc {
            let _uninit_bits = guarded(uninit_bits);
            let _live_loans_at_point = guarded(live_loans_at_point);
            let _linear_live_at_point = guarded(linear_live_at_point);
            let _linear_mask = guarded(linear_mask);
            let _live_locals_at_point = guarded(live_locals_at_point);
            let _active_loans_at_point = guarded(active_loans_at_point);
            let _origin_loans_at_point = guarded(origin_loans_at_point);
            let _reachable_at_point = guarded(reachable_at_point);
        }
    }
}

impl FlowSafetyWitness {
    #[inline]
    pub fn local_words(&self) -> usize {
        crate::bits::words_for(self.num_locals)
    }

    #[inline]
    pub fn place_words(&self) -> usize {
        crate::bits::words_for(self.num_places)
    }

    #[inline]
    pub fn loan_words(&self) -> usize {
        crate::bits::words_for(self.num_loans)
    }

    #[inline]
    pub fn is_reachable(&self, stmt: Stmt) -> bool {
        bit_get(&self.reachable_at_point, stmt.index())
    }

    #[inline]
    pub fn is_place_uninit(&self, stmt: Stmt, place: Place) -> bool {
        let w = self.place_words();
        row_slice(&self.uninit_bits, stmt.index(), w)
            .map_or(false, |row| bit_get(row, place.index()))
    }

    #[inline]
    pub fn set_place_uninit(&mut self, stmt: Stmt, place: Place, val: bool) {
        let w = self.place_words();
        if let Some(row) = row_slice_mut(&mut self.uninit_bits, stmt.index(), w) {
            bit_put(row, place.index(), val);
        }
    }

    #[inline]
    pub fn is_uninit(&self, stmt: Stmt, local: Local) -> bool {
        self.is_place_uninit(stmt, Place(local.0))
    }

    #[inline]
    pub fn set_uninit(&mut self, stmt: Stmt, local: Local, val: bool) {
        self.set_place_uninit(stmt, Place(local.0), val);
    }

    #[inline]
    pub fn is_loan_live(&self, stmt: Stmt, loan: Loan) -> bool {
        let w = self.loan_words();
        row_slice(&self.live_loans_at_point, stmt.index(), w)
            .map_or(false, |row| bit_get(row, loan.index()))
    }

    #[inline]
    pub fn set_loan_live(&mut self, stmt: Stmt, loan: Loan, val: bool) {
        let w = self.loan_words();
        if let Some(row) = row_slice_mut(&mut self.live_loans_at_point, stmt.index(), w) {
            bit_put(row, loan.index(), val);
        }
    }

    #[inline]
    pub fn is_linear_local(&self, local: Local) -> bool {
        bit_get(&self.linear_mask, local.index())
    }

    #[inline]
    pub fn is_linear_live(&self, stmt: Stmt, local: Local) -> bool {
        let w = self.local_words();
        row_slice(&self.linear_live_at_point, stmt.index(), w)
            .map_or(false, |row| bit_get(row, local.index()))
    }

    #[inline]
    pub fn set_linear_live(&mut self, stmt: Stmt, local: Local, val: bool) {
        let w = self.local_words();
        if let Some(row) = row_slice_mut(&mut self.linear_live_at_point, stmt.index(), w) {
            bit_put(row, local.index(), val);
        }
    }

    #[inline]
    pub fn is_local_live(&self, stmt: Stmt, local: Local) -> bool {
        let w = self.local_words();
        row_slice(&self.live_locals_at_point, stmt.index(), w)
            .map_or(false, |row| bit_get(row, local.index()))
    }

    #[inline]
    pub fn is_loan_active(&self, stmt: Stmt, loan: Loan) -> bool {
        let w = self.loan_words();
        row_slice(&self.active_loans_at_point, stmt.index(), w)
            .map_or(false, |row| bit_get(row, loan.index()))
    }

    #[inline]
    pub fn is_origin_loan(&self, stmt: Stmt, origin: Origin, loan: Loan) -> bool {
        let lw = self.loan_words();
        let row_idx = stmt.index().saturating_mul(self.num_origins).saturating_add(origin.index());
        row_slice(&self.origin_loans_at_point, row_idx, lw)
            .map_or(false, |row| bit_get(row, loan.index()))
    }
}

/// Proof token minted exclusively by [`verify_safety_witness`] (rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FlowSafetyProof {
    points_checked: usize,
    edges_checked: usize,
    loans_checked: usize,
    witness_hash: u64,
}

impl FlowSafetyProof {
    #[inline]
    pub fn points_checked(self) -> usize {
        self.points_checked
    }

    #[inline]
    pub fn edges_checked(self) -> usize {
        self.edges_checked
    }

    #[inline]
    pub fn loans_checked(self) -> usize {
        self.loans_checked
    }

    #[inline]
    pub fn witness_hash(self) -> u64 {
        self.witness_hash
    }
}

/// Failure from the untrusted witness emitter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EmitWitnessError {
    /// A packed matrix failed validation during subset closure.
    Matrix(crate::Bound),
    /// The flow has a move, borrow, or linear safety violation.
    UnsafeFlow,
    /// A fixed-point loop exhausted its deterministic work bound.
    BoundExceeded { what: &'static str, limit: u64 },
    /// The flow has no blocks or statements.
    EmptyFlow,
}

impl fmt::Display for EmitWitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Matrix(cause) => write!(f, "subset closure: {cause:?}"),
            Self::UnsafeFlow => f.write_str("flow failed move, borrow, or linear safety check"),
            Self::BoundExceeded { what, limit } => write!(f, "{what} exceeded bound of {limit}"),
            Self::EmptyFlow => f.write_str("flow has no statements or blocks"),
        }
    }
}

/// Failure from the independent TCB certificate verifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlowCertError {
    DimensionMismatch,
    EntryInvariantViolated { local: u32 },
    EdgeNotPreserved { from: u32, to: u32, kind: &'static str },
    UseAfterMoveOrUninit { point: u32, local: u32 },
    LoanConflict { point: u32, loan: u32 },
    LinearLeakAtExit { point: u32, local: u32 },
}

impl fmt::Display for FlowCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DimensionMismatch => f.write_str("witness dimensions do not match flow"),
            Self::EntryInvariantViolated { local } => {
                write!(f, "entry invariant violated for local _{local}")
            }
            Self::EdgeNotPreserved { from, to, kind } => {
                write!(f, "CFG edge s{from} -> s{to} violated {kind} invariant")
            }
            Self::UseAfterMoveOrUninit { point, local } => {
                write!(f, "use after move or uninit of local _{local} at s{point}")
            }
            Self::LoanConflict { point, loan } => {
                write!(f, "conflicting access with live loan L{loan} at s{point}")
            }
            Self::LinearLeakAtExit { point, local } => {
                write!(f, "linear local _{local} leaked at s{point}")
            }
        }
    }
}

#[inline]
fn bit_get(words: &[u64], idx: usize) -> bool {
    words.get(idx / 64).map_or(false, |w| (w >> (idx % 64)) & 1 == 1)
}

#[inline]
fn bit_put(words: &mut [u64], idx: usize, val: bool) {
    if let Some(w) = words.get_mut(idx / 64) {
        if val {
            *w |= 1u64 << (idx % 64);
        } else {
            *w &= !(1u64 << (idx % 64));
        }
    }
}

#[inline]
fn row_slice(buf: &[u64], row: usize, stride: usize) -> Option<&[u64]> {
    let start = row.checked_mul(stride)?;
    let end = start.checked_add(stride)?;
    buf.get(start..end)
}

#[inline]
fn row_slice_mut(buf: &mut [u64], row: usize, stride: usize) -> Option<&mut [u64]> {
    let start = row.checked_mul(stride)?;
    let end = start.checked_add(stride)?;
    buf.get_mut(start..end)
}

#[inline]
fn word_mask(word_idx: usize, bit_count: usize) -> u64 {
    let start = word_idx.saturating_mul(64);
    if start >= bit_count {
        return 0;
    }
    let rem = bit_count - start;
    if rem >= 64 { u64::MAX } else { (1u64 << rem) - 1 }
}

// =========================================================================
// TCB VERIFIER START
// =========================================================================

fn hash_word(mut h: u64, x: u64) -> u64 {
    h ^= x;
    h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^ (h >> 30)
}

fn compute_witness_hash(w: &FlowSafetyWitness) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for dim in [w.num_points, w.num_locals, w.num_places, w.num_loans, w.num_origins] {
        h = hash_word(h, u64::try_from(dim).unwrap_or(u64::MAX));
    }
    let slices: [&[u64]; 8] = [
        &w.uninit_bits, &w.live_loans_at_point, &w.linear_live_at_point, &w.linear_mask,
        &w.live_locals_at_point, &w.active_loans_at_point, &w.origin_loans_at_point,
        &w.reachable_at_point,
    ];
    for slice in slices {
        h = hash_word(h, u64::try_from(slice.len()).unwrap_or(u64::MAX));
        for &word in slice {
            h = hash_word(h, word);
        }
    }
    h
}

fn constant_disjoint(x: Proj, y: Proj) -> bool {
    use Proj::{ConstantIndex as Ci, Subslice as Sub};
    use Proj::{Deref, DerefBox, Downcast, Field, Fields, Index};
    match (x, y) {
        (Ci { offset: a, from_end: false, .. }, Ci { offset: b, from_end: false, .. })
        | (Ci { offset: a, from_end: true, .. }, Ci { offset: b, from_end: true, .. }) => a != b,
        (Ci { offset: b, min_length: m1, from_end: false }, Ci { offset: e, min_length: m2, from_end: true })
        | (Ci { offset: e, min_length: m2, from_end: true }, Ci { offset: b, min_length: m1, from_end: false }) => {
            b < m1.max(m2).saturating_sub(e)
        }
        (Ci { offset, from_end: false, .. }, Sub { from, to, from_end: false })
        | (Sub { from, to, from_end: false }, Ci { offset, from_end: false, .. }) => offset < from || offset >= to,
        (Ci { offset, from_end: false, .. }, Sub { from, from_end: true, .. })
        | (Sub { from, from_end: true, .. }, Ci { offset, from_end: false, .. }) => offset < from,
        (Ci { offset, from_end: true, .. }, Sub { to, from_end: true, .. })
        | (Sub { to, from_end: true, .. }, Ci { offset, from_end: true, .. }) => offset <= to,
        (Ci { from_end: true, .. }, Sub { from_end: false, .. })
        | (Sub { from_end: false, .. }, Ci { from_end: true, .. })
        | (Sub { .. }, Sub { .. })
        | (Field(_) | Fields(_) | Deref | DerefBox | Index | Downcast(_), _)
        | (_, Field(_) | Fields(_) | Deref | DerefBox | Index | Downcast(_)) => false,
    }
}

fn has_empty_field_mask<F: Allocator>(flow: &Flow<F>, p: Place) -> bool {
    if flow.field_masks.is_empty() {
        return false;
    }
    let mut cur = p;
    loop {
        let row = flow.place(cur);
        if matches!(row.proj, Some(Proj::Fields(m)) if flow.field_mask(m).is_empty()) {
            return true;
        }
        let Some(parent) = row.parent else { return false };
        cur = parent;
    }
}

/// Independent TCB place-overlap relation (distinct fields/variants/constant indices are disjoint;
/// `ConstantIndex` and `Index` overlap; shallow side does not reach through `Deref`).
fn places_overlap<F: Allocator>(flow: &Flow<F>, a: Place, a_shallow: bool, b: Place, b_shallow: bool) -> bool {
    let (ra, rb) = (flow.place(a), flow.place(b));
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
            | (Some(Proj::Field(y)), Some(Proj::Fields(mx))) => {
                !crate::view_borrows::FieldMask::try_bit(y)
                    .map_or(false, |bit| flow.field_mask(mx).is_disjoint(bit))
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

fn loan_conflicts<F: Allocator>(
    flow: &Flow<F>, loan: Loan, place: Place, is_write: bool, is_deep: bool,
    is_drop: bool, except: Option<Loan>, activated: bool,
) -> bool {
    if except == Some(loan) {
        return false;
    }
    let row = flow.loan(loan);
    if !is_write
        && !(row.kind == BorrowKind::Mut
            || row.kind == BorrowKind::Out
            || (row.kind == BorrowKind::TwoPhase && activated))
    {
        return false;
    }
    let (ra, rb) = (flow.place(row.place), flow.place(place));
    if ra.local == rb.local && rb.depth < ra.depth
        && places_overlap(flow, flow.ancestor(row.place, rb.depth), false, place, false)
    {
        for d in (rb.depth + 1)..=ra.depth {
            let step = flow.place(flow.ancestor(row.place, d));
            if step.of_shared_ref || (!is_write && !is_deep && step.proj == Some(Proj::DerefBox)) {
                return false;
            }
        }
        if is_drop && flow.is_prefix(place, row.place) {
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
    places_overlap(flow, row.place, row.kind == BorrowKind::Shallow, place, !is_deep)
}

fn stmt_kills_loan<F: Allocator>(flow: &Flow<F>, s: Stmt, loan: Loan) -> bool {
    if let StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } = flow.stmt(s).kind {
        flow.is_prefix(dest, flow.loan(loan).place)
    } else {
        false
    }
}

fn stmt_def<F: Allocator>(flow: &Flow<F>, s: Stmt) -> Option<Local> {
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } => {
            (flow.place(dest).depth == 0).then(|| flow.place(dest).local)
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => Some(l),
        StmtKind::Drop(_)
        | StmtKind::Activate(_)
        | StmtKind::Mention(_)
        | StmtKind::Goto(_)
        | StmtKind::Switch { .. }
        | StmtKind::Return
        | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => None,
    }
}

fn move_out_forbidden<F: Allocator>(flow: &Flow<F>, mut p: Place) -> bool {
    loop {
        let row = flow.place(p);
        match row.proj {
            Some(Proj::Deref | Proj::Index | Proj::Fields(_)) => return true,
            Some(Proj::ConstantIndex { .. } | Proj::Subslice { .. }) if row.of_slice => return true,
            Some(Proj::Field(_) | Proj::Subslice { .. }) if row.of_drop_type => return true,
            Some(
                Proj::Field(_)
                | Proj::DerefBox
                | Proj::ConstantIndex { .. }
                | Proj::Subslice { .. }
                | Proj::Downcast(_),
            )
            | None => {}
        }
        let Some(parent) = row.parent else { return false };
        p = parent;
    }
}

fn origin_is_live_fast<F: Allocator>(
    flow: &Flow<F>,
    w: &FlowSafetyWitness,
    q: Stmt,
    ll_q: &[u64],
    live_local_count: usize,
    local_origins_sorted: bool,
    o: Origin,
) -> bool {
    if flow.placeholder.get(o.index()).copied().unwrap_or(false) {
        return true;
    }
    if live_local_count == 0 {
        return false;
    }
    if local_origins_sorted && live_local_count.saturating_mul(16) < flow.local_origins.len() {
        for (wi, &word) in ll_q.iter().enumerate() {
            let mut bits = word & word_mask(wi, w.num_locals);
            let base = wi * 64;
            while bits != 0 {
                let off = usize::try_from(bits.trailing_zeros()).unwrap_or(0);
                bits &= bits - 1;
                if u32::try_from(base + off)
                    .map_or(false, |lu| flow.local_origins.binary_search(&(Local(lu), o)).is_ok())
                {
                    return true;
                }
            }
        }
        return false;
    }
    flow.local_origins.iter().any(|&(l, orig)| orig == o && w.is_local_live(q, l))
}

fn stmt_subsets_slice<F: Allocator>(
    flow: &Flow<F>,
    s: Stmt,
    subsets_sorted: bool,
) -> &[(Stmt, Origin, Origin)] {
    if subsets_sorted {
        let lo = flow.subsets.partition_point(|&(at, _, _)| at < s);
        let hi = lo + flow.subsets[lo..].partition_point(|&(at, _, _)| at == s);
        &flow.subsets[lo..hi]
    } else {
        &flow.subsets
    }
}

fn for_each_stmt_use<F: Allocator, A: Allocator>(
    flow: &Flow<F>,
    out_targets: &OutTargets<A>,
    s: Stmt,
    local_origins_sorted: bool,
    mut f: impl FnMut(Local),
) {
    let mut use_op = |op: Operand| {
        if let Operand::Copy(p) | Operand::Move(p) = op {
            f(flow.place(p).local);
        }
    };
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            if let Some(place) = flow.addressed_place(s) {
                f(flow.place(place).local);
            } else {
                crate::moves::for_each_operand(flow, value, use_op);
            }
            if flow.place(dest).depth > 0 {
                f(flow.place(dest).local);
            }
        }
        StmtKind::Call { args, dest } => {
            for &op in flow.ops(args) {
                use_op(op);
            }
            if flow.place(dest).depth > 0 {
                f(flow.place(dest).local);
            }
        }
        StmtKind::Activate(l) => {
            let loan = flow.loan(l);
            f(flow.place(loan.place).local);
            if let StmtKind::Assign { dest, .. } = flow.stmt(loan.at).kind {
                f(flow.place(dest).local);
            }
        }
        StmtKind::Switch { on, .. } => f(flow.place(on).local),
        StmtKind::Mention(p) => {
            if let Some(l) = flow.mention_use(p) {
                f(l);
            }
        }
        StmtKind::Return if flow.locals > 0 => f(Local(0)),
        StmtKind::Drop(p) => {
            if let Some(pointer) = flow.mention_use(p) {
                f(pointer);
            }
            let Some(l) = crate::loans::drop_local(flow, out_targets, s, p) else { return };
            let slice = if local_origins_sorted {
                let lo = flow.local_origins.partition_point(|&(loc, _)| loc < l);
                let hi = lo + flow.local_origins[lo..].partition_point(|&(loc, _)| loc == l);
                &flow.local_origins[lo..hi]
            } else {
                &flow.local_origins
            };
            let has_drop = slice.iter().any(|&(loc, orig)| {
                loc == l && flow.local_no_drop_origins.binary_search(&(loc, orig)).is_err()
            });
            if has_drop {
                f(l);
            }
        }
        StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::Goto(_)
        | StmtKind::Return
        | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => {}
    }
}

fn is_subset_mid_in(subsets: &[(Stmt, Origin, Origin)], s: Stmt, o: Origin) -> bool {
    let mut as_into = false;
    let mut as_from = false;
    for &(at, from, into) in subsets {
        if at == s {
            if into == o {
                as_into = true;
            }
            if from == o {
                as_from = true;
            }
            if as_into && as_from {
                return true;
            }
        }
    }
    false
}

fn any_uninit_overlap<F: Allocator>(flow: &Flow<F>, uninit_row: &[u64], q: Place, deep: bool) -> bool {
    for (wi, &word) in uninit_row.iter().enumerate() {
        let mut bits = word & word_mask(wi, flow.places.len());
        let base = wi * 64;
        while bits != 0 {
            let off = usize::try_from(bits.trailing_zeros()).unwrap_or(0);
            bits &= bits - 1;
            let Ok(r_u32) = u32::try_from(base + off) else { return true };
            // read_uninit checks the current carrier separately. The original
            // parameter may have moved without invalidating caller storage.
            let r = Place(r_u32);
            // A pointer load needs its storage, never the subtree behind it.
            if (deep || flow.last_deref_depth(r) <= flow.place(q).depth)
                && places_overlap(flow, r, false, q, false) && !flow.is_out_root(r)
            {
                return true;
            }
        }
    }
    false
}

fn check_live_loans<F: Allocator>(
    flow: &Flow<F>, w: &FlowSafetyWitness, s: Stmt, place: Place,
    is_write: bool, is_deep: bool, is_drop: bool, except: Option<Loan>,
    loans_checked: &mut usize,
) -> Result<(), FlowCertError> {
    let lw = w.loan_words();
    let Some(live_row) = row_slice(&w.live_loans_at_point, s.index(), lw) else {
        return Err(FlowCertError::DimensionMismatch);
    };
    let Some(act_row) = row_slice(&w.active_loans_at_point, s.index(), lw) else {
        return Err(FlowCertError::DimensionMismatch);
    };
    for (wi, &word) in live_row.iter().enumerate() {
        let mut bits = word & word_mask(wi, w.num_loans);
        let base = wi * 64;
        while bits != 0 {
            let off = usize::try_from(bits.trailing_zeros()).unwrap_or(0);
            bits &= bits - 1;
            let li = base + off;
            let Ok(lu) = u32::try_from(li) else { return Err(FlowCertError::DimensionMismatch) };
            *loans_checked = loans_checked.saturating_add(1);
            if loan_conflicts(flow, Loan(lu), place, is_write, is_deep, is_drop, except, bit_get(act_row, li)) {
                return Err(FlowCertError::LoanConflict { point: s.0, loan: lu });
            }
        }
    }
    Ok(())
}

fn post_origin_word<F: Allocator>(
    flow: &Flow<F>, w: &FlowSafetyWitness, s: Stmt, o: Origin, wi: usize,
) -> u64 {
    let lw = w.loan_words();
    let row_idx = s.index() * w.num_origins + o.index();
    let mut word = row_slice(&w.origin_loans_at_point, row_idx, lw)
        .and_then(|r| r.get(wi).copied())
        .unwrap_or(0)
        & word_mask(wi, w.num_loans);
    if matches!(flow.stmt(s).kind, StmtKind::Assign { .. } | StmtKind::Call { .. }) && word != 0 {
        let mut scan = word;
        let base = wi * 64;
        while scan != 0 {
            let off = usize::try_from(scan.trailing_zeros()).unwrap_or(0);
            scan &= scan - 1;
            if u32::try_from(base + off).map_or(false, |lu| stmt_kills_loan(flow, s, Loan(lu))) {
                word &= !(1u64 << off);
            }
        }
    }
    if let StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } = flow.stmt(s).kind {
        if flow.loan(loan).origin == o && loan.index() / 64 == wi {
            word |= 1u64 << (loan.index() % 64);
        }
    }
    word
}

/// TCB verifier: checks dimensions, entry invariants, every reachable
/// statement's move/borrow/linear safety (using full `places_overlap` for `UseAfterMoveOrUninit`),
/// and preservation of every invariant across every outgoing CFG edge.
pub fn verify_safety_witness<F: Allocator>(
    flow: &Flow<F>,
    witness: &FlowSafetyWitness,
) -> Result<FlowSafetyProof, FlowCertError> {
    flow.validate().map_err(|_| FlowCertError::DimensionMismatch)?;
    let num_points = flow.stmts.len();
    let num_places = flow.places.len();
    let num_loans = flow.loans.len();
    let Ok(num_locals) = usize::try_from(flow.locals) else { return Err(FlowCertError::DimensionMismatch) };
    let Ok(num_origins) = usize::try_from(flow.origins) else { return Err(FlowCertError::DimensionMismatch) };
    if flow.blocks.is_empty() || num_points == 0
        || witness.num_points != num_points || witness.num_locals != num_locals
        || witness.num_places != num_places || witness.num_loans != num_loans
        || witness.num_origins != num_origins || flow.placeholder.len() != num_origins
    {
        return Err(FlowCertError::DimensionMismatch);
    }
    let (lw_loc, lw_plc, lw_loan, lw_pt) = (
        crate::bits::words_for(num_locals), crate::bits::words_for(num_places),
        crate::bits::words_for(num_loans), crate::bits::words_for(num_points),
    );
    let ol_len = num_points.checked_mul(num_origins).and_then(|x| x.checked_mul(lw_loan));
    if Some(witness.uninit_bits.len()) != num_points.checked_mul(lw_plc)
        || Some(witness.live_loans_at_point.len()) != num_points.checked_mul(lw_loan)
        || Some(witness.linear_live_at_point.len()) != num_points.checked_mul(lw_loc)
        || witness.linear_mask.len() != lw_loc
        || Some(witness.live_locals_at_point.len()) != num_points.checked_mul(lw_loc)
        || Some(witness.active_loans_at_point.len()) != num_points.checked_mul(lw_loan)
        || Some(witness.origin_loans_at_point.len()) != ol_len
        || witness.reachable_at_point.len() != lw_pt
        || flow.entry().index() >= num_points
        || flow.places.iter().any(|p| p.local.index() >= num_locals)
        || flow.loans.iter().any(|l| l.origin.index() >= num_origins || l.place.index() >= num_places)
        || flow.local_origins.iter().any(|&(l, o)| l.index() >= num_locals || o.index() >= num_origins)
        || flow.subsets.iter().any(|&(at, f, i)| {
            at.index() >= num_points || f.index() >= num_origins || i.index() >= num_origins
        })
    {
        return Err(FlowCertError::DimensionMismatch);
    }

    // 1. Entry invariants.
    let entry = flow.entry();
    if !witness.is_reachable(entry) {
        return Err(FlowCertError::EntryInvariantViolated { local: 0 });
    }
    for (qi, row) in flow.places.iter().enumerate() {
        let Ok(qu) = u32::try_from(qi) else { return Err(FlowCertError::DimensionMismatch) };
        let p = Place(qu);
        if witness.is_place_uninit(entry, p) == flow.is_entry_initialized(p) {
            return Err(FlowCertError::EntryInvariantViolated { local: row.local.0 });
        }
    }
    for li in 0..num_locals {
        let Ok(lu) = u32::try_from(li) else { return Err(FlowCertError::DimensionMismatch) };
        let expect_lin = witness.is_linear_local(Local(lu)) && lu >= 1 && lu <= flow.args;
        if witness.is_linear_live(entry, Local(lu)) != expect_lin {
            return Err(FlowCertError::EntryInvariantViolated { local: lu });
        }
    }

    let out_targets = OutTargets::new_in(flow, flow.stmts.allocator());
    // Joined or escaped references have lost their exact target. If a linear
    // local's address was taken, an unknown output could create an obligation.
    let linear_output = flow.loans.iter()
        .filter(|loan| loan.kind == BorrowKind::Out)
        .map(|loan| flow.place(loan.place).local)
        .find(|&local| witness.is_linear_local(local));
    // 2. Single linear pass over every reachable statement and its outgoing CFG edges.
    let local_origins_sorted = flow.local_origins.windows(2).all(|w| w[0] <= w[1]);
    let subsets_sorted = flow.subsets.windows(2).all(|w| w[0].0 <= w[1].0);
    let (mut points_checked, mut edges_checked, mut loans_checked) = (0usize, 0usize, 0usize);
    for si in 0..num_points {
        let Ok(su) = u32::try_from(si) else { return Err(FlowCertError::DimensionMismatch) };
        let s = Stmt(su);
        if !witness.is_reachable(s) {
            continue;
        }
        points_checked += 1;
        let Some(uninit_row) = row_slice(&witness.uninit_bits, si, lw_plc) else {
            return Err(FlowCertError::DimensionMismatch);
        };
        let mut use_missing = None;
        for_each_stmt_use(flow, &out_targets, s, local_origins_sorted, |l| {
            if use_missing.is_none() && !witness.is_local_live(s, l) {
                use_missing = Some(l);
            }
        });
        if use_missing.is_some() {
            return Err(FlowCertError::EdgeNotPreserved { from: su, to: su, kind: "live_locals" });
        }

        let check_address = |p: Place| -> Result<(), FlowCertError> {
            let mut bad = false;
            out_targets.for_each_pointer_prefix(flow, s, p, |q| bad |= bit_get(uninit_row, q.index()));
            if bad || flow.deref_pointers(p).any(|pointer| {
                out_targets.read_uninit(flow, s, pointer,
                    |root| bit_get(uninit_row, root.index()),
                    |q| any_uninit_overlap(flow, uninit_row, q, false))
            }) {
                return Err(FlowCertError::UseAfterMoveOrUninit { point: su, local: flow.place(p).local.0 });
            }
            Ok(())
        };
        let read_uninit = |p| out_targets.read_uninit(flow, s, p,
            |root| bit_get(uninit_row, root.index()),
            |q| any_uninit_overlap(flow, uninit_row, q, true));
        // Check operands left-to-right (handling same-stmt move-then-use) and statement accesses.
        let ops_slice: &[Operand] = match &flow.stmts[si].kind {
            StmtKind::Assign { value: Value::Use(op), .. } => core::slice::from_ref(op),
            StmtKind::Assign { value: Value::Aggregate(ops), .. } => {
                if flow.raw_address(s).is_some() { &[] } else { flow.ops(*ops) }
            }
            StmtKind::Call { args, .. } => flow.ops(*args),
            StmtKind::Assign { value: Value::Borrow { .. }, .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::Drop(_)
            | StmtKind::Activate(_)
            | StmtKind::Mention(_)
            | StmtKind::Goto(_)
            | StmtKind::Switch { .. }
            | StmtKind::Return
            | StmtKind::Unreachable
            | StmtKind::Suspend { .. } => &[],
        };
        for (i, &op) in ops_slice.iter().enumerate() {
            let (p, is_move) = match op {
                Operand::Copy(p) => (p, false),
                Operand::Move(p) => (p, true),
                Operand::Const => continue,
            };
            let loc = flow.place(p).local;
            let output = out_targets.for_operand(flow, s, op);
            if output.is_err() && matches!(flow.stmt(s).kind, StmtKind::Call { .. }) {
                if let Some(local) = linear_output {
                    return Err(FlowCertError::LinearLeakAtExit { point: su, local: local.0 });
                }
            }
            // Passing the reference reads its pointer, not the output buffer.
            let uninit = if flow.is_out_root(p) || matches!(output, Ok(Some(_))) {
                bit_get(uninit_row, p.index())
            } else {
                read_uninit(p)
            };
            if uninit
                || ops_slice[..i].iter().any(|&prev| {
                    matches!(prev, Operand::Move(mp) if places_overlap(flow, mp, false, p, false))
                })
                || (is_move && move_out_forbidden(flow, p))
            {
                return Err(FlowCertError::UseAfterMoveOrUninit { point: su, local: loc.0 });
            }
            if !is_move && flow.place(p).depth == 0 && witness.is_linear_local(loc) {
                return Err(FlowCertError::LinearLeakAtExit { point: su, local: loc.0 });
            }
            check_live_loans(flow, witness, s, p, is_move, true, false, None, &mut loans_checked)?;
        }
        match flow.stmt(s).kind {
            StmtKind::Assign { dest, value } => {
                if let Some((place, mutable)) = flow.raw_address(s) {
                    check_address(place)?;
                    if (mutable && flow.is_out_root(place)) || out_targets.alias_target(flow, s, place).is_err() {
                        return Err(FlowCertError::UseAfterMoveOrUninit {
                            point: su, local: flow.place(place).local.0,
                        });
                    }
                    for pointer in flow.deref_pointers(place) {
                        check_live_loans(flow, witness, s, pointer, false, false, false, None, &mut loans_checked)?;
                    }
                }
                if let Value::Borrow { kind, place, .. } = value {
                    let invalid = if kind == BorrowKind::Out {
                        // The destination may be uninitialized. Computing its address
                        // still reads every pointer on the way to the destination.
                        check_address(place)?;
                        match out_targets.alias_target(flow, s, place) {
                            Err(()) => true,
                            Ok(None) => false,
                            Ok(Some(target)) => flow.place(place).depth > 1
                                && any_uninit_overlap(flow, uninit_row, target, true),
                        }
                    } else {
                        read_uninit(place)
                    };
                    if (flow.is_out_root(place)
                        && matches!(kind, BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out))
                        || invalid
                    {
                        return Err(FlowCertError::UseAfterMoveOrUninit {
                            point: su, local: flow.place(place).local.0,
                        });
                    }
                    match kind {
                        BorrowKind::Shared | BorrowKind::TwoPhase => {
                            check_live_loans(flow, witness, s, place, false, true, false, None, &mut loans_checked)?;
                        }
                        BorrowKind::Mut | BorrowKind::Out => {
                            check_live_loans(flow, witness, s, place, true, true, false, None, &mut loans_checked)?;
                        }
                        // Fake shallow borrow performs no runtime read at issuance (only issues a
                        // `Shallow` loan at Mid(s) that blocks subsequent writes across the guard).
                        BorrowKind::Shallow => {}
                    }
                }
                check_dest(flow, &out_targets, witness, s, uninit_row, ops_slice, dest, &mut loans_checked)?;
            }
            StmtKind::Call { dest, .. } => {
                check_dest(flow, &out_targets, witness, s, uninit_row, ops_slice, dest, &mut loans_checked)?;
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                check_live_loans(flow, witness, s, flow.local_place(l), true, false, false, None, &mut loans_checked)?;
                if witness.is_linear_local(l) && witness.is_linear_live(s, l) {
                    return Err(FlowCertError::LinearLeakAtExit { point: su, local: l.0 });
                }
            }
            StmtKind::Drop(p) => {
                check_address(p)?;
                let target = out_targets.alias_target(flow, s, p).map_err(|()| {
                    FlowCertError::UseAfterMoveOrUninit { point: su, local: flow.place(p).local.0 }
                })?.unwrap_or(p);
                check_live_loans(flow, witness, s, p, true, true, true, None, &mut loans_checked)?;
                let l = flow.place(target).local;
                if flow.place(target).depth == 0 && witness.is_linear_local(l) && witness.is_linear_live(s, l) {
                    return Err(FlowCertError::LinearLeakAtExit { point: su, local: l.0 });
                }
            }
            StmtKind::Activate(loan) => {
                check_live_loans(
                    flow, witness, s, flow.loan(loan).place, true, true, false, Some(loan), &mut loans_checked,
                )?;
            }
            StmtKind::Switch { on, .. } => {
                if read_uninit(on) {
                    return Err(FlowCertError::UseAfterMoveOrUninit {
                        point: su, local: flow.place(on).local.0,
                    });
                }
                check_live_loans(flow, witness, s, on, false, false, false, None, &mut loans_checked)?;
            }
            StmtKind::Return => {
                if num_locals > 0 && any_uninit_overlap(flow, uninit_row, flow.local_place(Local(0)), true) {
                    return Err(FlowCertError::UseAfterMoveOrUninit { point: su, local: 0 });
                }
                // The obligation survives moving the pointer, so it is independent of
                // both the pointer's initialization bit and local liveness.
                for &l in &flow.out_params {
                    if l.0 == 0 || l.0 > flow.args {
                        continue;
                    }
                    let mut has_pointee = false;
                    for (i, row) in flow.places.iter().enumerate() {
                        if row.local == l && row.parent.is_some() {
                            has_pointee |= row.depth == 1 && row.proj == Some(Proj::Deref);
                            if bit_get(uninit_row, i) {
                                return Err(FlowCertError::UseAfterMoveOrUninit { point: su, local: l.0 });
                            }
                        }
                    }
                    if !has_pointee {
                        return Err(FlowCertError::UseAfterMoveOrUninit { point: su, local: l.0 });
                    }
                }
                for li in 1..num_locals {
                    let Ok(lu) = u32::try_from(li) else { return Err(FlowCertError::DimensionMismatch) };
                    if witness.is_linear_local(Local(lu)) && witness.is_linear_live(s, Local(lu)) {
                        return Err(FlowCertError::LinearLeakAtExit { point: su, local: lu });
                    }
                }
            }
            StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
        }

        // Check every outgoing CFG edge `s -> q` preserves post(s) ⊆ pre(q).
        let mut edge_err: Option<FlowCertError> = None;
        flow.for_each_succ(s, |q| {
            if edge_err.is_some() {
                return;
            }
            edges_checked = edges_checked.saturating_add(1);
            if let Err(e) = check_edge(
                flow, witness, s, q, &out_targets, local_origins_sorted, subsets_sorted, &mut loans_checked,
            ) {
                edge_err = Some(e);
            }
        });
        if let Some(e) = edge_err {
            return Err(e);
        }
    }

    Ok(FlowSafetyProof {
        points_checked,
        edges_checked,
        loans_checked,
        witness_hash: compute_witness_hash(witness),
    })
}

fn check_dest<F: Allocator, A: Allocator>(
    flow: &Flow<F>, out_targets: &OutTargets<A>, w: &FlowSafetyWitness, s: Stmt, uninit_row: &[u64],
    ops: &[Operand], dest: Place, loans_checked: &mut usize,
) -> Result<(), FlowCertError> {
    let missing_parent = match out_targets.alias_parent(flow, s, dest) {
        Err(()) => true,
        Ok(None) => false,
        Ok(Some(parent)) => bit_get(uninit_row, parent.index()),
    };
    if flow.is_out_root(dest) || missing_parent {
        return Err(FlowCertError::UseAfterMoveOrUninit { point: s.0, local: flow.place(dest).local.0 });
    }
    let mut cur = dest;
    while let Some(parent) = flow.place(cur).parent {
        let load = matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox));
        cur = parent;
        if bit_get(uninit_row, cur.index())
            || (load && any_uninit_overlap(flow, uninit_row, cur, false))
            || ops.iter().any(|&op| matches!(op, Operand::Move(mp) if flow.is_prefix(mp, cur)
                || (load && flow.last_deref_depth(mp) <= flow.place(cur).depth
                    && places_overlap(flow, mp, false, cur, false))))
        {
            return Err(FlowCertError::UseAfterMoveOrUninit { point: s.0, local: flow.place(cur).local.0 });
        }
    }
    check_live_loans(flow, w, s, dest, true, false, false, None, loans_checked)?;
    Ok(())
}

// Killing the reference does not destroy the caller's storage.
fn value_contains<F: Allocator>(flow: &Flow<F>, p: Place, q: Place) -> bool {
    p == q || (!flow.is_out_root(p) && flow.is_prefix(p, q))
}

fn check_edge<F: Allocator, A: Allocator + Copy>(
    flow: &Flow<F>, w: &FlowSafetyWitness, s: Stmt, q: Stmt,
    out_targets: &OutTargets<A>,
    local_origins_sorted: bool, subsets_sorted: bool, loans_checked: &mut usize,
) -> Result<(), FlowCertError> {
    if q.index() >= w.num_points {
        return Err(FlowCertError::DimensionMismatch);
    }
    if !w.is_reachable(q) {
        return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "reachable" });
    }
    let (lw_plc, lw_loc, lw_loan) = (w.place_words(), w.local_words(), w.loan_words());
    let (si, qi) = (s.index(), q.index());
    let (Some(u_s), Some(u_q)) = (row_slice(&w.uninit_bits, si, lw_plc), row_slice(&w.uninit_bits, qi, lw_plc)) else {
        return Err(FlowCertError::DimensionMismatch);
    };
    for wi in 0..lw_plc {
        let base = wi * 64;
        let end = (base + 64).min(w.num_places);
        let mut word = u_s[wi] & word_mask(wi, w.num_places);
        for_each_init_effect(flow, out_targets, s, |p, initialized| {
            for r in base..end {
                if u32::try_from(r).map_or(false, |ru| value_contains(flow, p, Place(ru))) {
                    let bit = 1u64 << (r - base);
                    if initialized {
                        word &= !bit;
                    } else {
                        word |= bit;
                    }
                }
            }
        });
        if (word & !u_q[wi]) != 0 {
            return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "uninit" });
        }
    }

    let (Some(lin_s), Some(lin_q)) = (
        row_slice(&w.linear_live_at_point, si, lw_loc),
        row_slice(&w.linear_live_at_point, qi, lw_loc),
    ) else { return Err(FlowCertError::DimensionMismatch) };
    let (Some(ll_s), Some(ll_q)) = (
        row_slice(&w.live_locals_at_point, si, lw_loc),
        row_slice(&w.live_locals_at_point, qi, lw_loc),
    ) else { return Err(FlowCertError::DimensionMismatch) };
    let def = stmt_def(flow, s);
    for wi in 0..lw_loc {
        let mask = word_mask(wi, w.num_locals);
        let mut post_lin = lin_s[wi] & mask;
        if w.linear_mask[wi] != 0 && matches!(flow.stmt(s).kind, StmtKind::Assign { .. } | StmtKind::Call { .. }) {
            let mut overwrite = None;
            for_each_init_effect(flow, out_targets, s, |p, initialized| {
                let row = flow.place(p);
                let l = row.local;
                if row.depth == 0 && l.index() / 64 == wi && w.is_linear_local(l) {
                    let bit = 1u64 << (l.index() % 64);
                    if initialized {
                        if post_lin & bit != 0 {
                            overwrite = Some(l);
                        }
                        post_lin |= bit;
                    } else {
                        post_lin &= !bit;
                    }
                }
            });
            if let Some(l) = overwrite {
                return Err(FlowCertError::LinearLeakAtExit { point: s.0, local: l.0 });
            }
        }
        if (post_lin & !lin_q[wi]) != 0 {
            return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "linear_live" });
        }
        let mut need_live = ll_q[wi] & mask;
        if let Some(d) = def.filter(|d| d.index() / 64 == wi) {
            need_live &= !(1u64 << (d.index() % 64));
        }
        if (need_live & !ll_s[wi]) != 0 {
            return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "live_locals" });
        }
    }

    let (Some(loans_q), Some(act_s), Some(act_q)) = (
        row_slice(&w.live_loans_at_point, qi, lw_loan),
        row_slice(&w.active_loans_at_point, si, lw_loan),
        row_slice(&w.active_loans_at_point, qi, lw_loan),
    ) else { return Err(FlowCertError::DimensionMismatch) };
    let live_local_count: usize = ll_q
        .iter()
        .enumerate()
        .map(|(wi, &word)| usize::try_from((word & word_mask(wi, w.num_locals)).count_ones()).unwrap_or(0))
        .sum();
    let stmt_subsets = stmt_subsets_slice(flow, s, subsets_sorted);
    let borrow_origin = match flow.stmt(s).kind {
        StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } => Some(flow.loan(loan).origin),
        StmtKind::Assign { value: Value::Use(_) | Value::Aggregate(_), .. }
        | StmtKind::Call { .. }
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::Drop(_)
        | StmtKind::Activate(_)
        | StmtKind::Mention(_)
        | StmtKind::Goto(_)
        | StmtKind::Switch { .. }
        | StmtKind::Return
        | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => None,
    };
    if lw_loan > 0 {
        for oi in 0..w.num_origins {
            let Ok(ou) = u32::try_from(oi) else { return Err(FlowCertError::DimensionMismatch) };
            let o = Origin(ou);
            let Some(ol_s) = row_slice(&w.origin_loans_at_point, si * w.num_origins + oi, lw_loan) else {
                return Err(FlowCertError::DimensionMismatch);
            };
            if borrow_origin != Some(o) && ol_s.iter().all(|&word| word == 0) {
                continue;
            }
            let Some(ol_q) = row_slice(&w.origin_loans_at_point, qi * w.num_origins + oi, lw_loan) else {
                return Err(FlowCertError::DimensionMismatch);
            };
            let mut missing_live = false;
            let mut missing_ol = false;
            let mut bits_total = 0usize;
            for wi in 0..lw_loan {
                let post_w = post_origin_word(flow, w, s, o, wi);
                if post_w != 0 {
                    bits_total = bits_total.saturating_add(usize::try_from(post_w.count_ones()).unwrap_or(0));
                    missing_live |= (post_w & !loans_q[wi]) != 0;
                    missing_ol |= (post_w & !ol_q[wi]) != 0;
                }
            }
            if bits_total == 0 {
                continue;
            }
            if missing_live || missing_ol {
                let live_q = origin_is_live_fast(flow, w, q, ll_q, live_local_count, local_origins_sorted, o);
                if missing_live && live_q {
                    return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "live_loans" });
                }
                if missing_ol && (live_q || is_subset_mid_in(stmt_subsets, s, o)) {
                    return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "origin_loans" });
                }
                if live_q || is_subset_mid_in(stmt_subsets, s, o) {
                    *loans_checked = loans_checked.saturating_add(bits_total);
                }
            } else {
                *loans_checked = loans_checked.saturating_add(bits_total);
            }
        }
        for &(at, from, into) in stmt_subsets {
            if at != s {
                continue;
            }
            let Some(ol_q_into) = row_slice(&w.origin_loans_at_point, qi * w.num_origins + into.index(), lw_loan) else {
                return Err(FlowCertError::DimensionMismatch);
            };
            let ol_q_from = row_slice(&w.origin_loans_at_point, qi * w.num_origins + from.index(), lw_loan);
            let mut from_mid_cached: Option<bool> = None;
            let mut missing_live = false;
            let mut missing_ol = false;
            for wi in 0..lw_loan {
                let mut flow_w = post_origin_word(flow, w, s, from, wi);
                if let Some(qf) = ol_q_from {
                    let qfw = qf[wi] & word_mask(wi, w.num_loans);
                    if (qfw & !flow_w) != 0 {
                        let from_mid = *from_mid_cached.get_or_insert_with(|| is_subset_mid_in(stmt_subsets, s, from));
                        if from_mid {
                            flow_w |= qfw;
                        }
                    }
                }
                if flow_w != 0 {
                    missing_live |= (flow_w & !loans_q[wi]) != 0;
                    missing_ol |= (flow_w & !ol_q_into[wi]) != 0;
                }
            }
            if missing_live || missing_ol {
                let live_into = origin_is_live_fast(flow, w, q, ll_q, live_local_count, local_origins_sorted, into);
                if missing_live && live_into {
                    return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "live_loans" });
                }
                if missing_ol && (live_into || is_subset_mid_in(stmt_subsets, s, into)) {
                    return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "origin_loans" });
                }
            }
        }
    }
    for wi in 0..lw_loan {
        let mut word = act_s[wi] & word_mask(wi, w.num_loans);
        if matches!(flow.stmt(s).kind, StmtKind::Assign { .. } | StmtKind::Call { .. }) && word != 0 {
            let mut scan = word;
            let base = wi * 64;
            while scan != 0 {
                let off = usize::try_from(scan.trailing_zeros()).unwrap_or(0);
                scan &= scan - 1;
                if u32::try_from(base + off).map_or(false, |lu| stmt_kills_loan(flow, s, Loan(lu))) {
                    word &= !(1u64 << off);
                }
            }
        }
        if let StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } = flow.stmt(s).kind {
            if loan.index() / 64 == wi {
                word &= !(1u64 << (loan.index() % 64));
            }
        } else if let StmtKind::Activate(loan) = flow.stmt(s).kind {
            if loan.index() / 64 == wi {
                word |= 1u64 << (loan.index() % 64);
            }
        }
        if ((word & loans_q[wi]) & !act_q[wi]) != 0 {
            return Err(FlowCertError::EdgeNotPreserved { from: s.0, to: q.0, kind: "active_loans" });
        }
    }
    Ok(())
}

/// Verifies `witness` against `flow` AND enforces that every local in `linear_locals` is marked
/// linear in `witness.linear_mask` (preventing an untrusted emitter from dropping linear obligations).
pub fn verify_safety_witness_with_linear<F: Allocator>(
    flow: &Flow<F>,
    linear_locals: &[Local],
    witness: &FlowSafetyWitness,
) -> Result<FlowSafetyProof, FlowCertError> {
    for &l in linear_locals {
        if l.index() >= witness.num_locals {
            return Err(FlowCertError::DimensionMismatch);
        }
        if !witness.is_linear_local(l) {
            return Err(FlowCertError::EntryInvariantViolated { local: l.0 });
        }
    }
    verify_safety_witness(flow, witness)
}

// =========================================================================
// TCB VERIFIER END
// =========================================================================

// =========================================================================
// UNTRUSTED WITNESS EMITTER
// =========================================================================

fn union_slice(dst: &mut [u64], src: &[u64]) -> bool {
    let mut changed = false;
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        let prev = *d;
        *d |= s;
        changed |= *d != prev;
    }
    changed
}

#[derive(Debug)]
enum CandidateError {
    Emit(EmitWitnessError),
    Overwrite { point: u32, local: u32 },
}

impl From<crate::Bound> for CandidateError {
    fn from(cause: crate::Bound) -> Self {
        Self::Emit(EmitWitnessError::Matrix(cause))
    }
}

fn build_candidate_witness<'a, F: Allocator>(
    flow: &Flow<F>,
    linear_locals: &[Local],
) -> Result<
    LinearGuard<FlowSafetyWitness, impl FnOnce(FlowSafetyWitness) + 'a>,
    CandidateError,
>
using alloc: Alloc<'a> {
    let (witness, _) = build_candidate_witness_counted(flow, linear_locals, 4)?;
    Ok(witness)
}

fn build_candidate_witness_counted<'a, F: Allocator>(
    flow: &Flow<F>,
    linear_locals: &[Local],
    min_subset_edges: usize,
) -> Result<
    (LinearGuard<FlowSafetyWitness, impl FnOnce(FlowSafetyWitness) + 'a>, usize),
    CandidateError,
>
using alloc: Alloc<'a> {
    let mut subset_closures = 0usize;
    let num_points = flow.stmts.len();
    let num_places = flow.places.len();
    let num_loans = flow.loans.len();
    let Ok(num_locals) = usize::try_from(flow.locals) else {
        return Err(CandidateError::Emit(EmitWitnessError::EmptyFlow));
    };
    let Ok(num_origins) = usize::try_from(flow.origins) else {
        return Err(CandidateError::Emit(EmitWitnessError::EmptyFlow));
    };
    if flow.blocks.is_empty() || num_points == 0 {
        return Err(CandidateError::Emit(EmitWitnessError::EmptyFlow));
    }

    let lw_loc = crate::bits::words_for(num_locals);
    let lw_plc = crate::bits::words_for(num_places);
    let lw_loan = crate::bits::words_for(num_loans);
    let lw_pt = crate::bits::words_for(num_points);

    flow.validate().map_err(|_| CandidateError::Emit(EmitWitnessError::UnsafeFlow))?;
    let max_words = (usize::MAX / 2) / core::mem::size_of::<u64>();
    let matrix_len = |rows: usize, stride: usize| {
        rows.checked_mul(stride).filter(|&n| n <= max_words).ok_or(
            CandidateError::Emit(EmitWitnessError::BoundExceeded {
                what: "certificate matrix words",
                limit: crate::count64(max_words),
            }),
        )
    };
    let place_len = matrix_len(num_points, lw_plc)?;
    let loan_len = matrix_len(num_points, lw_loan)?;
    let local_len = matrix_len(num_points, lw_loc)?;
    let ol_stride = matrix_len(num_origins, lw_loan)?;
    let origin_len = matrix_len(num_points, ol_stride)?;
    let mut uninit_bits = guarded(Vec::from_elem(0u64, place_len));
    let mut live_loans_at_point = guarded(Vec::from_elem(0u64, loan_len));
    let mut linear_live_at_point = guarded(Vec::from_elem(0u64, local_len));
    let mut linear_mask = guarded(Vec::from_elem(0u64, lw_loc));
    for &l in linear_locals {
        if l.index() < num_locals {
            bit_put(&mut linear_mask, l.index(), true);
        }
    }
    let mut live_locals_at_point = guarded(Vec::from_elem(0u64, local_len));
    let mut active_loans_at_point = guarded(Vec::from_elem(0u64, loan_len));
    let mut origin_loans_at_point = guarded(Vec::from_elem(0u64, origin_len));
    let mut reachable_at_point = guarded(Vec::from_elem(0u64, lw_pt));

    // Pass 1: Reachability + DFS postorder from entry (reverse = RPO for 1-pass acyclic forward flow).
    let entry = flow.entry();
    let mut postorder = guarded(Vec::<Stmt>::with_capacity(num_points));
    let mut post_rank = guarded(Vec::from_elem(u32::MAX, num_points));
    {
        // Schedule each successor list once, in reverse stack order, even for wide switches.
        let mut dfs = guarded(Vec::<(Stmt, bool)>::with_capacity(num_points));
        dfs.push((entry, false));
        while let Some((s, exiting)) = dfs.pop() {
            if exiting {
                post_rank[s.index()] = u32::try_from(postorder.len()).unwrap_or(u32::MAX);
                postorder.push(s);
                continue;
            }
            if bit_get(&reachable_at_point, s.index()) {
                continue;
            }
            bit_put(&mut reachable_at_point, s.index(), true);
            dfs.push((s, true));
            let start = dfs.len();
            flow.for_each_succ(s, |q| {
                if q.index() < num_points && !bit_get(&reachable_at_point, q.index()) {
                    with alloc = alloc { dfs.push((q, false)); }
                }
            });
            dfs[start..].reverse();
        }
    }
    let num_reach = postorder.len();
    let mut worklist = BitWorklist::new_in(num_reach.max(1), alloc);

    // Precompute `places_by_local` CSR so Pass 2 prefix walks touch only places on one local.
    let mut pl_off = guarded(Vec::<usize>::from_elem(0, num_locals + 1));
    for row in &flow.places {
        let li = row.local.index();
        if li < num_locals {
            pl_off[li] += 1;
        }
    }
    let mut pl_total = 0usize;
    for c in pl_off[..num_locals].iter_mut() {
        let v = *c;
        *c = pl_total;
        pl_total += v;
    }
    pl_off[num_locals] = pl_total;
    let mut pl_cur = guarded(Vec::from_slice(&pl_off[..num_locals]));
    let mut pl_entries = guarded(Vec::<Place>::from_elem(Place(0), pl_total));
    for (qi, row) in flow.places.iter().enumerate() {
        let li = row.local.index();
        if let (true, Ok(qu)) = (li < num_locals, u32::try_from(qi)) {
            let pos = pl_cur[li];
            pl_entries[pos] = Place(qu);
            pl_cur[li] = pos + 1;
        }
    }

    // Pass 2: Forward uninit (place-grained) + linear_live fixed-point in RPO.
    let out_targets = OutTargets::new_in(flow, alloc);
    for qi in 0..num_places {
        let Ok(qu) = u32::try_from(qi) else { return Err(CandidateError::Emit(EmitWitnessError::UnsafeFlow)) };
        if flow.is_entry_initialized(Place(qu)) {
            continue;
        }
        if let Some(r) = row_slice_mut(&mut uninit_bits, entry.index(), lw_plc) {
            bit_put(r, qi, true);
        }
    }
    for li in 0..num_locals {
        if !u32::try_from(li).map_or(false, |lu| lu >= 1 && lu <= flow.args) || !bit_get(&linear_mask, li) {
            continue;
        }
        if let Some(r) = row_slice_mut(&mut linear_live_at_point, entry.index(), lw_loc) {
            bit_put(r, li, true);
        }
    }

    let mut post_u = guarded(Vec::from_elem(0u64, lw_plc));
    let mut post_lin = guarded(Vec::from_elem(0u64, lw_loc));

    // Even an all-zero input can generate facts, e.g. StorageDead after the last initialization.
    for rank in 0..num_reach {
        worklist.push(rank);
    }
    let fwd_limit = u64::try_from(num_points)
        .unwrap_or(u64::MAX)
        .saturating_mul(crate::count64(num_places).saturating_add(crate::count64(num_locals)).saturating_add(2))
        .saturating_mul(4)
        .saturating_add(64);
    let mut steps = 0u64;
    while let Some(rpo_r) = worklist.pop_min() {
        let s = postorder[num_reach - 1 - rpo_r];
        let si = s.index();
        if steps >= fwd_limit {
            return Err(CandidateError::Emit(EmitWitnessError::BoundExceeded {
                what: "cert forward uninit/linear dataflow",
                limit: fwd_limit,
            }));
        }
        steps += 1;
        if let Some(r) = row_slice(&uninit_bits, si, lw_plc) {
            post_u.copy_from_slice(r);
        }
        if let Some(r) = row_slice(&linear_live_at_point, si, lw_loc) {
            post_lin.copy_from_slice(r);
        }
        // Only operand moves consume linear values. Drops and storage changes
        // leave their obligations for the verifier to reject.
        let transfer_linear = matches!(flow.stmt(s).kind, StmtKind::Assign { .. } | StmtKind::Call { .. });
        let mut overwrite = None;
        for_each_init_effect(flow, &out_targets, s, |p, initialized| {
            let row = flow.place(p);
            let li = row.local.index();
            if li < num_locals {
                for &rp in &pl_entries[pl_off[li]..pl_off[li + 1]] {
                    if value_contains(flow, p, rp) {
                        bit_put(&mut post_u, rp.index(), !initialized);
                    }
                }
                if transfer_linear && row.depth == 0 && bit_get(&linear_mask, li) {
                    if initialized && bit_get(&post_lin, li) {
                        overwrite = Some(row.local);
                    }
                    bit_put(&mut post_lin, li, initialized);
                }
            }
        });
        if let Some(l) = overwrite {
            return Err(CandidateError::Overwrite { point: s.0, local: l.0 });
        }
        flow.for_each_succ(s, |q| {
            let qi = q.index();
            let mut grew = false;
            if let Some(r) = row_slice_mut(&mut uninit_bits, qi, lw_plc) {
                grew |= union_slice(r, &post_u);
            }
            if let Some(r) = row_slice_mut(&mut linear_live_at_point, qi, lw_loc) {
                grew |= union_slice(r, &post_lin);
            }
            if grew && post_rank[qi] != u32::MAX {
                worklist.push(num_reach - 1 - crate::wide(post_rank[qi]));
            }
        });
    }

    // Pass 3: Backward local liveness fixed-point over reachable statements in postorder.
    let mut pred_counts = guarded(Vec::from_elem(0usize, num_points + 1));
    for &s in postorder.as_slice() {
        flow.for_each_succ(s, |q| {
            if q.index() < num_points {
                let count = &mut pred_counts[q.index()];
                *count = count.saturating_add(1);
            }
        });
    }
    let mut total_edges = 0usize;
    for c in pred_counts[..num_points].iter_mut() {
        let v = *c;
        *c = total_edges;
        let max_edges = (usize::MAX / 2) / core::mem::size_of::<Stmt>();
        total_edges = total_edges.checked_add(v).filter(|&n| n <= max_edges).ok_or(
            CandidateError::Emit(EmitWitnessError::BoundExceeded {
                what: "certificate predecessor edges",
                limit: crate::count64(max_edges),
            }),
        )?;
    }
    pred_counts[num_points] = total_edges;
    let mut pred_cursor = guarded(Vec::from_slice(&pred_counts[..num_points]));
    let mut pred_list = guarded(Vec::from_elem(Stmt(0), total_edges));
    for &s in postorder.as_slice() {
        flow.for_each_succ(s, |q| {
            if q.index() < num_points {
                let pos = pred_cursor[q.index()];
                pred_list[pos] = s;
                pred_cursor[q.index()] = pos + 1;
            }
        });
    }

    let local_origins_sorted = flow.local_origins.windows(2).all(|w| w[0] <= w[1]);
    for &s in postorder.as_slice() {
        let si = s.index();
        let mut any = false;
        if let Some(row) = row_slice_mut(&mut live_locals_at_point, si, lw_loc) {
            for_each_stmt_use(flow, &out_targets, s, local_origins_sorted, |l| {
                if l.index() < num_locals {
                    bit_put(row, l.index(), true);
                    any = true;
                }
            });
        }
        if any {
            worklist.push(crate::wide(post_rank[si]));
        }
    }
    let mut needed = guarded(Vec::from_elem(0u64, lw_loc));
    let bwd_limit = u64::try_from(num_points)
        .unwrap_or(u64::MAX)
        .saturating_mul(crate::count64(num_locals).saturating_add(2))
        .saturating_mul(4)
        .saturating_add(64);
    steps = 0;
    while let Some(pr) = worklist.pop_min() {
        let q = postorder[pr];
        let qi = q.index();
        if steps >= bwd_limit {
            return Err(CandidateError::Emit(EmitWitnessError::BoundExceeded {
                what: "cert backward local liveness",
                limit: bwd_limit,
            }));
        }
        steps += 1;
        let preds = &pred_list[pred_counts[qi]..pred_counts[qi + 1]];
        for &p in preds {
            let pi = p.index();
            if let Some(rq) = row_slice(&live_locals_at_point, qi, lw_loc) {
                needed.copy_from_slice(rq);
            }
            if let Some(d) = stmt_def(flow, p) {
                bit_put(&mut needed, d.index(), false);
            }
            let grew = row_slice_mut(&mut live_locals_at_point, pi, lw_loc)
                .map_or(false, |rp| union_slice(rp, &needed));
            if grew && post_rank[pi] != u32::MAX {
                worklist.push(crate::wide(post_rank[pi]));
            }
        }
    }

    // Pass 4: Forward origin-loans, live-loans, and two-phase activation fixed-point in RPO.
    if num_loans > 0 && num_origins > 0 {
        // Precompute CSRs: `subsets_by_stmt`, `origins_by_local`, `loans_by_local`, and `placeholders`.
        let mut sub_off = guarded(Vec::<usize>::from_elem(0, num_points + 1));
        for &(at, _, _) in &flow.subsets {
            if at.index() < num_points {
                sub_off[at.index()] += 1;
            }
        }
        let mut sub_total = 0usize;
        for c in sub_off[..num_points].iter_mut() {
            let v = *c;
            *c = sub_total;
            sub_total += v;
        }
        sub_off[num_points] = sub_total;
        let mut sub_cur = guarded(Vec::from_slice(&sub_off[..num_points]));
        let mut sub_entries = guarded(Vec::<(Origin, Origin)>::from_elem((Origin(0), Origin(0)), sub_total));
        for &(at, from, into) in &flow.subsets {
            if at.index() < num_points {
                let pos = sub_cur[at.index()];
                sub_entries[pos] = (from, into);
                sub_cur[at.index()] = pos + 1;
            }
        }

        let mut lo_off = guarded(Vec::<usize>::from_elem(0, num_locals + 1));
        for &(l, _) in &flow.local_origins {
            if l.index() < num_locals {
                lo_off[l.index()] += 1;
            }
        }
        let mut lo_total = 0usize;
        for c in lo_off[..num_locals].iter_mut() {
            let v = *c;
            *c = lo_total;
            lo_total += v;
        }
        lo_off[num_locals] = lo_total;
        let mut lo_cur = guarded(Vec::from_slice(&lo_off[..num_locals]));
        let mut lo_entries = guarded(Vec::<Origin>::from_elem(Origin(0), lo_total));
        for &(l, o) in &flow.local_origins {
            if l.index() < num_locals {
                let pos = lo_cur[l.index()];
                lo_entries[pos] = o;
                lo_cur[l.index()] = pos + 1;
            }
        }

        let mut lbl_off = guarded(Vec::<usize>::from_elem(0, num_locals + 1));
        for row in &flow.loans {
            let li = flow.place(row.place).local.index();
            if li < num_locals {
                lbl_off[li] += 1;
            }
        }
        let mut lbl_total = 0usize;
        for c in lbl_off[..num_locals].iter_mut() {
            let v = *c;
            *c = lbl_total;
            lbl_total += v;
        }
        lbl_off[num_locals] = lbl_total;
        let mut lbl_cur = guarded(Vec::from_slice(&lbl_off[..num_locals]));
        let mut lbl_entries = guarded(Vec::<Loan>::from_elem(Loan(0), lbl_total));
        for (i, row) in flow.loans.iter().enumerate() {
            let li = flow.place(row.place).local.index();
            if let (true, Ok(lu)) = (li < num_locals, u32::try_from(i)) {
                let pos = lbl_cur[li];
                lbl_entries[pos] = Loan(lu);
                lbl_cur[li] = pos + 1;
            }
        }

        let mut placeholders = guarded(Vec::<Origin>::new());
        for (oi, &is_ph) in flow.placeholder.iter().enumerate() {
            if let (true, Ok(ou)) = (is_ph, u32::try_from(oi)) {
                placeholders.push(Origin(ou));
            }
        }

        let mut post_ol = guarded(Vec::from_elem(0u64, ol_stride));
        let mut post_act = guarded(Vec::from_elem(0u64, lw_loan));
        let mut kill_mask = guarded(Vec::from_elem(0u64, lw_loan));
        let mut live_for_q = guarded(Vec::from_elem(0u64, lw_loan));
        let mut act_for_q = guarded(Vec::from_elem(0u64, lw_loan));
        let mut live_q_gen = guarded(Vec::<u32>::from_elem(0u32, num_origins));
        let mut cur_gen = 0u32;
        let mut mid_flags = guarded(Vec::<u8>::from_elem(0u8, num_origins));
        let mut sub_head = guarded(Vec::<u32>::from_elem(u32::MAX, num_origins));
        let mut sub_next = guarded(Vec::<u32>::new());
        let mut sub_in_q = guarded(Vec::<u8>::from_elem(0u8, num_origins));
        let mut sub_q = guarded(Vec::<Origin>::new());

        for &s in postorder.as_slice() {
            let si = s.index();
            if matches!(
                flow.stmt(s).kind,
                StmtKind::Assign { value: Value::Borrow { .. }, .. } | StmtKind::Activate(_)
            ) {
                worklist.push(num_reach - 1 - crate::wide(post_rank[si]));
            }
        }
        let loan_limit = u64::try_from(num_points)
            .unwrap_or(u64::MAX)
            .saturating_mul(crate::count64(num_origins).saturating_mul(crate::count64(num_loans))
                .saturating_add(crate::count64(num_loans)).saturating_add(2))
            .saturating_mul(4)
            .saturating_add(64);
        steps = 0;
        while let Some(rpo_r) = worklist.pop_min() {
            let s = postorder[num_reach - 1 - rpo_r];
            let si = s.index();
            if steps >= loan_limit {
                return Err(CandidateError::Emit(EmitWitnessError::BoundExceeded {
                    what: "cert loan/origin dataflow",
                    limit: loan_limit,
                }));
            }
            steps += 1;
            if let Some(src) = row_slice(&origin_loans_at_point, si, ol_stride) {
                post_ol.copy_from_slice(src);
            }
            if let Some(src) = row_slice(&active_loans_at_point, si, lw_loan) {
                post_act.copy_from_slice(src);
            }
            if let StmtKind::Assign { dest, .. } | StmtKind::Call { dest, .. } = flow.stmt(s).kind {
                let dli = flow.place(dest).local.index();
                if dli < num_locals {
                    let same_local = &lbl_entries[lbl_off[dli]..lbl_off[dli + 1]];
                    if !same_local.is_empty() {
                        let mut any_killed = false;
                        for &loan in same_local {
                            if stmt_kills_loan(flow, s, loan) {
                                if !any_killed {
                                    kill_mask.fill(0);
                                    any_killed = true;
                                }
                                bit_put(&mut kill_mask, loan.index(), true);
                            }
                        }
                        if any_killed {
                            for wi in 0..lw_loan {
                                post_act[wi] &= !kill_mask[wi];
                            }
                            for oi in 0..num_origins {
                                let base = oi * lw_loan;
                                for wi in 0..lw_loan {
                                    post_ol[base + wi] &= !kill_mask[wi];
                                }
                            }
                        }
                    }
                }
            }
            if let StmtKind::Assign { value: Value::Borrow { loan, .. }, .. } = flow.stmt(s).kind {
                let orig = flow.loan(loan).origin;
                if let Some(row) = row_slice_mut(&mut post_ol, orig.index(), lw_loan) {
                    bit_put(row, loan.index(), true);
                }
                bit_put(&mut post_act, loan.index(), false);
            } else if let StmtKind::Activate(loan) = flow.stmt(s).kind {
                bit_put(&mut post_act, loan.index(), true);
            }
            // Close `post_ol` under subsets at `s`. Each matrix row gathers the origins
            // that flow into it, so a subset (from, into) sets the entry (into, from).
            let s_subs = &sub_entries[sub_off[si]..sub_off[si + 1]];
            for &(from, into) in s_subs {
                if from.index() < num_origins {
                    mid_flags[from.index()] |= 1;
                }
                if into.index() < num_origins {
                    mid_flags[into.index()] |= 2;
                }
            }
            let mut squared = None;
            if s_subs.len() >= min_subset_edges && (2..=256).contains(&num_origins) {
                let mut adjacency_data = guarded(scratch_words(bit_matrix_words(num_origins, num_origins))?);
                let mut adjacency = BitMatrixMut::new(num_origins, num_origins, &mut adjacency_data)?;
                for &(from, into) in s_subs {
                    if from.index() < num_origins && into.index() < num_origins {
                        adjacency.set(into.index(), from.index())?;
                    }
                }
                let (closure, stats) = reflexive_transitive_closure(adjacency.as_view())?;
                let closure = guarded(closure);
                debug_assert!(stats.squaring_steps > 0);
                squared = Some(guarded(apply_closure_to_rows(
                    BitMatrixView::new(num_origins, num_origins, &closure)?,
                    &post_ol,
                    lw_loan,
                )?));
                subset_closures = subset_closures.saturating_add(1);
            } else if !s_subs.is_empty() {
                sub_next.clear();
                sub_next.resize(s_subs.len(), u32::MAX);
                sub_q.clear();
                for (ei, &(from, into)) in s_subs.iter().enumerate() {
                    let fi = from.index();
                    let ii = into.index();
                    if from != into && fi < num_origins && ii < num_origins {
                        sub_next[ei] = sub_head[fi];
                        sub_head[fi] = u32::try_from(ei).unwrap_or(u32::MAX);
                        if sub_in_q[fi] == 0 {
                            let f_off = fi * lw_loan;
                            if post_ol[f_off..f_off + lw_loan].iter().any(|&w| w != 0) {
                                sub_in_q[fi] = 1;
                                sub_q.push(from);
                            }
                        }
                    }
                }
                let mut qh = 0usize;
                while qh < sub_q.len() {
                    let u = sub_q[qh];
                    qh += 1;
                    let ui = u.index();
                    sub_in_q[ui] = 0;
                    let f_off = ui * lw_loan;
                    let mut ei = sub_head[ui];
                    while ei != u32::MAX {
                        let (_, into) = s_subs[crate::wide(ei)];
                        let ii = into.index();
                        let i_off = ii * lw_loan;
                        let mut grew = false;
                        for wi in 0..lw_loan {
                            let next = post_ol[i_off + wi] | post_ol[f_off + wi];
                            if next != post_ol[i_off + wi] {
                                post_ol[i_off + wi] = next;
                                grew = true;
                            }
                        }
                        if grew && sub_head[ii] != u32::MAX && sub_in_q[ii] == 0 {
                            sub_in_q[ii] = 1;
                            sub_q.push(into);
                        }
                        ei = sub_next[crate::wide(ei)];
                    }
                }
                for &(from, _) in s_subs {
                    let fi = from.index();
                    if fi < num_origins {
                        sub_head[fi] = u32::MAX;
                        sub_in_q[fi] = 0;
                    }
                }
            }

            let closed = squared.as_ref().map(|rows| rows.as_slice()).unwrap_or(post_ol.as_slice());
            flow.for_each_succ(s, |q| {
                let qi = q.index();
                cur_gen = cur_gen.wrapping_add(1);
                if cur_gen == 0 {
                    live_q_gen.fill(0);
                    cur_gen = 1;
                }
                for &ph in placeholders.as_slice() {
                    live_q_gen[ph.index()] = cur_gen;
                }
                if let Some(ll_q) = row_slice(&live_locals_at_point, qi, lw_loc) {
                    for (wi, &word) in ll_q.iter().enumerate() {
                        let mut bits = word & word_mask(wi, num_locals);
                        let base = wi * 64;
                        while bits != 0 {
                            let off = usize::try_from(bits.trailing_zeros()).unwrap_or(0);
                            bits &= bits - 1;
                            let li = base + off;
                            for &o in &lo_entries[lo_off[li]..lo_off[li + 1]] {
                                live_q_gen[o.index()] = cur_gen;
                            }
                        }
                    }
                }

                let mut grew = false;
                live_for_q.fill(0);
                for oi in 0..num_origins {
                    let src_start = oi * lw_loan;
                    let src_slice = &closed[src_start..src_start + lw_loan];
                    if src_slice.iter().all(|&w| w == 0) {
                        continue;
                    }
                    let live_q = live_q_gen[oi] == cur_gen;
                    let mid_s = mid_flags[oi] == 3;
                    if !live_q && !mid_s {
                        continue;
                    }
                    let dst_row = qi * num_origins + oi;
                    if let Some(dst) = row_slice_mut(&mut origin_loans_at_point, dst_row, lw_loan) {
                        grew |= union_slice(dst, src_slice);
                    }
                    if live_q {
                        for (d, &src_w) in live_for_q.iter_mut().zip(src_slice.iter()) {
                            *d |= src_w;
                        }
                    }
                }
                if let Some(dst) = row_slice_mut(&mut live_loans_at_point, qi, lw_loan) {
                    grew |= union_slice(dst, &live_for_q);
                }
                for wi in 0..lw_loan {
                    act_for_q[wi] = post_act[wi] & live_for_q[wi];
                }
                if let Some(dst) = row_slice_mut(&mut active_loans_at_point, qi, lw_loan) {
                    grew |= union_slice(dst, &act_for_q);
                }
                if grew && post_rank[qi] != u32::MAX {
                    worklist.push(num_reach - 1 - crate::wide(post_rank[qi]));
                }
            });

            if !s_subs.is_empty() {
                for &(from, into) in s_subs {
                    if from.index() < num_origins {
                        mid_flags[from.index()] = 0;
                    }
                    if into.index() < num_origins {
                        mid_flags[into.index()] = 0;
                    }
                }
            }
        }
    }

    let witness = guarded(FlowSafetyWitness {
        num_points,
        num_locals,
        num_places,
        num_loans,
        num_origins,
        uninit_bits: LinearGuard::dismiss(uninit_bits),
        live_loans_at_point: LinearGuard::dismiss(live_loans_at_point),
        linear_live_at_point: LinearGuard::dismiss(linear_live_at_point),
        linear_mask: LinearGuard::dismiss(linear_mask),
        live_locals_at_point: LinearGuard::dismiss(live_locals_at_point),
        active_loans_at_point: LinearGuard::dismiss(active_loans_at_point),
        origin_loans_at_point: LinearGuard::dismiss(origin_loans_at_point),
        reachable_at_point: LinearGuard::dismiss(reachable_at_point),
    });
    Ok((witness, subset_closures))
}

/// Untrusted witness emitter for a [`Flow`] with no linear locals.
pub fn emit_safety_witness<'a, F: Allocator>(
    flow: &Flow<F>,
) -> Result<
    LinearGuard<FlowSafetyWitness, impl FnOnce(FlowSafetyWitness) + 'a>,
    EmitWitnessError,
>
using alloc: Alloc<'a> {
    emit_safety_witness_with_linear(flow, &[])
}

/// Untrusted witness emitter for a [`Flow`] with explicit linear locals.
pub fn emit_safety_witness_with_linear<'a, F: Allocator>(
    flow: &Flow<F>,
    linear_locals: &[Local],
) -> Result<
    LinearGuard<FlowSafetyWitness, impl FnOnce(FlowSafetyWitness) + 'a>,
    EmitWitnessError,
>
using alloc: Alloc<'a> {
    let witness = build_candidate_witness(flow, linear_locals).map_err(|error| match error {
        CandidateError::Emit(cause) => cause,
        CandidateError::Overwrite { .. } => EmitWitnessError::UnsafeFlow,
    })?;
    match verify_safety_witness_with_linear(flow, linear_locals, &witness) {
        Ok(_) => Ok(witness),
        Err(_) => Err(EmitWitnessError::UnsafeFlow),
    }
}

/// Zero-allocation O(S) linear fast-path move + borrow + TCB certificate verifier for trivial
/// acyclic straight-line bodies (no loops, no branches/joins, no subset/reborrow edges, no
/// placeholder outlives constraints, single-assignment loan owners).
///
/// Returns `Some(FlowSafetyProof)` ONLY when the body is mathematically proven move-safe and
/// borrow-safe under exact point-by-point initialization and NLL loan liveness. Any non-trivial
/// CFG, subset/reborrow flow, placeholder, `&out`, or candidate move/borrow violation returns
/// `None` so the caller runs the full `moves` + `loans` (tier one / Polonius tier two) +
/// `certify_flow` pipeline with identical diagnostics and `LoanParts` (Rule 4).
pub(crate) fn try_certify_linear_flow<F: Allocator>(flow: &Flow<F>) -> Option<FlowSafetyProof> {
    const MAX_BLOCKS: usize = 64;
    const MAX_STMTS: usize = 256;
    const MAX_LOCALS: usize = 64;
    const MAX_PLACES: usize = 64;
    const MAX_LOANS: usize = 32;

    let num_blocks = flow.blocks.len();
    let num_points = flow.stmts.len();
    let num_places = flow.places.len();
    let num_loans = flow.loans.len();
    let num_locals = usize::try_from(flow.locals).ok()?;
    let num_origins = usize::try_from(flow.origins).ok()?;

    if num_blocks == 0
        || num_points == 0
        || num_blocks > MAX_BLOCKS
        || num_points > MAX_STMTS
        || num_locals > MAX_LOCALS
        || num_places > MAX_PLACES
        || num_loans > MAX_LOANS
        || flow.placeholder.len() != num_origins
        || !flow.subsets.is_empty()
        || !flow.known.is_empty()
        || !flow.out_params.is_empty()
        || flow.placeholder.iter().any(|&p| p)
        || flow.loans.iter().any(|l| {
            l.kind == BorrowKind::Out
                || l.origin.index() >= num_origins
                || l.place.index() >= num_places
        })
        || flow.places.iter().any(|p| p.local.index() >= num_locals)
        || flow
            .local_origins
            .iter()
            .any(|&(l, o)| l.index() >= num_locals || o.index() >= num_origins)
    {
        return None;
    }

    // 1. Walk the CFG linearly from `flow.entry()`'s block. Reject any branch, suspend, cycle,
    //    or unreachable block so every statement has a unique linear execution order `0..n`.
    let entry_stmt = flow.entry();
    let entry_block = *flow.stmt_block.get(entry_stmt.index())?;
    let mut visited_blocks = 0u64;
    let mut order = [Stmt(0); MAX_STMTS];
    let mut stmt_pos = [u16::MAX; MAX_STMTS];
    let mut n = 0usize;
    let mut cur_block = entry_block;
    loop {
        let bi = cur_block.index();
        if bi >= num_blocks || ((visited_blocks >> bi) & 1) != 0 {
            return None;
        }
        visited_blocks |= 1u64 << bi;
        let range = flow.blocks[bi];
        if range.start >= range.end || crate::wide(range.end) > num_points {
            return None;
        }
        for s_raw in range.start..range.end {
            // The compact path assumes no address escapes and only checks
            // operand initialization. Delegate pointer prefixes to the full verifier.
            if n >= MAX_STMTS || flow.raw_address(Stmt(s_raw)).is_some() {
                return None;
            }
            let pos_u16 = u16::try_from(n).ok()?;
            order[n] = Stmt(s_raw);
            stmt_pos[crate::wide(s_raw)] = pos_u16;
            n += 1;
        }
        let term = flow.stmt(Stmt(range.end - 1)).kind;
        match term {
            StmtKind::Goto(next) => cur_block = next,
            StmtKind::Return | StmtKind::Unreachable => break,
            StmtKind::Switch { .. }
            | StmtKind::Suspend { .. }
            | StmtKind::Assign { .. }
            | StmtKind::Call { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::Drop(_)
            | StmtKind::Activate(_)
            | StmtKind::Mention(_) => return None,
        }
    }
    if usize::try_from(visited_blocks.count_ones()).ok()? != num_blocks || n != num_points {
        return None;
    }

    // 2. Build per-local place bitmasks and verify single-owner / single-assignment loan discipline.
    let mut local_places = [0u64; MAX_LOCALS];
    for (pi, row) in flow.places.iter().enumerate() {
        local_places[row.local.index()] |= 1u64 << pi;
    }

    let mut loan_issue_pos = [u16::MAX; MAX_LOANS];
    let mut loan_owner = [Local(0); MAX_LOANS];
    let mut loan_owner_mask = 0u64;
    for (li, row) in flow.loans.iter().enumerate() {
        let pos = *stmt_pos.get(row.at.index())?;
        if pos == u16::MAX {
            return None;
        }
        let StmtKind::Assign { dest, value: Value::Borrow { loan, .. } } = flow.stmt(row.at).kind
        else {
            return None;
        };
        if loan.index() != li || flow.place(dest).depth != 0 {
            return None;
        }
        let owner = flow.place(dest).local;
        // Every `(local, origin)` entry mentioning `row.origin` must belong solely to `owner`
        // (no other local can hold or keep `row.origin` live).
        for &(loc, orig) in flow.local_origins.iter() {
            if orig == row.origin && loc != owner {
                return None;
            }
        }
        loan_issue_pos[li] = pos;
        loan_owner[li] = owner;
        loan_owner_mask |= 1u64 << owner.index();
    }

    // Verify single-assignment & non-escaping discipline for loan-owning locals:
    // a loan owner may only be assigned at its issuing Borrow statement (never reassigned) and
    // must not be copied/moved whole into another `Assign`/`Aggregate` (preventing untracked
    // reference copies even on hand-built flows without subset edges).
    if loan_owner_mask != 0 {
        let mut owner_assigns = [0u8; MAX_LOCALS];
        for &stmt in &order[..n] {
            match flow.stmt(stmt).kind {
                StmtKind::Assign { dest, value } => {
                    let dl = flow.place(dest).local.index();
                    if ((loan_owner_mask >> dl) & 1) != 0 {
                        if flow.place(dest).depth != 0
                            || !matches!(value, Value::Borrow { .. })
                            || owner_assigns[dl] != 0
                        {
                            return None;
                        }
                        owner_assigns[dl] = 1;
                    }
                    let mut bad_escape = false;
                    crate::moves::for_each_operand(flow, value, |op| {
                        if let Operand::Copy(p) | Operand::Move(p) = op {
                            bad_escape |= flow.place(p).depth == 0
                                && ((loan_owner_mask >> flow.place(p).local.index()) & 1) != 0;
                        }
                    });
                    if bad_escape {
                        return None;
                    }
                }
                StmtKind::Call { dest, .. } => {
                    let dl = flow.place(dest).local.index();
                    if ((loan_owner_mask >> dl) & 1) != 0 {
                        return None;
                    }
                }
                StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_)
                | StmtKind::Drop(_)
                | StmtKind::Activate(_)
                | StmtKind::Mention(_)
                | StmtKind::Goto(_)
                | StmtKind::Switch { .. }
                | StmtKind::Return
                | StmtKind::Unreachable
                | StmtKind::Suspend { .. } => {}
            }
        }
    }

    // 3. Single reverse scan: exact `last_use[local]` over the linear execution order.
    // The fast path excludes all out parameters and loans, so this stays empty.
    let out_targets = OutTargets::new_in(flow, flow.stmts.allocator());
    let local_origins_sorted = flow.local_origins.windows(2).all(|w| w[0] <= w[1]);
    let mut last_use = [u16::MAX; MAX_LOCALS];
    for pos in (0..n).rev() {
        let pos_u16 = u16::try_from(pos).ok()?;
        for_each_stmt_use(flow, &out_targets, order[pos], local_origins_sorted, |loc| {
            let li = loc.index();
            if li < MAX_LOCALS && last_use[li] == u16::MAX {
                last_use[li] = pos_u16;
            }
        });
    }

    // 4. Single forward scan: check live-loan conflicts and exact point-by-point initialization.
    let mut uninit = 0u64;
    for (pi, row) in flow.places.iter().enumerate() {
        let is_param = row.local.0 >= 1 && row.local.0 <= flow.args;
        if !is_param {
            uninit |= 1u64 << pi;
        }
    }

    let overlaps_uninit = |uninit_bits: u64, q: Place| -> bool {
        let mut bits = uninit_bits & local_places[flow.place(q).local.index()];
        while bits != 0 {
            let pi = bits.trailing_zeros();
            bits &= bits - 1;
            if places_overlap(flow, Place(pi), false, q, false) {
                return true;
            }
        }
        false
    };

    let mark_subtree_uninit = |uninit_bits: &mut u64, p: Place| {
        let p_depth = flow.place(p).depth;
        if p_depth == 0 {
            *uninit_bits |= local_places[flow.place(p).local.index()];
            return;
        }
        let mut candidates = local_places[flow.place(p).local.index()];
        while candidates != 0 {
            let qi = candidates.trailing_zeros();
            candidates &= candidates - 1;
            let q = Place(qi);
            if q == p
                || (flow.place(q).depth > p_depth && flow.ancestor(q, p_depth) == p)
            {
                *uninit_bits |= 1u64 << qi;
            }
        }
    };

    let mut active_loans = 0u32;
    let mut loans_checked = 0usize;
    let mut witness_hash = 0xcbf2_9ce4_8422_2325u64;
    for dim in [num_points, num_locals, num_places, num_loans, num_origins] {
        witness_hash = hash_word(witness_hash, u64::try_from(dim).unwrap_or(u64::MAX));
    }

    for pos in 0..n {
        let pos_u16 = u16::try_from(pos).ok()?;
        let stmt = order[pos];

        // 4a. Compute live loans at `Start(stmt)` and check every access for conflict.
        if num_loans > 0 {
            let mut live_loans = 0u32;
            for li in 0..num_loans {
                let owner_last = last_use[loan_owner[li].index()];
                if pos_u16 > loan_issue_pos[li] && owner_last != u16::MAX && pos_u16 <= owner_last {
                    live_loans |= 1u32 << li;
                }
            }
            if live_loans != 0 {
                let mut conflict_found = false;
                crate::loans::for_each_access(flow, stmt, |access| {
                    if conflict_found {
                        return;
                    }
                    let mut bits = live_loans;
                    while bits != 0 {
                        let li = bits.trailing_zeros();
                        bits &= bits - 1;
                        loans_checked = loans_checked.saturating_add(1);
                        let is_active = ((active_loans >> li) & 1) != 0;
                        if crate::loans::conflicts(flow, Loan(li), access, is_active) {
                            conflict_found = true;
                            return;
                        }
                    }
                });
                if conflict_found {
                    return None;
                }
            }
        }

        // 4b. Check move/init obligations in exact operand order and update `uninit`.
        let check_op = |op: Operand, uninit_bits: &mut u64| -> bool {
            match op {
                Operand::Const => true,
                Operand::Copy(p) => !overlaps_uninit(*uninit_bits, p),
                Operand::Move(p) => {
                    if crate::moves::move_out(flow, p).is_some()
                        || overlaps_uninit(*uninit_bits, p)
                    {
                        return false;
                    }
                    mark_subtree_uninit(uninit_bits, p);
                    true
                }
            }
        };

        match flow.stmt(stmt).kind {
            StmtKind::Assign { dest, value } => {
                let mut ok = true;
                crate::moves::for_each_operand(flow, value, |op| {
                    if ok && !check_op(op, &mut uninit) {
                        ok = false;
                    }
                });
                if !ok {
                    return None;
                }
                if matches!(value, Value::Borrow { place, .. } if overlaps_uninit(uninit, place)) {
                    return None;
                }
                if flow.place(dest).depth == 0 {
                    uninit &= !local_places[flow.place(dest).local.index()];
                } else if (uninit & local_places[flow.place(dest).local.index()]) != 0 {
                    // Partial field re-initialization or assign through uninit local: defer to full moves.rs.
                    return None;
                }
            }
            StmtKind::Call { args, dest } => {
                for &op in flow.ops(args) {
                    if !check_op(op, &mut uninit) {
                        return None;
                    }
                }
                if flow.place(dest).depth == 0 {
                    uninit &= !local_places[flow.place(dest).local.index()];
                } else if (uninit & local_places[flow.place(dest).local.index()]) != 0 {
                    return None;
                }
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                uninit |= local_places[l.index()];
            }
            StmtKind::Drop(p) => {
                if flow.place(p).depth == 0 {
                    uninit |= local_places[flow.place(p).local.index()];
                } else {
                    return None;
                }
            }
            StmtKind::Activate(l) => {
                active_loans |= 1u32 << l.index();
            }
            StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Unreachable => {}
            StmtKind::Return => {
                if flow.locals > 0 && overlaps_uninit(uninit, flow.local_place(Local(0))) {
                    return None;
                }
            }
            StmtKind::Switch { .. } | StmtKind::Suspend { .. } => return None,
        }

        witness_hash = hash_word(witness_hash, uninit ^ (u64::from(active_loans) << 32) ^ u64::from(stmt.0));
    }

    Some(FlowSafetyProof {
        points_checked: n,
        edges_checked: n.saturating_sub(1),
        loans_checked,
        witness_hash,
    })
}

/// Emits a witness for `flow` and certifies it with the TCB verifier.
pub fn certify_flow<'a, F: Allocator>(
    flow: &Flow<F>,
) -> Result<
    (LinearGuard<FlowSafetyWitness, impl FnOnce(FlowSafetyWitness) + 'a>, FlowSafetyProof),
    FlowCertError,
>
using alloc: Alloc<'a> {
    certify_flow_with_linear(flow, &[])
}

/// Emits a witness for `flow` with explicit linear locals and certifies it with the TCB verifier.
pub fn certify_flow_with_linear<'a, F: Allocator>(
    flow: &Flow<F>,
    linear_locals: &[Local],
) -> Result<
    (LinearGuard<FlowSafetyWitness, impl FnOnce(FlowSafetyWitness) + 'a>, FlowSafetyProof),
    FlowCertError,
>
using alloc: Alloc<'a> {
    let witness = build_candidate_witness(flow, linear_locals).map_err(|error| match error {
        CandidateError::Emit(_) => FlowCertError::DimensionMismatch,
        CandidateError::Overwrite { point, local } => FlowCertError::LinearLeakAtExit { point, local },
    })?;
    let proof = verify_safety_witness_with_linear(flow, linear_locals, &witness)?;
    Ok((witness, proof))
}

#[cfg(test)]
mod tests {
    use std::alloc::Global;

    use blaze_own::Erased;

    use super::{
        EmitWitnessError, FlowCertError, build_candidate_witness, certify_flow,
        certify_flow_with_linear, emit_safety_witness, emit_safety_witness_with_linear,
        verify_safety_witness, verify_safety_witness_with_linear,
    };
    use crate::flow::{BorrowKind, FlowBuilder, Local, Operand, Place, Proj, Span, StmtKind};

    const S: Span = Span { lo: 0, hi: 0 };

    #[test]
    fn cyclic_flow_squares_subset_witness_with_kills() {
        let alloc = crate::test_alloc();
        let mut b = FlowBuilder::new_in(5, 1, alloc);
        let first = b.origin(false);
        let second = b.origin(false);
        let third = b.origin(false);
        let fourth = b.origin(false);
        b.mentions(3, fourth);
        let reference = b.project(Place(3), Proj::Deref);
        let entry = b.block();
        let header = b.block();
        let latch = b.block();
        let exit = b.block();

        b.start(entry);
        b.goto(header, S);
        b.start(header);
        b.assign(Place(2), Operand::Const, S);
        let loan = b.borrow(Place(3), BorrowKind::Shared, Place(2), first, S);
        b.subset(first, second);
        b.subset(second, third);
        b.subset(third, fourth);
        b.subset(fourth, first);
        b.goto(latch, S);
        b.start(latch);
        let use_stmt = b.assign(Place(0), Operand::Copy(reference), S);
        b.stmt(StmtKind::StorageDead(Local(3)), S);
        b.stmt(StmtKind::StorageDead(Local(2)), S);
        let after_kill = b.assign(Place(4), Operand::Const, S);
        b.switch(Place(1), &[header, exit], S);
        b.start(exit);
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed cyclic flow");
        let (squared, closures) = crate::must_ok(
            with alloc = alloc { super::build_candidate_witness_counted(&flow, &[], 4) },
            "squaring witness",
        );
        assert!(closures > 0, "certificate subset closure must run");
        let (reference, reference_closures) = crate::must_ok(with alloc = alloc {
            super::build_candidate_witness_counted(&flow, &[], usize::MAX)
        }, "worklist witness");
        assert_eq!(reference_closures, 0);
        assert_eq!(squared.origin_loans_at_point[..], reference.origin_loans_at_point[..]);
        assert_eq!(squared.live_loans_at_point[..], reference.live_loans_at_point[..]);
        assert_eq!(squared.active_loans_at_point[..], reference.active_loans_at_point[..]);
        assert!(squared.is_loan_live(use_stmt, loan));
        assert!(!squared.is_loan_live(after_kill, loan));
        let proof = crate::must_ok(verify_safety_witness(&flow, &squared), "cyclic witness verifies");
        let checked = crate::must_ok(crate::check(&flow, alloc), "cyclic flow checks");
        assert!(checked.moves.is_empty());
        assert!(checked.borrows.is_empty());
        assert_eq!(checked.proof.and_then(crate::Checked::tcb_proof), Some(proof));
    }

    #[test]
    fn certifies_safe_branching_borrow_and_move_flow() {
        // Multi-block flow with:
        // - two concurrent shared borrows (`&x`) read through derefs
        // - conditional branch (`switch`)
        // - sequential `&mut x` borrow after both `&x` borrows end
        // - move of `x` into `y`, then re-init of `x`, then read of `x`
        // _0 ret, _1 cond (arg), _2 x, _3 r1, _4 r2, _5 m, _6 y
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(7, 1, Global);
        let o_r1 = b.origin(false);
        let o_r2 = b.origin(false);
        let o_m = b.origin(false);
        b.mentions(3, o_r1);
        b.mentions(4, o_r2);
        b.mentions(5, o_m);
        let r1_deref = b.project(Place(3), Proj::Deref);
        let r2_deref = b.project(Place(4), Proj::Deref);
        let m_deref = b.project(Place(5), Proj::Deref);

        let bb0 = b.block();
        let bb_then = b.block();
        let bb_else = b.block();
        let bb_join = b.block();

        b.start(bb0);
        b.assign(Place(2), Operand::Const, S); // x = const
        b.borrow(Place(3), BorrowKind::Shared, Place(2), o_r1, S); // r1 = &x
        b.borrow(Place(4), BorrowKind::Shared, Place(2), o_r2, S); // r2 = &x
        b.switch(Place(1), &[bb_then, bb_else], S);

        b.start(bb_then);
        b.assign(Place(0), Operand::Copy(r1_deref), S); // _0 = *r1
        b.assign(Place(6), Operand::Copy(r2_deref), S); // y = *r2 (r1, r2 dead after here)
        b.borrow(Place(5), BorrowKind::Mut, Place(2), o_m, S); // m = &mut x
        b.assign(m_deref, Operand::Const, S); // *m = const (m dead after here)
        b.goto(bb_join, S);

        b.start(bb_else);
        b.assign(Place(6), Operand::Move(Place(2)), S); // y = move x (r1, r2 dead on else!)
        b.assign(Place(2), Operand::Const, S); // re-init x = const
        b.assign(Place(0), Operand::Copy(Place(2)), S); // _0 = copy x
        b.goto(bb_join, S);

        b.start(bb_join);
        b.assign(Place(0), Operand::Copy(Place(2)), S); // x init on both arms
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        let (witness, proof) = crate::must_ok(with alloc = alloc { certify_flow(&flow) }, "safe flow must certify");
        assert!(proof.points_checked() > 0);
        assert!(proof.edges_checked() > 0);
        assert!(proof.loans_checked() > 0);
        assert_ne!(proof.witness_hash(), 0);
        // Re-verifying the emitted witness deterministically produces the exact same proof.
        let proof2 = crate::must_ok(verify_safety_witness(&flow, &witness), "re-verification succeeds");
        assert_eq!(proof, proof2);
    }

    #[test]
    fn tcb_rejects_planted_bug_dropped_loan_on_edge() {
        // Live `&mut x` crosses branch edge `bb0 (switch) -> bb1 (use *m)`.
        // _0 ret, _1 cond (arg), _2 x, _3 m
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(4, 1, Global);
        let om = b.origin(false);
        b.mentions(3, om);
        let m_deref = b.project(Place(3), Proj::Deref);
        let bb0 = b.block();
        let bb1 = b.block();
        let bb2 = b.block();
        let bb3 = b.block();

        b.start(bb0);
        b.assign(Place(2), Operand::Const, S);
        let loan = b.borrow(Place(3), BorrowKind::Mut, Place(2), om, S);
        let sw = b.switch(Place(1), &[bb1, bb2], S);

        b.start(bb1);
        let use_m = b.assign(m_deref, Operand::Const, S);
        b.goto(bb3, S);

        b.start(bb2);
        b.goto(bb3, S);

        b.start(bb3);
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        let (mut witness, _proof) = crate::must_ok(with alloc = alloc { certify_flow(&flow) }, "valid flow certifies");
        assert!(witness.is_loan_live(use_m, loan));

        // Plant bug: silently drop the live `&mut` loan at the branch target `use_m`.
        witness.set_loan_live(use_m, loan, false);
        let err = crate::must_err(verify_safety_witness(&flow, &witness), "dropped loan must be rejected");
        assert_eq!(
            err,
            FlowCertError::EdgeNotPreserved {
                from: sw.0,
                to: use_m.0,
                kind: "live_loans",
            }
        );
    }

    #[test]
    fn tcb_rejects_planted_bug_write_while_borrowed() {
        // Writes `x` while `&x` (`r`) is still live (used later).
        // _0 ret, _1 x (arg), _2 r
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(3, 1, Global);
        let or = b.origin(false);
        b.mentions(2, or);
        let r_deref = b.project(Place(2), Proj::Deref);
        let bb0 = b.block();

        b.start(bb0);
        let loan = b.borrow(Place(2), BorrowKind::Shared, Place(1), or, S);
        let bad_write = b.assign(Place(1), Operand::Const, S); // writes x while &x live!
        b.assign(Place(0), Operand::Copy(r_deref), S); // uses *r!
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        assert_eq!(with alloc = alloc { emit_safety_witness(&flow) }.err(), Some(EmitWitnessError::UnsafeFlow));

        // Craft a witness with valid edge invariants -> TCB catches LoanConflict at `bad_write`.
        let mut witness = crate::must_ok(
            with alloc = alloc { build_candidate_witness(&flow, &[]) },
            "candidate builds",
        );
        let err = crate::must_err(verify_safety_witness(&flow, &witness), "write while borrowed fails");
        assert_eq!(err, FlowCertError::LoanConflict { point: bad_write.0, loan: loan.0 });

        // Trying to lie by clearing the live loan at `bad_write` fails EdgeNotPreserved instead.
        witness.set_loan_live(bad_write, loan, false);
        let err_lie = crate::must_err(verify_safety_witness(&flow, &witness), "lying witness rejected");
        assert!(matches!(err_lie, FlowCertError::EdgeNotPreserved { kind: "live_loans", .. }));
    }

    #[test]
    fn tcb_rejects_planted_bug_use_after_move() {
        // Moves `x` into `y`, then reads `x` without re-initializing.
        // _0 ret, _1 x (arg), _2 y
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(3, 1, Global);
        let bb0 = b.block();

        b.start(bb0);
        b.assign(Place(2), Operand::Move(Place(1)), S);
        let bad_read = b.assign(Place(0), Operand::Copy(Place(1)), S);
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        assert_eq!(with alloc = alloc { emit_safety_witness(&flow) }.err(), Some(EmitWitnessError::UnsafeFlow));

        let mut witness = crate::must_ok(
            with alloc = alloc { build_candidate_witness(&flow, &[]) },
            "candidate builds",
        );
        let err = crate::must_err(verify_safety_witness(&flow, &witness), "use after move fails");
        assert_eq!(err, FlowCertError::UseAfterMoveOrUninit { point: bad_read.0, local: 1 });

        // Trying to lie by clearing uninit bit fails EdgeNotPreserved.
        witness.set_uninit(bad_read, Local(1), false);
        let err_lie = crate::must_err(verify_safety_witness(&flow, &witness), "lying witness rejected");
        assert!(matches!(err_lie, FlowCertError::EdgeNotPreserved { kind: "uninit", .. }));
    }

    #[test]
    fn tcb_rejects_planted_bug_linear_leak_on_early_return() {
        // Linear handle `_1` (arg) is consumed on `bb_consume`, leaked on early return `bb_leak`.
        // _0 ret, _1 linear_handle (arg), _2 cond (arg)
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(3, 2, Global);
        let bb0 = b.block();
        let bb_consume = b.block();
        let bb_leak = b.block();

        b.start(bb0);
        let sw = b.switch(Place(2), &[bb_consume, bb_leak], S);

        b.start(bb_consume);
        b.call(&[Operand::Move(Place(1))], Place(0), S); // consumes linear _1
        b.ret(S);

        b.start(bb_leak);
        let leak_assign = b.assign(Place(0), Operand::Const, S);
        let leak_ret = b.ret(S); // leaks linear _1!

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        let linear = [Local(1)];
        assert_eq!(
            with alloc = alloc { emit_safety_witness_with_linear(&flow, &linear) }.err(),
            Some(EmitWitnessError::UnsafeFlow)
        );

        let mut witness = crate::must_ok(
            with alloc = alloc { build_candidate_witness(&flow, &linear) },
            "candidate builds",
        );
        let err = crate::must_err(
            verify_safety_witness_with_linear(&flow, &linear, &witness),
            "linear leak on early return must fail",
        );
        assert_eq!(err, FlowCertError::LinearLeakAtExit { point: leak_ret.0, local: 1 });

        // Lying by clearing `linear_live` on the leak arm fails EdgeNotPreserved.
        witness.set_linear_live(leak_assign, Local(1), false);
        witness.set_linear_live(leak_ret, Local(1), false);
        let err_lie = crate::must_err(verify_safety_witness(&flow, &witness), "lying witness rejected");
        assert_eq!(
            err_lie,
            FlowCertError::EdgeNotPreserved {
                from: sw.0,
                to: leak_assign.0,
                kind: "linear_live",
            }
        );

        // Fixed version: both arms consume `_1` -> certifies cleanly!
        let mut b2 = FlowBuilder::new_in(3, 2, Global);
        let c0 = b2.block();
        let c1 = b2.block();
        let c2 = b2.block();
        b2.start(c0);
        b2.switch(Place(2), &[c1, c2], S);
        b2.start(c1);
        b2.call(&[Operand::Move(Place(1))], Place(0), S);
        b2.ret(S);
        b2.start(c2);
        b2.call(&[Operand::Move(Place(1))], Place(0), S);
        b2.ret(S);
        let safe_flow = crate::must_ok(b2.finish(), "well-formed flow");
        let (_w, proof) = crate::must_ok(
            with alloc = alloc { certify_flow_with_linear(&safe_flow, &linear) },
            "consumed on all paths",
        );
        assert!(proof.points_checked() > 0);
    }

    #[test]
    fn drop_union_field_moves_are_rejected_by_analyzer_and_verifier() {
        use crate::flow::PlaceMark;
        use crate::moves::{MoveFindingKind, MoveOut};

        let alloc = crate::test_alloc();
        for (mark, by_move) in [(PlaceMark::DropField, true), (PlaceMark::None, true), (PlaceMark::DropField, false)] {
            let mut b = FlowBuilder::new_in(2, 1, alloc);
            // Same overlapping field encoding as borrow_air::emit::field.
            let field = b.project_in(Place(1), Proj::Subslice { from: 0, to: 0, from_end: false }, mark);
            let entry = b.block();
            b.start(entry);
            let op = if by_move { Operand::Move(field) } else { Operand::Copy(field) };
            let at = b.assign(Place(0), op, S);
            b.ret(S);
            let flow = crate::must_ok(b.finish(), "well-formed union field access");
            let record = crate::must_ok(crate::check(&flow, alloc), "bounded flow");
            let certificate = with alloc = alloc { certify_flow(&flow) };
            if mark == PlaceMark::DropField && by_move {
                assert!(record.proof.is_none());
                assert_eq!(record.moves.len(), 1);
                assert_eq!(record.moves[0].kind, MoveFindingKind::MoveOut(MoveOut::DropField));
                assert_eq!(certificate.err(), Some(FlowCertError::UseAfterMoveOrUninit { point: at.0, local: 1 }));
            } else {
                assert!(record.proof.is_some());
                assert!(certificate.is_ok());
            }
        }
    }

    #[test]
    fn tcb_rejects_constant_index_move_followed_by_index_borrow() {
        // Dave Plummer / rustc nested-index UAF soundness regression:
        // `let [row] = arr;` moves `arr[0]` (`ConstantIndex`), then `&mut arr[i][j]` (`Index`)
        // borrows an overlapping index place. Because TCB checks `places_overlap` (NOT just
        // `is_prefix`) against uninit places, the TCB verifier MUST reject this!
        // _0 ret, _1 arr (arg), _2 row, _3 borrow_ref
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(4, 1, Global);
        let o_ref = b.origin(false);
        b.mentions(3, o_ref);
        let arr_ci0 = b.project(
            Place(1),
            Proj::ConstantIndex { offset: 0, min_length: 1, from_end: false },
        );
        let arr_idx = b.project(Place(1), Proj::Index);
        let arr_idx_nested = b.project(arr_idx, Proj::Index);
        let bb0 = b.block();

        b.start(bb0);
        b.assign(Place(2), Operand::Move(arr_ci0), S); // `let [row] = arr;`
        let loan = b.borrow(Place(3), BorrowKind::Mut, arr_idx_nested, o_ref, S);
        b.assign(Place(0), Operand::Const, S);
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        let bad_borrow_stmt = flow.loan(loan).at.0;
        assert_eq!(with alloc = alloc { emit_safety_witness(&flow) }.err(), Some(EmitWitnessError::UnsafeFlow));

        let witness = crate::must_ok(with alloc = alloc { build_candidate_witness(&flow, &[]) }, "candidate builds");
        let err = crate::must_err(
            verify_safety_witness(&flow, &witness),
            "ConstantIndex move + Index borrow must be rejected by TCB",
        );
        assert_eq!(
            err,
            FlowCertError::UseAfterMoveOrUninit {
                point: bad_borrow_stmt,
                local: 1,
            }
        );
    }

    #[test]
    fn certifies_polonius_rfc2094_problem_case_3() {
        // RFC 2094 problem case #3 (conditional return of `&mut` through placeholder `'m` +
        // subset edges + two-phase borrow on the `None` arm): Polonius-grade flow certifies!
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(7, 1, Global);
        let om = b.origin(true);
        let o1 = b.origin(false);
        let or = b.origin(false);
        let o2 = b.origin(false);
        let o3 = b.origin(false);
        b.mentions(0, om);
        b.mentions(1, om);
        b.mentions(2, o1);
        b.mentions(3, or);
        b.mentions(4, o2);
        b.mentions(6, o3);
        let star = b.project(Place(1), Proj::Deref);
        let b0 = b.block();
        let some = b.block();
        let none = b.block();
        let end = b.block();

        b.start(b0);
        b.borrow(Place(2), BorrowKind::Mut, star, o1, S);
        b.subset(om, o1);
        b.call(&[Operand::Move(Place(2))], Place(3), S);
        b.subset(o1, or);
        b.switch(Place(3), &[some, none], S);

        b.start(some);
        b.assign(Place(0), Operand::Move(Place(3)), S);
        b.subset(or, om);
        b.goto(end, S);

        b.start(none);
        let ins = b.borrow(Place(4), BorrowKind::TwoPhase, star, o2, S);
        b.stmt(StmtKind::Activate(ins), S);
        b.call(&[Operand::Move(Place(4)), Operand::Const], Place(5), S);
        b.borrow(Place(6), BorrowKind::Mut, star, o3, S);
        b.call(&[Operand::Move(Place(6))], Place(0), S);
        b.subset(o3, om);
        b.goto(end, S);

        b.start(end);
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        let (_witness, proof) = crate::must_ok(
            with alloc = alloc { certify_flow(&flow) },
            "Polonius case #3 certifies",
        );
        assert!(proof.points_checked() > 0);
        assert!(proof.edges_checked() > 0);
        assert!(proof.loans_checked() > 0);
    }

    #[test]
    fn tcb_rejects_dropped_origin_loan_through_subset_bridge() {
        // Soundness control for fast `verify_safety_witness` subset/liveness paths:
        // `_2 = &x [L0 in o0]`, `o0: o_mid`, `o_mid: o1` (subset bridge), then `_0 = *_3`
        // where `_3` mentions `o1`. Corrupting `origin_loans_at_point` for `o1` MUST fail with
        // `EdgeNotPreserved { kind: "origin_loans" }`.
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut b = FlowBuilder::new_in(4, 1, Global);
        let o0 = b.origin(false);
        let o_mid = b.origin(false);
        let o1 = b.origin(false);
        b.mentions(2, o0);
        b.mentions(3, o1);
        let r3_deref = b.project(Place(3), Proj::Deref);
        let bb0 = b.block();

        b.start(bb0);
        let loan = b.borrow(Place(2), BorrowKind::Shared, Place(1), o0, S);
        let bridge_stmt = b.assign(Place(3), Operand::Copy(Place(2)), S);
        b.subset(o0, o_mid);
        b.subset(o_mid, o1);
        let use_stmt = b.assign(Place(0), Operand::Copy(r3_deref), S);
        b.ret(S);

        let flow = crate::must_ok(b.finish(), "well-formed flow");
        let (mut witness, _proof) = crate::must_ok(
            with alloc = alloc { certify_flow(&flow) },
            "valid bridge certifies",
        );
        assert!(witness.is_origin_loan(use_stmt, o1, loan));

        // Corrupt `origin_loans_at_point[use_stmt, o1]` to clear `loan`: TCB must catch it!
        let lw = witness.loan_words();
        let row = use_stmt.index() * witness.num_origins + o1.index();
        witness.origin_loans_at_point[row * lw] &= !(1u64 << (loan.index() % 64));
        let err = crate::must_err(verify_safety_witness(&flow, &witness), "corrupted origin_loans must fail");
        assert_eq!(
            err,
            FlowCertError::EdgeNotPreserved {
                from: bridge_stmt.0,
                to: use_stmt.0,
                kind: "origin_loans",
            }
        );
    }
}
