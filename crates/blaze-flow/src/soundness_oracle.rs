//! Concrete operational cell-memory soundness oracle and exhaustive soundness-hole hunter
//! directly on [`crate::flow::Flow`] (Miri-for-Flow).
//!
//! Instead of abstracting places by syntactic tree prefixes, every `Local` is backed by
//! [`CELLS_PER_LOCAL`] (= 4) concrete memory cells supporting both 1D arrays/structs (`0..4`)
//! and 2D arrays (`[[T; 2]; 2]` with concrete cells `(0,0), (0,1), (1,0), (1,1)`).
//!
//! Every `Proj::Index` nondeterministically branches across **every** concrete runtime index
//! `0..len` and every `Switch` / `Suspend` branches across **every** successor block under a
//! bounded BFS explorer ([`explore_concrete_ub`]).
//!
//! **Soundness law ([`check_flow_soundness_against_oracle`]):**
//! If [`explore_concrete_ub`] discovers ANY concrete execution trace reaching a [`UbKind`]
//! while [`crate::record::check`] accepted the flow (`proof.is_some()`), then the checker has
//! a soundness hole and [`SoundnessCheckResult::SoundnessHoleDetected`] is returned.
#![blaze::sans_io]

use blaze_own::cap::{BTreeMap, String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use core::alloc::Allocator;
use core::fmt::{self, Write};

use crate::flow::{
    Block, BorrowKind, Flow, FlowBuilder, Loan, Local, Operand, Place, Proj, Span, Stmt,
    StmtKind, Value,
};
use crate::record;

// Results can outlive the call. Keep their cleanup armed even when only is_some() is queried.
type Guarded<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
) -> Guarded<'a, T> using alloc: Alloc<'a> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    LinearGuard::new((value, alloc), release::<T> as for<'b> fn((T, Alloc<'b>)))
}

/// Concrete memory cells modeled per local (supports 1D `[T; 4]`, structs `0..4`, and 2D `[[T; 2]; 2]`).
pub const CELLS_PER_LOCAL: usize = 4;

/// Maximum locals tracked by the fixed-width concrete cell machine.
pub const MAX_TRACKED_LOCALS: usize = 24;

/// Maximum origins tracked in bitmasks.
pub const MAX_TRACKED_ORIGINS: usize = 32;

/// Maximum loans tracked in `u32` per-cell borrow bitmasks.
pub const MAX_TRACKED_LOANS: usize = 32;

/// Default bounded BFS state budget used by [`check_flow_soundness_against_oracle`].
pub const DEFAULT_MAX_STATES: usize = 256;

const CELL_ALL_MASK: u8 = 0b1111;
const ZERO_SPAN: Span = Span { lo: 0, hi: 0 };

// --------------------------------------------------------------------------- public oracle types

/// Concrete operational state of one memory cell inside a [`Local`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CellState {
    /// Whether this concrete cell currently holds an initialized value.
    pub init: bool,
    /// Bitmask of active shared, shallow, or reserved two-phase loans referencing this cell.
    pub shared_loans: u32,
    /// Bitmask of active mutable (or activated two-phase) loans referencing this cell.
    pub mut_loans: u32,
    /// Whether this cell was explicitly moved out since last initialization.
    pub was_moved: bool,
}

impl CellState {
    pub const fn uninit() -> Self {
        Self { init: false, shared_loans: 0, mut_loans: 0, was_moved: false }
    }

    pub const fn initialized() -> Self {
        Self { init: true, shared_loans: 0, mut_loans: 0, was_moved: false }
    }
}

/// Concrete undefined behavior detected by the operational cell-memory machine.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UbKind {
    /// Reading, copying, moving, or borrowing a concrete cell with `init == false`.
    UseAfterMoveOrUninit { stmt: Stmt, local: Local, cell: u8 },
    /// Writing, moving, or dropping a concrete cell with `shared_loans != 0 || mut_loans != 0`
    /// while a loan on that cell is later used.
    WriteWhileBorrowed { stmt: Stmt, local: Local, cell: u8 },
    /// Reading or shared-borrowing a cell with `mut_loans != 0`, or mut-borrowing / activating
    /// a cell with `shared_loans != 0 || mut_loans != 0`, while the conflicting loan is later used.
    MutAliasing { stmt: Stmt, local: Local, cell: u8 },
    /// Moving out of a concrete cell that was already moved out.
    DoubleMove { stmt: Stmt, local: Local, cell: u8 },
}

impl fmt::Display for UbKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UseAfterMoveOrUninit { stmt, local, cell } => {
                write!(f, "UseAfterMoveOrUninit at {stmt} on {local}[cell {cell}]")
            }
            Self::WriteWhileBorrowed { stmt, local, cell } => {
                write!(f, "WriteWhileBorrowed at {stmt} on {local}[cell {cell}]")
            }
            Self::MutAliasing { stmt, local, cell } => {
                write!(f, "MutAliasing at {stmt} on {local}[cell {cell}]")
            }
            Self::DoubleMove { stmt, local, cell } => {
                write!(f, "DoubleMove at {stmt} on {local}[cell {cell}]")
            }
        }
    }
}

/// One concrete execution step in a [`ConcreteUbTrace`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TraceStep {
    pub stmt: Stmt,
    /// Concrete runtime index chosen for `Proj::Index` during this step, if any.
    pub index_choice: Option<u8>,
    /// Target basic block taken on a control-flow edge, if any.
    pub branch_target: Option<Block>,
}

/// A concrete execution witness reaching undefined behavior in [`Flow`].
pub struct ConcreteUbTrace<'a> {
    pub kind: UbKind,
    path: Guarded<'a, Vec<TraceStep>>,
}

impl ConcreteUbTrace<'_> {
    pub fn path(&self) -> &[TraceStep] {
        self.path.0.as_slice()
    }
}

impl fmt::Debug for ConcreteUbTrace<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConcreteUbTrace").field("kind", &self.kind).field("path", &self.path()).finish()
    }
}

impl fmt::Display for ConcreteUbTrace<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UB: {} (steps={}):", self.kind, self.path().len())?;
        for step in self.path() {
            match (step.index_choice, step.branch_target) {
                (Some(idx), Some(blk)) => write!(f, " {}[i={idx}->{blk}]", step.stmt),
                (Some(idx), None) => write!(f, " {}[i={idx}]", step.stmt),
                (None, Some(blk)) => write!(f, " {}[->{blk}]", step.stmt),
                (None, None) => write!(f, " {}", step.stmt),
            }?;
        }
        Ok(())
    }
}

/// Result of verifying [`crate::record::check`] against the concrete cell-memory oracle.
#[derive(Debug)]
pub enum SoundnessCheckResult<'a> {
    /// Either no concrete UB exists within the state bound, or `blaze-flow` rejected the flow.
    Sound,
    /// CRITICAL: a concrete UB execution trace exists AND `blaze-flow` accepted the flow!
    SoundnessHoleDetected(ConcreteUbTrace<'a>),
}

impl SoundnessCheckResult<'_> {
    pub fn is_sound(&self) -> bool {
        matches!(self, Self::Sound)
    }
}

/// Concrete cell geometry inferred for a single [`Local`] from the flow's place table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LocalLayout {
    /// Number of outer elements (`1..=4`).
    pub outer_len: u8,
    /// Number of concrete cells per outer element (`1` for 1D, `2` for 2D `2x2`).
    pub outer_stride: u8,
    /// Number of inner elements per outer element (`1` for 1D, `2` for 2D `2x2`).
    pub inner_len: u8,
    /// Whether multiple distinct `Proj::Downcast` variants appear on this local.
    pub has_multi_downcast: bool,
}

impl LocalLayout {
    const fn default_flat() -> Self {
        Self { outer_len: 4, outer_stride: 1, inner_len: 1, has_multi_downcast: false }
    }

    /// Total active concrete cells for this local (`1..=4`).
    #[inline]
    pub const fn total_cells(self) -> u8 {
        let total = self.outer_len.saturating_mul(self.outer_stride);
        if total == 0 {
            1
        } else if total > 4 {
            4
        } else {
            total
        }
    }

    /// Bitmask covering all active concrete cells of this local.
    #[inline]
    pub const fn full_mask(self) -> u8 {
        let count = self.total_cells();
        if count >= 4 { CELL_ALL_MASK } else { (1u8 << count) - 1 }
    }
}

/// One concrete cell resolution result for a [`Place`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ResolvedCells {
    pub local: Local,
    /// Low 4 bits indicate which concrete cells `0..4` of `local` are addressed.
    pub cell_mask: u8,
    /// Last concrete runtime index chosen while resolving `Proj::Index`, if any.
    pub chosen_index: Option<u8>,
}

/// Summary report returned by [`run_soundness_hunter_suite`].
#[derive(Debug)]
pub struct HunterSummary<'a> {
    pub gallery_checked: u32,
    pub gallery_ub_caught_by_both: u32,
    pub random_checked: u32,
    pub both_accepted_safe: u32,
    pub both_rejected_ub: u32,
    pub checker_conservative_rejects: u32,
    pub soundness_holes: u32,
    pub first_hole: Option<ConcreteUbTrace<'a>>,
    pub first_hole_description: Option<HoleDescription<'a>>,
}

/// Write the witness and the optional flow directly into one guarded buffer.
pub struct HoleDescription<'a> {
    text: Guarded<'a, String>,
}

impl HoleDescription<'_> {
    pub fn as_str(&self) -> &str {
        self.text.0.as_str()
    }
}

impl fmt::Debug for HoleDescription<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Write for HoleDescription<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.text.1 {
            self.text.0.push_str(text);
        }
        Ok(())
    }
}

// --------------------------------------------------------------------------- projection resolution

const MAX_PLACE_DEPTH: usize = 16;

/// Infers a consistent concrete cell layout per local from `flow.places`.
///
/// Guarantees that any two places `blaze-flow` proves disjoint (`Field(x) != Field(y)`,
/// `Downcast(x) != Downcast(y)`, or `constant_disjoint` on `ConstantIndex`/`Subslice`)
/// map to strictly disjoint cell masks (never aliasing via modulo wraparound).
fn infer_local_layouts<A: Allocator>(flow: &Flow<A>) -> [LocalLayout; MAX_TRACKED_LOCALS] {
    let mut layouts = [LocalLayout::default_flat(); MAX_TRACKED_LOCALS];
    let mut max_depth = [0u8; MAX_TRACKED_LOCALS];
    let mut d1_req = [0u32; MAX_TRACKED_LOCALS];
    let mut d2_req = [0u32; MAX_TRACKED_LOCALS];
    let mut first_downcast = [u32::MAX; MAX_TRACKED_LOCALS];
    let mut multi_downcast = [false; MAX_TRACKED_LOCALS];

    for p_idx in 0..flow.places.len() {
        let Ok(p_u32) = u32::try_from(p_idx) else {
            break;
        };
        let place = Place(p_u32);
        let row = flow.place(place);
        let li = row.local.index();
        if li >= MAX_TRACKED_LOCALS {
            continue;
        }
        let mut projs = [Proj::Deref; MAX_PLACE_DEPTH];
        let mut proj_len = 0usize;
        let mut cur = place;
        // The resolver cannot observe deeper places. Their prefixes have
        // their own rows, so never infer a layout from a truncated suffix.
        if !matches!(usize::try_from(row.depth), Ok(depth) if depth <= MAX_PLACE_DEPTH) {
            continue;
        }
        for slot in &mut projs {
            let Some(proj) = flow.place(cur).proj else { break };
            *slot = proj;
            proj_len += 1;
            match flow.place(cur).parent {
                Some(parent) => cur = parent,
                None => break,
            }
        }
        projs[..proj_len].reverse();

        let mut struct_depth = 0u8;
        for &proj in &projs[..proj_len] {
            let req = match proj {
                Proj::Deref | Proj::DerefBox => continue,
                Proj::Downcast(variant) => {
                    if first_downcast[li] == u32::MAX {
                        first_downcast[li] = variant;
                    } else if first_downcast[li] != variant {
                        multi_downcast[li] = true;
                    }
                    continue;
                }
                Proj::Field(field) => field.saturating_add(1),
                Proj::Fields(_) => 4,
                Proj::Index => 2,
                Proj::ConstantIndex { offset, min_length, from_end: false } => {
                    min_length.max(offset.saturating_add(1))
                }
                Proj::ConstantIndex { offset, min_length, from_end: true } => {
                    min_length.max(offset)
                }
                Proj::Subslice { from, to, from_end: false } => from.max(to),
                Proj::Subslice { from, to, from_end: true } => {
                    // Request one extra slot so `from..(len - to)` is non-empty when <= 4.
                    from.saturating_add(to).saturating_add(1)
                }
            };
            struct_depth = struct_depth.saturating_add(1);
            if struct_depth == 1 {
                if req > d1_req[li] {
                    d1_req[li] = req;
                }
            } else if struct_depth == 2 && req > d2_req[li] {
                d2_req[li] = req;
            }
        }
        if struct_depth > max_depth[li] {
            max_depth[li] = struct_depth;
        }
    }

    for li in 0..MAX_TRACKED_LOCALS {
        let md = max_depth[li];
        let r1 = d1_req[li];
        let r2 = d2_req[li];
        if md >= 2 && r1 <= 2 && r2 <= 2 {
            layouts[li] = LocalLayout {
                outer_len: 2,
                outer_stride: 2,
                inner_len: 2,
                has_multi_downcast: multi_downcast[li],
            };
        } else {
            let clamped = if r1 == 0 || r1 >= 4 {
                4u8
            } else {
                u8::try_from(r1).unwrap_or(4)
            };
            layouts[li] = LocalLayout {
                outer_len: clamped,
                outer_stride: 1,
                inner_len: 1,
                has_multi_downcast: multi_downcast[li],
            };
        }
    }
    layouts
}

#[derive(Clone, Copy)]
struct CellRange {
    start: u8,
    len: u8,
    step_index: u8,
    chosen_index: Option<u8>,
}

impl CellRange {
    fn to_mask(self) -> u8 {
        if self.len == 0 || self.start >= 4 {
            return 0;
        }
        let end = self.start.saturating_add(self.len).min(4);
        let mut mask = 0u8;
        let mut c = self.start;
        while c < end {
            mask |= 1u8 << c;
            c += 1;
        }
        mask
    }
}

/// Resolves `place` to one or more concrete cell masks inside its [`Local`].
/// Invalid flows and unknown places have no concrete resolutions.
///
/// - When `runtime_index_choices` is non-empty, each `Proj::Index` consumes the next concrete
///   index from `runtime_index_choices`.
/// - When `runtime_index_choices` is empty (`&[]`), each `Proj::Index` exhaustively branches
///   across **every** concrete runtime index `0..len` in the local's layout.
pub fn resolve_cells<A: Allocator>(
    flow: &Flow<A>,
    place: Place,
    runtime_index_choices: &[u8],
) -> Vec<ResolvedCells> using alloc: Alloc<'_> {
    if place.index() >= flow.places.len() || flow.validate().is_err() {
        return Vec::new();
    }
    let layouts = infer_local_layouts(flow);
    LinearGuard::dismiss(resolve_cells_with_layouts(flow, &layouts, place, runtime_index_choices)).0
}

fn resolve_cells_with_layouts<'a, A: Allocator>(
    flow: &Flow<A>,
    layouts: &[LocalLayout; MAX_TRACKED_LOCALS],
    place: Place,
    runtime_index_choices: &[u8],
) -> Guarded<'a, Vec<ResolvedCells>> using alloc: Alloc<'a> {
    let mut out = guard(Vec::new());
    let row = flow.place(place);
    let li = row.local.index();
    if li >= MAX_TRACKED_LOCALS {
        return out;
    }
    let layout = layouts[li];

    // Collect projections from root local down to `place`.
    let mut projs = [Proj::Deref; MAX_PLACE_DEPTH];
    let mut proj_len = 0usize;
    let mut cur = place;
    while let Some(proj) = flow.place(cur).proj {
        if proj_len >= MAX_PLACE_DEPTH {
            return out;
        }
        projs[proj_len] = proj;
        proj_len += 1;
        match flow.place(cur).parent {
            Some(parent) => cur = parent,
            None => break,
        }
    }
    projs[..proj_len].reverse();

    let release = move |v: Vec<CellRange>| v.drop_with(alloc);
    let mut frontier = LinearGuard::new(Vec::with_capacity(4), release);
    let mut next_frontier = LinearGuard::new(Vec::with_capacity(4), release);
    frontier.push(CellRange {
        start: 0,
        len: layout.total_cells(),
        step_index: 0,
        chosen_index: None,
    });

    let mut choice_cursor = 0usize;
    for &proj in &projs[..proj_len] {
        next_frontier.clear();
        let supplied_choice = if matches!(proj, Proj::Index) && !runtime_index_choices.is_empty() {
            let c = runtime_index_choices.get(choice_cursor).copied();
            choice_cursor += 1;
            c
        } else {
            None
        };
        let explicit_mode = !runtime_index_choices.is_empty();

        for range in frontier.iter().copied() {
            let stride = if range.step_index == 0 && layout.outer_stride > 1 {
                layout.outer_stride
            } else {
                1u8
            };
            let elem_count = range.len / stride;

            match proj {
                Proj::Deref | Proj::DerefBox | Proj::Fields(_) => {
                    next_frontier.push(range);
                }
                Proj::Downcast(variant) => {
                    if layout.has_multi_downcast {
                        if let Some(v) = u8::try_from(variant).ok().filter(|&v| v < elem_count) {
                            next_frontier.push(CellRange {
                                start: range.start.saturating_add(v.saturating_mul(stride)),
                                len: stride,
                                step_index: range.step_index.saturating_add(1),
                                chosen_index: range.chosen_index,
                            });
                        }
                    } else {
                        next_frontier.push(range);
                    }
                }
                Proj::Field(field) => {
                    if let Some(f) = u8::try_from(field).ok().filter(|&f| f < elem_count) {
                        next_frontier.push(CellRange {
                            start: range.start.saturating_add(f.saturating_mul(stride)),
                            len: stride,
                            step_index: range.step_index.saturating_add(1),
                            chosen_index: range.chosen_index,
                        });
                    }
                }
                Proj::ConstantIndex { offset, min_length, from_end } => {
                    let elem_u32 = u32::from(elem_count);
                    if elem_u32 < min_length {
                        continue;
                    }
                    let idx_opt = if from_end {
                        if offset >= 1 && offset <= elem_u32 {
                            u8::try_from(elem_u32 - offset).ok()
                        } else {
                            None
                        }
                    } else if offset < elem_u32 {
                        u8::try_from(offset).ok()
                    } else {
                        None
                    };
                    if let Some(idx) = idx_opt {
                        next_frontier.push(CellRange {
                            start: range.start.saturating_add(idx.saturating_mul(stride)),
                            len: stride,
                            step_index: range.step_index.saturating_add(1),
                            chosen_index: range.chosen_index,
                        });
                    }
                }
                Proj::Subslice { from, to, from_end } => {
                    let (Ok(lo), Ok(end)) = (u8::try_from(from), u8::try_from(to)) else {
                        continue;
                    };
                    if end > elem_count {
                        continue;
                    }
                    let hi = if from_end { elem_count - end } else { end };
                    if lo < hi {
                        next_frontier.push(CellRange {
                            start: range.start.saturating_add(lo.saturating_mul(stride)),
                            len: (hi - lo).saturating_mul(stride),
                            step_index: range.step_index.saturating_add(1),
                            chosen_index: range.chosen_index,
                        });
                    }
                }
                Proj::Index => {
                    if explicit_mode {
                        if let Some(c) = supplied_choice.filter(|&c| c < elem_count) {
                            next_frontier.push(CellRange {
                                start: range.start.saturating_add(c.saturating_mul(stride)),
                                len: stride,
                                step_index: range.step_index.saturating_add(1),
                                chosen_index: Some(c),
                            });
                        }
                    } else {
                        for idx in 0..elem_count {
                            next_frontier.push(CellRange {
                                start: range.start.saturating_add(idx.saturating_mul(stride)),
                                len: stride,
                                step_index: range.step_index.saturating_add(1),
                                chosen_index: Some(idx),
                            });
                        }
                    }
                }
            }
        }
        blaze_own::swap_linear(&mut frontier, &mut next_frontier);
        if frontier.is_empty() {
            return out;
        }
    }

    for range in frontier.iter().copied() {
        let mask = range.to_mask();
        if mask != 0 {
            out.0.push(ResolvedCells {
                local: row.local,
                cell_mask: mask,
                chosen_index: range.chosen_index,
            });
        }
    }
    out
}

// --------------------------------------------------------------------------- concrete machine

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ConflictCause {
    /// 0 = none, 1 = WriteWhileBorrowed, 2 = MutAliasing
    tag: u8,
    cell: u8,
    local: u16,
    stmt: u32,
}

impl ConflictCause {
    const NONE: Self = Self { tag: 0, cell: 0, local: 0, stmt: 0 };

    fn to_ub(self) -> Option<UbKind> {
        let stmt = Stmt(self.stmt);
        let local = Local(u32::from(self.local));
        match self.tag {
            1 => Some(UbKind::WriteWhileBorrowed { stmt, local, cell: self.cell }),
            2 => Some(UbKind::MutAliasing { stmt, local, cell: self.cell }),
            _ => None,
        }
    }
}

/// Complete concrete machine state (dedup key for BFS).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct MachineState {
    pc: u32,
    init_mask: [u8; MAX_TRACKED_LOCALS],
    // Dereferences share a concrete cell. When its contents are moved out,
    // remember the depth of the innermost dereference crossed by the move.
    live_pointers: [[u8; CELLS_PER_LOCAL]; MAX_TRACKED_LOCALS],
    moved_mask: [u8; MAX_TRACKED_LOCALS],
    shared_loans: [[u32; CELLS_PER_LOCAL]; MAX_TRACKED_LOCALS],
    mut_loans: [[u32; CELLS_PER_LOCAL]; MAX_TRACKED_LOCALS],
    local_loans: [u32; MAX_TRACKED_LOCALS],
    invalidated_loans: u32,
    loan_cell_mask: [u8; MAX_TRACKED_LOANS],
}

impl MachineState {
    fn initial<A: Allocator>(flow: &Flow<A>, layouts: &[LocalLayout; MAX_TRACKED_LOCALS]) -> Self {
        let mut init_mask = [0u8; MAX_TRACKED_LOCALS];
        let tracked = usize::try_from(flow.locals).unwrap_or(0).min(MAX_TRACKED_LOCALS);
        for li in 0..tracked {
            let l_u32 = u32::try_from(li).unwrap_or(0);
            if l_u32 >= 1 && l_u32 <= flow.args {
                init_mask[li] = layouts[li].full_mask();
            }
        }
        Self {
            pc: flow.entry().0,
            init_mask,
            live_pointers: [[0; CELLS_PER_LOCAL]; MAX_TRACKED_LOCALS],
            moved_mask: [0u8; MAX_TRACKED_LOCALS],
            shared_loans: [[0u32; CELLS_PER_LOCAL]; MAX_TRACKED_LOCALS],
            mut_loans: [[0u32; CELLS_PER_LOCAL]; MAX_TRACKED_LOCALS],
            local_loans: [0u32; MAX_TRACKED_LOCALS],
            invalidated_loans: 0,
            loan_cell_mask: [0u8; MAX_TRACKED_LOANS],
        }
    }

    fn clear_cells<A: Allocator>(&mut self, flow: &Flow<A>, place: Place, mask: u8) {
        let li = flow.place(place).local.index();
        // Only resolved projections (at most MAX_PLACE_DEPTH) reach this point.
        let depth = u8::try_from(flow.last_deref_depth(place)).unwrap_or(u8::MAX);
        for (cell, live) in self.live_pointers[li].iter_mut().enumerate() {
            let bit = 1u8 << cell;
            if mask & bit != 0 {
                *live = if self.init_mask[li] & bit != 0 { depth } else { (*live).min(depth) };
            }
        }
        self.init_mask[li] &= !mask;
    }

    fn cell_state(&self, local: Local, cell: usize) -> CellState {
        let li = local.index();
        if li >= MAX_TRACKED_LOCALS || cell >= CELLS_PER_LOCAL {
            return CellState::uninit();
        }
        let bit = 1u8 << cell;
        CellState {
            init: (self.init_mask[li] & bit) != 0,
            shared_loans: self.shared_loans[li][cell],
            mut_loans: self.mut_loans[li][cell],
            was_moved: (self.moved_mask[li] & bit) != 0,
        }
    }

    fn fingerprint(&self) -> u64 {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        let mix = |acc: &mut u64, v: u64| {
            *acc ^= v;
            *acc = acc.wrapping_mul(0x0000_0100_0000_01b3u64);
        };
        mix(&mut h, u64::from(self.pc));
        mix(&mut h, u64::from(self.invalidated_loans));
        for li in 0..MAX_TRACKED_LOCALS {
            let packed = u64::from(self.init_mask[li])
                | (u64::from(self.moved_mask[li]) << 8)
                | (u64::from(self.local_loans[li]) << 16);
            if packed != 0 {
                mix(&mut h, packed ^ (u64::try_from(li).unwrap_or(0) << 56));
            }
            let live = u32::from_le_bytes(self.live_pointers[li]);
            if live != 0 {
                mix(&mut h, u64::from(live) | (u64::try_from(li).unwrap_or(0) << 32));
            }
            for c in 0..CELLS_PER_LOCAL {
                let s = self.shared_loans[li][c];
                let m = self.mut_loans[li][c];
                if s != 0 || m != 0 {
                    // Sparse hashing must preserve position. Otherwise all permutations of
                    // occupied cells with the same loan sequence share one collision chain.
                    mix(&mut h, crate::count64(li * CELLS_PER_LOCAL + c));
                    mix(&mut h, u64::from(s) | (u64::from(m) << 32));
                }
            }
        }
        for (idx, &mask) in self.loan_cell_mask.iter().enumerate() {
            if mask != 0 {
                mix(&mut h, u64::from(mask) | (u64::try_from(idx).unwrap_or(0) << 8));
            }
        }
        h
    }
}

/// Precomputed static metadata of a `Flow` for fast concrete execution.
struct OracleCtx {
    layouts: [LocalLayout; MAX_TRACKED_LOCALS],
    local_origin_mask: [u32; MAX_TRACKED_LOCALS],
    local_drop_origin_mask: [u32; MAX_TRACKED_LOCALS],
    /// Transitive closure of `flow.subsets`: bit `j` set in `origin_reaches[i]` iff `i ->* j`.
    origin_reaches: [u32; MAX_TRACKED_ORIGINS],
    loan_origin: [u8; MAX_TRACKED_LOANS],
}

impl OracleCtx {
    fn new<A: Allocator>(flow: &Flow<A>) -> Self {
        let layouts = infer_local_layouts(flow);
        let mut local_origin_mask = [0u32; MAX_TRACKED_LOCALS];
        let mut local_no_drop_mask = [0u32; MAX_TRACKED_LOCALS];

        for &(l, o) in flow.local_origins.iter() {
            let li = l.index();
            let oi = o.index();
            if li < MAX_TRACKED_LOCALS && oi < MAX_TRACKED_ORIGINS {
                local_origin_mask[li] |= 1u32 << oi;
            }
        }
        for &(l, o) in flow.local_no_drop_origins.iter() {
            let li = l.index();
            let oi = o.index();
            if li < MAX_TRACKED_LOCALS && oi < MAX_TRACKED_ORIGINS {
                local_no_drop_mask[li] |= 1u32 << oi;
            }
        }
        let mut local_drop_origin_mask = [0u32; MAX_TRACKED_LOCALS];
        for li in 0..MAX_TRACKED_LOCALS {
            local_drop_origin_mask[li] = local_origin_mask[li] & !local_no_drop_mask[li];
        }

        let mut origin_reaches = [0u32; MAX_TRACKED_ORIGINS];
        for oi in 0..MAX_TRACKED_ORIGINS {
            origin_reaches[oi] = 1u32 << oi;
        }
        for &(_, from, into) in flow.subsets.iter() {
            let fi = from.index();
            let ti = into.index();
            if fi < MAX_TRACKED_ORIGINS && ti < MAX_TRACKED_ORIGINS {
                origin_reaches[fi] |= 1u32 << ti;
            }
        }
        // Floyd-Warshall bitset transitive closure over <= 32 origins.
        for k in 0..MAX_TRACKED_ORIGINS {
            let k_bit = 1u32 << k;
            let k_row = origin_reaches[k];
            for row in origin_reaches.iter_mut() {
                if (*row & k_bit) != 0 {
                    *row |= k_row;
                }
            }
        }

        let mut loan_origin = [u8::MAX; MAX_TRACKED_LOANS];
        for (idx, row) in flow.loans.iter().enumerate() {
            if idx >= MAX_TRACKED_LOANS {
                break;
            }
            if let Some(o8) = u8::try_from(row.origin.0).ok().filter(|&o| usize::from(o) < MAX_TRACKED_ORIGINS) {
                loan_origin[idx] = o8;
            }
        }

        Self {
            layouts,
            local_origin_mask,
            local_drop_origin_mask,
            origin_reaches,
            loan_origin,
        }
    }

    fn filter_loans_for_local(&self, local: Local, candidate_loans: u32) -> u32 {
        let li = local.index();
        if li >= MAX_TRACKED_LOCALS || candidate_loans == 0 {
            return 0;
        }
        let target_origins = self.local_origin_mask[li];
        if target_origins == 0 {
            return 0;
        }
        let mut kept = 0u32;
        let mut rem = candidate_loans;
        while rem != 0 {
            let bit_idx = usize::try_from(rem.trailing_zeros()).unwrap_or(0);
            let bit = 1u32 << bit_idx;
            rem &= rem - 1;
            let o = usize::from(self.loan_origin[bit_idx]);
            if o < MAX_TRACKED_ORIGINS && (self.origin_reaches[o] & target_origins) != 0 {
                kept |= bit;
            }
        }
        kept
    }

    fn filter_drop_loans_for_local(&self, local: Local, candidate_loans: u32) -> u32 {
        let li = local.index();
        if li >= MAX_TRACKED_LOCALS || candidate_loans == 0 {
            return 0;
        }
        let drop_origins = self.local_drop_origin_mask[li];
        if drop_origins == 0 {
            return 0;
        }
        let mut kept = 0u32;
        let mut rem = candidate_loans;
        while rem != 0 {
            let bit_idx = usize::try_from(rem.trailing_zeros()).unwrap_or(0);
            let bit = 1u32 << bit_idx;
            rem &= rem - 1;
            let o = usize::from(self.loan_origin[bit_idx]);
            if o < MAX_TRACKED_ORIGINS && (self.origin_reaches[o] & drop_origins) != 0 {
                kept |= bit;
            }
        }
        kept
    }
}

#[derive(Clone, Copy)]
struct AccessSpec {
    stmt: Stmt,
    place: Place,
    write: bool,
    deep: bool,
    drop: bool,
    is_borrow_or_activate: bool,
    except: Option<Loan>,
}

/// Checks whether a loan and a concrete cell access touch the same side of any `Proj::Deref`
/// boundary (separating a stack pointer slot from its heap/referent target).
fn deref_boundary_allows_conflict<A: Allocator>(
    flow: &Flow<A>,
    loan_id: Loan,
    access: AccessSpec,
) -> bool {
    let loan_row = flow.loan(loan_id);
    let ra = flow.place(loan_row.place);
    let rb = flow.place(access.place);
    if ra.local != rb.local {
        return false;
    }
    if rb.depth <= ra.depth {
        if !access.deep && flow.deref_below(loan_row.place, rb.depth) {
            return false;
        }
    } else if loan_row.kind == BorrowKind::Shallow && flow.deref_below(access.place, ra.depth) {
        return false;
    }

    // The caller already intersected the loan and access on a concrete cell,
    // so their prefixes overlap even when their index projections differ.
    if rb.depth < ra.depth {
        for d in (rb.depth + 1)..=ra.depth {
            let step = flow.place(flow.ancestor(loan_row.place, d));
            if step.of_shared_ref || (!access.write && !access.deep && step.proj == Some(Proj::DerefBox)) {
                return false;
            }
        }
        if access.drop && flow.is_prefix(access.place, loan_row.place) {
            for d in (rb.depth + 1)..=ra.depth {
                let step = flow.place(flow.ancestor(loan_row.place, d));
                if step.of_drop_type {
                    break;
                }
                if step.proj == Some(Proj::Deref) {
                    return false;
                }
            }
        }
    }
    true
}

/// Removes `loan_bit` from all cell loan bitmasks of `loan_local`.
fn clear_loan_from_cells(state: &mut MachineState, loan_local: usize, loan_bit: u32) {
    if loan_local >= MAX_TRACKED_LOCALS {
        return;
    }
    for c in 0..CELLS_PER_LOCAL {
        state.shared_loans[loan_local][c] &= !loan_bit;
        state.mut_loans[loan_local][c] &= !loan_bit;
    }
}

/// Checks whether using `loans_mask` touches any previously invalidated loan.
fn check_invalidated_loans(
    state: &MachineState,
    causes: &[ConflictCause; MAX_TRACKED_LOANS],
    loans_mask: u32,
) -> Option<UbKind> {
    let bad = loans_mask & state.invalidated_loans;
    if bad == 0 {
        return None;
    }
    let idx = usize::try_from(bad.trailing_zeros()).unwrap_or(0);
    causes[idx].to_ub()
}

/// Checks initialization of every concrete cell in `cell_mask` of `local`.
fn check_cells_initialized(
    state: &MachineState,
    stmt: Stmt,
    local: Local,
    cell_mask: u8,
    is_move: bool,
) -> Option<UbKind> {
    let li = local.index();
    if li >= MAX_TRACKED_LOCALS {
        return None;
    }
    let uninit = cell_mask & !state.init_mask[li];
    if uninit == 0 {
        return None;
    }
    let cell = u8::try_from(uninit.trailing_zeros()).unwrap_or(0);
    let cs = state.cell_state(local, usize::from(cell));
    if is_move && cs.was_moved {
        Some(UbKind::DoubleMove { stmt, local, cell })
    } else {
        Some(UbKind::UseAfterMoveOrUninit { stmt, local, cell })
    }
}

/// Applies concrete loan conflict detection on `cell_mask` of `local`.
///
/// Any conflicting active loan is marked invalidated (recording the exact `WriteWhileBorrowed`
/// or `MutAliasing` cause) and removed from active cell masks; if that loan is subsequently used
/// (or escapes live), the machine reports the recorded [`UbKind`].
fn apply_loan_conflicts<A: Allocator>(
    flow: &Flow<A>,
    state: &mut MachineState,
    causes: &mut [ConflictCause; MAX_TRACKED_LOANS],
    local: Local,
    cell_mask: u8,
    access: AccessSpec,
) {
    let li = local.index();
    if li >= MAX_TRACKED_LOCALS || cell_mask == 0 {
        return;
    }
    let cause_tag: u8 = if access.is_borrow_or_activate || !access.write { 2 } else { 1 };
    let local_u16 = u16::try_from(local.0).unwrap_or(u16::MAX);

    for c in 0..CELLS_PER_LOCAL {
        if (cell_mask & (1u8 << c)) == 0 {
            continue;
        }
        let mut conflicting = if access.write {
            state.shared_loans[li][c] | state.mut_loans[li][c]
        } else {
            state.mut_loans[li][c]
        };
        if let Some(ex) = access.except {
            let ex_idx = ex.index();
            if ex_idx < MAX_TRACKED_LOANS {
                conflicting &= !(1u32 << ex_idx);
            }
        }
        while conflicting != 0 {
            let loan_idx = usize::try_from(conflicting.trailing_zeros()).unwrap_or(0);
            let loan_bit = 1u32 << loan_idx;
            conflicting &= conflicting - 1;
            let Ok(loan_u32) = u32::try_from(loan_idx) else {
                continue;
            };
            if !deref_boundary_allows_conflict(flow, Loan(loan_u32), access) {
                continue;
            }
            state.invalidated_loans |= loan_bit;
            if causes[loan_idx].tag == 0 {
                causes[loan_idx] = ConflictCause {
                    tag: cause_tag,
                    cell: u8::try_from(c).unwrap_or(0),
                    local: local_u16,
                    stmt: access.stmt.0,
                };
            }
            clear_loan_from_cells(state, li, loan_bit);
        }
    }
}

/// Applies `loans::kills`: overwriting a prefix `dest` detaches any active loan below `dest`.
fn apply_kills<A: Allocator>(flow: &Flow<A>, state: &mut MachineState, dest: Place) {
    let dest_local = flow.place(dest).local.index();
    if dest_local >= MAX_TRACKED_LOCALS {
        return;
    }
    let mut active_on_local = 0u32;
    for c in 0..CELLS_PER_LOCAL {
        active_on_local |= state.shared_loans[dest_local][c] | state.mut_loans[dest_local][c];
    }
    while active_on_local != 0 {
        let loan_idx = usize::try_from(active_on_local.trailing_zeros()).unwrap_or(0);
        let loan_bit = 1u32 << loan_idx;
        active_on_local &= active_on_local - 1;
        let Ok(loan_u32) = u32::try_from(loan_idx) else {
            continue;
        };
        if flow.is_prefix(dest, flow.loan(Loan(loan_u32)).place) {
            clear_loan_from_cells(state, dest_local, loan_bit);
        }
    }
}

/// Checks whether a destination place passes through `Deref` or `DerefBox`, and if so verifies
/// the pointer prefix above the deref is initialized and holds no invalidated loans.
fn check_dest_deref_prefix<A: Allocator>(
    flow: &Flow<A>,
    ctx: &OracleCtx,
    state: &MachineState,
    causes: &[ConflictCause; MAX_TRACKED_LOANS],
    stmt: Stmt,
    dest: Place,
) -> Option<UbKind> using alloc: Alloc<'_> {
    let mut cur = dest;
    let mut saw_deref = false;
    while let Some(parent) = flow.place(cur).parent {
        if matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox)) {
            saw_deref = true;
        }
        cur = parent;
        if saw_deref {
            let li = flow.place(cur).local.index();
            if let Some(&loans) = state.local_loans.get(li) {
                if let Some(ub) = check_invalidated_loans(state, causes, loans) {
                    return Some(ub);
                }
            }
            let prefix_res = resolve_cells_with_layouts(flow, &ctx.layouts, cur, &[]);
            for res in prefix_res.0.iter() {
                if let Some(ub) =
                    check_cells_initialized(state, stmt, res.local, res.cell_mask, false)
                {
                    return Some(ub);
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy)]
struct BranchState {
    state: MachineState,
    causes: [ConflictCause; MAX_TRACKED_LOANS],
    index_choice: Option<u8>,
    incoming_loans: u32,
}

impl BranchState {
    fn invalidated_at(&self, local: usize) -> Option<UbKind> {
        let &loans = self.state.local_loans.get(local)?;
        check_invalidated_loans(&self.state, &self.causes, loans)
    }
}

fn push_branch_capped(
    out: &mut Vec<BranchState>,
    branch: &BranchState,
    cap: usize,
) using alloc: Alloc<'_> {
    if out.len() < cap {
        out.push(*branch);
    }
}

enum Input {
    Operand(Operand),
    PointerPrefix(Place),
}

/// A pointer prefix uses the same concrete index choices as an operand. It is
/// read shallowly and does not transfer the pointer's loans into the result.
fn apply_operand_frontier<A: Allocator>(
    flow: &Flow<A>,
    ctx: &OracleCtx,
    stmt: Stmt,
    input: Input,
    frontier: &mut Vec<BranchState>,
    next_frontier: &mut Vec<BranchState>,
    branch_cap: usize,
) -> Option<(UbKind, Option<u8>)> using alloc: Alloc<'_> {
    let (place, is_move, deep) = match input {
        Input::Operand(Operand::Copy(p)) => (p, false, true),
        Input::Operand(Operand::Move(p)) => (p, true, true),
        Input::Operand(Operand::Const) => return None,
        Input::PointerPrefix(p) => (p, false, false),
    };
    let resolved = resolve_cells_with_layouts(flow, &ctx.layouts, place, &[]);
    let pointer_depth = if deep { None } else { Some(flow.place(place).depth) };
    next_frontier.clear();

    for br in frontier.iter() {
        let li = flow.place(place).local.index();
        if let Some(ub) = br.invalidated_at(li) {
            return Some((ub, br.index_choice));
        }
        if resolved.0.is_empty() {
            let mut updated = *br;
            if deep && li < MAX_TRACKED_LOCALS {
                updated.incoming_loans |= br.state.local_loans[li];
            }
            push_branch_capped(next_frontier, &updated, branch_cap);
            continue;
        }
        for res in resolved.0.iter() {
            let idx_choice = res.chosen_index.or(br.index_choice);
            let mut required = res.cell_mask;
            if let Some(depth) = pointer_depth {
                for (cell, &live) in br.state.live_pointers[li].iter().enumerate() {
                    if depth < u32::from(live) {
                        required &= !(1u8 << cell);
                    }
                }
            }
            if let Some(ub) = check_cells_initialized(&br.state, stmt, res.local, required, is_move) {
                return Some((ub, idx_choice));
            }
            let mut updated = *br;
            updated.index_choice = idx_choice;
            apply_loan_conflicts(
                flow,
                &mut updated.state,
                &mut updated.causes,
                res.local,
                res.cell_mask,
                AccessSpec {
                    stmt,
                    place,
                    write: is_move,
                    deep,
                    drop: false,
                    is_borrow_or_activate: false,
                    except: None,
                },
            );
            if deep && li < MAX_TRACKED_LOCALS {
                updated.incoming_loans |= updated.state.local_loans[li];
                if is_move {
                    updated.state.clear_cells(flow, place, res.cell_mask);
                    updated.state.moved_mask[li] |= res.cell_mask;
                    if flow.place(place).depth == 0 {
                        updated.state.local_loans[li] = 0;
                    }
                }
            }
            push_branch_capped(next_frontier, &updated, branch_cap);
        }
    }
    blaze_own::swap_linear(frontier, next_frontier);
    None
}

/// Applies destination write `dest` across every state in `frontier`.
fn apply_dest_frontier<A: Allocator>(
    flow: &Flow<A>,
    ctx: &OracleCtx,
    stmt: Stmt,
    dest: Place,
    frontier: &mut Vec<BranchState>,
    next_frontier: &mut Vec<BranchState>,
    branch_cap: usize,
) -> Option<(UbKind, Option<u8>)> using alloc: Alloc<'_> {
    let dest_row = flow.place(dest);
    let dest_li = dest_row.local.index();
    let resolved = resolve_cells_with_layouts(flow, &ctx.layouts, dest, &[]);
    next_frontier.clear();

    for br in frontier.iter() {
        if let Some(ub) =
            check_dest_deref_prefix(flow, ctx, &br.state, &br.causes, stmt, dest)
        {
            return Some((ub, br.index_choice));
        }
        if dest_row.depth > 0 {
            if let Some(ub) = br.invalidated_at(dest_li) {
                return Some((ub, br.index_choice));
            }
        }
        if resolved.0.is_empty() {
            let mut updated = *br;
            if dest_li < MAX_TRACKED_LOCALS {
                let filtered = ctx.filter_loans_for_local(dest_row.local, updated.incoming_loans);
                if dest_row.depth == 0 {
                    updated.state.local_loans[dest_li] = filtered;
                } else {
                    updated.state.local_loans[dest_li] |= filtered;
                }
            }
            push_branch_capped(next_frontier, &updated, branch_cap);
            continue;
        }
        for res in resolved.0.iter() {
            let idx_choice = res.chosen_index.or(br.index_choice);
            let mut updated = *br;
            updated.index_choice = idx_choice;
            apply_loan_conflicts(
                flow,
                &mut updated.state,
                &mut updated.causes,
                res.local,
                res.cell_mask,
                AccessSpec {
                    stmt,
                    place: dest,
                    write: true,
                    deep: false,
                    drop: false,
                    is_borrow_or_activate: false,
                    except: None,
                },
            );
            apply_kills(flow, &mut updated.state, dest);
            if dest_li < MAX_TRACKED_LOCALS {
                updated.state.init_mask[dest_li] |= res.cell_mask;
                for (cell, live) in updated.state.live_pointers[dest_li].iter_mut().enumerate() {
                    if res.cell_mask & (1u8 << cell) != 0 {
                        *live = 0;
                    }
                }
                updated.state.moved_mask[dest_li] &= !res.cell_mask;
                let filtered = ctx.filter_loans_for_local(dest_row.local, updated.incoming_loans);
                if dest_row.depth == 0 {
                    updated.state.local_loans[dest_li] = filtered;
                } else {
                    updated.state.local_loans[dest_li] |= filtered;
                }
            }
            push_branch_capped(next_frontier, &updated, branch_cap);
        }
    }
    blaze_own::swap_linear(frontier, next_frontier);
    None
}

struct BfsNode {
    state: MachineState,
    causes: [ConflictCause; MAX_TRACKED_LOANS],
    parent: Option<usize>,
    step: TraceStep,
    // Exact state equality still decides membership when fingerprints collide.
    same_hash: Option<usize>,
}

fn build_trace<'a>(
    nodes: &[BfsNode],
    parent_idx: usize,
    final_step: TraceStep,
    kind: UbKind,
) -> ConcreteUbTrace<'a> using alloc: Alloc<'a> {
    let mut path = guard(Vec::new());
    path.0.push(final_step);
    let mut cur = parent_idx;
    while let Some(prev) = nodes[cur].parent {
        path.0.push(nodes[cur].step);
        cur = prev;
    }
    path.0.reverse();
    ConcreteUbTrace { kind, path }
}

/// Exhaustively explores concrete executions of `flow` up to `max_states` distinct states.
///
/// Branches across every successor of `Switch`/`Suspend` AND every concrete runtime index
/// `i in 0..len` of `Proj::Index`. Returns the first concrete [`ConcreteUbTrace`] discovered,
/// or `None` if no UB was observed. Malformed flows have no executions.
pub fn explore_concrete_ub<'a, A: Allocator>(
    flow: &Flow<A>,
    max_states: usize,
    alloc: Alloc<'a>,
) -> Option<ConcreteUbTrace<'a>> {
    with alloc = alloc {
        explore(flow, max_states)
    }
}

fn explore<'a, A: Allocator>(
    flow: &Flow<A>,
    max_states: usize,
) -> Option<ConcreteUbTrace<'a>> using alloc: Alloc<'a> {
    if max_states == 0 || flow.validate().is_err() {
        return None;
    }

    let ctx = OracleCtx::new(flow);
    let initial = MachineState::initial(flow, &ctx.layouts);

    let mut nodes = LinearGuard::new(
        Vec::with_capacity(max_states.min(256)),
        move |v: Vec<BfsNode>| v.drop_with(alloc),
    );
    let mut hashes = LinearGuard::new(BTreeMap::new(), move |m: BTreeMap<u64, usize>| m.drop_with(alloc));

    let init_hash = initial.fingerprint();
    nodes.push(BfsNode {
        state: initial,
        causes: [ConflictCause::NONE; MAX_TRACKED_LOANS],
        parent: None,
        step: TraceStep { stmt: flow.entry(), index_choice: None, branch_target: None },
        same_hash: None,
    });
    hashes.insert(init_hash, 0);

    let release = move |v: Vec<BranchState>| v.drop_with(alloc);
    let mut frontier = LinearGuard::new(Vec::with_capacity(16), release);
    let mut next_frontier = LinearGuard::new(Vec::with_capacity(16), release);
    let branch_cap = max_states.clamp(16, 64);

    // Each new state is appended once, so the unread suffix is the BFS queue.
    let mut cursor = 0;
    while cursor < nodes.len() {
        let node_idx = cursor;
        cursor += 1;
        let cur_state = nodes[node_idx].state;
        let cur_causes = nodes[node_idx].causes;
        let stmt = Stmt(cur_state.pc);
        if stmt.index() >= flow.stmts.len() {
            continue;
        }
        let kind = flow.stmt(stmt).kind;

        frontier.clear();
        frontier.push(BranchState {
            state: cur_state,
            causes: cur_causes,
            index_choice: None,
            incoming_loans: 0,
        });

        match kind {
            StmtKind::Assign { dest, value } => match value {
                Value::Use(_) | Value::Aggregate(_) => {
                    let mut apply = |input: Input| -> Option<(UbKind, Option<u8>)> {
                        apply_operand_frontier(
                            flow,
                            &ctx,
                            stmt,
                            input,
                            &mut frontier,
                            &mut next_frontier,
                            branch_cap,
                        )
                    };
                    let failure: Option<(UbKind, Option<u8>)> = match flow.raw_address(stmt) {
                        Some((mut place, _)) => {
                            let mut error = None::<(UbKind, Option<u8>)>;
                            while let Some(prefix) = flow.next_deref_pointer(&mut place) {
                                error = apply(Input::PointerPrefix(prefix));
                                if error.is_some() {
                                    break;
                                }
                            }
                            error
                        }
                        None => {
                            let mut error = None::<(UbKind, Option<u8>)>;
                            crate::moves::for_each_operand(flow, value, |op| {
                                if error.is_none() {
                                    error = apply(Input::Operand(op));
                                }
                            });
                            error
                        }
                    };
                    if let Some((ub, idx_choice)) = failure {
                        return Some(build_trace(
                            &nodes,
                            node_idx,
                            TraceStep { stmt, index_choice: idx_choice, branch_target: None },
                            ub,
                        ));
                    }
                    if let Some((ub, idx_choice)) = apply_dest_frontier(
                        flow,
                        &ctx,
                        stmt,
                        dest,
                        &mut frontier,
                        &mut next_frontier,
                        branch_cap,
                    ) {
                        return Some(build_trace(
                            &nodes,
                            node_idx,
                            TraceStep { stmt, index_choice: idx_choice, branch_target: None },
                            ub,
                        ));
                    }
                }
                Value::Borrow { kind: bkind, place, loan } => {
                    let place_li = flow.place(place).local.index();
                    let resolved_borrow =
                        resolve_cells_with_layouts(flow, &ctx.layouts, place, &[]);
                    let is_write = matches!(bkind, BorrowKind::Mut | BorrowKind::Out);
                    let is_deep = !matches!(bkind, BorrowKind::Shallow);
                    let through_deref = flow.deref_below(place, 0);
                    let loan_idx = loan.index();
                    let loan_bit = if loan_idx < MAX_TRACKED_LOANS {
                        1u32 << loan_idx
                    } else {
                        0u32
                    };

                    next_frontier.clear();
                    for br in frontier.iter() {
                        if let Some(ub) = br.invalidated_at(place_li) {
                            return Some(build_trace(
                                &nodes,
                                node_idx,
                                TraceStep {
                                    stmt,
                                    index_choice: br.index_choice,
                                    branch_target: None,
                                },
                                ub,
                            ));
                        }
                        if resolved_borrow.0.is_empty() {
                            let mut updated = *br;
                            if loan_bit != 0 {
                                updated.incoming_loans |= loan_bit;
                            }
                            if through_deref && place_li < MAX_TRACKED_LOCALS {
                                updated.incoming_loans |= updated.state.local_loans[place_li];
                            }
                            push_branch_capped(&mut next_frontier, &updated, branch_cap);
                            continue;
                        }
                        for res in resolved_borrow.0.iter() {
                            let idx_choice = res.chosen_index.or(br.index_choice);
                            if let Some(ub) = check_cells_initialized(
                                &br.state,
                                stmt,
                                res.local,
                                res.cell_mask,
                                false,
                            ) {
                                return Some(build_trace(
                                    &nodes,
                                    node_idx,
                                    TraceStep {
                                        stmt,
                                        index_choice: idx_choice,
                                        branch_target: None,
                                    },
                                    ub,
                                ));
                            }
                            let mut updated = *br;
                            updated.index_choice = idx_choice;
                            if bkind != BorrowKind::Shallow {
                                apply_loan_conflicts(
                                    flow,
                                    &mut updated.state,
                                    &mut updated.causes,
                                    res.local,
                                    res.cell_mask,
                                    AccessSpec {
                                        stmt,
                                        place,
                                        write: is_write,
                                        deep: is_deep,
                                        drop: false,
                                        is_borrow_or_activate: true,
                                        except: None,
                                    },
                                );
                            }
                            if loan_idx < MAX_TRACKED_LOANS {
                                updated.state.loan_cell_mask[loan_idx] = res.cell_mask;
                                updated.incoming_loans |= loan_bit;
                            }
                            if through_deref && place_li < MAX_TRACKED_LOCALS {
                                updated.incoming_loans |= updated.state.local_loans[place_li];
                            }
                            push_branch_capped(&mut next_frontier, &updated, branch_cap);
                        }
                    }
                    blaze_own::swap_linear(&mut frontier, &mut next_frontier);

                    // Write destination (shallow write before loan issuance at Mid(s)).
                    if let Some((ub, idx_choice)) = apply_dest_frontier(
                        flow,
                        &ctx,
                        stmt,
                        dest,
                        &mut frontier,
                        &mut next_frontier,
                        branch_cap,
                    ) {
                        return Some(build_trace(
                            &nodes,
                            node_idx,
                            TraceStep { stmt, index_choice: idx_choice, branch_target: None },
                            ub,
                        ));
                    }

                    // Issue loan into place's resolved concrete cells at Mid(s).
                    if loan_idx < MAX_TRACKED_LOANS && place_li < MAX_TRACKED_LOCALS {
                        let dest_li = flow.place(dest).local.index();
                        for br in frontier.iter_mut() {
                            clear_loan_from_cells(&mut br.state, place_li, loan_bit);
                            // If no other local still holds an old invalidated instance of this
                            // static loan id (e.g. a loop overwriting its own ref), clear its
                            // invalidated mark on fresh re-issuance.
                            let mut held_elsewhere = false;
                            for (li, &m) in br.state.local_loans.iter().enumerate() {
                                if li != dest_li && (m & loan_bit) != 0 {
                                    held_elsewhere = true;
                                    break;
                                }
                            }
                            if !held_elsewhere {
                                br.state.invalidated_loans &= !loan_bit;
                                br.causes[loan_idx] = ConflictCause::NONE;
                            }
                            let mask = br.state.loan_cell_mask[loan_idx];
                            for c in 0..CELLS_PER_LOCAL {
                                if (mask & (1u8 << c)) == 0 {
                                    continue;
                                }
                                match bkind {
                                    BorrowKind::Mut | BorrowKind::Out => {
                                        br.state.mut_loans[place_li][c] |= loan_bit;
                                    }
                                    BorrowKind::Shared
                                    | BorrowKind::TwoPhase
                                    | BorrowKind::Shallow => {
                                        br.state.shared_loans[place_li][c] |= loan_bit;
                                    }
                                }
                            }
                        }
                    }
                }
            },
            StmtKind::Call { args, dest } => {
                for &op in flow.ops(args) {
                    if let Some((ub, idx_choice)) = apply_operand_frontier(
                        flow,
                        &ctx,
                        stmt,
                        Input::Operand(op),
                        &mut frontier,
                        &mut next_frontier,
                        branch_cap,
                    ) {
                        return Some(build_trace(
                            &nodes,
                            node_idx,
                            TraceStep { stmt, index_choice: idx_choice, branch_target: None },
                            ub,
                        ));
                    }
                }
                if let Some((ub, idx_choice)) = apply_dest_frontier(
                    flow,
                    &ctx,
                    stmt,
                    dest,
                    &mut frontier,
                    &mut next_frontier,
                    branch_cap,
                ) {
                    return Some(build_trace(
                        &nodes,
                        node_idx,
                        TraceStep { stmt, index_choice: idx_choice, branch_target: None },
                        ub,
                    ));
                }
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                let li = l.index();
                if li < MAX_TRACKED_LOCALS {
                    let full_mask = ctx.layouts[li].full_mask();
                    let lp = flow.local_place(l);
                    for br in frontier.iter_mut() {
                        apply_loan_conflicts(
                            flow,
                            &mut br.state,
                            &mut br.causes,
                            l,
                            full_mask,
                            AccessSpec {
                                stmt,
                                place: lp,
                                write: true,
                                deep: false,
                                drop: false,
                                is_borrow_or_activate: false,
                                except: None,
                            },
                        );
                        apply_kills(flow, &mut br.state, lp);
                        br.state.init_mask[li] = 0;
                        br.state.live_pointers[li] = [0; CELLS_PER_LOCAL];
                        br.state.moved_mask[li] = 0;
                        br.state.local_loans[li] = 0;
                    }
                }
            }
            StmtKind::Drop(place) => {
                let row = flow.place(place);
                let li = row.local.index();
                let resolved = resolve_cells_with_layouts(flow, &ctx.layouts, place, &[]);
                next_frontier.clear();
                for br in frontier.iter() {
                    if resolved.0.is_empty() {
                        push_branch_capped(&mut next_frontier, br, branch_cap);
                        continue;
                    }
                    for res in resolved.0.iter() {
                        let idx_choice = res.chosen_index.or(br.index_choice);
                        let mut updated = *br;
                        updated.index_choice = idx_choice;
                        if li < MAX_TRACKED_LOCALS {
                            let live_cells = updated.state.init_mask[li] & res.cell_mask;
                            if live_cells != 0 {
                                let drop_loans = ctx.filter_drop_loans_for_local(
                                    row.local,
                                    updated.state.local_loans[li],
                                );
                                if let Some(ub) =
                                    check_invalidated_loans(&updated.state, &updated.causes, drop_loans)
                                {
                                    return Some(build_trace(
                                        &nodes,
                                        node_idx,
                                        TraceStep {
                                            stmt,
                                            index_choice: idx_choice,
                                            branch_target: None,
                                        },
                                        ub,
                                    ));
                                }
                                apply_loan_conflicts(
                                    flow,
                                    &mut updated.state,
                                    &mut updated.causes,
                                    res.local,
                                    res.cell_mask,
                                    AccessSpec {
                                        stmt,
                                        place,
                                        write: true,
                                        deep: true,
                                        drop: true,
                                        is_borrow_or_activate: false,
                                        except: None,
                                    },
                                );
                                updated.state.moved_mask[li] &= !res.cell_mask;
                                if row.depth == 0 {
                                    updated.state.local_loans[li] = 0;
                                }
                            }
                            updated.state.clear_cells(flow, place, res.cell_mask);
                        }
                        push_branch_capped(&mut next_frontier, &updated, branch_cap);
                    }
                }
                blaze_own::swap_linear(&mut frontier, &mut next_frontier);
            }
            StmtKind::Activate(loan) => {
                let loan_idx = loan.index();
                if loan_idx < MAX_TRACKED_LOANS {
                    let loan_bit = 1u32 << loan_idx;
                    let loan_place = flow.loan(loan).place;
                    let loan_local = flow.place(loan_place).local;
                    let li = loan_local.index();
                    for br in frontier.iter_mut() {
                        if let Some(ub) = check_invalidated_loans(&br.state, &br.causes, loan_bit) {
                            return Some(build_trace(
                                &nodes,
                                node_idx,
                                TraceStep {
                                    stmt,
                                    index_choice: br.index_choice,
                                    branch_target: None,
                                },
                                ub,
                            ));
                        }
                        let mask = br.state.loan_cell_mask[loan_idx];
                        if mask == 0 || li >= MAX_TRACKED_LOCALS {
                            continue;
                        }
                        apply_loan_conflicts(
                            flow,
                            &mut br.state,
                            &mut br.causes,
                            loan_local,
                            mask,
                            AccessSpec {
                                stmt,
                                place: loan_place,
                                write: true,
                                deep: true,
                                drop: false,
                                is_borrow_or_activate: true,
                                except: Some(loan),
                            },
                        );
                        for c in 0..CELLS_PER_LOCAL {
                            if (mask & (1u8 << c)) != 0 {
                                br.state.shared_loans[li][c] &= !loan_bit;
                                br.state.mut_loans[li][c] |= loan_bit;
                            }
                        }
                    }
                }
            }
            StmtKind::Mention(place) => {
                if let Some(l) = flow.mention_use(place) {
                    let li = l.index();
                    if li < MAX_TRACKED_LOCALS {
                        for br in frontier.iter() {
                            if let Some(ub) = check_invalidated_loans(
                                &br.state,
                                &br.causes,
                                br.state.local_loans[li],
                            ) {
                                return Some(build_trace(
                                    &nodes,
                                    node_idx,
                                    TraceStep {
                                        stmt,
                                        index_choice: br.index_choice,
                                        branch_target: None,
                                    },
                                    ub,
                                ));
                            }
                        }
                    }
                }
            }
            StmtKind::Switch { on, targets } => {
                let on_li = flow.place(on).local.index();
                let resolved = resolve_cells_with_layouts(flow, &ctx.layouts, on, &[]);
                next_frontier.clear();
                for br in frontier.iter() {
                    if let Some(ub) = br.invalidated_at(on_li) {
                        return Some(build_trace(
                            &nodes,
                            node_idx,
                            TraceStep {
                                stmt,
                                index_choice: br.index_choice,
                                branch_target: None,
                            },
                            ub,
                        ));
                    }
                    if resolved.0.is_empty() {
                        push_branch_capped(&mut next_frontier, br, branch_cap);
                        continue;
                    }
                    for res in resolved.0.iter() {
                        let idx_choice = res.chosen_index.or(br.index_choice);
                        if let Some(ub) =
                            check_cells_initialized(&br.state, stmt, res.local, res.cell_mask, false)
                        {
                            return Some(build_trace(
                                &nodes,
                                node_idx,
                                TraceStep { stmt, index_choice: idx_choice, branch_target: None },
                                ub,
                            ));
                        }
                        let mut updated = *br;
                        updated.index_choice = idx_choice;
                        apply_loan_conflicts(
                            flow,
                            &mut updated.state,
                            &mut updated.causes,
                            res.local,
                            res.cell_mask,
                            AccessSpec {
                                stmt,
                                place: on,
                                write: false,
                                deep: false,
                                drop: false,
                                is_borrow_or_activate: false,
                                except: None,
                            },
                        );
                        push_branch_capped(&mut next_frontier, &updated, branch_cap);
                    }
                }
                blaze_own::swap_linear(&mut frontier, &mut next_frontier);

                let (Ok(succ_start), Ok(succ_end)) =
                    (usize::try_from(targets.start), usize::try_from(targets.end))
                else {
                    return None;
                };
                let successors = flow.succ.get(succ_start..succ_end)?;
                for br in frontier.iter() {
                    for &target_blk in successors {
                        let Some(blk_range) = flow.blocks.get(target_blk.index()) else {
                            continue;
                        };
                        let mut next_state = br.state;
                        next_state.pc = blk_range.start;
                        enqueue_unique(
                            &mut nodes,
                            &mut hashes,
                            max_states,
                            &next_state,
                            &br.causes,
                            node_idx,
                            TraceStep {
                                stmt,
                                index_choice: br.index_choice,
                                branch_target: Some(target_blk),
                            },
                        );
                    }
                }
                continue;
            }
            StmtKind::Goto(target_blk) => {
                if let Some(blk_range) = flow.blocks.get(target_blk.index()) {
                    let next_pc = blk_range.start;
                    for br in frontier.iter() {
                        let mut next_state = br.state;
                        next_state.pc = next_pc;
                        enqueue_unique(
                            &mut nodes,
                            &mut hashes,
                            max_states,
                            &next_state,
                            &br.causes,
                            node_idx,
                            TraceStep {
                                stmt,
                                index_choice: br.index_choice,
                                branch_target: Some(target_blk),
                            },
                        );
                    }
                }
                continue;
            }
            StmtKind::Suspend { resume, cancel } => {
                let targets = [resume, cancel];
                for br in frontier.iter() {
                    for target_blk in targets {
                        let Some(blk_range) = flow.blocks.get(target_blk.index()) else {
                            continue;
                        };
                        let mut next_state = br.state;
                        next_state.pc = blk_range.start;
                        enqueue_unique(
                            &mut nodes,
                            &mut hashes,
                            max_states,
                            &next_state,
                            &br.causes,
                            node_idx,
                            TraceStep {
                                stmt,
                                index_choice: br.index_choice,
                                branch_target: Some(target_blk),
                            },
                        );
                    }
                }
                continue;
            }
            StmtKind::Return => {
                if flow.locals > 0 {
                    let ret_mask = ctx.layouts[0].full_mask();
                    for br in frontier.iter() {
                        if let Some(ub) =
                            check_cells_initialized(&br.state, stmt, Local(0), ret_mask, false)
                        {
                            return Some(build_trace(
                                &nodes,
                                node_idx,
                                TraceStep {
                                    stmt,
                                    index_choice: br.index_choice,
                                    branch_target: None,
                                },
                                ub,
                            ));
                        }
                        if let Some(ub) =
                            check_invalidated_loans(&br.state, &br.causes, br.state.local_loans[0])
                        {
                            return Some(build_trace(
                                &nodes,
                                node_idx,
                                TraceStep {
                                    stmt,
                                    index_choice: br.index_choice,
                                    branch_target: None,
                                },
                                ub,
                            ));
                        }
                    }
                }
                continue;
            }
            StmtKind::Unreachable => {
                continue;
            }
        }

        // Non-terminator statement falls through to `stmt + 1`.
        let next_pc = stmt.0.saturating_add(1);
        for br in frontier.iter() {
            let mut next_state = br.state;
            next_state.pc = next_pc;
            enqueue_unique(
                &mut nodes,
                &mut hashes,
                max_states,
                &next_state,
                &br.causes,
                node_idx,
                TraceStep { stmt, index_choice: br.index_choice, branch_target: None },
            );
        }
    }

    None
}

fn enqueue_unique(
    nodes: &mut Vec<BfsNode>,
    hashes: &mut BTreeMap<u64, usize>,
    max_states: usize,
    next_state: &MachineState,
    causes: &[ConflictCause; MAX_TRACKED_LOANS],
    parent_idx: usize,
    step: TraceStep,
) using alloc: Alloc<'_> {
    if nodes.len() >= max_states {
        return;
    }
    let fp = next_state.fingerprint();
    let same_hash = hashes.get(&fp).copied();
    let mut candidate = same_hash;
    while let Some(idx) = candidate {
        if nodes[idx].state == *next_state {
            return;
        }
        candidate = nodes[idx].same_hash;
    }
    let new_idx = nodes.len();
    nodes.push(BfsNode { state: *next_state, causes: *causes, parent: Some(parent_idx), step, same_hash });
    hashes.insert(fp, new_idx);
}

// --------------------------------------------------------------------------- soundness law checker

/// Checks the fundamental soundness law on `flow`:
/// runs BOTH [`crate::record::check`] and [`explore_concrete_ub`] (budget 256 states).
///
/// If a concrete UB trace is found AND `blaze_flow::record::check` returned `proof.is_some()`
/// (accepted the flow with zero findings), returns [`SoundnessCheckResult::SoundnessHoleDetected`].
pub fn check_flow_soundness_against_oracle<'a>(
    flow: &Flow<Alloc<'a>>,
    alloc: Alloc<'a>,
) -> SoundnessCheckResult<'a> {
    let checker_accepted = match record::check(flow, alloc) {
        Ok(rec) => rec.proof.is_some(),
        Err(_) => false,
    };
    let concrete_ub = explore_concrete_ub(flow, DEFAULT_MAX_STATES, alloc);
    match concrete_ub {
        Some(trace) if checker_accepted => SoundnessCheckResult::SoundnessHoleDetected(trace),
        Some(_) | None => SoundnessCheckResult::Sound,
    }
}

// --------------------------------------------------------------------------- hard regression gallery

#[track_caller]
fn finish_fixture<'a>(builder: FlowBuilder<Alloc<'a>>, context: &str) -> Flow<Alloc<'a>> {
    match builder.finish() {
        Ok(flow) => flow,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

/// Builds Dave Plummer's nested-index UAF flow on `arr: [[Box<T>; 2]; 2]`:
/// `let [row, _] = arr;` (`ConstantIndex(0)` move) followed by `&mut arr[i][j]` (`Index`, `Index` borrow).
pub fn build_dave_plummer_nested_index_uaf<'a>(alloc: Alloc<'a>) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let p_arr = b.local(1);
    let p_row0 = b.project(p_arr, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
    let p_arr_i = b.project(p_arr, Proj::Index);
    let p_arr_i_j = b.project(p_arr_i, Proj::Index);
    let o0 = b.origin(false);
    b.mentions(3, o0);

    let bb0 = b.block();
    b.start(bb0);
    let dest_row = b.local(2);
    b.assign(dest_row, Operand::Move(p_row0), ZERO_SPAN);
    let dest_ref = b.local(3);
    let _loan = b.borrow(dest_ref, BorrowKind::Mut, p_arr_i_j, o0, ZERO_SPAN);
    let dest_ret = b.local(0);
    b.assign(dest_ret, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);
    finish_fixture(b, "valid dave plummer flow")
}

/// Builds `Subslice(0..1)` move followed by `Index` borrow (`UseAfterMoveOrUninit`).
pub fn build_subslice_move_then_index_borrow<'a>(alloc: Alloc<'a>) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let p_arr = b.local(1);
    let p_sub = b.project(p_arr, Proj::Subslice { from: 0, to: 1, from_end: false });
    let p_idx = b.project(p_arr, Proj::Index);
    let o0 = b.origin(false);
    b.mentions(3, o0);

    let bb0 = b.block();
    b.start(bb0);
    let dest_sub = b.local(2);
    b.assign(dest_sub, Operand::Move(p_sub), ZERO_SPAN);
    let dest_ref = b.local(3);
    let _loan = b.borrow(dest_ref, BorrowKind::Shared, p_idx, o0, ZERO_SPAN);
    let dest_ret = b.local(0);
    b.assign(dest_ret, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);
    finish_fixture(b, "valid subslice uaf flow")
}

/// Builds `ConstantIndex { offset: 1, from_end: true }` move followed by `Index` borrow.
pub fn build_from_end_move_then_index_borrow<'a>(alloc: Alloc<'a>) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let p_arr = b.local(1);
    let p_last =
        b.project(p_arr, Proj::ConstantIndex { offset: 1, min_length: 2, from_end: true });
    let p_idx = b.project(p_arr, Proj::Index);
    let o0 = b.origin(false);
    b.mentions(3, o0);

    let bb0 = b.block();
    b.start(bb0);
    let dest_last = b.local(2);
    b.assign(dest_last, Operand::Move(p_last), ZERO_SPAN);
    let dest_ref = b.local(3);
    let _loan = b.borrow(dest_ref, BorrowKind::Shared, p_idx, o0, ZERO_SPAN);
    let dest_ret = b.local(0);
    b.assign(dest_ret, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);
    finish_fixture(b, "valid from_end uaf flow")
}

/// Builds write to `arr[0]` while `&mut arr[0]` is live (`WriteWhileBorrowed`).
pub fn build_write_while_mut_borrowed<'a>(alloc: Alloc<'a>) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let p_arr = b.local(1);
    let p_0 = b.project(p_arr, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
    let o0 = b.origin(false);
    b.mentions(2, o0);

    let bb0 = b.block();
    b.start(bb0);
    let dest_ref = b.local(2);
    let _loan = b.borrow(dest_ref, BorrowKind::Mut, p_0, o0, ZERO_SPAN);
    b.assign(p_0, Operand::Const, ZERO_SPAN);
    let dest_use = b.local(3);
    b.assign(dest_use, Operand::Copy(dest_ref), ZERO_SPAN);
    let dest_ret = b.local(0);
    b.assign(dest_ret, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);
    finish_fixture(b, "valid write-while-mut-borrowed flow")
}

/// Builds write to `arr[0]` while `&arr[i]` is live (`WriteWhileBorrowed`).
pub fn build_write_while_index_borrowed<'a>(alloc: Alloc<'a>) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(4, 1, alloc);
    let p_arr = b.local(1);
    let p_0 = b.project(p_arr, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
    let p_i = b.project(p_arr, Proj::Index);
    let o0 = b.origin(false);
    b.mentions(2, o0);

    let bb0 = b.block();
    b.start(bb0);
    let dest_ref = b.local(2);
    let _loan = b.borrow(dest_ref, BorrowKind::Shared, p_i, o0, ZERO_SPAN);
    b.assign(p_0, Operand::Const, ZERO_SPAN);
    let dest_use = b.local(3);
    b.assign(dest_use, Operand::Copy(dest_ref), ZERO_SPAN);
    let dest_ret = b.local(0);
    b.assign(dest_ret, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);
    finish_fixture(b, "valid write-while-index-borrowed flow")
}

/// Builds simultaneous `&mut arr[0]` and `&arr[i]` with both kept live (`MutAliasing`).
pub fn build_simultaneous_mut_and_index_borrow<'a>(alloc: Alloc<'a>) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(5, 1, alloc);
    let p_arr = b.local(1);
    let p_0 = b.project(p_arr, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
    let p_i = b.project(p_arr, Proj::Index);
    let o0 = b.origin(false);
    let o1 = b.origin(false);
    b.mentions(2, o0);
    b.mentions(3, o1);

    let bb0 = b.block();
    b.start(bb0);
    let r_mut = b.local(2);
    let r_shr = b.local(3);
    let _l0 = b.borrow(r_mut, BorrowKind::Mut, p_0, o0, ZERO_SPAN);
    let _l1 = b.borrow(r_shr, BorrowKind::Shared, p_i, o1, ZERO_SPAN);
    let sink = b.local(4);
    b.assign(sink, Operand::Copy(r_mut), ZERO_SPAN);
    b.assign(sink, Operand::Copy(r_shr), ZERO_SPAN);
    let dest_ret = b.local(0);
    b.assign(dest_ret, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);
    finish_fixture(b, "valid mut-aliasing flow")
}

// --------------------------------------------------------------------------- deterministic PRNG

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15u64);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11ebu64);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u32) -> u32 {
        if bound <= 1 {
            return 0;
        }
        let rem = self.next_u64() % u64::from(bound);
        u32::try_from(rem).unwrap_or(0)
    }

    fn coin(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }
}

// --------------------------------------------------------------------------- random flow generator

/// Builds a rich pool of projections over `root` (1D array, 2D `2x2` array, or 4-field struct).
fn build_projection_pool<'a>(
    b: &mut FlowBuilder<Alloc<'a>>,
    root: Place,
    mode: u32,
) -> Guarded<'a, Vec<Place>> using alloc: Alloc<'a> {
    let mut pool = guard(Vec::with_capacity(8));
    match mode {
        0 => {
            // 1D array with ConstantIndex (start + end), Subslice (start + end), and Index.
            let c0 =
                b.project(root, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
            let c1 =
                b.project(root, Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false });
            let e1 =
                b.project(root, Proj::ConstantIndex { offset: 1, min_length: 2, from_end: true });
            let sub01 = b.project(root, Proj::Subslice { from: 0, to: 1, from_end: false });
            let sub12 = b.project(root, Proj::Subslice { from: 1, to: 2, from_end: false });
            let sub_end = b.project(root, Proj::Subslice { from: 0, to: 1, from_end: true });
            let idx = b.project(root, Proj::Index);
            pool.0.push(c0);
            pool.0.push(c1);
            pool.0.push(e1);
            pool.0.push(sub01);
            pool.0.push(sub12);
            pool.0.push(sub_end);
            pool.0.push(idx);
        }
        1 => {
            // 2D `[[Box<T>; 2]; 2]` layout (Dave Plummer class).
            let r0 =
                b.project(root, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
            let r1 =
                b.project(root, Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false });
            let r0_c0 =
                b.project(r0, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
            let r0_c1 =
                b.project(r0, Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false });
            let r1_c0 =
                b.project(r1, Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false });
            let ri = b.project(root, Proj::Index);
            let ri_cj = b.project(ri, Proj::Index);
            pool.0.push(r0);
            pool.0.push(r1);
            pool.0.push(r0_c0);
            pool.0.push(r0_c1);
            pool.0.push(r1_c0);
            pool.0.push(ri);
            pool.0.push(ri_cj);
        }
        _ => {
            // 4-field struct layout.
            let f0 = b.project(root, Proj::Field(0));
            let f1 = b.project(root, Proj::Field(1));
            let f2 = b.project(root, Proj::Field(2));
            let f3 = b.project(root, Proj::Field(3));
            pool.0.push(f0);
            pool.0.push(f1);
            pool.0.push(f2);
            pool.0.push(f3);
        }
    }
    pool
}

/// Archetype 0: clean-by-construction multi-block flows (disjoint moves/borrows, NLL dead loans,
/// properly sequenced two-phase borrows, branch reinitialization), occasionally perturbed to test
/// boundary sensitivity.
fn generate_structured_safe_or_boundary_flow<'a>(
    rng: &mut SplitMix64,
    alloc: Alloc<'a>,
) -> Flow<Alloc<'a>> {
    let mut b = FlowBuilder::new_in(8, 2, alloc);
    let p_data = b.local(1);
    let p_disc = b.local(2);
    let r_a = b.local(3);
    let r_b = b.local(4);
    let tmp_a = b.local(5);
    let tmp_b = b.local(6);
    let sink = b.local(7);
    let ret_place = b.local(0);

    let o_a = b.origin(false);
    let o_b = b.origin(false);
    b.mentions(3, o_a);
    b.mentions(4, o_b);

    let variant = rng.below(5);
    let inject_bug = rng.below(5) == 0;

    let bb0 = b.block();
    let bb1 = b.block();
    let bb2 = b.block();
    let bb3 = b.block();

    match variant {
        0 => {
            // Disjoint fields (or overlapping if `inject_bug`) with simultaneous `&mut` across Switch.
            let f0 = b.project(p_data, Proj::Field(0));
            let f1 = b.project(p_data, Proj::Field(if inject_bug { 0 } else { 1 }));
            b.start(bb0);
            b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

            b.start(bb1);
            let _la = b.borrow(r_a, BorrowKind::Mut, f0, o_a, ZERO_SPAN);
            let _lb = b.borrow(r_b, BorrowKind::Mut, f1, o_b, ZERO_SPAN);
            b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            b.assign(sink, Operand::Copy(r_b), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.assign(tmp_a, Operand::Move(f0), ZERO_SPAN);
            b.assign(f0, Operand::Const, ZERO_SPAN);
            b.assign(tmp_b, Operand::Copy(f1), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        1 => {
            // Disjoint ConstantIndex(0) and ConstantIndex(1) with NLL write after last ref use.
            let c0 = b.project(
                p_data,
                Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false },
            );
            let c1 = b.project(
                p_data,
                Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false },
            );
            b.start(bb0);
            b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

            b.start(bb1);
            let _la = b.borrow(r_a, BorrowKind::Mut, c0, o_a, ZERO_SPAN);
            if inject_bug {
                b.assign(c0, Operand::Const, ZERO_SPAN);
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            } else {
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
                b.assign(c0, Operand::Const, ZERO_SPAN);
            }
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            let _lb = b.borrow(r_b, BorrowKind::Shared, c1, o_b, ZERO_SPAN);
            b.assign(tmp_a, Operand::Copy(c0), ZERO_SPAN);
            b.assign(sink, Operand::Copy(r_b), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        2 => {
            // Two-phase borrow: shared read while reserved, then activate, then use.
            let c0 = b.project(
                p_data,
                Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false },
            );
            b.start(bb0);
            b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

            b.start(bb1);
            let l_tp = b.borrow(r_a, BorrowKind::TwoPhase, c0, o_a, ZERO_SPAN);
            if inject_bug {
                let _l_shr = b.borrow(r_b, BorrowKind::Shared, c0, o_b, ZERO_SPAN);
                b.stmt(StmtKind::Activate(l_tp), ZERO_SPAN);
                b.assign(sink, Operand::Copy(r_b), ZERO_SPAN);
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            } else {
                b.assign(tmp_a, Operand::Copy(c0), ZERO_SPAN);
                b.stmt(StmtKind::Activate(l_tp), ZERO_SPAN);
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            }
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.assign(tmp_b, Operand::Copy(c0), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        3 => {
            // Branch move + reinit on both branches (or missing reinit on bb1 if `inject_bug`).
            let c0 = b.project(
                p_data,
                Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false },
            );
            let idx = b.project(p_data, Proj::Index);
            b.start(bb0);
            b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

            b.start(bb1);
            b.assign(tmp_a, Operand::Move(c0), ZERO_SPAN);
            if !inject_bug {
                b.assign(c0, Operand::Const, ZERO_SPAN);
            }
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.assign(tmp_b, Operand::Copy(c0), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            let _la = b.borrow(r_a, BorrowKind::Shared, idx, o_a, ZERO_SPAN);
            b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        _ => {
            // Disjoint Subslice(0..1) vs ConstantIndex(1, from_end: false) + Drop of tmp.
            let sub01 = b.project(p_data, Proj::Subslice { from: 0, to: 1, from_end: false });
            let c1 = b.project(
                p_data,
                Proj::ConstantIndex { offset: 1, min_length: 2, from_end: false },
            );
            let c0 = b.project(
                p_data,
                Proj::ConstantIndex { offset: 0, min_length: 2, from_end: false },
            );
            b.start(bb0);
            b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

            b.start(bb1);
            let _la = b.borrow(r_a, BorrowKind::Shared, sub01, o_a, ZERO_SPAN);
            let target = if inject_bug { c0 } else { c1 };
            b.assign(target, Operand::Const, ZERO_SPAN);
            b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.assign(tmp_a, Operand::Const, ZERO_SPAN);
            b.stmt(StmtKind::Drop(tmp_a), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
    }

    finish_fixture(b, "valid structured flow")
}

/// Archetype 1: adversarial pair-interaction multi-block flows pairing arbitrary projections
/// from `{ConstantIndex(start/end), Subslice(start/end), Index, 2D Index, Field}` with
/// move/borrow/write/drop/activate across a `Switch` diamond.
fn generate_adversarial_pair_flow<'a>(
    rng: &mut SplitMix64,
) -> Flow<Alloc<'a>> using alloc: Alloc<'a> {
    let mut b = FlowBuilder::new_in(8, 2, alloc);
    let p_data = b.local(1);
    let p_disc = b.local(2);
    let r_a = b.local(3);
    let r_b = b.local(4);
    let tmp_a = b.local(5);
    let sink = b.local(6);
    let ret_place = b.local(0);

    let o_a = b.origin(false);
    let o_b = b.origin(false);
    b.mentions(3, o_a);
    b.mentions(4, o_b);

    let mode = rng.below(3);
    let projections = build_projection_pool(&mut b, p_data, mode);
    let pool = projections.0.as_slice();
    let pool_len = u32::try_from(pool.len()).unwrap_or(1);
    let pa = pool[usize::try_from(rng.below(pool_len)).unwrap_or(0)];
    let pb = pool[usize::try_from(rng.below(pool_len)).unwrap_or(0)];
    let pattern = rng.below(5);
    let keep_live = rng.coin();
    let reinit_pa = rng.below(4) == 0;

    let bb0 = b.block();
    let bb1 = b.block();
    let bb2 = b.block();
    let bb3 = b.block();

    b.start(bb0);
    b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

    match pattern {
        0 => {
            // Move `pa` in bb1 (optionally reinit), then borrow/copy `pb` in join bb3.
            b.start(bb1);
            b.assign(tmp_a, Operand::Move(pa), ZERO_SPAN);
            if reinit_pa {
                b.assign(pa, Operand::Const, ZERO_SPAN);
            }
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.assign(tmp_a, Operand::Const, ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            if rng.coin() {
                let bkind = if rng.coin() { BorrowKind::Mut } else { BorrowKind::Shared };
                let _la = b.borrow(r_a, bkind, pb, o_a, ZERO_SPAN);
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            } else {
                b.assign(sink, Operand::Copy(pb), ZERO_SPAN);
            }
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        1 => {
            // Borrow `pa`, then write or drop `pb`, then optionally use `r_a` (testing NLL vs UB).
            let bkind = match rng.below(3) {
                0 => BorrowKind::Shared,
                1 => BorrowKind::Mut,
                _ => BorrowKind::TwoPhase,
            };
            b.start(bb1);
            let l0 = b.borrow(r_a, bkind, pa, o_a, ZERO_SPAN);
            if bkind == BorrowKind::TwoPhase && rng.coin() {
                b.stmt(StmtKind::Activate(l0), ZERO_SPAN);
            }
            if rng.coin() {
                b.assign(pb, Operand::Const, ZERO_SPAN);
            } else {
                b.stmt(StmtKind::Drop(pb), ZERO_SPAN);
            }
            if keep_live {
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            }
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.assign(sink, Operand::Copy(pa), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        2 => {
            // Simultaneous borrows of `pa` and `pb` (at least one `Mut` or `TwoPhase` + `Activate`).
            let k1 = if rng.coin() { BorrowKind::Mut } else { BorrowKind::TwoPhase };
            let k2 = if rng.coin() { BorrowKind::Shared } else { BorrowKind::Mut };
            b.start(bb1);
            let l0 = b.borrow(r_a, k1, pa, o_a, ZERO_SPAN);
            let _l1 = b.borrow(r_b, k2, pb, o_b, ZERO_SPAN);
            if k1 == BorrowKind::TwoPhase {
                b.stmt(StmtKind::Activate(l0), ZERO_SPAN);
            }
            if keep_live {
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
                b.assign(sink, Operand::Copy(r_b), ZERO_SPAN);
            }
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        3 => {
            // Move `pa` in bb1, move `pb` in bb3 (potential DoubleMove or disjoint moves).
            b.start(bb1);
            b.assign(tmp_a, Operand::Move(pa), ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            b.assign(sink, Operand::Move(pb), ZERO_SPAN);
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
        _ => {
            // Borrow `pa` in bb0-like branch bb1, pass to join bb3, then mutate `pb` vs read `r_a`.
            b.start(bb1);
            let _l0 = b.borrow(r_a, BorrowKind::Mut, pa, o_a, ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb2);
            let _l1 = b.borrow(r_a, BorrowKind::Mut, pa, o_a, ZERO_SPAN);
            b.goto(bb3, ZERO_SPAN);

            b.start(bb3);
            if rng.coin() {
                b.assign(pb, Operand::Const, ZERO_SPAN);
            } else {
                b.assign(tmp_a, Operand::Copy(pb), ZERO_SPAN);
            }
            if keep_live {
                b.assign(sink, Operand::Copy(r_a), ZERO_SPAN);
            }
            b.assign(ret_place, Operand::Const, ZERO_SPAN);
            b.ret(ZERO_SPAN);
        }
    }

    finish_fixture(b, "valid adversarial pair flow")
}

/// Archetype 2: general free-form multi-block randomized flow mixing all statement kinds
/// (`Assign`, `Move`, `Copy`, `Borrow(Shared|Mut|TwoPhase)`, `Activate`, `Drop`, `Switch`).
fn generate_freeform_multiblock_flow<'a>(
    rng: &mut SplitMix64,
) -> Flow<Alloc<'a>> using alloc: Alloc<'a> {
    let mut b = FlowBuilder::new_in(9, 2, alloc);
    let p_data = b.local(1);
    let p_disc = b.local(2);
    let refs = [b.local(3), b.local(4), b.local(5)];
    let tmps = [b.local(6), b.local(7), b.local(8)];
    let ret_place = b.local(0);

    let origins = [b.origin(false), b.origin(false), b.origin(false)];
    b.mentions(3, origins[0]);
    b.mentions(4, origins[1]);
    b.mentions(5, origins[2]);

    let mode = rng.below(3);
    let projections = build_projection_pool(&mut b, p_data, mode);
    let pool = projections.0.as_slice();
    let pool_len = u32::try_from(pool.len()).unwrap_or(1);

    let bb0 = b.block();
    let bb1 = b.block();
    let bb2 = b.block();
    let bb3 = b.block();

    // Entry block switches into two parallel work blocks that reconverge at `bb3`.
    b.start(bb0);
    let entry_steps = 1 + rng.below(2);
    let release = move |v: Vec<Loan>| v.drop_with(alloc);
    let mut entry_tp_loans = LinearGuard::new(Vec::new(), release);
    let mut active_ref_mask = 0u8;
    for _ in 0..entry_steps {
        let p = pool[usize::try_from(rng.below(pool_len)).unwrap_or(0)];
        match rng.below(3) {
            0 => {
                let r_idx = usize::try_from(rng.below(3)).unwrap_or(0);
                let bkind = match rng.below(3) {
                    0 => BorrowKind::Shared,
                    1 => BorrowKind::Mut,
                    _ => BorrowKind::TwoPhase,
                };
                let loan = b.borrow(refs[r_idx], bkind, p, origins[r_idx], ZERO_SPAN);
                active_ref_mask |= 1u8 << r_idx;
                if bkind == BorrowKind::TwoPhase {
                    entry_tp_loans.push(loan);
                }
            }
            1 => {
                let t_idx = usize::try_from(rng.below(3)).unwrap_or(0);
                b.assign(tmps[t_idx], Operand::Copy(p), ZERO_SPAN);
            }
            _ => {
                let t_idx = usize::try_from(rng.below(3)).unwrap_or(0);
                b.assign(tmps[t_idx], Operand::Move(p), ZERO_SPAN);
            }
        }
    }
    b.switch(p_disc, &[bb1, bb2], ZERO_SPAN);

    let work_blocks = [bb1, bb2];
    for blk in work_blocks {
        b.start(blk);
        let mut local_tp_loans = LinearGuard::new(Vec::from_slice(&entry_tp_loans), release);
        let mut local_ref_mask = active_ref_mask;
        let stmt_count = 2 + rng.below(3);
        for _ in 0..stmt_count {
            let p = pool[usize::try_from(rng.below(pool_len)).unwrap_or(0)];
            match rng.below(7) {
                0 => {
                    let t_idx = usize::try_from(rng.below(3)).unwrap_or(0);
                    b.assign(tmps[t_idx], Operand::Move(p), ZERO_SPAN);
                }
                1 => {
                    let t_idx = usize::try_from(rng.below(3)).unwrap_or(0);
                    b.assign(tmps[t_idx], Operand::Copy(p), ZERO_SPAN);
                }
                2 => {
                    b.assign(p, Operand::Const, ZERO_SPAN);
                }
                3 => {
                    let r_idx = usize::try_from(rng.below(3)).unwrap_or(0);
                    let bkind = match rng.below(3) {
                        0 => BorrowKind::Shared,
                        1 => BorrowKind::Mut,
                        _ => BorrowKind::TwoPhase,
                    };
                    let loan = b.borrow(refs[r_idx], bkind, p, origins[r_idx], ZERO_SPAN);
                    local_ref_mask |= 1u8 << r_idx;
                    if bkind == BorrowKind::TwoPhase {
                        local_tp_loans.push(loan);
                    }
                }
                4 => {
                    if !local_tp_loans.is_empty() {
                        let pick = usize::try_from(
                            rng.below(u32::try_from(local_tp_loans.len()).unwrap_or(1)),
                        )
                        .unwrap_or(0);
                        b.stmt(StmtKind::Activate(local_tp_loans[pick]), ZERO_SPAN);
                    } else {
                        b.stmt(StmtKind::Drop(p), ZERO_SPAN);
                    }
                }
                5 => {
                    b.stmt(StmtKind::Drop(p), ZERO_SPAN);
                }
                _ => {
                    // Use an initialized reference local if one exists, keeping its borrow live.
                    let mut used = false;
                    for r_idx in 0..3usize {
                        if (local_ref_mask & (1u8 << r_idx)) != 0 {
                            b.assign(tmps[0], Operand::Copy(refs[r_idx]), ZERO_SPAN);
                            used = true;
                            break;
                        }
                    }
                    if !used {
                        b.assign(tmps[0], Operand::Copy(p), ZERO_SPAN);
                    }
                }
            }
        }
        b.goto(bb3, ZERO_SPAN);
    }

    b.start(bb3);
    for r_idx in 0..3usize {
        if (active_ref_mask & (1u8 << r_idx)) != 0 && rng.coin() {
            b.assign(tmps[2], Operand::Copy(refs[r_idx]), ZERO_SPAN);
        }
    }
    b.assign(ret_place, Operand::Const, ZERO_SPAN);
    b.ret(ZERO_SPAN);

    finish_fixture(b, "valid freeform flow")
}

/// Runs the full deterministic soundness-hole hunter suite:
/// 1. Explicit hard regression gallery (Dave Plummer nested-index UAF, `Subslice(0..1)` + `Index`,
///    `from_end` + `Index`, write-while-borrowed, simultaneous `&mut` + `&` aliasing).
/// 2. `count` deterministically generated nasty multi-block flows combining `ConstantIndex`,
///    `Subslice`, `Index`, `Field`, `Move`, `Copy`, `Borrow(Shared|Mut|TwoPhase)`, `Activate`,
///    `Assign`, `Drop`, and `Switch`.
pub fn run_soundness_hunter_suite<'a>(
    seed: u64,
    count: u32,
) -> HunterSummary<'a> using alloc: Alloc<'a> {
    let mut summary = HunterSummary {
        gallery_checked: 0,
        gallery_ub_caught_by_both: 0,
        random_checked: 0,
        both_accepted_safe: 0,
        both_rejected_ub: 0,
        checker_conservative_rejects: 0,
        soundness_holes: 0,
        first_hole: None,
        first_hole_description: None,
    };

    // 1. Explicit Hard Regression Gallery.
    let gallery = [
        ("dave_plummer_nested_index_uaf", build_dave_plummer_nested_index_uaf(alloc)),
        ("subslice_move_then_index_borrow", build_subslice_move_then_index_borrow(alloc)),
        ("from_end_move_then_index_borrow", build_from_end_move_then_index_borrow(alloc)),
        ("write_while_mut_borrowed", build_write_while_mut_borrowed(alloc)),
        ("write_while_index_borrowed", build_write_while_index_borrowed(alloc)),
        ("simultaneous_mut_and_index_borrow", build_simultaneous_mut_and_index_borrow(alloc)),
    ];

    for (name, flow) in gallery.iter() {
        summary.gallery_checked += 1;
        let checker_accepted = match record::check(flow, alloc) {
            Ok(rec) => rec.proof.is_some(),
            Err(_) => false,
        };
        let oracle_ub = explore_concrete_ub(flow, DEFAULT_MAX_STATES, alloc);
        match oracle_ub {
            Some(trace) if checker_accepted => {
                summary.soundness_holes = summary.soundness_holes.saturating_add(1);
                if summary.first_hole.is_none() {
                    let mut description = HoleDescription { text: guard(String::new()) };
                    if let Err(error) = write!(description, "gallery[{name}]: {trace}") {
                        panic!("format gallery witness: {error:?}");
                    }
                    summary.first_hole_description = Some(description);
                    summary.first_hole = Some(trace);
                }
            }
            Some(_) => {
                summary.gallery_ub_caught_by_both += 1;
            }
            None => {}
        }
    }

    // 2. Deterministic Randomized Multi-Block Flow Generator.
    let mut rng = SplitMix64::new(seed);
    for idx in 0..count {
        let flow = match idx % 3 {
            0 => generate_structured_safe_or_boundary_flow(&mut rng, alloc),
            1 => generate_adversarial_pair_flow(&mut rng),
            _ => generate_freeform_multiblock_flow(&mut rng),
        };
        summary.random_checked += 1;
        let checker_accepted = match record::check(&flow, alloc) {
            Ok(rec) => rec.proof.is_some(),
            Err(_) => false,
        };
        let oracle_ub = explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc);
        match (checker_accepted, oracle_ub) {
            (true, Some(trace)) => {
                summary.soundness_holes = summary.soundness_holes.saturating_add(1);
                if summary.first_hole.is_none() {
                    let mut description = HoleDescription { text: guard(String::new()) };
                    if let Err(error) = write!(description, "random[{idx}]: {trace}\n--- FLOW ---\n") {
                        panic!("format random witness: {error:?}");
                    }
                    if let Err(error) = flow.print(&mut description) {
                        panic!("format witness flow: {error:?}");
                    }
                    summary.first_hole_description = Some(description);
                    summary.first_hole = Some(trace);
                }
            }
            (true, None) => {
                summary.both_accepted_safe += 1;
            }
            (false, Some(_)) => {
                summary.both_rejected_ub += 1;
            }
            (false, None) => {
                summary.checker_conservative_rejects += 1;
            }
        }
    }

    summary
}

// --------------------------------------------------------------------------- unit tests

#[cfg(test)]
mod tests {
    use super::{
        DEFAULT_MAX_STATES, SoundnessCheckResult, UbKind,
        build_dave_plummer_nested_index_uaf, build_from_end_move_then_index_borrow,
        build_simultaneous_mut_and_index_borrow, build_subslice_move_then_index_borrow,
        build_write_while_index_borrowed, build_write_while_mut_borrowed,
        check_flow_soundness_against_oracle, explore_concrete_ub, run_soundness_hunter_suite,
    };
    use crate::flow::{FlowBuilder, Local, Operand, Span, Stmt};
    use crate::record::{self, Plant};

    #[test]
    fn bfs_distinguishes_cell_positions_and_checks_collisions() {
        use super::{
            BTreeMap, ConflictCause, MAX_TRACKED_LOANS, MachineState, OracleCtx, TraceStep,
            Vec, enqueue_unique, guard,
        };

        let flow = build_dave_plummer_nested_index_uaf(crate::test_alloc());
        let mut a = MachineState::initial(&flow, &OracleCtx::new(&flow).layouts);
        let mut b = a;
        a.shared_loans[1][0] = 1;
        b.shared_loans[1][1] = 1;
        assert_ne!(a.fingerprint(), b.fingerprint());
        let counting = blaze_own::testing::Counting::new(crate::test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        with alloc = erased.handle() {
            let mut nodes = guard(Vec::new());
            let mut hashes = guard(BTreeMap::new());
            let causes = [ConflictCause::NONE; MAX_TRACKED_LOANS];
            let step = TraceStep { stmt: flow.entry(), index_choice: None, branch_target: None };
            enqueue_unique(&mut nodes.0, &mut hashes.0, 4, &a, &causes, 0, step);
            // Force both states into the same chain, then probe its head and tail.
            hashes.0.insert(b.fingerprint(), 0);
            enqueue_unique(&mut nodes.0, &mut hashes.0, 4, &b, &causes, 0, step);
            hashes.0.insert(a.fingerprint(), 1);
            for state in [&a, &b] {
                enqueue_unique(&mut nodes.0, &mut hashes.0, 4, state, &causes, 0, step);
            }
            assert_eq!(nodes.0.len(), 2);
            assert_eq!(nodes.0[0].state, a);
            assert_eq!(nodes.0[1].state, b);
        }
        counting.assert_empty();
    }

    #[test]
    fn oracle_catches_dave_plummer_uaf_and_verifies_blaze_flow_rejects_it() {
        let alloc = crate::test_alloc();

        // 1. Dave Plummer's nested-index UAF: ConstantIndex(0) move + Index/Index borrow -> cell 0.
        let dave = build_dave_plummer_nested_index_uaf(alloc);
        let trace = crate::must_some(
            explore_concrete_ub(&dave, DEFAULT_MAX_STATES, alloc),
            "concrete oracle must detect Dave Plummer nested-index UAF",
        );
        assert_eq!(
            trace.kind,
            UbKind::UseAfterMoveOrUninit { stmt: Stmt(1), local: Local(1), cell: 0 },
            "expected concrete UseAfterMoveOrUninit at cell 0, got {}",
            trace,
        );
        let rec = crate::must_ok(record::check(&dave, alloc), "record::check should complete");
        assert!(
            rec.proof.is_none() && !rec.moves.is_empty(),
            "blaze_flow::record::check must reject Dave Plummer nested-index UAF",
        );
        assert!(check_flow_soundness_against_oracle(&dave, alloc).is_sound());

        // 2. Subslice(0..1) move + Index borrow -> UseAfterMoveOrUninit at cell 0.
        let sub = build_subslice_move_then_index_borrow(alloc);
        let sub_ub = crate::must_some(
            explore_concrete_ub(&sub, DEFAULT_MAX_STATES, alloc),
            "oracle must catch Subslice(0..1) + Index UAF",
        );
        assert!(matches!(
            sub_ub.kind,
            UbKind::UseAfterMoveOrUninit { local: Local(1), cell: 0, .. }
        ));
        assert!(crate::must_ok(record::check(&sub, alloc), "check").proof.is_none());
        assert!(check_flow_soundness_against_oracle(&sub, alloc).is_sound());

        // 3. ConstantIndex(from_end: true) move + Index borrow -> UseAfterMoveOrUninit.
        let from_end = build_from_end_move_then_index_borrow(alloc);
        let fe_ub = crate::must_some(
            explore_concrete_ub(&from_end, DEFAULT_MAX_STATES, alloc),
            "oracle must catch from_end + Index UAF",
        );
        assert!(matches!(
            fe_ub.kind,
            UbKind::UseAfterMoveOrUninit { local: Local(1), .. }
        ));
        assert!(crate::must_ok(record::check(&from_end, alloc), "check").proof.is_none());
        assert!(check_flow_soundness_against_oracle(&from_end, alloc).is_sound());

        // 4. Write to arr[0] while &mut arr[0] or &arr[i] is live -> WriteWhileBorrowed.
        let w_mut = build_write_while_mut_borrowed(alloc);
        let wm_ub = crate::must_some(
            explore_concrete_ub(&w_mut, DEFAULT_MAX_STATES, alloc),
            "oracle must catch write while &mut arr[0] live",
        );
        assert!(matches!(
            wm_ub.kind,
            UbKind::WriteWhileBorrowed { local: Local(1), cell: 0, .. }
        ));
        assert!(crate::must_ok(record::check(&w_mut, alloc), "check").proof.is_none());

        let w_idx = build_write_while_index_borrowed(alloc);
        let wi_ub = crate::must_some(
            explore_concrete_ub(&w_idx, DEFAULT_MAX_STATES, alloc),
            "oracle must catch write while &arr[i] live",
        );
        assert!(matches!(
            wi_ub.kind,
            UbKind::WriteWhileBorrowed { local: Local(1), cell: 0, .. }
        ));
        assert!(crate::must_ok(record::check(&w_idx, alloc), "check").proof.is_none());

        // 5. Simultaneous &mut arr[0] and &arr[i] -> MutAliasing.
        let alias = build_simultaneous_mut_and_index_borrow(alloc);
        let al_ub = crate::must_some(
            explore_concrete_ub(&alias, DEFAULT_MAX_STATES, alloc),
            "oracle must catch simultaneous &mut arr[0] and &arr[i]",
        );
        assert!(matches!(
            al_ub.kind,
            UbKind::MutAliasing { local: Local(1), cell: 0, .. }
        ));
        assert!(crate::must_ok(record::check(&alias, alloc), "check").proof.is_none());
        assert!(check_flow_soundness_against_oracle(&alias, alloc).is_sound());
    }

    #[test]
    fn soundness_hunter_250_random_flows_zero_soundness_holes() {
        let alloc = crate::test_alloc();

        let summary = with alloc = alloc {
            run_soundness_hunter_suite(0x50u64.wrapping_mul(0x9e37_79b9_7f4a_7c15), 250)
        };
        assert_eq!(
            summary.gallery_ub_caught_by_both, summary.gallery_checked,
            "every hard gallery case must be caught by both the concrete oracle and blaze-flow",
        );
        assert_eq!(
            summary.soundness_holes,
            0,
            "SOUNDNESS HOLE DETECTED: {:?}",
            summary.first_hole_description,
        );
        assert!(
            summary.random_checked >= 250,
            "expected at least 250 random flows checked, got {}",
            summary.random_checked,
        );
        assert!(
            summary.both_rejected_ub >= 20,
            "non-vacuous coverage requires >= 20 genuine UBs caught by both, got {}",
            summary.both_rejected_ub,
        );
        assert!(
            summary.both_accepted_safe >= 20,
            "non-vacuous coverage requires >= 20 clean safe flows accepted by both, got {}",
            summary.both_accepted_safe,
        );
    }

    #[test]
    fn planted_bug_control_detects_soundness_hole() {
        // Control test (rule 43): plant `Plant::OperandsAtEntry` so `(move _1, move _1)` slips past
        // the planted checker, and verify the concrete oracle flags `DoubleMove` as a soundness hole.
        let alloc = crate::test_alloc();
        let span = Span { lo: 0, hi: 0 };

        let mut b = FlowBuilder::new_in(3, 1, alloc);
        let p_arg = b.local(1);
        let p_tmp = b.local(2);
        let p_ret = b.local(0);
        let bb0 = b.block();
        b.start(bb0);
        b.aggregate(p_tmp, &[Operand::Move(p_arg), Operand::Move(p_arg)], span);
        b.assign(p_ret, Operand::Const, span);
        b.ret(span);
        let flow = crate::must_ok(b.finish(), "valid double-move aggregate flow");

        // Real unplanted checker rejects it cleanly.
        assert!(check_flow_soundness_against_oracle(&flow, alloc).is_sound());

        // Planted buggy checker accepts `(move _1, move _1)`, while our concrete oracle catches
        // `UbKind::DoubleMove` — proving the soundness check detects real checker bugs.
        let planted = crate::must_ok(record::check_planted(&flow, Plant::OperandsAtEntry, alloc), "planted");
        assert!(planted.proof.is_some(), "planted bug should wrongly accept double-move");
        let trace = crate::must_some(
            explore_concrete_ub(&flow, DEFAULT_MAX_STATES, alloc),
            "oracle must detect DoubleMove in aggregate operands",
        );
        assert!(matches!(
            trace.kind,
            UbKind::DoubleMove { stmt: Stmt(0), local: Local(1), cell: 0 }
        ));
        let verdict = if planted.proof.is_some() {
            SoundnessCheckResult::SoundnessHoleDetected(trace)
        } else {
            SoundnessCheckResult::Sound
        };
        assert!(!verdict.is_sound());
    }
}
