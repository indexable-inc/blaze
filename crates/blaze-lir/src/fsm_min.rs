//! Myhill-Nerode State-Machine Minimization (`blaze_lir::fsm_min`).
//!
//! Implements Hopcroft's `O(|Σ| · n log n)` partition-refinement algorithm (with Valmari's flat
//! refinable-partition representation and inverse-transition CSR) to collapse bisimilar /
//! Myhill-Nerode-equivalent states of deterministic Mealy state machines
//! (`(StateId, InputSymbol) -> (NextStateId, OutputAction)`) — such as `#![blaze::sans_io]`
//! `blaze-machine` protocol & coroutine dispatch graphs — into their **unique minimal canonical
//! quotient automaton**:
//!
//! 1. **Reachability pruning:** deterministic BFS from `initial_state` removes unreachable states.
//! 2. **1-step output partitioning:** groups reachable states with identical output vectors
//!    `sym -> output(state, sym)` deterministically by lexicographic row order.
//! 3. **Hopcroft `O(|Σ| · n log n)` refinement:** flat refinable partition with smaller-half
//!    splitting and inverse transition CSR (zero per-block heap allocations).
//! 4. **Canonical BFS quotient numbering:** numbers equivalence classes `0..M` in deterministic
//!    BFS discovery order from `initial_state` (so `minimized_initial_state == 0`, minimization
//!    is strictly idempotent `minimize(minimize(M)) == minimize(M)`, and isomorphic automata map
//!    to byte-identical canonical tables).
//! 5. **LIR `Op::Switch` emission ([`emit_fsm_step_lir`]):** compiles an [`FsmSpec`] directly into
//!    a verified `blaze-lir` step function with dense `Op::Switch` state/symbol dispatch, shrinking
//!    state enum bit-width, frame size, and jump-table footprint.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only, zero stored-allocator ADTs.

use core::alloc::Allocator;

use blaze_own::Vec;

use crate::{
    Func, Ty,
    builder::{Builder, Full, Param, To, Variadic},
    func::{BlockKind, Conv},
    simplify::SimplifyError,
    verify,
};

/// Sentinel in `old_to_new` for original states unreachable from `initial_state`.
pub const UNREACHABLE_STATE: u32 = u32::MAX;

/// Deterministic `Op::Trap` code emitted by [`emit_fsm_step_lir`] on an out-of-range state or
/// input symbol (follows `defunc::DEFUNC_INVALID_TAG_TRAP = 0xfe13`).
pub const FSM_INVALID_INPUT_TRAP: u32 = 0xfe14;

/// One deterministic transition `(next_state, output)` of a Mealy state machine.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct FsmTransition {
    /// Target state ID (`0..num_states`).
    pub next_state: u32,
    /// Observable output action emitted on this transition.
    pub output: u32,
}

impl FsmTransition {
    /// Constructs a transition to `next_state` emitting `output`.
    #[inline]
    pub const fn new(next_state: u32, output: u32) -> Self {
        Self { next_state, output }
    }
}

/// Borrowed dense specification of a deterministic Mealy finite state machine.
///
/// The transition for `(state, sym)` lives at `transitions[state * num_symbols + sym]`.
#[derive(Clone, Copy)]
pub struct FsmSpec<'a> {
    pub num_states: u32,
    pub num_symbols: u32,
    pub initial_state: u32,
    pub transitions: &'a [FsmTransition],
}

impl<'a> FsmSpec<'a> {
    /// Looks up the deterministic transition for `(state, sym)`.
    #[inline]
    pub fn transition(self, state: u32, sym: u32) -> Option<FsmTransition> {
        if state >= self.num_states || sym >= self.num_symbols {
            return None;
        }
        let idx = to_idx(state).checked_mul(to_idx(self.num_symbols))?.checked_add(to_idx(sym))?;
        self.transitions.get(idx).copied()
    }
}

/// Validation failure returned when an [`FsmSpec`] is malformed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FsmMinError {
    ZeroStates,
    ZeroSymbols,
    InvalidInitialState,
    TransitionTableLengthMismatch,
    InvalidNextState { state: u32, symbol: u32, next_state: u32 },
    InvalidInputSymbol { step: u32, symbol: u32 },
}

/// Telemetry returned by [`minimize_fsm_in`].
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct FsmMinStats {
    /// Number of states in the input automaton.
    pub original_states: u32,
    /// Number of states reachable from `initial_state`.
    pub reachable_states: u32,
    /// Number of states in the unique canonical minimal quotient automaton.
    pub minimized_states: u32,
    /// Reachable states collapsed by Myhill-Nerode equivalence (`reachable - minimized`).
    pub collapsed_states: u32,
    /// Unreachable states pruned (`original - reachable`).
    pub unreachable_pruned: u32,
    /// Number of Hopcroft partition splits performed.
    pub refinement_steps: u32,
    /// Minimum bit width required to represent a state enum before minimization.
    pub state_bits_before: u8,
    /// Minimum bit width required to represent a state enum after minimization.
    pub state_bits_after: u8,
    /// Total transition table entries before minimization.
    pub transitions_before: u32,
    /// Total transition table entries after minimization.
    pub transitions_after: u32,
    /// Initial state in the minimized automaton (always `0` in canonical BFS numbering).
    pub minimized_initial_state: u32,
}

#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FsmMinPlant {
    None,
    /// Planted bug 1: stops after 1-step output partitioning without running Hopcroft refinement!
    SkipRefinement,
    /// Planted bug 2: erroneously merges canonical classes `0` and `1` when `M >= 2`!
    MergeWrongClasses,
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn at<T: Copy>(slice: &[T], idx: usize, default: T) -> T {
    slice.get(idx).copied().unwrap_or(default)
}

#[inline]
fn set_at<T>(slice: &mut [T], idx: usize, val: T) {
    if let Some(slot) = slice.get_mut(idx) {
        *slot = val;
    }
}

/// Minimum number of bits needed to encode `count` distinct enum variants (`0` for `<= 1` state).
#[inline]
pub const fn state_enum_bits(count: u32) -> u8 {
    if count <= 1 {
        return 0;
    }
    let max_idx = count - 1;
    let bits = 32u32.saturating_sub(max_idx.leading_zeros());
    match bits {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 3,
        4 => 4,
        5 => 5,
        6 => 6,
        7 => 7,
        8 => 8,
        9 => 9,
        10 => 10,
        11 => 11,
        12 => 12,
        13 => 13,
        14 => 14,
        15 => 15,
        16 => 16,
        17 => 17,
        18 => 18,
        19 => 19,
        20 => 20,
        21 => 21,
        22 => 22,
        23 => 23,
        24 => 24,
        25 => 25,
        26 => 26,
        27 => 27,
        28 => 28,
        29 => 29,
        30 => 30,
        31 => 31,
        _ => 32,
    }
}

/// Validates an [`FsmSpec`] before execution or minimization.
pub fn validate_fsm(spec: FsmSpec<'_>) -> Result<(), FsmMinError> {
    if spec.num_states == 0 {
        return Err(FsmMinError::ZeroStates);
    }
    if spec.num_symbols == 0 {
        return Err(FsmMinError::ZeroSymbols);
    }
    if spec.initial_state >= spec.num_states {
        return Err(FsmMinError::InvalidInitialState);
    }
    let expected = to_idx(spec.num_states)
        .checked_mul(to_idx(spec.num_symbols))
        .ok_or(FsmMinError::TransitionTableLengthMismatch)?;
    if spec.transitions.len() != expected {
        return Err(FsmMinError::TransitionTableLengthMismatch);
    }
    let syms = to_idx(spec.num_symbols);
    for s in 0..to_idx(spec.num_states) {
        for sym in 0..syms {
            let tr = spec.transitions[s.saturating_mul(syms).saturating_add(sym)];
            if tr.next_state >= spec.num_states {
                return Err(FsmMinError::InvalidNextState {
                    state: u32_of(s),
                    symbol: u32_of(sym),
                    next_state: tr.next_state,
                });
            }
        }
    }
    Ok(())
}

/// Runs `spec` from `spec.initial_state` over `inputs`, returning `(final_state, outputs)`.
pub fn run_fsm_in<A: Allocator + Copy>(
    spec: FsmSpec<'_>,
    inputs: &[u32],
    alloc: A,
) -> Result<(u32, Vec<u32, A>), FsmMinError> {
    validate_fsm(spec)?;
    let mut state = spec.initial_state;
    let mut outputs: Vec<u32, A> = Vec::with_capacity_in(inputs.len(), alloc);
    for (step, &sym) in inputs.iter().enumerate() {
        let Some(tr) = spec.transition(state, sym) else {
            return Err(FsmMinError::InvalidInputSymbol { step: u32_of(step), symbol: sym });
        };
        outputs.push(tr.output);
        state = tr.next_state;
    }
    Ok((state, outputs))
}

/// Minimizes `spec` via Hopcroft's `O(|Σ| · n log n)` Myhill-Nerode partition refinement into the
/// unique canonical minimal quotient automaton!
///
/// Returns `(min_transitions, old_to_new, stats)`:
/// - `min_transitions`: dense row-major table of length `stats.minimized_states * spec.num_symbols`
///   with canonical initial state `0`.
/// - `old_to_new`: length `spec.num_states`, mapping each original state to its canonical quotient
///   state ID `0..stats.minimized_states`, or [`UNREACHABLE_STATE`] if unreachable.
/// - `stats`: exact reduction & refinement telemetry.
pub fn minimize_fsm_in<A: Allocator + Copy>(
    spec: FsmSpec<'_>,
    alloc: A,
) -> Result<(Vec<FsmTransition, A>, Vec<u32, A>, FsmMinStats), FsmMinError> {
    minimize_fsm_impl(
        spec,
        #[cfg(test)]
        FsmMinPlant::None,
        alloc,
    )
}

#[cfg(test)]
pub(crate) fn minimize_fsm_planted<A: Allocator + Copy>(
    spec: FsmSpec<'_>,
    plant: FsmMinPlant,
    alloc: A,
) -> Result<(Vec<FsmTransition, A>, Vec<u32, A>, FsmMinStats), FsmMinError> {
    minimize_fsm_impl(spec, plant, alloc)
}

fn minimize_fsm_impl<A: Allocator + Copy>(
    spec: FsmSpec<'_>,
    #[cfg(test)] plant: FsmMinPlant,
    alloc: A,
) -> Result<(Vec<FsmTransition, A>, Vec<u32, A>, FsmMinStats), FsmMinError> {
    validate_fsm(spec)?;

    let orig_n = to_idx(spec.num_states);
    let syms = to_idx(spec.num_symbols);

    // 1. Reachability pruning via deterministic BFS from `spec.initial_state`.
    let mut orig_to_reach = Vec::from_elem_in(UNREACHABLE_STATE, orig_n, alloc);
    let mut reach_to_orig: Vec<u32, A> = Vec::with_capacity_in(orig_n, alloc);
    set_at(&mut orig_to_reach, to_idx(spec.initial_state), 0);
    reach_to_orig.push(spec.initial_state);

    let mut q_head = 0usize;
    while q_head < reach_to_orig.len() {
        let orig_s = reach_to_orig[q_head];
        q_head = q_head.saturating_add(1);
        let row = to_idx(orig_s).saturating_mul(syms);
        for sym in 0..syms {
            let next_orig = spec.transitions[row.saturating_add(sym)].next_state;
            let ni = to_idx(next_orig);
            if at(&orig_to_reach, ni, UNREACHABLE_STATE) == UNREACHABLE_STATE {
                let rid = u32_of(reach_to_orig.len());
                set_at(&mut orig_to_reach, ni, rid);
                reach_to_orig.push(next_orig);
            }
        }
    }

    let r_count = reach_to_orig.len();
    // Compact transition table over reachable states `0..r_count`.
    let mut r_next = Vec::from_elem_in(0u32, r_count.saturating_mul(syms), alloc);
    let mut r_out = Vec::from_elem_in(0u32, r_count.saturating_mul(syms), alloc);
    for rs in 0..r_count {
        let orig_s = to_idx(reach_to_orig[rs]);
        let src_row = orig_s.saturating_mul(syms);
        let dst_row = rs.saturating_mul(syms);
        for sym in 0..syms {
            let tr = spec.transitions[src_row.saturating_add(sym)];
            let next_r = at(&orig_to_reach, to_idx(tr.next_state), 0);
            set_at(&mut r_next, dst_row.saturating_add(sym), next_r);
            set_at(&mut r_out, dst_row.saturating_add(sym), tr.output);
        }
    }

    // 2. Initial partition `P_0`: group reachable states by identical 1-step output row.
    //    Sort state indices lexicographically by their output slice `&r_out[s*syms..(s+1)*syms]`.
    let mut elems: Vec<u32, A> = Vec::with_capacity_in(r_count, alloc);
    for rs in 0..r_count {
        elems.push(u32_of(rs));
    }
    elems.sort_unstable_by(|&a, &b| {
        let ra = to_idx(a).saturating_mul(syms);
        let rb = to_idx(b).saturating_mul(syms);
        let sa = r_out.get(ra..ra.saturating_add(syms)).unwrap_or(&[]);
        let sb = r_out.get(rb..rb.saturating_add(syms)).unwrap_or(&[]);
        sa.cmp(sb).then_with(|| a.cmp(&b))
    });

    // Valmari flat refinable partition arrays (pre-allocated to max `r_count` blocks!).
    let mut loc = Vec::from_elem_in(0u32, r_count, alloc);
    let mut blk_of = Vec::from_elem_in(0u32, r_count, alloc);
    let mut blk_first = Vec::from_elem_in(0u32, r_count, alloc);
    let mut blk_past = Vec::from_elem_in(0u32, r_count, alloc);
    let mut blk_split = Vec::from_elem_in(0u32, r_count, alloc);
    let mut in_worklist = Vec::from_elem_in(false, r_count, alloc);
    let mut worklist: Vec<u32, A> = Vec::with_capacity_in(r_count, alloc);

    let mut num_blocks = 0usize;
    let mut largest_blk = 0usize;
    let mut largest_len = 0usize;
    {
        let mut run_start = 0usize;
        while run_start < r_count {
            let rep = to_idx(elems[run_start]);
            let rep_row = rep.saturating_mul(syms);
            let rep_out = r_out.get(rep_row..rep_row.saturating_add(syms)).unwrap_or(&[]);
            let mut run_end = run_start.saturating_add(1);
            while run_end < r_count {
                let cand = to_idx(elems[run_end]);
                let cand_row = cand.saturating_mul(syms);
                let cand_out = r_out.get(cand_row..cand_row.saturating_add(syms)).unwrap_or(&[]);
                if cand_out != rep_out {
                    break;
                }
                run_end = run_end.saturating_add(1);
            }
            let b = num_blocks;
            num_blocks = num_blocks.saturating_add(1);
            set_at(&mut blk_first, b, u32_of(run_start));
            set_at(&mut blk_past, b, u32_of(run_end));
            set_at(&mut blk_split, b, u32_of(run_start));
            for pos in run_start..run_end {
                let s = to_idx(elems[pos]);
                set_at(&mut loc, s, u32_of(pos));
                set_at(&mut blk_of, s, u32_of(b));
            }
            let len = run_end.saturating_sub(run_start);
            if len > largest_len {
                largest_len = len;
                largest_blk = b;
            }
            run_start = run_end;
        }
    }

    // 3. Build inverse transition CSR: for `(sym, target)` -> list of source states `u` with
    //    `r_next[u * syms + sym] == target`.
    let total_buckets = syms.saturating_mul(r_count);
    let mut inv_deg = Vec::from_elem_in(0u32, total_buckets, alloc);
    for u in 0..r_count {
        let row = u.saturating_mul(syms);
        for sym in 0..syms {
            let t = to_idx(at(&r_next, row.saturating_add(sym), 0));
            let bucket = sym.saturating_mul(r_count).saturating_add(t);
            if let Some(d) = inv_deg.get_mut(bucket) {
                *d = d.saturating_add(1);
            }
        }
    }
    let mut inv_off: Vec<u32, A> = Vec::with_capacity_in(total_buckets.saturating_add(1), alloc);
    let mut acc = 0u32;
    inv_off.push(0);
    for b in 0..total_buckets {
        acc = acc.saturating_add(at(&inv_deg, b, 0));
        inv_off.push(acc);
    }
    let mut inv_cur = Vec::from_elem_in(0u32, total_buckets, alloc);
    for b in 0..total_buckets {
        set_at(&mut inv_cur, b, at(&inv_off, b, 0));
    }
    let mut inv_data = Vec::from_elem_in(0u32, to_idx(acc), alloc);
    for u in 0..r_count {
        let row = u.saturating_mul(syms);
        for sym in 0..syms {
            let t = to_idx(at(&r_next, row.saturating_add(sym), 0));
            let bucket = sym.saturating_mul(r_count).saturating_add(t);
            let pos = to_idx(at(&inv_cur, bucket, 0));
            set_at(&mut inv_data, pos, u32_of(u));
            set_at(&mut inv_cur, bucket, u32_of(pos.saturating_add(1)));
        }
    }

    // 4. Hopcroft O(|Σ| · n log n) partition refinement!
    //    Seed worklist with every initial block except the single largest block.
    for b in 0..num_blocks {
        if b != largest_blk {
            set_at(&mut in_worklist, b, true);
            worklist.push(u32_of(b));
        }
    }

    let mut refinement_steps = 0u32;
    #[cfg(test)]
    let run_hopcroft = !matches!(plant, FsmMinPlant::SkipRefinement);
    #[cfg(not(test))]
    let run_hopcroft = true;

    if run_hopcroft && num_blocks > 1 {
        let mut splitter_states: Vec<u32, A> = Vec::with_capacity_in(r_count, alloc);
        let mut touched: Vec<u32, A> = Vec::with_capacity_in(r_count, alloc);

        while let Some(splitter_u32) = worklist.pop() {
            let splitter = to_idx(splitter_u32);
            set_at(&mut in_worklist, splitter, false);

            // Snapshot states of `splitter` so self-splits during symbol scans stay sound.
            let s_first = to_idx(at(&blk_first, splitter, 0));
            let s_past = to_idx(at(&blk_past, splitter, 0));
            splitter_states.clear();
            for pos in s_first..s_past {
                splitter_states.push(elems[pos]);
            }

            for sym in 0..syms {
                touched.clear();
                let sym_base = sym.saturating_mul(r_count);

                for &t_u32 in &splitter_states {
                    let bucket = sym_base.saturating_add(to_idx(t_u32));
                    let start = to_idx(at(&inv_off, bucket, 0));
                    let end = to_idx(at(&inv_off, bucket.saturating_add(1), 0));
                    for idx in start..end {
                        let u = to_idx(at(&inv_data, idx, 0));
                        let b = to_idx(at(&blk_of, u, 0));
                        let b_first = to_idx(at(&blk_first, b, 0));
                        let split_pos = to_idx(at(&blk_split, b, 0));
                        if split_pos == b_first {
                            touched.push(u32_of(b));
                        }
                        let u_loc = to_idx(at(&loc, u, 0));
                        if u_loc >= split_pos {
                            // Swap `elems[u_loc]` and `elems[split_pos]`.
                            let other = to_idx(at(&elems, split_pos, 0));
                            set_at(&mut elems, split_pos, u32_of(u));
                            set_at(&mut elems, u_loc, u32_of(other));
                            set_at(&mut loc, u, u32_of(split_pos));
                            set_at(&mut loc, other, u32_of(u_loc));
                            set_at(&mut blk_split, b, u32_of(split_pos.saturating_add(1)));
                        }
                    }
                }

                for &b_u32 in &touched {
                    let b = to_idx(b_u32);
                    let first = to_idx(at(&blk_first, b, 0));
                    let mid = to_idx(at(&blk_split, b, 0));
                    let past = to_idx(at(&blk_past, b, 0));
                    set_at(&mut blk_split, b, u32_of(first));

                    if mid == first || mid == past {
                        continue;
                    }

                    // Split `b` into `[first..mid)` and `[mid..past)`.
                    // Always assign `new_b` to the SMALLER half so:
                    // - `blk_of` is rewritten only on the smaller half (O(n log n) total),
                    // - pushing `new_b` preserves Hopcroft's invariant whether or not `b` is
                    //   already in `worklist`!
                    let left_len = mid.saturating_sub(first);
                    let right_len = past.saturating_sub(mid);
                    let new_b = num_blocks;
                    num_blocks = num_blocks.saturating_add(1);

                    let (new_first, new_past, keep_first, keep_past) = if left_len <= right_len {
                        (first, mid, mid, past)
                    } else {
                        (mid, past, first, mid)
                    };

                    set_at(&mut blk_first, b, u32_of(keep_first));
                    set_at(&mut blk_past, b, u32_of(keep_past));
                    set_at(&mut blk_split, b, u32_of(keep_first));

                    set_at(&mut blk_first, new_b, u32_of(new_first));
                    set_at(&mut blk_past, new_b, u32_of(new_past));
                    set_at(&mut blk_split, new_b, u32_of(new_first));

                    for pos in new_first..new_past {
                        let s = to_idx(at(&elems, pos, 0));
                        set_at(&mut blk_of, s, u32_of(new_b));
                    }

                    set_at(&mut in_worklist, new_b, true);
                    worklist.push(u32_of(new_b));
                    refinement_steps = refinement_steps.saturating_add(1);
                }
            }
        }
    }

    // 5. Canonical BFS quotient numbering from reachable state `0` (`spec.initial_state`)!
    //    Guarantees:
    //    - `minimized_initial_state == 0`,
    //    - Byte-identical canonical table for all isomorphic automata,
    //    - Strict idempotence `minimize(minimize(M)) == minimize(M)`.
    let mut blk_to_canon = Vec::from_elem_in(UNREACHABLE_STATE, num_blocks, alloc);
    let mut canon_rep_reach: Vec<u32, A> = Vec::with_capacity_in(num_blocks, alloc);

    let init_blk = to_idx(at(&blk_of, 0, 0));
    set_at(&mut blk_to_canon, init_blk, 0);
    canon_rep_reach.push(0);

    let mut bfs_head = 0usize;
    while bfs_head < canon_rep_reach.len() {
        let rep_r = to_idx(canon_rep_reach[bfs_head]);
        bfs_head = bfs_head.saturating_add(1);
        let row = rep_r.saturating_mul(syms);
        for sym in 0..syms {
            let next_r = to_idx(at(&r_next, row.saturating_add(sym), 0));
            let next_blk = to_idx(at(&blk_of, next_r, 0));
            if at(&blk_to_canon, next_blk, UNREACHABLE_STATE) == UNREACHABLE_STATE {
                let cid = u32_of(canon_rep_reach.len());
                set_at(&mut blk_to_canon, next_blk, cid);
                canon_rep_reach.push(u32_of(next_r));
            }
        }
    }

    let mut min_n = canon_rep_reach.len();

    #[cfg(test)]
    if matches!(plant, FsmMinPlant::MergeWrongClasses) && min_n >= 2 {
        // Planted bug: erroneously collapse canonical class `1` into class `0`!
        let last = min_n.saturating_sub(1);
        for slot in blk_to_canon.iter_mut() {
            if *slot == 1 {
                *slot = 0;
            } else if *slot > 1 && *slot != UNREACHABLE_STATE {
                *slot = slot.saturating_sub(1);
            }
        }
        for idx in 1..last {
            let next_val = canon_rep_reach[idx.saturating_add(1)];
            set_at(&mut canon_rep_reach, idx, next_val);
        }
        let _ = canon_rep_reach.pop();
        min_n = last;
    }

    // Build canonical minimal transition table.
    let mut min_transitions: Vec<FsmTransition, A> =
        Vec::with_capacity_in(min_n.saturating_mul(syms), alloc);
    for c in 0..min_n {
        let rep_r = to_idx(canon_rep_reach[c]);
        let row = rep_r.saturating_mul(syms);
        for sym in 0..syms {
            let next_r = to_idx(at(&r_next, row.saturating_add(sym), 0));
            let next_blk = to_idx(at(&blk_of, next_r, 0));
            let next_c = at(&blk_to_canon, next_blk, 0);
            let output = at(&r_out, row.saturating_add(sym), 0);
            min_transitions.push(FsmTransition { next_state: next_c, output });
        }
    }

    // Build `old_to_new` mapping for all original states `0..orig_n`.
    let mut old_to_new = Vec::from_elem_in(UNREACHABLE_STATE, orig_n, alloc);
    for orig_s in 0..orig_n {
        let r = at(&orig_to_reach, orig_s, UNREACHABLE_STATE);
        if r != UNREACHABLE_STATE {
            let b = to_idx(at(&blk_of, to_idx(r), 0));
            let c = at(&blk_to_canon, b, UNREACHABLE_STATE);
            set_at(&mut old_to_new, orig_s, c);
        }
    }

    let stats = FsmMinStats {
        original_states: spec.num_states,
        reachable_states: u32_of(r_count),
        minimized_states: u32_of(min_n),
        collapsed_states: u32_of(r_count.saturating_sub(min_n)),
        unreachable_pruned: spec.num_states.saturating_sub(u32_of(r_count)),
        refinement_steps,
        state_bits_before: state_enum_bits(spec.num_states),
        state_bits_after: state_enum_bits(u32_of(min_n)),
        transitions_before: u32_of(spec.transitions.len()),
        transitions_after: u32_of(min_transitions.len()),
        minimized_initial_state: 0,
    };

    Ok((min_transitions, old_to_new, stats))
}

/// Compiles a validated [`FsmSpec`] into a verified `blaze-lir` step function:
/// `fn step(state: i32, sym: i32) -> i64` returning `((next_state as u64) << 32) | (output as u64)`,
/// dispatching through dense nested `Op::Switch` tables (and trapping with
/// [`FSM_INVALID_INPUT_TRAP`] on an out-of-range state or symbol).
pub fn emit_fsm_step_lir<A: Allocator + Copy>(
    spec: FsmSpec<'_>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    if validate_fsm(spec).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "invalid FSM specification" });
    }

    let n_states = to_idx(spec.num_states);
    let n_syms = to_idx(spec.num_symbols);

    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let trap_blk = b.create_block(BlockKind::Cold);
    let ret_blk = b.create_block(BlockKind::Normal);

    let mut state_blks: Vec<crate::Block, A> = Vec::with_capacity_in(n_states, alloc);
    for _ in 0..n_states {
        state_blks.push(b.create_block(BlockKind::Normal));
    }

    // Entry: `switch state` -> `state_blks[0..n_states]`, default -> `trap_blk`.
    b.begin(entry);
    let state_param = b.param(Ty::I32);
    let sym_param = b.param(Ty::I32);
    let mut state_cases: Vec<(u128, To<'_>), A> = Vec::with_capacity_in(n_states, alloc);
    for (s, &blk) in state_blks.iter().enumerate() {
        state_cases.push((u128::from(u32_of(s)), (blk, &[])));
    }
    b.switch(state_param, (trap_blk, &[]), state_cases.as_slice());

    // Per-state dispatch block: `switch sym` -> leaf transition block jumping to `ret_blk(packed)`.
    let mut leaf_blks: Vec<crate::Block, A> = Vec::with_capacity_in(n_syms, alloc);
    let mut sym_cases: Vec<(u128, To<'_>), A> = Vec::with_capacity_in(n_syms, alloc);
    for s in 0..n_states {
        leaf_blks.clear();
        sym_cases.clear();
        for _ in 0..n_syms {
            leaf_blks.push(b.create_block(BlockKind::Normal));
        }
        b.begin(state_blks[s]);
        for (sym, &lblk) in leaf_blks.iter().enumerate() {
            sym_cases.push((u128::from(u32_of(sym)), (lblk, &[])));
        }
        b.switch(sym_param, (trap_blk, &[]), sym_cases.as_slice());

        let row = s.saturating_mul(n_syms);
        for (sym, &lblk) in leaf_blks.iter().enumerate() {
            let tr = spec.transitions[row.saturating_add(sym)];
            let packed = (u64::from(tr.next_state) << 32) | u64::from(tr.output);
            b.begin(lblk);
            let val = b.iconst(Ty::I64, u128::from(packed));
            b.jump((ret_blk, &[val]));
        }
    }

    b.begin(trap_blk);
    b.trap(FSM_INVALID_INPUT_TRAP);

    b.begin(ret_blk);
    let res = b.param(Ty::I64);
    b.ret(&[res]);

    let func = b.finish().map_err(SimplifyError::Build)?;
    verify::verify_in(func.view(), alloc).map_err(SimplifyError::Verify)?;
    Ok(func)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_sim::{Broke, Config, Tape, broke};

    use super::*;
    use crate::eval::{self, Outcome, Val};

    const FUEL: u64 = 100_000;

    fn unwrap_fsm<T>(res: Result<T, FsmMinError>) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("unexpected FsmMinError"),
        }
    }

    /// Checks mathematical Myhill-Nerode minimality of a connected deterministic Mealy machine:
    /// every pair of distinct states `(u, v)` (`u < v`) MUST be distinguishable by some finite
    /// input sequence (computed via exact product-automaton backward BFS).
    fn assert_pairwise_distinguishable(spec: FsmSpec<'_>) -> Result<(), Broke> {
        let n = to_idx(spec.num_states);
        let syms = to_idx(spec.num_symbols);
        let alloc = TestHeap;

        // `dist[u * n + v]` is true iff `(u, v)` is provably distinguishable.
        let mut dist = Vec::from_elem_in(false, n.saturating_mul(n), alloc);

        // Base case: length-1 distinguishing input (different immediate output on some symbol).
        for u in 0..n {
            for v in (u + 1)..n {
                for sym in 0..syms {
                    let tu = spec.transitions[u * syms + sym];
                    let tv = spec.transitions[v * syms + sym];
                    if tu.output != tv.output {
                        dist[u * n + v] = true;
                        dist[v * n + u] = true;
                        break;
                    }
                }
            }
        }

        // Fixed-point propagation: `(u, v)` is distinguishable if some symbol leads to a
        // distinguishable pair `(delta(u, sym), delta(v, sym))`.
        loop {
            let mut changed = false;
            for u in 0..n {
                for v in (u + 1)..n {
                    if dist[u * n + v] {
                        continue;
                    }
                    for sym in 0..syms {
                        let nu = to_idx(spec.transitions[u * syms + sym].next_state);
                        let nv = to_idx(spec.transitions[v * syms + sym].next_state);
                        if nu != nv && dist[nu * n + nv] {
                            dist[u * n + v] = true;
                            dist[v * n + u] = true;
                            changed = true;
                            break;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        for u in 0..n {
            for v in (u + 1)..n {
                if !dist[u * n + v] {
                    return Err(broke!(oracle: "minimized FSM still has indistinguishable state pair"));
                }
            }
        }
        Ok(())
    }

    /// Generates a random Mealy FSM from `tape`, intentionally planting bisimilar state clones
    /// and unreachable states so the minimizer exercises collapsing, multi-step refinement,
    /// and reachability pruning on every seed!
    fn draw_random_fsm(tape: &Tape) -> (u32, u32, u32, Vec<FsmTransition, TestHeap>) {
        let alloc = TestHeap;
        let base_n = u32::try_from(tape.range(2..8, "base_states")).unwrap_or(3);
        let syms = u32::try_from(tape.range(2..5, "symbols")).unwrap_or(2);
        let out_domain = u32::try_from(tape.range(2..4, "outputs")).unwrap_or(2);
        let clone_count = u32::try_from(tape.range(0..5, "clone_states")).unwrap_or(1);
        let unreach_count = u32::try_from(tape.range(0..3, "unreachable_states")).unwrap_or(0);

        let total_n = base_n.saturating_add(clone_count).saturating_add(unreach_count);
        let mut transitions: Vec<FsmTransition, TestHeap> =
            Vec::with_capacity_in(to_idx(total_n).saturating_mul(to_idx(syms)), alloc);

        // Base states `0..base_n`.
        for _s in 0..base_n {
            for _sym in 0..syms {
                let next_state = u32::try_from(tape.below(u64::from(base_n), "next")).unwrap_or(0);
                let output =
                    u32::try_from(tape.below(u64::from(out_domain), "out")).unwrap_or(0);
                transitions.push(FsmTransition { next_state, output });
            }
        }

        // Bisimilar clones `base_n .. base_n + clone_count`: copy an existing state's behavior
        // and optionally redirect one base transition into the clone so the clone is reachable!
        for c in 0..clone_count {
            let src = u32::try_from(tape.below(u64::from(base_n), "clone_of")).unwrap_or(0);
            let clone_id = base_n.saturating_add(c);
            let src_row = to_idx(src).saturating_mul(to_idx(syms));
            for sym in 0..to_idx(syms) {
                let tr = transitions[src_row + sym];
                transitions.push(tr);
            }
            // Redirect a transition targeting `src` into `clone_id` (preserves bisimulation!).
            if tape.coin("wire_clone_edge") {
                for tr in transitions.iter_mut() {
                    if tr.next_state == src && tape.coin("retarget_to_clone") {
                        tr.next_state = clone_id;
                    }
                }
            }
        }

        // Unreachable island states `base_n + clone_count .. total_n`.
        let island_start = base_n.saturating_add(clone_count);
        for u in 0..unreach_count {
            let self_id = island_start.saturating_add(u);
            for _sym in 0..syms {
                let output =
                    u32::try_from(tape.below(u64::from(out_domain), "unreach_out")).unwrap_or(0);
                transitions.push(FsmTransition { next_state: self_id, output });
            }
        }

        let init = u32::try_from(tape.below(u64::from(base_n), "init")).unwrap_or(0);
        (total_n, syms, init, transitions)
    }

    /// Core DST oracle shared by the 256-seed DST and planted-bug controls!
    fn check_fsm_minimization_property(tape: &Tape, plant: FsmMinPlant) -> Result<(), Broke> {
        let alloc = TestHeap;
        let (num_states, num_symbols, initial_state, transitions) = draw_random_fsm(tape);
        let orig = FsmSpec {
            num_states,
            num_symbols,
            initial_state,
            transitions: transitions.as_slice(),
        };

        let (min_tr, old_to_new, stats) = minimize_fsm_planted(orig, plant, alloc)
            .map_err(|_| broke!(oracle: "minimize_fsm_planted failed on valid FSM"))?;
        let min_spec = FsmSpec {
            num_states: stats.minimized_states,
            num_symbols,
            initial_state: stats.minimized_initial_state,
            transitions: min_tr.as_slice(),
        };

        // 1. State count bound & initial state mapping.
        if stats.minimized_states > stats.original_states
            || stats.minimized_states > stats.reachable_states
            || stats.minimized_states == 0
        {
            return Err(broke!(oracle: "minimized state count violates bounds"));
        }
        if old_to_new[to_idx(initial_state)] != stats.minimized_initial_state {
            return Err(broke!(oracle: "initial state does not map to minimized initial state"));
        }

        // 2. Exact observable I/O trace equivalence across random + exhaustive short input words!
        let seq_count = usize::try_from(tape.range(8..17, "seq_count")).unwrap_or(10);
        for _ in 0..seq_count {
            let seq_len = usize::try_from(tape.range(1..15, "seq_len")).unwrap_or(8);
            let mut inputs: Vec<u32, TestHeap> = Vec::with_capacity_in(seq_len, alloc);
            for _ in 0..seq_len {
                let sym = u32::try_from(tape.below(u64::from(num_symbols), "sym")).unwrap_or(0);
                inputs.push(sym);
            }
            let (_, orig_out) = run_fsm_in(orig, inputs.as_slice(), alloc)
                .map_err(|_| broke!(oracle: "orig run failed"))?;
            let (_, min_out) = run_fsm_in(min_spec, inputs.as_slice(), alloc)
                .map_err(|_| broke!(oracle: "min run failed"))?;
            if orig_out.as_slice() != min_out.as_slice() {
                return Err(broke!(oracle: "observable I/O trace diverges from original FSM"));
            }
        }

        // Also test EVERY length-1..=3 input word deterministically so subtle 2-step bugs
        // cannot hide behind sparse random draws.
        let mut word = [0u32; 3];
        for a in 0..num_symbols {
            word[0] = a;
            let (_, o1) = run_fsm_in(orig, &word[..1], alloc).map_err(|_| broke!(oracle: "o1"))?;
            let (_, m1) =
                run_fsm_in(min_spec, &word[..1], alloc).map_err(|_| broke!(oracle: "m1"))?;
            if o1.as_slice() != m1.as_slice() {
                return Err(broke!(oracle: "observable I/O trace diverges on length-1 input"));
            }
            for b in 0..num_symbols {
                word[1] = b;
                let (_, o2) =
                    run_fsm_in(orig, &word[..2], alloc).map_err(|_| broke!(oracle: "o2"))?;
                let (_, m2) =
                    run_fsm_in(min_spec, &word[..2], alloc).map_err(|_| broke!(oracle: "m2"))?;
                if o2.as_slice() != m2.as_slice() {
                    return Err(broke!(oracle: "observable I/O trace diverges on length-2 input"));
                }
                for c in 0..num_symbols {
                    word[2] = c;
                    let (_, o3) =
                        run_fsm_in(orig, &word[..3], alloc).map_err(|_| broke!(oracle: "o3"))?;
                    let (_, m3) =
                        run_fsm_in(min_spec, &word[..3], alloc).map_err(|_| broke!(oracle: "m3"))?;
                    if o3.as_slice() != m3.as_slice() {
                        return Err(broke!(oracle: "observable I/O trace diverges on length-3 input"));
                    }
                }
            }
        }

        // 3. Mathematical Myhill-Nerode minimality (every pair of minimized states is
        //    distinguishable!).
        assert_pairwise_distinguishable(min_spec)?;

        // 4. Strict idempotence: `minimize(minimize(M)) == minimize(M)` byte-for-byte!
        let (min2_tr, _, stats2) = minimize_fsm_planted(min_spec, plant, alloc)
            .map_err(|_| broke!(oracle: "second minimize failed"))?;
        if stats2.minimized_states != stats.minimized_states
            || min2_tr.as_slice() != min_tr.as_slice()
        {
            return Err(broke!(oracle: "minimization is not idempotent"));
        }

        Ok(())
    }

    /// The invariant: 256-seed random FSM DST proving:
    /// - exact observable I/O trace equivalence (`orig.run(w) == min.run(w)`),
    /// - Myhill-Nerode minimality (pairwise distinguishability of all quotient states),
    /// - strict canonical idempotence (`minimize(minimize(M)) == minimize(M)`).
    #[test]
    fn fsm_min_256_seed_dst_trace_equivalence_minimality_and_idempotence() {
        blaze_sim::check(Config::cases(256), |tape| {
            check_fsm_minimization_property(tape, FsmMinPlant::None)
        });
    }

    /// Planted-bug control 1: proves our DST oracle catches an erroneous merge of inequivalent
    /// states via observable I/O trace divergence!
    #[test]
    fn the_oracle_catches_wrong_state_merge() {
        blaze_sim::control(
            Config::cases(256),
            FsmMinPlant::None,
            FsmMinPlant::MergeWrongClasses,
            "observable I/O trace diverges",
            check_fsm_minimization_property,
        );
    }

    /// Planted-bug control 2: proves our DST oracle catches skipping Hopcroft refinement (stopping
    /// after 1-step output partition leaves multi-step inequivalent states merged)!
    #[test]
    fn the_oracle_catches_skipped_hopcroft_refinement() {
        blaze_sim::control(
            Config::cases(256),
            FsmMinPlant::None,
            FsmMinPlant::SkipRefinement,
            "observable I/O trace diverges",
            check_fsm_minimization_property,
        );
    }

    /// Textbook 6-state redundant protocol automaton collapsing to 2 canonical states + LIR
    /// `Op::Switch` emission and `blaze_lir::eval` exact trace equivalence!
    #[test]
    fn fsm_min_collapses_bisimilar_protocol_states_and_shrinks_lir_switch() {
        let alloc = TestHeap;
        // 6-state parity-toggle Mealy machine with 3 redundant copies of Even {0, 2, 4} and
        // 2 redundant copies of Odd {1, 3}, plus 1 unreachable state {5}:
        // - On sym 0: stay in same parity, output 0 (Even) or 1 (Odd)
        // - On sym 1: flip parity, output 1 (Even -> Odd) or 0 (Odd -> Even)
        let transitions = [
            // state 0 (Even)
            FsmTransition::new(2, 0),
            FsmTransition::new(1, 1),
            // state 1 (Odd)
            FsmTransition::new(3, 1),
            FsmTransition::new(4, 0),
            // state 2 (Even, bisimilar to 0)
            FsmTransition::new(4, 0),
            FsmTransition::new(3, 1),
            // state 3 (Odd, bisimilar to 1)
            FsmTransition::new(1, 1),
            FsmTransition::new(0, 0),
            // state 4 (Even, bisimilar to 0)
            FsmTransition::new(0, 0),
            FsmTransition::new(1, 1),
            // state 5 (Unreachable)
            FsmTransition::new(5, 9),
            FsmTransition::new(5, 9),
        ];
        let orig = FsmSpec {
            num_states: 6,
            num_symbols: 2,
            initial_state: 0,
            transitions: &transitions,
        };

        let (min_tr, old_to_new, stats) = unwrap_fsm(minimize_fsm_in(orig, alloc));
        assert_eq!(stats.original_states, 6);
        assert_eq!(stats.reachable_states, 5);
        assert_eq!(stats.minimized_states, 2);
        assert_eq!(stats.collapsed_states, 3);
        assert_eq!(stats.unreachable_pruned, 1);
        assert_eq!(stats.state_bits_before, 3);
        assert_eq!(stats.state_bits_after, 1);
        assert_eq!(old_to_new[0], 0);
        assert_eq!(old_to_new[2], 0);
        assert_eq!(old_to_new[4], 0);
        assert_eq!(old_to_new[1], 1);
        assert_eq!(old_to_new[3], 1);
        assert_eq!(old_to_new[5], UNREACHABLE_STATE);

        let min_spec = FsmSpec {
            num_states: stats.minimized_states,
            num_symbols: 2,
            initial_state: stats.minimized_initial_state,
            transitions: min_tr.as_slice(),
        };

        // Compile BOTH original and minimized FSMs to verified `blaze-lir` `Op::Switch` step
        // functions and prove: (a) minimized LIR has strictly fewer blocks & instructions,
        // (b) `blaze_lir::eval` produces 100% identical observable traces!
        let orig_lir = emit_fsm_step_lir(orig, alloc).unwrap();
        let min_lir = emit_fsm_step_lir(min_spec, alloc).unwrap();
        assert!(min_lir.view().blocks() < orig_lir.view().blocks());
        assert!(min_lir.view().len() < orig_lir.view().len());

        let seq = [0u32, 1, 0, 1, 1, 0, 0, 1, 1, 1];
        let mut s_orig = orig.initial_state;
        let mut s_min = min_spec.initial_state;
        for &sym in &seq {
            let r_orig = eval::run_in(
                orig_lir.view(),
                &[Val::Int(u128::from(s_orig)), Val::Int(u128::from(sym))],
                FUEL,
                alloc,
            )
            .unwrap();
            let r_min = eval::run_in(
                min_lir.view(),
                &[Val::Int(u128::from(s_min)), Val::Int(u128::from(sym))],
                FUEL,
                alloc,
            )
            .unwrap();
            let packed_orig = match r_orig {
                Outcome::Returned(vs) => match vs[0] {
                    Val::Int(v) => u64::try_from(v).unwrap_or(0),
                    _ => panic!("expected integer"),
                },
                _ => panic!("expected return"),
            };
            let packed_min = match r_min {
                Outcome::Returned(vs) => match vs[0] {
                    Val::Int(v) => u64::try_from(v).unwrap_or(0),
                    _ => panic!("expected integer"),
                },
                _ => panic!("expected return"),
            };
            let out_orig = u32::try_from(packed_orig & 0xffff_ffff).unwrap_or(0);
            let out_min = u32::try_from(packed_min & 0xffff_ffff).unwrap_or(0);
            assert_eq!(out_orig, out_min);
            s_orig = u32::try_from(packed_orig >> 32).unwrap_or(0);
            s_min = u32::try_from(packed_min >> 32).unwrap_or(0);
            assert_eq!(old_to_new[to_idx(s_orig)], s_min);
        }
    }

    /// Zero-leak proof under `blaze_own::testing::Counting`.
    #[test]
    fn fsm_min_zero_leaks_under_counting_allocator() {
        let counting = Counting::new(TestHeap);
        {
            let transitions = [
                FsmTransition::new(1, 0),
                FsmTransition::new(2, 1),
                FsmTransition::new(3, 1),
                FsmTransition::new(0, 0),
                FsmTransition::new(3, 0),
                FsmTransition::new(0, 1),
                FsmTransition::new(1, 1),
                FsmTransition::new(2, 0),
            ];
            let spec = FsmSpec {
                num_states: 4,
                num_symbols: 2,
                initial_state: 0,
                transitions: &transitions,
            };
            let (min_tr, old_to_new, stats) = unwrap_fsm(minimize_fsm_in(spec, &counting));
            assert_eq!(stats.minimized_states, 2);
            assert_eq!(old_to_new.len(), 4);
            let min_spec = FsmSpec {
                num_states: stats.minimized_states,
                num_symbols: 2,
                initial_state: 0,
                transitions: min_tr.as_slice(),
            };
            let lir = emit_fsm_step_lir(min_spec, &counting).unwrap();
            let _ = eval::run_in(lir.view(), &[Val::Int(0), Val::Int(1)], FUEL, &counting).unwrap();
            let _ = unwrap_fsm(run_fsm_in(min_spec, &[0, 1, 0, 1], &counting));
        }
        counting.assert_empty();
    }
}
