//! Pure iterative Thompson NFA compiler and linear-time PikeVM executor.
//!
//! Guaranteed `O(n * m)` worst-case runtime (no backtracking), zero recursion, zero `unsafe`,
//! zero panics, zero integer `as` casts, and zero `.clone()`.

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::{Alloc, Erased, LinearGuard, cap::Vec, replace_linear};

use super::parse::{AnchorKind, Ast, CharRange, Node, NodeId};
use super::{Match, RegexError, RegexErrorKind, RegexLimits, RegexPlant};

/// Dense index into [`Nfa::states`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StateId(u32);

/// One Thompson NFA instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Inst {
    Char {
        ch: char,
        case_insensitive: bool,
        next: StateId,
    },
    AnyChar {
        dot_all: bool,
        next: StateId,
    },
    Class {
        range_start: u32,
        range_len: u32,
        negated: bool,
        next: StateId,
    },
    Anchor {
        kind: AnchorKind,
        next: StateId,
    },
    /// Epsilon branch: `primary` has strictly higher priority than `secondary`.
    Split {
        primary: StateId,
        secondary: StateId,
    },
    Save {
        slot: u32,
        next: StateId,
    },
    Match,
}

/// Compiled Thompson NFA.
pub(crate) struct Nfa<A: Allocator> {
    pub(super) storage: A,
    states: Vec<Inst>,
    ranges: Vec<CharRange>,
    start: StateId,
    num_groups: usize,
}

impl<A: Allocator> core::fmt::Debug for Nfa<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Nfa")
            .field("states", &self.states)
            .field("ranges", &self.ranges)
            .field("start", &self.start)
            .field("num_groups", &self.num_groups)
            .finish()
    }
}

impl<A: Allocator> Drop for Nfa<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.states, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.ranges, Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<A: Allocator> Nfa<A> {
    #[inline]
    pub(crate) fn state_count(&self) -> usize {
        self.states.len()
    }

    #[inline]
    pub(crate) const fn num_groups(&self) -> usize {
        self.num_groups
    }

    #[inline]
    pub(crate) const fn num_slots(&self) -> usize {
        self.num_groups.saturating_mul(2)
    }

    /// Search `text` starting from byte offset `start_pos` (which must be a UTF-8 char boundary).
    ///
    /// Anchors observe the full `text`, not a sliced suffix.
    pub(crate) fn search_from<S: Allocator>(
        &self,
        text: &str,
        start_pos: usize,
        vm: &mut PikeVmScratch<S>,
        remaining_steps: &mut usize,
        max_steps: usize,
    ) -> Result<bool, RegexError> {
        vm.reset_search();
        let mut pos = start_pos;
        let mut matched = false;

        loop {
            charge_step(remaining_steps, max_steps, pos)?;

            // Seed a new start thread at `pos` only if no earlier match has succeeded yet.
            if !matched {
                for slot in vm.work_slots.as_mut_slice() {
                    *slot = None;
                }
                self.epsilon_closure(
                    self.start,
                    text,
                    pos,
                    &mut vm.curr,
                    &mut vm.work_slots,
                    &mut vm.eps_stack,
                    remaining_steps,
                    max_steps,
                )?;
            }

            let next_char_info = text.get(pos..).and_then(|s| s.chars().next());
            let next_pos = match next_char_info {
                Some(ch) => pos.saturating_add(ch.len_utf8()),
                None => pos,
            };

            vm.next.clear_for_step();

            let mut improved = false;
            let curr_count = vm.curr.states.len();
            let slots_per_thread = vm.curr.slots_per_thread;

            for thread_idx in 0..curr_count {
                charge_step(remaining_steps, max_steps, pos)?;
                let Some(state_id) = vm.curr.states.get(thread_idx).copied() else {
                    break;
                };
                if let Ok(index) = usize::try_from(state_id.0) {
                    if vm.failed.get(index).is_some_and(|run| run.contains(pos)) {
                        continue;
                    }
                }
                let Some(inst) = self.state(state_id) else {
                    continue;
                };
                match inst {
                    Inst::Match => {
                        matched = true;
                        improved = true;
                        if slots_per_thread > 0 {
                            copy_thread_slots(
                                vm.best_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                        }
                        // All subsequent threads in `curr` have strictly lower priority.
                        break;
                    }
                    Inst::Char { ch: expected, case_insensitive, next } => {
                        if next_char_info.is_some_and(|actual| {
                            char_matches(expected, actual, case_insensitive)
                        }) {
                            copy_thread_slots(
                                vm.work_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                            self.epsilon_closure(
                                next,
                                text,
                                next_pos,
                                &mut vm.next,
                                &mut vm.work_slots,
                                &mut vm.eps_stack,
                                remaining_steps,
                                max_steps,
                            )?;
                        }
                    }
                    Inst::AnyChar { dot_all, next } => {
                        if next_char_info.is_some_and(|actual| dot_all || actual != '\n') {
                            copy_thread_slots(
                                vm.work_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                            self.epsilon_closure(
                                next,
                                text,
                                next_pos,
                                &mut vm.next,
                                &mut vm.work_slots,
                                &mut vm.eps_stack,
                                remaining_steps,
                                max_steps,
                            )?;
                        }
                    }
                    Inst::Class { range_start, range_len, negated, next } => {
                        if next_char_info.is_some_and(|actual| {
                            self.class_matches(range_start, range_len, negated, actual)
                        }) {
                            copy_thread_slots(
                                vm.work_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                            self.epsilon_closure(
                                next,
                                text,
                                next_pos,
                                &mut vm.next,
                                &mut vm.work_slots,
                                &mut vm.eps_stack,
                                remaining_steps,
                                max_steps,
                            )?;
                        }
                    }
                    Inst::Anchor { .. } | Inst::Split { .. } | Inst::Save { .. } => {}
                }
            }

            // After a match, only higher-priority paths remain. At a position
            // strictly beyond the winning end all those paths failed. We may
            // record speculatively: if a later match wins, the next search
            // starts past these positions. Never record the winning end itself.
            if matched && !improved && !vm.failed.is_empty() {
                for &state in vm.curr.states.as_slice() {
                    if let Ok(index) = usize::try_from(state.0) {
                        if let Some(run) = vm.failed.get_mut(index) {
                            run.record(pos);
                        }
                    }
                }
            }

            // For `is_match` (`slots_per_thread == 0`), any match ends immediately.
            if matched && slots_per_thread == 0 {
                return Ok(true);
            }

            core::mem::swap(&mut vm.curr, &mut vm.next);

            // Once we have a match and no higher-priority threads remain, we are done.
            if matched && vm.curr.states.is_empty() {
                break;
            }

            if next_char_info.is_none() {
                break;
            }
            pos = next_pos;
        }

        Ok(matched)
    }

    /// Anchored full-string match (`0..text.len()`): seeds a single start thread at byte 0 and
    /// accepts `Inst::Match` only at `pos == text.len()`.
    pub(crate) fn match_full<S: Allocator>(
        &self,
        text: &str,
        vm: &mut PikeVmScratch<S>,
        remaining_steps: &mut usize,
        max_steps: usize,
    ) -> Result<bool, RegexError> {
        vm.reset_search();
        for slot in vm.work_slots.as_mut_slice() {
            *slot = None;
        }
        self.epsilon_closure(
            self.start,
            text,
            0,
            &mut vm.curr,
            &mut vm.work_slots,
            &mut vm.eps_stack,
            remaining_steps,
            max_steps,
        )?;

        let mut pos = 0usize;
        let mut matched = false;

        loop {
            charge_step(remaining_steps, max_steps, pos)?;

            let next_char_info = text.get(pos..).and_then(|s| s.chars().next());
            let next_pos = match next_char_info {
                Some(ch) => pos.saturating_add(ch.len_utf8()),
                None => pos,
            };

            vm.next.clear_for_step();

            let curr_count = vm.curr.states.len();
            let slots_per_thread = vm.curr.slots_per_thread;

            for thread_idx in 0..curr_count {
                charge_step(remaining_steps, max_steps, pos)?;
                let Some(state_id) = vm.curr.states.get(thread_idx).copied() else {
                    break;
                };
                let Some(inst) = self.state(state_id) else {
                    continue;
                };
                match inst {
                    Inst::Match => {
                        if next_char_info.is_none() {
                            matched = true;
                            if slots_per_thread > 0 {
                                copy_thread_slots(
                                    vm.best_slots.as_mut_slice(),
                                    vm.curr.slots.as_slice(),
                                    thread_idx,
                                    slots_per_thread,
                                );
                            }
                            break;
                        }
                    }
                    Inst::Char { ch: expected, case_insensitive, next } => {
                        if next_char_info.is_some_and(|actual| {
                            char_matches(expected, actual, case_insensitive)
                        }) {
                            copy_thread_slots(
                                vm.work_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                            self.epsilon_closure(
                                next,
                                text,
                                next_pos,
                                &mut vm.next,
                                &mut vm.work_slots,
                                &mut vm.eps_stack,
                                remaining_steps,
                                max_steps,
                            )?;
                        }
                    }
                    Inst::AnyChar { dot_all, next } => {
                        if next_char_info.is_some_and(|actual| dot_all || actual != '\n') {
                            copy_thread_slots(
                                vm.work_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                            self.epsilon_closure(
                                next,
                                text,
                                next_pos,
                                &mut vm.next,
                                &mut vm.work_slots,
                                &mut vm.eps_stack,
                                remaining_steps,
                                max_steps,
                            )?;
                        }
                    }
                    Inst::Class { range_start, range_len, negated, next } => {
                        if next_char_info.is_some_and(|actual| {
                            self.class_matches(range_start, range_len, negated, actual)
                        }) {
                            copy_thread_slots(
                                vm.work_slots.as_mut_slice(),
                                vm.curr.slots.as_slice(),
                                thread_idx,
                                slots_per_thread,
                            );
                            self.epsilon_closure(
                                next,
                                text,
                                next_pos,
                                &mut vm.next,
                                &mut vm.work_slots,
                                &mut vm.eps_stack,
                                remaining_steps,
                                max_steps,
                            )?;
                        }
                    }
                    Inst::Anchor { .. } | Inst::Split { .. } | Inst::Save { .. } => {}
                }
            }

            if next_char_info.is_none() {
                break;
            }
            core::mem::swap(&mut vm.curr, &mut vm.next);
            if vm.curr.states.is_empty() {
                break;
            }
            pos = next_pos;
        }

        Ok(matched)
    }

    #[inline]
    fn state(&self, id: StateId) -> Option<Inst> {
        let Ok(idx) = usize::try_from(id.0) else { return None };
        self.states.get(idx).copied()
    }

    fn class_matches(&self, range_start: u32, range_len: u32, negated: bool, ch: char) -> bool {
        let Ok(start) = usize::try_from(range_start) else {
            return negated;
        };
        let Ok(len) = usize::try_from(range_len) else {
            return negated;
        };
        let Some(end) = start.checked_add(len) else {
            return negated;
        };
        let slice = self.ranges.get(start..end).unwrap_or(&[]);
        let found = if slice.len() <= 8 {
            let mut hit = false;
            for r in slice {
                if ch < r.start {
                    break;
                }
                if ch <= r.end {
                    hit = true;
                    break;
                }
            }
            hit
        } else {
            slice
                .binary_search_by(|r| {
                    if ch < r.start {
                        Ordering::Greater
                    } else if ch > r.end {
                        Ordering::Less
                    } else {
                        Ordering::Equal
                    }
                })
                .is_ok()
        };
        found ^ negated
    }

    /// Iterative priority-preserving epsilon closure with O(1) `Save` undo trail.
    fn epsilon_closure<S: Allocator>(
        &self,
        start: StateId,
        text: &str,
        at_pos: usize,
        dest: &mut ThreadList<S>,
        work_slots: &mut [Option<usize>],
        eps_stack: &mut Vec<EpsFrame>,
        remaining_steps: &mut usize,
        max_steps: usize,
    ) -> Result<(), RegexError> {
        let erased = Erased::new(&dest.storage);
        with alloc = erased.handle() {
            eps_stack.clear();
            eps_stack.try_push(EpsFrame::Explore(start)).map_err(|r| RegexError::alloc(r.why))?;

            while let Some(frame) = eps_stack.pop() {
                match frame {
                    EpsFrame::RestoreSlot { slot, prev } => {
                        if let Some(cell) = work_slots.get_mut(slot) {
                            *cell = prev;
                        }
                    }
                    EpsFrame::Explore(state_id) => {
                        charge_step(remaining_steps, max_steps, at_pos)?;
                        let Ok(idx) = usize::try_from(state_id.0) else {
                            continue;
                        };
                        let Some(mark) = dest.visited.get_mut(idx) else {
                            continue;
                        };
                        if *mark == dest.epoch {
                            continue;
                        }
                        *mark = dest.epoch;

                        let Some(inst) = self.state(state_id) else {
                            continue;
                        };
                        match inst {
                            Inst::Split { primary, secondary } => {
                                // Push secondary first so primary is popped and explored first.
                                eps_stack
                                    .try_push(EpsFrame::Explore(secondary))
                                    .map_err(|r| RegexError::alloc(r.why))?;
                                eps_stack
                                    .try_push(EpsFrame::Explore(primary))
                                    .map_err(|r| RegexError::alloc(r.why))?;
                            }
                            Inst::Save { slot, next } => {
                                if let Ok(slot) = usize::try_from(slot) {
                                    if let Some(cell) = work_slots.get_mut(slot) {
                                        let prev = cell.replace(at_pos);
                                        eps_stack
                                            .try_push(EpsFrame::RestoreSlot { slot, prev })
                                            .map_err(|r| RegexError::alloc(r.why))?;
                                    }
                                }
                                eps_stack
                                    .try_push(EpsFrame::Explore(next))
                                    .map_err(|r| RegexError::alloc(r.why))?;
                            }
                            Inst::Anchor { kind, next } => {
                                if anchor_matches(kind, text, at_pos) {
                                    eps_stack
                                        .try_push(EpsFrame::Explore(next))
                                        .map_err(|r| RegexError::alloc(r.why))?;
                                }
                            }
                            Inst::Char { .. }
                            | Inst::AnyChar { .. }
                            | Inst::Class { .. }
                            | Inst::Match => {
                                dest.states
                                    .try_push(state_id)
                                    .map_err(|r| RegexError::alloc(r.why))?;
                                if !work_slots.is_empty() {
                                    dest.slots
                                        .try_extend_from_slice(work_slots)
                                        .map_err(RegexError::alloc)?;
                                }
                            }
                        }
                    }
                }
            }
            Ok(())
        }
    }
}

#[derive(Clone, Copy)]
enum EpsFrame {
    Explore(StateId),
    RestoreSlot { slot: usize, prev: Option<usize> },
}

struct ThreadList<S: Allocator> {
    storage: S,
    states: Vec<StateId>,
    slots: Vec<Option<usize>>,
    visited: Vec<u32>,
    epoch: u32,
    slots_per_thread: usize,
}

impl<S: Allocator> Drop for ThreadList<S> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.states, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.slots, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.visited, Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<S: Allocator> ThreadList<S> {
    fn new(num_states: usize, slots_per_thread: usize, alloc: S) -> Result<Self, RegexError>
    where
        S: Copy,
    {
        let mut list = Self {
            storage: alloc,
            states: Vec::new(),
            slots: Vec::new(),
            visited: Vec::new(),
            epoch: 1,
            slots_per_thread,
        };
        try_fill_vec(&mut list.visited, num_states, 0u32, alloc)?;
        Ok(list)
    }

    fn clear_for_step(&mut self) {
        self.states.clear();
        self.slots.clear();
        if self.epoch == u32::MAX {
            for v in self.visited.as_mut_slice() {
                *v = 0;
            }
            self.epoch = 1;
        } else {
            self.epoch = self.epoch.saturating_add(1);
        }
    }
}

// A single arithmetic progression per state compresses long failed scans
// (including periodic patterns). Only offsets actually visited are recorded.
// Irregular gaps evict earlier runs instead of growing scratch with the input.
#[derive(Clone, Copy)]
struct FailedRun {
    first: usize,
    last: usize,
    stride: usize,
}

impl FailedRun {
    const EMPTY: Self = Self { first: usize::MAX, last: 0, stride: 0 };

    fn contains(&self, pos: usize) -> bool {
        pos >= self.first && pos <= self.last
            && (self.stride == 0 || (pos - self.first) % self.stride == 0)
    }

    fn record(&mut self, pos: usize) {
        if self.first > self.last {
            self.first = pos;
            self.last = pos;
        } else if pos > self.last {
            let gap = pos - self.last;
            if gap != self.stride {
                self.first = self.last;
                self.stride = gap;
            }
            self.last = pos;
        }
    }
}

/// Reusable scratch buffers for PikeVM execution (allocated once per search / `find_all` call).
pub(crate) struct PikeVmScratch<S: Allocator> {
    storage: S,
    curr: ThreadList<S>,
    next: ThreadList<S>,
    work_slots: Vec<Option<usize>>,
    best_slots: Vec<Option<usize>>,
    eps_stack: Vec<EpsFrame>,
    failed: Vec<FailedRun>,
}

impl<S: Allocator> Drop for PikeVmScratch<S> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.work_slots, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.best_slots, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.eps_stack, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.failed, Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<S: Allocator> PikeVmScratch<S> {
    pub(crate) fn new(
        num_states: usize,
        slots_per_thread: usize,
        alloc: S,
    ) -> Result<Self, RegexError>
    where
        S: Copy,
    {
        let curr = ThreadList::new(num_states, slots_per_thread, alloc)?;
        let next = ThreadList::new(num_states, slots_per_thread, alloc)?;
        let mut vm = Self {
            storage: alloc,
            curr,
            next,
            work_slots: Vec::new(),
            best_slots: Vec::new(),
            eps_stack: Vec::new(),
            failed: Vec::new(),
        };
        try_fill_vec(&mut vm.work_slots, slots_per_thread, None, alloc)?;
        try_fill_vec(&mut vm.best_slots, slots_per_thread, None, alloc)?;
        Ok(vm)
    }

    pub(crate) fn for_scan(
        num_states: usize,
        slots_per_thread: usize,
        alloc: S,
    ) -> Result<Self, RegexError>
    where
        S: Copy,
    {
        let mut vm = Self::new(num_states, slots_per_thread, alloc)?;
        try_fill_vec(&mut vm.failed, num_states, FailedRun::EMPTY, alloc)?;
        Ok(vm)
    }

    fn reset_search(&mut self) {
        self.curr.clear_for_step();
        self.next.clear_for_step();
        for slot in self.best_slots.as_mut_slice() {
            *slot = None;
        }
    }

    #[inline]
    pub(crate) fn match_zero(&self) -> Option<Match> {
        let start = self.best_slots.first().copied().flatten()?;
        let end = self.best_slots.get(1).copied().flatten()?;
        Some(Match { start, end })
    }

    #[inline]
    pub(crate) fn best_slots(&self) -> &[Option<usize>] {
        self.best_slots.as_slice()
    }

    pub(crate) fn extract_groups(
        &self,
        num_groups: usize,
        alloc: S,
    ) -> Result<super::Captures<S>, RegexError> {
        let mut captures = super::Captures { storage: alloc, groups: Vec::new() };
        let erased = Erased::new(&captures.storage);
        with alloc = erased.handle() {
            captures.groups.try_reserve_exact(num_groups.min(crate::INITIAL_ITEMS))
                .map_err(RegexError::alloc)?;
            for g in 0..num_groups {
                let base = g.checked_mul(2);
                let entry = match (
                    base.and_then(|i| self.best_slots.get(i)).copied().flatten(),
                    base.and_then(|i| i.checked_add(1))
                        .and_then(|i| self.best_slots.get(i))
                        .copied()
                        .flatten(),
                ) {
                    (Some(start), Some(end)) => Some(Match { start, end }),
                    (None, None | Some(_)) | (Some(_), None) => None,
                };
                captures.groups.try_push(entry).map_err(|r| RegexError::alloc(r.why))?;
            }
        }
        Ok(captures)
    }
}

#[derive(Clone, Copy)]
enum CompileFrame {
    Emit {
        node: NodeId,
        next: StateId,
    },
    CaptureStart {
        slot_start: u32,
    },
    ConcatStep {
        children_start: u32,
        remaining: u32,
    },
    AltFinish {
        count: u32,
    },
    RepeatOptWrap {
        inner: NodeId,
        remaining_opt: u32,
        exit: StateId,
        greedy: bool,
        remaining_min: u32,
    },
    RepeatReqStep {
        inner: NodeId,
        remaining_min: u32,
    },
    RepeatLoopFinish {
        split: StateId,
        exit: StateId,
        greedy: bool,
        inner: NodeId,
        remaining_min: u32,
        return_split: bool,
    },
}

/// Compile a parsed [`Ast`] into a Thompson [`Nfa`] iteratively (zero recursion).
pub(crate) fn compile_ast<A: Allocator + Copy>(
    ast: &mut Ast<A>,
    mut limits: RegexLimits,
    storage: A,
    plant: RegexPlant,
) -> Result<Nfa<A>, RegexError> using alloc: Alloc<'_> {
    // Each list admits at most one thread per state. Bound the product
    // before expanding repeats, even for captures hidden inside {0}.
    let slots_per_thread = ast.num_groups.saturating_mul(2).max(1);
    limits.most_states = limits.most_states
        .min(crate::MAX_STATES)
        .min(crate::MAX_THREAD_SLOTS / slots_per_thread);
    let mut states = LinearGuard::new(Vec::<Inst>::new(), move |v| v.drop_with_fn(&storage, drop));
    let mut frames = LinearGuard::new(Vec::<CompileFrame>::new(), move |v| v.drop_with_fn(&storage, drop));
    let mut results = LinearGuard::new(Vec::<StateId>::new(), move |v| v.drop_with_fn(&storage, drop));
    let invalid = RegexError::new(0, RegexErrorKind::InvalidQuantifier);
    let mut plan = LinearGuard::new(Vec::<NodePlan>::new(), move |v| v.drop_with_fn(&storage, drop));
    plan_nodes(ast, &mut plan, plant)?;
    let root = index_of(ast.root.0, invalid)?;
    let size = plan.get(root).ok_or(invalid)?.states.checked_add(3);
    if size.map_or(true, |n| n > limits.most_states || u32::try_from(n).is_err()) {
        return Err(RegexError::new(0, RegexErrorKind::TooManyStates { limit: limits.most_states }));
    }

    let match_state = push_state(&mut states, Inst::Match, limits.most_states)?;
    let save_end =
        push_state(&mut states, Inst::Save { slot: 1, next: match_state }, limits.most_states)?;

    frames
        .try_push(CompileFrame::Emit { node: ast.root, next: save_end })
        .map_err(|r| RegexError::alloc(r.why))?;

    while let Some(frame) = frames.pop() {
        match frame {
            CompileFrame::Emit { node, next } => {
                let ast_node = node_at(&ast.nodes, node).ok_or(invalid)?;
                match ast_node {
                    Node::Empty => {
                        results.try_push(next).map_err(|r| RegexError::alloc(r.why))?;
                    }
                    Node::Literal { ch, case_insensitive } => {
                        let s = push_state(
                            &mut states,
                            Inst::Char { ch, case_insensitive, next },
                            limits.most_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexError::alloc(r.why))?;
                    }
                    Node::AnyChar { dot_all } => {
                        let s = push_state(
                            &mut states,
                            Inst::AnyChar { dot_all, next },
                            limits.most_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexError::alloc(r.why))?;
                    }
                    Node::Class { range_start, range_len, negated } => {
                        let s = push_state(
                            &mut states,
                            Inst::Class { range_start, range_len, negated, next },
                            limits.most_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexError::alloc(r.why))?;
                    }
                    Node::Anchor(kind) => {
                        let s = push_state(
                            &mut states,
                            Inst::Anchor { kind, next },
                            limits.most_states,
                        )?;
                        results.try_push(s).map_err(|r| RegexError::alloc(r.why))?;
                    }
                    Node::Capture { group, inner } => {
                        let slot_start = group.checked_mul(2).ok_or_else(|| {
                            RegexError::new(
                                0,
                                RegexErrorKind::TooManyCaptures { limit: limits.most_captures },
                            )
                        })?;
                        let slot_end = slot_start.checked_add(1).ok_or_else(|| {
                            RegexError::new(
                                0,
                                RegexErrorKind::TooManyCaptures { limit: limits.most_captures },
                            )
                        })?;
                        let s_end = push_state(
                            &mut states,
                            Inst::Save { slot: slot_end, next },
                            limits.most_states,
                        )?;
                        frames
                            .try_push(CompileFrame::CaptureStart { slot_start })
                            .map_err(|r| RegexError::alloc(r.why))?;
                        frames
                            .try_push(CompileFrame::Emit { node: inner, next: s_end })
                            .map_err(|r| RegexError::alloc(r.why))?;
                    }
                    Node::Concat { children_start, children_len } => {
                        if children_len == 0 {
                            results.try_push(next).map_err(|r| RegexError::alloc(r.why))?;
                        } else {
                            let last_idx = children_len.saturating_sub(1);
                            let last_child = child_at(&ast.children, children_start, last_idx)?;
                            if last_idx > 0 {
                                frames
                                    .try_push(CompileFrame::ConcatStep {
                                        children_start,
                                        remaining: last_idx,
                                    })
                                    .map_err(|r| RegexError::alloc(r.why))?;
                            }
                            frames
                                .try_push(CompileFrame::Emit { node: last_child, next })
                                .map_err(|r| RegexError::alloc(r.why))?;
                        }
                    }
                    Node::Alt { children_start, children_len } => {
                        if children_len == 0 {
                            results.try_push(next).map_err(|r| RegexError::alloc(r.why))?;
                        } else if children_len == 1 {
                            let child = child_at(&ast.children, children_start, 0)?;
                            frames
                                .try_push(CompileFrame::Emit { node: child, next })
                                .map_err(|r| RegexError::alloc(r.why))?;
                        } else {
                            frames
                                .try_push(CompileFrame::AltFinish { count: children_len })
                                .map_err(|r| RegexError::alloc(r.why))?;
                            // Push in reverse order so branch 0 is compiled first and branch k-1 last.
                            for idx in (0..children_len).rev() {
                                let child = child_at(&ast.children, children_start, idx)?;
                                frames
                                    .try_push(CompileFrame::Emit { node: child, next })
                                    .map_err(|r| RegexError::alloc(r.why))?;
                            }
                        }
                    }
                    Node::Repeat { inner, min, max, greedy } => {
                        let effective_greedy =
                            if plant == RegexPlant::InvertGreediness { !greedy } else { greedy };
                        match max {
                            None => {
                                let split = push_state(
                                    &mut states,
                                    Inst::Split { primary: next, secondary: next },
                                    limits.most_states,
                                )?;
                                let (remaining_min, return_split) = if min == 0 {
                                    (0, true)
                                } else {
                                    (min.saturating_sub(1), false)
                                };
                                frames
                                    .try_push(CompileFrame::RepeatLoopFinish {
                                        split,
                                        exit: next,
                                        greedy: effective_greedy,
                                        inner,
                                        remaining_min,
                                        return_split,
                                    })
                                    .map_err(|r| RegexError::alloc(r.why))?;
                                frames
                                    .try_push(CompileFrame::Emit { node: inner, next: split })
                                    .map_err(|r| RegexError::alloc(r.why))?;
                            }
                            Some(max_val) => {
                                let opt = max_val.saturating_sub(min);
                                if opt > 0 {
                                    frames
                                        .try_push(CompileFrame::RepeatOptWrap {
                                            inner,
                                            remaining_opt: opt.saturating_sub(1),
                                            exit: next,
                                            greedy: effective_greedy,
                                            remaining_min: min,
                                        })
                                        .map_err(|r| RegexError::alloc(r.why))?;
                                    frames
                                        .try_push(CompileFrame::Emit { node: inner, next })
                                        .map_err(|r| RegexError::alloc(r.why))?;
                                } else if min > 0 {
                                    frames
                                        .try_push(CompileFrame::RepeatReqStep {
                                            inner,
                                            remaining_min: min.saturating_sub(1),
                                        })
                                        .map_err(|r| RegexError::alloc(r.why))?;
                                    frames
                                        .try_push(CompileFrame::Emit { node: inner, next })
                                        .map_err(|r| RegexError::alloc(r.why))?;
                                } else {
                                    results
                                        .try_push(next)
                                        .map_err(|r| RegexError::alloc(r.why))?;
                                }
                            }
                        }
                    }
                }
            }
            CompileFrame::CaptureStart { slot_start } => {
                let inner_entry = results.pop().ok_or(invalid)?;
                let s_start = push_state(
                    &mut states,
                    Inst::Save { slot: slot_start, next: inner_entry },
                    limits.most_states,
                )?;
                results.try_push(s_start).map_err(|r| RegexError::alloc(r.why))?;
            }
            CompileFrame::ConcatStep { children_start, remaining } => {
                let tail_entry = results.pop().ok_or(invalid)?;
                let prev_idx = remaining.saturating_sub(1);
                let prev_child = child_at(&ast.children, children_start, prev_idx)?;
                if prev_idx > 0 {
                    frames
                        .try_push(CompileFrame::ConcatStep { children_start, remaining: prev_idx })
                        .map_err(|r| RegexError::alloc(r.why))?;
                }
                frames
                    .try_push(CompileFrame::Emit { node: prev_child, next: tail_entry })
                    .map_err(|r| RegexError::alloc(r.why))?;
            }
            CompileFrame::AltFinish { count } => {
                let mut tail = results.pop().ok_or(invalid)?;
                for _ in 1..count {
                    let head = results.pop().ok_or(invalid)?;
                    tail = push_state(
                        &mut states,
                        Inst::Split { primary: head, secondary: tail },
                        limits.most_states,
                    )?;
                }
                results.try_push(tail).map_err(|r| RegexError::alloc(r.why))?;
            }
            CompileFrame::RepeatOptWrap {
                inner,
                remaining_opt,
                exit,
                greedy,
                remaining_min,
            } => {
                let copy_entry = results.pop().ok_or(invalid)?;
                let (primary, secondary) =
                    if greedy { (copy_entry, exit) } else { (exit, copy_entry) };
                let split = push_state(
                    &mut states,
                    Inst::Split { primary, secondary },
                    limits.most_states,
                )?;
                if remaining_opt > 0 {
                    frames
                        .try_push(CompileFrame::RepeatOptWrap {
                            inner,
                            remaining_opt: remaining_opt.saturating_sub(1),
                            exit,
                            greedy,
                            remaining_min,
                        })
                        .map_err(|r| RegexError::alloc(r.why))?;
                    frames
                        .try_push(CompileFrame::Emit { node: inner, next: split })
                        .map_err(|r| RegexError::alloc(r.why))?;
                } else if remaining_min > 0 {
                    frames
                        .try_push(CompileFrame::RepeatReqStep {
                            inner,
                            remaining_min: remaining_min.saturating_sub(1),
                        })
                        .map_err(|r| RegexError::alloc(r.why))?;
                    frames
                        .try_push(CompileFrame::Emit { node: inner, next: split })
                        .map_err(|r| RegexError::alloc(r.why))?;
                } else {
                    results.try_push(split).map_err(|r| RegexError::alloc(r.why))?;
                }
            }
            CompileFrame::RepeatReqStep { inner, remaining_min } => {
                let tail_entry = results.pop().ok_or(invalid)?;
                if remaining_min > 0 {
                    frames
                        .try_push(CompileFrame::RepeatReqStep {
                            inner,
                            remaining_min: remaining_min.saturating_sub(1),
                        })
                        .map_err(|r| RegexError::alloc(r.why))?;
                    frames
                        .try_push(CompileFrame::Emit { node: inner, next: tail_entry })
                        .map_err(|r| RegexError::alloc(r.why))?;
                } else {
                    results.try_push(tail_entry).map_err(|r| RegexError::alloc(r.why))?;
                }
            }
            CompileFrame::RepeatLoopFinish {
                split,
                exit,
                greedy,
                inner,
                remaining_min,
                return_split,
            } => {
                let inner_entry = results.pop().ok_or(invalid)?;
                let (primary, secondary) =
                    if greedy { (inner_entry, exit) } else { (exit, inner_entry) };
                let invalid_split = RegexError::new(
                    0,
                    RegexErrorKind::TooManyStates { limit: limits.most_states },
                );
                let idx = index_of(split.0, invalid_split)?;
                let slot = states.get_mut(idx).ok_or(invalid_split)?;
                *slot = Inst::Split { primary, secondary };
                // A greedy star whose body can match empty needs a distinct entry.
                // Otherwise the visited mark on the loop suppresses the first empty
                // iteration, losing its captures and priority over later alternatives.
                let entry = index_of(inner_entry.0, invalid_split)?;
                let loop_entry = if !return_split {
                    inner_entry
                } else if greedy
                    && inner_entry != split
                    && matches!(
                        states.get(entry),
                        Some(Inst::Save { .. } | Inst::Anchor { .. } | Inst::Split { .. })
                    )
                    && plan.get(index_of(inner.0, invalid)?).ok_or(invalid)?.nullable
                {
                    push_state(&mut states, Inst::Split { primary, secondary }, limits.most_states)?
                } else {
                    split
                };
                if remaining_min > 0 {
                    frames
                        .try_push(CompileFrame::RepeatReqStep {
                            inner,
                            remaining_min: remaining_min.saturating_sub(1),
                        })
                        .map_err(|r| RegexError::alloc(r.why))?;
                    frames
                        .try_push(CompileFrame::Emit { node: inner, next: loop_entry })
                        .map_err(|r| RegexError::alloc(r.why))?;
                } else {
                    results.try_push(loop_entry).map_err(|r| RegexError::alloc(r.why))?;
                }
            }
        }
    }

    let root_entry = results.pop().ok_or(invalid)?;
    let start =
        push_state(&mut states, Inst::Save { slot: 0, next: root_entry }, limits.most_states)?;

    drop(plan);
    drop(results);
    drop(frames);
    Ok(Nfa {
        storage,
        ranges: Vec::try_from_slice(ast.ranges.as_slice()).map_err(RegexError::alloc)?,
        states: LinearGuard::dismiss(states),
        start,
        num_groups: ast.num_groups,
    })
}

#[derive(Clone, Copy)]
struct NodePlan {
    states: usize,
    nullable: bool,
}

// Children precede parents and each child list belongs to exactly one node.
// Compact zero-state concatenands and identity repeats before making any copies.
// Saturation defers overflow to the root: a parent {0} can discard a huge body.
fn plan_nodes<A: Allocator>(
    ast: &mut Ast<A>,
    plan: &mut Vec<NodePlan>,
    plant: RegexPlant,
) -> Result<(), RegexError> using alloc: Alloc<'_> {
    let invalid = RegexError::new(0, RegexErrorKind::InvalidQuantifier);
    plan.try_reserve_exact(ast.nodes.len().min(crate::INITIAL_ITEMS)).map_err(RegexError::alloc)?;
    for index in 0..ast.nodes.len() {
        let node = *ast.nodes.get(index).ok_or(invalid)?;
        let child = |id: NodeId| {
            let i = index_of(id.0, invalid)?;
            plan.get(i).copied().ok_or(invalid)
        };
        let mut simplified = node;
        let (states, nullable) = match node {
            Node::Empty => (0, true),
            Node::Anchor(_) => (1, true),
            Node::Literal { .. } | Node::AnyChar { .. } | Node::Class { .. } => (1, false),
            Node::Capture { inner, .. } => {
                let body = child(inner)?;
                (body.states.saturating_add(2), body.nullable)
            }
            Node::Repeat { inner, min, max, greedy } => {
                let body = child(inner)?;
                let least = index_of(min, invalid)?;
                let (copies, splits) = match max {
                    Some(bound) => {
                        let count = index_of(bound, invalid)?;
                        (count, count.checked_sub(least).ok_or(invalid)?)
                    }
                    None => {
                        let greedy = greedy != (plant == RegexPlant::InvertGreediness);
                        let extra = greedy && min == 0 && body.nullable && body.states != 0;
                        (least.max(1), if extra { 2 } else { 1 })
                    }
                };
                if body.states == 0 {
                    // Retain the optional splits, but never walk a required
                    // prefix that emits no instructions, even for {huge,}.
                    simplified = Node::Repeat {
                        inner,
                        min: 0,
                        max: max.map(|bound| bound.saturating_sub(min)),
                        greedy,
                    };
                } else if copies == 1 && splits == 0 {
                    simplified = node_at(&ast.nodes, inner).ok_or(invalid)?;
                }
                (body.states.saturating_mul(copies).saturating_add(splits), min == 0 || body.nullable)
            }
            Node::Concat { children_start, children_len }
            | Node::Alt { children_start, children_len } => {
                let start = index_of(children_start, invalid)?;
                let len = index_of(children_len, invalid)?;
                let end = start.checked_add(len).ok_or(invalid)?;
                let ids = ast.children.get_mut(start..end).ok_or(invalid)?;
                let concat = matches!(node, Node::Concat { .. });
                let mut nullable = concat;
                let mut states = if concat { 0 } else { len.saturating_sub(1) };
                let mut kept = 0usize;
                for i in 0..len {
                    let id = *ids.get(i).ok_or(invalid)?;
                    let item = child(id)?;
                    states = states.saturating_add(item.states);
                    if item.nullable != concat {
                        nullable = item.nullable;
                    }
                    if concat && item.states != 0 {
                        *ids.get_mut(kept).ok_or(invalid)? = id;
                        kept += 1;
                    }
                }
                if concat {
                    simplified = if kept == 1 {
                        node_at(&ast.nodes, *ids.first().ok_or(invalid)?).ok_or(invalid)?
                    } else {
                        let Ok(children_len) = u32::try_from(kept) else { return Err(invalid) };
                        Node::Concat { children_start, children_len }
                    };
                }
                (states, nullable)
            }
        };
        *ast.nodes.get_mut(index).ok_or(invalid)? = if states == 0 { Node::Empty } else { simplified };
        plan.try_push(NodePlan { states, nullable }).map_err(|r| RegexError::alloc(r.why))?;
    }
    Ok(())
}

fn push_state(
    states: &mut Vec<Inst>,
    inst: Inst,
    limit: usize,
) -> Result<StateId, RegexError> using alloc: Alloc<'_> {
    if states.len() >= limit {
        return Err(RegexError::new(0, RegexErrorKind::TooManyStates { limit }));
    }
    let Ok(id) = u32::try_from(states.len()) else {
        return Err(RegexError::new(0, RegexErrorKind::TooManyStates { limit }));
    };
    states.try_push(inst).map_err(|r| RegexError::alloc(r.why))?;
    Ok(StateId(id))
}

#[inline]
fn index_of(value: u32, error: RegexError) -> Result<usize, RegexError> {
    let Ok(index) = usize::try_from(value) else { return Err(error) };
    Ok(index)
}

#[inline]
fn node_at(nodes: &[Node], id: NodeId) -> Option<Node> {
    let Ok(idx) = usize::try_from(id.0) else { return None };
    nodes.get(idx).copied()
}

#[inline]
fn child_at(children: &[NodeId], start: u32, offset: u32) -> Result<NodeId, RegexError> {
    let invalid = RegexError::new(0, RegexErrorKind::InvalidQuantifier);
    let sum = start.checked_add(offset).ok_or(invalid)?;
    let idx = index_of(sum, invalid)?;
    children.get(idx).copied().ok_or(invalid)
}

#[inline]
fn charge_step(
    remaining_steps: &mut usize,
    max_steps: usize,
    offset: usize,
) -> Result<(), RegexError> {
    if *remaining_steps == 0 {
        return Err(RegexError::new(
            offset,
            RegexErrorKind::StepLimitExceeded { steps: max_steps, limit: max_steps },
        ));
    }
    *remaining_steps = remaining_steps.saturating_sub(1);
    Ok(())
}

#[inline]
fn char_matches(expected: char, actual: char, case_insensitive: bool) -> bool {
    if case_insensitive {
        expected.eq_ignore_ascii_case(&actual)
    } else {
        expected == actual
    }
}

#[inline]
fn is_word_byte(b: u8) -> bool {
    let letter = (b | 0x20).wrapping_sub(b'a') < 26;
    let digit = b.wrapping_sub(b'0') < 10;
    letter | digit | (b == b'_')
}

#[inline]
fn anchor_matches(kind: AnchorKind, text: &str, pos: usize) -> bool {
    let bytes = text.as_bytes();
    match kind {
        AnchorKind::StartText => pos == 0,
        AnchorKind::EndText => pos == bytes.len(),
        AnchorKind::StartLine => {
            pos == 0 || pos.checked_sub(1).and_then(|i| bytes.get(i)).copied() == Some(b'\n')
        }
        AnchorKind::EndLine => pos == bytes.len() || bytes.get(pos).copied() == Some(b'\n'),
        AnchorKind::WordBoundary => {
            let prev = pos
                .checked_sub(1)
                .and_then(|i| bytes.get(i))
                .copied()
                .is_some_and(is_word_byte);
            let next = bytes.get(pos).copied().is_some_and(is_word_byte);
            prev != next
        }
        AnchorKind::NonWordBoundary => {
            let prev = pos
                .checked_sub(1)
                .and_then(|i| bytes.get(i))
                .copied()
                .is_some_and(is_word_byte);
            let next = bytes.get(pos).copied().is_some_and(is_word_byte);
            prev == next
        }
    }
}

fn copy_thread_slots(
    dst: &mut [Option<usize>],
    src_flat: &[Option<usize>],
    thread_idx: usize,
    slots_per_thread: usize,
) {
    if slots_per_thread == 0 {
        return;
    }
    let Some(start) = thread_idx.checked_mul(slots_per_thread) else {
        return;
    };
    let Some(end) = start.checked_add(slots_per_thread) else {
        return;
    };
    let Some(src) = src_flat.get(start..end) else {
        return;
    };
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        *d = *s;
    }
}

fn try_fill_vec<T: Copy, A: Allocator>(
    out: &mut Vec<T>,
    len: usize,
    value: T,
    storage: A,
) -> Result<(), RegexError> {
    let erased = Erased::new(storage);
    with alloc = erased.handle() {
        out.try_reserve_exact(len.min(crate::INITIAL_ITEMS)).map_err(RegexError::alloc)?;
        for _ in 0..len {
            out.try_push(value).map_err(|r| RegexError::alloc(r.why))?;
        }
        Ok(())
    }
}

#[test]
fn word_byte_matches_ascii_for_all_bytes() {
    for byte in 0..=u8::MAX {
        assert_eq!(is_word_byte(byte), byte.is_ascii_alphanumeric() || byte == b'_');
    }
}
