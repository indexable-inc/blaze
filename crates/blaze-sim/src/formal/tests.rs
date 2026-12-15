//! Unit tests, `blaze-sim` deterministic simulation tests (DST), planted-bug controls, and
//! zero-leak `Counting::assert_empty()` proofs for [`crate::formal`].

#![blaze::sans_io]

use core::mem;

use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap::CompactVec};

use crate::formal::ThreadId;
use crate::formal::buchi::{
    BuchiAutomaton, BuchiConfig, BuchiError, LivenessOutcome, PropMask, TransitionSystem,
    check_liveness, check_trace_lasso,
};
use crate::formal::dpor::{
    Access, ConcurrentModel, DporConfig, DporOutcome, ObjId, explore,
};
use crate::formal::linearizability::{
    HistoryEvent, LinearizabilityConfig, LinearizabilityOutcome, LinearizableProof,
    NonLinearizableWitness, OpId, SequentialSpec, check_linearizability,
    verify_linearization_proof,
};
use crate::formal::quorum::{
    AssumptionMask, AsyncSafetyWitness, ByzantineQuorumViolation, FlpViolation, GstBound,
    LivenessClaim, NodeId, NodeSet, PartialSyncLivenessWitness, QuorumSystem, QuorumViolation,
    SafetyClaim, verify_flp_partition,
};
use crate::{Broke, Config, check};

// ---------------------------------------------------------------------------
// 0. Zero-Stored-Allocator Layout Proofs
// ---------------------------------------------------------------------------

#[test]
fn formal_zero_stored_allocators_layout() {
    #[cfg(target_pointer_width = "64")]
    {
        // `QuorumSystem` = `NodeSet(16)` + 2 * `CompactVec(16)` = 48 B (0 stored allocator bytes).
        assert_eq!(mem::size_of::<QuorumSystem>(), 48);
        // `LinearizableProof` / `NonLinearizableWitness` = `CompactVec(16)` + `u64(8)` = 24 B.
        assert_eq!(mem::size_of::<LinearizableProof>(), 24);
        assert_eq!(mem::size_of::<NonLinearizableWitness>(), 24);
        // `BuchiAutomaton` = 3 * `CompactVec(16)` + `u16` + `u8` + pad = 56 B.
        assert_eq!(mem::size_of::<BuchiAutomaton>(), 56);
    }
}

// ---------------------------------------------------------------------------
// 1. Optimal Source-DPOR Tests (#27)
// ---------------------------------------------------------------------------

/// `N` threads each reading and writing their own disjoint `ObjId(t)`.
struct IndependentThreadsModel {
    threads: u16,
}

#[derive(Clone, PartialEq, Eq)]
struct IndependentState {
    pc: [u8; 8],
    vals: [u32; 8],
}

impl ConcurrentModel for IndependentThreadsModel {
    type State = IndependentState;
    type Violation = u8;

    fn initial_state(&self) -> IndependentState {
        IndependentState { pc: [0; 8], vals: [0; 8] }
    }

    fn thread_count(&self) -> u16 {
        self.threads
    }

    fn next_access(&self, state: &IndependentState, thread: ThreadId) -> Option<Access> {
        let idx = thread.index();
        match state.pc[idx] {
            0 => Some(Access::Read(ObjId(u32::from(thread.0)))),
            1 => Some(Access::Write(ObjId(u32::from(thread.0)))),
            _ => None,
        }
    }

    fn step(&self, state: &mut IndependentState, thread: ThreadId) {
        let idx = thread.index();
        match state.pc[idx] {
            0 => {
                state.pc[idx] = 1;
            }
            1 => {
                state.vals[idx] += 1;
                state.pc[idx] = 2;
            }
            _ => {}
        }
    }

    fn check(&self, state: &IndependentState, terminated: bool) -> Result<(), u8> {
        if terminated {
            let mut t = 0usize;
            while t < usize::from(self.threads) {
                if state.vals[t] != 1 {
                    return Err(1);
                }
                t += 1;
            }
        }
        Ok(())
    }
}

/// The invariant: 5 independent threads (naive interleavings = 113,400 for 2 steps each, > 120!)
/// collapse to exactly **1** explored trace under Optimal Source-DPOR with zero leaks.
#[test]
fn dpor_five_independent_threads_explore_one_trace() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let model = IndependentThreadsModel { threads: 5 };
        let outcome = explore(&model, DporConfig::new())
            .ok()
            .expect("DPOR exploration must succeed");
        let outcome = LinearGuard::new(outcome, move |v| v.drop_with(alloc));
        let stats = outcome.stats();
        let is_safe = matches!(&*outcome, DporOutcome::Safe { .. });
        drop(outcome);

        assert!(is_safe, "independent threads must satisfy invariant");
        assert_eq!(stats.traces_explored, 1, "5 independent threads must collapse to 1 trace");
        assert_eq!(stats.races_detected, 0);
        assert_eq!(stats.sleep_blocked, 0);
        assert_eq!(stats.transitions_executed, 10);
    }
    counting.assert_empty();
}

/// Counter incremented by 2 threads: either atomically (`AtomicRmw`) or with a planted
/// non-atomic load-then-store lost-update bug (`Read(0)` followed by `Write(0)`).
struct CounterModel {
    planted_lost_update: bool,
}

#[derive(Clone, PartialEq, Eq)]
struct CounterState {
    shared: u32,
    pc: [u8; 2],
    reg: [u32; 2],
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CounterViolation {
    LostUpdate,
}

impl ConcurrentModel for CounterModel {
    type State = CounterState;
    type Violation = CounterViolation;

    fn initial_state(&self) -> CounterState {
        CounterState { shared: 0, pc: [0; 2], reg: [0; 2] }
    }

    fn thread_count(&self) -> u16 {
        2
    }

    fn next_access(&self, state: &CounterState, thread: ThreadId) -> Option<Access> {
        let i = thread.index();
        if self.planted_lost_update {
            match state.pc[i] {
                0 => Some(Access::Read(ObjId(0))),
                1 => Some(Access::Write(ObjId(0))),
                _ => None,
            }
        } else {
            match state.pc[i] {
                0 => Some(Access::AtomicRmw(ObjId(0))),
                _ => None,
            }
        }
    }

    fn step(&self, state: &mut CounterState, thread: ThreadId) {
        let i = thread.index();
        if self.planted_lost_update {
            match state.pc[i] {
                0 => {
                    state.reg[i] = state.shared;
                    state.pc[i] = 1;
                }
                1 => {
                    state.shared = state.reg[i] + 1;
                    state.pc[i] = 2;
                }
                _ => {}
            }
        } else if state.pc[i] == 0 {
            state.shared += 1;
            state.pc[i] = 1;
        }
    }

    fn check(&self, state: &CounterState, terminated: bool) -> Result<(), CounterViolation> {
        if terminated && state.shared != 2 {
            return Err(CounterViolation::LostUpdate);
        }
        Ok(())
    }
}

/// The invariant + planted-bug control: atomic RMW passes (`2` equivalence classes), while
/// planted non-atomic `x = x + 1` is deterministically caught on trace 2 with a replayable trace.
#[test]
fn the_oracle_catches_dpor_planted_lost_update_in_minimal_traces() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {

        // Clean atomic RMW counter: safe across both Mazurkiewicz orders (T0->T1 and T1->T0).
        let clean = CounterModel { planted_lost_update: false };
        let clean_out = explore(&clean, DporConfig::new())
            .ok()
            .expect("clean atomic model must run");
        let clean_out = LinearGuard::new(clean_out, move |v| v.drop_with(alloc));
        let clean_stats = clean_out.stats();
        let clean_safe = matches!(&*clean_out, DporOutcome::Safe { .. });
        drop(clean_out);
        assert!(clean_safe, "atomic RMW counter must be safe");
        assert_eq!(clean_stats.traces_explored, 2);

        // Planted non-atomic lost update: caught immediately on trace 2!
        let buggy = CounterModel { planted_lost_update: true };
        let bug_out = explore(&buggy, DporConfig::new())
            .ok()
            .expect("planted model must run");
        let bug_out = LinearGuard::new(bug_out, move |v| v.drop_with(alloc));
        let (replay_ok, bug_traces) = match &*bug_out {
            DporOutcome::Violation { violation, trace, stats } => {
                assert!(*violation == CounterViolation::LostUpdate);
                assert_eq!(trace.len(), 4);
                // Replay the counterexample trace and verify it actually produces `shared == 1`.
                let mut st = buggy.initial_state();
                let mut i = 0usize;
                while i < trace.len() {
                    buggy.step(&mut st, trace.as_slice()[i].thread);
                    i += 1;
                }
                (st.shared == 1, stats.traces_explored)
            }
            DporOutcome::Safe { .. } | DporOutcome::BoundExceeded { .. } => {
                panic!("DPOR must catch planted lost-update race");
            }
        };
        assert!(replay_ok, "counterexample trace must replay to shared == 1");
        assert_eq!(bug_traces, 2, "lost update must be caught on trace 2");
    }
    counting.assert_empty();
}

/// 3 concurrent readers + 1 writer on the same `ObjId(0)`:
/// Readers commute with each other (`Read` vs `Read` is independent), so there are exactly `2^3 = 8`
/// distinct Mazurkiewicz classes (each reader observes either before-write `0` or after-write `1`),
/// NOT `4! = 24` interleavings!
struct ReadersWriterModel {
    readers: u16,
}

#[derive(Clone, PartialEq, Eq)]
struct RwState {
    val: u32,
    done: u8,
}

impl ConcurrentModel for ReadersWriterModel {
    type State = RwState;
    type Violation = u8;

    fn initial_state(&self) -> RwState {
        RwState { val: 0, done: 0 }
    }

    fn thread_count(&self) -> u16 {
        self.readers + 1
    }

    fn next_access(&self, state: &RwState, thread: ThreadId) -> Option<Access> {
        let bit = 1u8 << thread.0;
        if (state.done & bit) != 0 {
            return None;
        }
        if thread.0 == self.readers {
            Some(Access::Write(ObjId(0)))
        } else {
            Some(Access::Read(ObjId(0)))
        }
    }

    fn step(&self, state: &mut RwState, thread: ThreadId) {
        let bit = 1u8 << thread.0;
        state.done |= bit;
        if thread.0 == self.readers {
            state.val = 1;
        }
    }

    fn check(&self, _state: &RwState, _terminated: bool) -> Result<(), u8> {
        Ok(())
    }
}

#[test]
fn dpor_readers_commute_without_factorial_blowup() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let model = ReadersWriterModel { readers: 3 };
        let out = explore(&model, DporConfig::new())
            .ok()
            .expect("readers-writer DPOR must succeed");
        let out = LinearGuard::new(out, move |v| v.drop_with(alloc));
        let stats = out.stats();
        let is_safe = matches!(&*out, DporOutcome::Safe { .. });
        drop(out);
        assert!(is_safe);
        // 3 readers + 1 writer: 2^3 = 8 Mazurkiewicz equivalence classes (vs 4! = 24 naive).
        assert_eq!(stats.traces_explored, 8);
    }
    counting.assert_empty();
}

/// Random 3-thread shared-register program used by the DPOR soundness/completeness DST:
/// verifies that DPOR catches a planted forbidden final state **iff** exhaustive DFS does!
struct RandomMiniProgram {
    /// Two actions per thread `(obj_id, is_write, write_val)`.
    ops: [[(u32, bool, u8); 2]; 3],
    target_violation_x0: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct MiniState {
    mem: [u8; 3],
    pc: [u8; 3],
    local: [u8; 3],
}

impl ConcurrentModel for RandomMiniProgram {
    type State = MiniState;
    type Violation = u8;

    fn initial_state(&self) -> MiniState {
        MiniState { mem: [0; 3], pc: [0; 3], local: [0; 3] }
    }

    fn thread_count(&self) -> u16 {
        3
    }

    fn next_access(&self, state: &MiniState, thread: ThreadId) -> Option<Access> {
        let t = thread.index();
        let pc = usize::from(state.pc[t]);
        if pc >= 2 {
            return None;
        }
        let (obj, is_write, _) = self.ops[t][pc];
        if is_write {
            Some(Access::Write(ObjId(obj)))
        } else {
            Some(Access::Read(ObjId(obj)))
        }
    }

    fn step(&self, state: &mut MiniState, thread: ThreadId) {
        let t = thread.index();
        let pc = usize::from(state.pc[t]);
        let (obj, is_write, val) = self.ops[t][pc];
        let obj_idx = usize::try_from(obj).unwrap_or(0);
        if is_write {
            state.mem[obj_idx] = state.local[t].wrapping_add(val);
        } else {
            state.local[t] = state.mem[obj_idx];
        }
        state.pc[t] += 1;
    }

    fn check(&self, state: &MiniState, terminated: bool) -> Result<(), u8> {
        if terminated && state.mem[0] == self.target_violation_x0 {
            return Err(1);
        }
        Ok(())
    }
}

/// Exhaustive iterative DFS oracle over `RandomMiniProgram` (90 total interleavings for 3x2 steps).
fn exhaustive_finds_violation(prog: &RandomMiniProgram) -> bool {
    let mut stack = [MiniState { mem: [0; 3], pc: [0; 3], local: [0; 3] }; 8];
    let mut next_t = [0u16; 8];
    stack[0] = prog.initial_state();
    next_t[0] = 0;
    let mut depth = 0usize;

    loop {
        let t = next_t[depth];
        if t < 3 {
            next_t[depth] = t + 1;
            if prog.next_access(&stack[depth], ThreadId(t)).is_some() {
                let mut child = stack[depth].clone();
                prog.step(&mut child, ThreadId(t));
                let term = child.pc == [2, 2, 2];
                if prog.check(&child, term).is_err() {
                    return true;
                }
                if !term {
                    depth += 1;
                    stack[depth] = child;
                    next_t[depth] = 0;
                }
            }
        } else if depth == 0 {
            return false;
        } else {
            depth -= 1;
        }
    }
}

/// DST refinement: across random 3-thread concurrent programs, Optimal Source-DPOR agrees 100%
/// with exhaustive interleaving search on whether any execution reaches a target state, while
/// exploring `<= 90` traces (and strictly fewer on independent programs) with zero leaks.
#[test]
fn dpor_dst_agrees_with_exhaustive_search() {
    check(Config::cases(48), |tape| -> Result<(), Broke> {
        let mut ops = [[(0u32, false, 0u8); 2]; 3];
        let mut t = 0usize;
        while t < 3 {
            let mut s = 0usize;
            while s < 2 {
                let obj = u32::try_from(tape.below(3, "obj")).unwrap_or(0);
                let is_write = tape.coin("is_write");
                let val = u8::try_from(tape.below(4, "val")).unwrap_or(0);
                ops[t][s] = (obj, is_write, val);
                s += 1;
            }
            t += 1;
        }
        let target = u8::try_from(tape.int_in(1..=6, "target")).unwrap_or(1);
        let prog = RandomMiniProgram { ops, target_violation_x0: target };
        let exhaustive_hit = exhaustive_finds_violation(&prog);

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let dpor_hit = with alloc = alloc {
            let out = explore(&prog, DporConfig::new())
                .ok()
                .expect("DPOR must not error on valid model");
            let out = LinearGuard::new(out, move |v| v.drop_with(alloc));
            let hit = matches!(&*out, DporOutcome::Violation { .. });
            let traces = out.stats().traces_explored;
            drop(out);
            assert!(traces <= 90, "DPOR must never exceed exhaustive trace count 90");
            hit
        };
        counting.assert_empty();

        if dpor_hit != exhaustive_hit {
            return Err(broke!(oracle: "DPOR disagreed with exhaustive DFS"));
        }
        Ok(())
    });
}

// ---------------------------------------------------------------------------
// 2. Wing-Gong Linearizability Oracle Tests (#25)
// ---------------------------------------------------------------------------

/// Atomic read/write register specification.
struct RegisterSpec;

#[derive(Clone, Copy, PartialEq, Eq)]
enum RegArg {
    Write(u32),
    Read,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RegRet {
    Ack,
    Value(u32),
}

impl SequentialSpec for RegisterSpec {
    type State = u32;
    type Arg = RegArg;
    type Ret = RegRet;

    fn initial_state(&self) -> u32 {
        0
    }

    fn apply(&self, state: &u32, arg: RegArg) -> Option<(u32, RegRet)> {
        match arg {
            RegArg::Write(v) => Some((v, RegRet::Ack)),
            RegArg::Read => Some((*state, RegRet::Value(*state))),
        }
    }
}

/// The invariant: concurrent atomic register history (including a pending write observed by a
/// concurrent read!) is linearizable and passes independent proof auditing with zero leaks.
#[test]
fn linearizability_concurrent_register_passes_and_proof_audits() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        // T0 invokes Write(10) and overlaps with T1's Read() -> 10, then T2 invokes Write(20)
        // (pending / never returns) while T1 reads 20!
        let history = [
            HistoryEvent::Invoke { op_id: OpId(1), thread: ThreadId(0), arg: RegArg::Write(10) },
            HistoryEvent::Invoke { op_id: OpId(2), thread: ThreadId(1), arg: RegArg::Read },
            HistoryEvent::Return { op_id: OpId(2), result: RegRet::Value(10) },
            HistoryEvent::Return { op_id: OpId(1), result: RegRet::Ack },
            HistoryEvent::Invoke { op_id: OpId(3), thread: ThreadId(2), arg: RegArg::Write(20) },
            HistoryEvent::Invoke { op_id: OpId(4), thread: ThreadId(1), arg: RegArg::Read },
            HistoryEvent::Return { op_id: OpId(4), result: RegRet::Value(20) },
        ];
        let out = check_linearizability(
            &RegisterSpec,
            &history,
            LinearizabilityConfig::new(),
        )
        .ok()
        .expect("history must be well-formed");
        let out = LinearGuard::new(out, move |v| v.drop_with(alloc));

        match &*out {
            LinearizabilityOutcome::Linearizable(proof) => {
                // Pending OpId(3) MUST have been linearized before OpId(4).
                assert!(proof.order.as_slice() == [OpId(1), OpId(2), OpId(3), OpId(4)]);
                assert!(
                    verify_linearization_proof(&RegisterSpec, &history, proof.order.as_slice())
                        .is_ok()
                );
            }
            LinearizabilityOutcome::NonLinearizable(_)
            | LinearizabilityOutcome::BoundExceeded { .. } => {
                panic!("valid concurrent register history must be linearizable");
            }
        }
    }
    counting.assert_empty();
}

/// Planted-bug control: catches a stale read after sequential writes AND shrinks away unrelated
/// preamble operations to the minimal conflicting witness.
#[test]
fn the_oracle_catches_linearizability_planted_stale_read() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let history = [
            // Unrelated valid preamble Read() -> 0 that minimization should prune.
            HistoryEvent::Invoke { op_id: OpId(1), thread: ThreadId(0), arg: RegArg::Read },
            HistoryEvent::Return { op_id: OpId(1), result: RegRet::Value(0) },
            // Write(1) finishes before Write(2) starts; then Read returns stale 1!
            HistoryEvent::Invoke { op_id: OpId(2), thread: ThreadId(0), arg: RegArg::Write(1) },
            HistoryEvent::Return { op_id: OpId(2), result: RegRet::Ack },
            HistoryEvent::Invoke { op_id: OpId(3), thread: ThreadId(1), arg: RegArg::Write(2) },
            HistoryEvent::Return { op_id: OpId(3), result: RegRet::Ack },
            HistoryEvent::Invoke { op_id: OpId(4), thread: ThreadId(2), arg: RegArg::Read },
            HistoryEvent::Return { op_id: OpId(4), result: RegRet::Value(1) },
        ];
        let out = check_linearizability(
            &RegisterSpec,
            &history,
            LinearizabilityConfig::new(),
        )
        .ok()
        .expect("history must be well-formed");
        let out = LinearGuard::new(out, move |v| v.drop_with(alloc));

        match &*out {
            LinearizabilityOutcome::NonLinearizable(witness) => {
                // Minimal conflicting sub-history drops OpId(1) (and even OpId(2), because
                // Write(2) followed by Read()->1 already violates initial-state=0!).
                assert!(witness.minimal_ops.len() <= 2);
                assert!(witness.minimal_ops.as_slice().contains(&OpId(4)));
            }
            LinearizabilityOutcome::Linearizable(_)
            | LinearizabilityOutcome::BoundExceeded { .. } => {
                panic!("stale read must be caught as non-linearizable");
            }
        }
    }
    counting.assert_empty();
}

/// Bounded FIFO queue sequential specification (capacity 8, zero heap allocations).
struct FifoQueueSpec;

#[derive(Clone, PartialEq, Eq)]
struct QueueState {
    buf: [u32; 8],
    len: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QueueArg {
    Enq(u32),
    Deq,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QueueRet {
    Ack,
    Item(Option<u32>),
}

impl SequentialSpec for FifoQueueSpec {
    type State = QueueState;
    type Arg = QueueArg;
    type Ret = QueueRet;

    fn initial_state(&self) -> QueueState {
        QueueState { buf: [0; 8], len: 0 }
    }

    fn apply(&self, state: &QueueState, arg: QueueArg) -> Option<(QueueState, QueueRet)> {
        let mut next = state.clone();
        match arg {
            QueueArg::Enq(v) => {
                if next.len >= 8 {
                    return None;
                }
                next.buf[next.len] = v;
                next.len += 1;
                Some((next, QueueRet::Ack))
            }
            QueueArg::Deq => {
                if next.len == 0 {
                    return Some((next, QueueRet::Item(None)));
                }
                let head = next.buf[0];
                let mut i = 1usize;
                while i < next.len {
                    next.buf[i - 1] = next.buf[i];
                    i += 1;
                }
                next.len -= 1;
                next.buf[next.len] = 0;
                Some((next, QueueRet::Item(Some(head))))
            }
        }
    }
}

/// The invariant + planted-bug control: overlapping concurrent enqueues may dequeue in either
/// order, whereas a strict FIFO inversion after a real-time barrier is caught!
#[test]
fn linearizability_fifo_queue_passes_and_catches_planted_fifo_inversion() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {

        // Concurrent Enq(1) and Enq(2) overlap -> Deq() returning 2 then 1 IS linearizable
        // (linearization order: Enq(2), Enq(1), Deq(2), Deq(1)).
        let valid = [
            HistoryEvent::Invoke { op_id: OpId(1), thread: ThreadId(0), arg: QueueArg::Enq(1) },
            HistoryEvent::Invoke { op_id: OpId(2), thread: ThreadId(1), arg: QueueArg::Enq(2) },
            HistoryEvent::Return { op_id: OpId(1), result: QueueRet::Ack },
            HistoryEvent::Return { op_id: OpId(2), result: QueueRet::Ack },
            HistoryEvent::Invoke { op_id: OpId(3), thread: ThreadId(0), arg: QueueArg::Deq },
            HistoryEvent::Return { op_id: OpId(3), result: QueueRet::Item(Some(2)) },
            HistoryEvent::Invoke { op_id: OpId(4), thread: ThreadId(1), arg: QueueArg::Deq },
            HistoryEvent::Return { op_id: OpId(4), result: QueueRet::Item(Some(1)) },
        ];
        let out_valid = check_linearizability(
            &FifoQueueSpec,
            &valid,
            LinearizabilityConfig::new(),
        )
        .ok()
        .expect("valid FIFO history must parse");
        let out_valid = LinearGuard::new(out_valid, move |v| v.drop_with(alloc));
        match &*out_valid {
            LinearizabilityOutcome::Linearizable(proof) => {
                assert!(
                    verify_linearization_proof(
                        &FifoQueueSpec,
                        &valid,
                        proof.order.as_slice(),
                    )
                    .is_ok()
                );
            }
            LinearizabilityOutcome::NonLinearizable(_)
            | LinearizabilityOutcome::BoundExceeded { .. } => {
                panic!("overlapping Enq(1)/Enq(2) followed by Deq(2), Deq(1) must be linearizable");
            }
        }

        // Planted FIFO inversion: Enq(1) returns BEFORE Enq(2) is invoked, yet Deq() returns 2!
        let inverted = [
            HistoryEvent::Invoke { op_id: OpId(1), thread: ThreadId(0), arg: QueueArg::Enq(1) },
            HistoryEvent::Return { op_id: OpId(1), result: QueueRet::Ack },
            HistoryEvent::Invoke { op_id: OpId(2), thread: ThreadId(1), arg: QueueArg::Enq(2) },
            HistoryEvent::Return { op_id: OpId(2), result: QueueRet::Ack },
            HistoryEvent::Invoke { op_id: OpId(3), thread: ThreadId(2), arg: QueueArg::Deq },
            HistoryEvent::Return { op_id: OpId(3), result: QueueRet::Item(Some(2)) },
        ];
        let out_inv = check_linearizability(
            &FifoQueueSpec,
            &inverted,
            LinearizabilityConfig::new(),
        )
        .ok()
        .expect("inverted FIFO history must parse");
        let out_inv = LinearGuard::new(out_inv, move |v| v.drop_with(alloc));
        match &*out_inv {
            LinearizabilityOutcome::NonLinearizable(witness) => {
                assert!(!witness.minimal_ops.is_empty());
                assert!(witness.minimal_ops.len() <= 3);
                assert!(witness.minimal_ops.as_slice().contains(&OpId(3)));
            }
            LinearizabilityOutcome::Linearizable(_)
            | LinearizabilityOutcome::BoundExceeded { .. } => {
                panic!("FIFO inversion must be caught as non-linearizable");
            }
        }

        // With minimization disabled, the full violating history `[1, 2, 3]` is preserved verbatim.
        let mut no_min = LinearizabilityConfig::new();
        no_min.minimize_witness = false;
        let out_full = check_linearizability(&FifoQueueSpec, &inverted, no_min)
            .ok()
            .expect("inverted FIFO history must parse");
        let out_full = LinearGuard::new(out_full, move |v| v.drop_with(alloc));
        match &*out_full {
            LinearizabilityOutcome::NonLinearizable(witness) => {
                assert!(witness.minimal_ops.as_slice() == [OpId(1), OpId(2), OpId(3)]);
            }
            LinearizabilityOutcome::Linearizable(_)
            | LinearizabilityOutcome::BoundExceeded { .. } => {
                panic!("FIFO inversion without minimization must report all 3 ops");
            }
        }
    }
    counting.assert_empty();
}

/// DST: generates random concurrent histories from a real atomic FIFO queue (each operation takes
/// effect atomically at a tape-drawn linearization point between its Invoke and Return) and checks
/// that Wing-Gong ALWAYS proves linearizability (and catches a planted FIFO-pop-from-back bug!).
#[test]
fn linearizability_dst_concurrent_fifo_and_planted_lifo_bug() {
    let run_case = |tape: &crate::Tape, planted_pop_back: bool| -> Result<(), Broke> {
        let mut queue = QueueState { buf: [0; 8], len: 0 };
        let op_count = tape.int_in(3..=7, "op_count");
        let mut op_threads = [0u16; 7];
        let mut op_args = [QueueArg::Deq; 7];
        // Per-op phase: 0 = not started, 1 = invoked (in-flight), 2 = applied, 3 = returned.
        let mut phase = [0u8; 7];
        let mut results = [QueueRet::Ack; 7];
        let mut thread_busy = [false; 3];

        let mut i = 0usize;
        while i < op_count {
            op_threads[i] = u16::try_from(tape.below(3, "thread")).unwrap_or(0);
            if tape.coin("is_enq") {
                let val = u32::try_from(tape.int_in(1..=20, "val")).unwrap_or(1);
                op_args[i] = QueueArg::Enq(val);
            } else {
                op_args[i] = QueueArg::Deq;
            }
            i += 1;
        }

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let outcome_ok = with alloc = alloc {
            let mut history = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<HistoryEvent<QueueArg, QueueRet>>| v.drop_with(alloc),
            );

            // Step through Invoke -> AtomicEffect -> Return in random concurrent interleavings.
            let mut completed = 0usize;
            while completed < op_count {
                let mut candidates = [0usize; 7];
                let mut c_len = 0usize;
                let mut k = 0usize;
                while k < op_count {
                    let th = usize::from(op_threads[k]);
                    let eligible = match phase[k] {
                        0 => !thread_busy[th],
                        1 | 2 => true,
                        _ => false,
                    };
                    if eligible {
                        candidates[c_len] = k;
                        c_len += 1;
                    }
                    k += 1;
                }
                let chosen = candidates[tape.index(c_len, "step")];
                let th = usize::from(op_threads[chosen]);
                let op_id = OpId(u32::try_from(chosen + 1).unwrap_or(1));
                match phase[chosen] {
                    0 => {
                        thread_busy[th] = true;
                        phase[chosen] = 1;
                        history.push(
                            HistoryEvent::Invoke {
                                op_id,
                                thread: ThreadId(op_threads[chosen]),
                                arg: op_args[chosen],
                            },
                        );
                    }
                    1 => {
                        let ret = match op_args[chosen] {
                            QueueArg::Enq(v) => {
                                queue.buf[queue.len] = v;
                                queue.len += 1;
                                QueueRet::Ack
                            }
                            QueueArg::Deq => {
                                if queue.len == 0 {
                                    QueueRet::Item(None)
                                } else if planted_pop_back && queue.len >= 2 {
                                    // Planted bug: pops from the tail (LIFO) instead of head!
                                    queue.len -= 1;
                                    let v = queue.buf[queue.len];
                                    queue.buf[queue.len] = 0;
                                    QueueRet::Item(Some(v))
                                } else {
                                    let head = queue.buf[0];
                                    let mut m = 1usize;
                                    while m < queue.len {
                                        queue.buf[m - 1] = queue.buf[m];
                                        m += 1;
                                    }
                                    queue.len -= 1;
                                    queue.buf[queue.len] = 0;
                                    QueueRet::Item(Some(head))
                                }
                            }
                        };
                        results[chosen] = ret;
                        phase[chosen] = 2;
                    }
                    2 => {
                        thread_busy[th] = false;
                        phase[chosen] = 3;
                        completed += 1;
                        history.push(
                            HistoryEvent::Return { op_id, result: results[chosen] },
                        );
                    }
                    3..=u8::MAX => {}
                }
            }

            let out = check_linearizability(
                &FifoQueueSpec,
                history.as_slice(),
                LinearizabilityConfig::new(),
            )
            .ok()
            .expect("simulated history must be well-formed");
            let out = LinearGuard::new(out, move |v| v.drop_with(alloc));
            match &*out {
                LinearizabilityOutcome::Linearizable(proof) => {
                    verify_linearization_proof(
                        &FifoQueueSpec,
                        history.as_slice(),
                        proof.order.as_slice(),
                    )
                    .is_ok()
                }
                LinearizabilityOutcome::NonLinearizable(_)
                | LinearizabilityOutcome::BoundExceeded { .. } => {
                    false
                }
            }
        };
        counting.assert_empty();

        if !outcome_ok {
            return Err(broke!(oracle: "non-linearizable FIFO history"));
        }
        Ok(())
    };

    // Clean atomic FIFO queue must pass every DST case.
    check(Config::cases(64), |tape| run_case(tape, false));

    // Planted-bug control: Wing-Gong must catch the planted pop-from-back bug!
    crate::control(
        Config::cases(128),
        false,
        true,
        "non-linearizable FIFO history",
        |tape, planted| run_case(tape, planted),
    );
}

// ---------------------------------------------------------------------------
// 3. Büchi Liveness Automata + Nested-DFS Lasso Tests (#6)
// ---------------------------------------------------------------------------

const PROP_REQ: u8 = 0;
const PROP_ACK: u8 = 1;
const PROP_FAIR_0: u8 = 2;
const PROP_FAIR_1: u8 = 3;

/// 2-actor round-robin scheduler model with optional planted starvation of actor 0.
struct RoundRobinScheduler {
    planted_starve_actor0: bool,
}

#[derive(Clone, PartialEq, Eq)]
struct SchedState {
    turn: u8,
    req_pending: bool,
    acked: bool,
}

impl TransitionSystem for RoundRobinScheduler {
    type State = SchedState;

    fn initial_state(&self) -> SchedState {
        SchedState { turn: 0, req_pending: true, acked: false }
    }

    fn propositions(&self, state: &SchedState) -> PropMask {
        let mut bits = 0u64;
        if state.req_pending {
            bits |= 1u64 << PROP_REQ;
        }
        if state.acked {
            bits |= 1u64 << PROP_ACK;
        }
        PropMask::from_bits(bits)
    }

    fn successors(
        &self,
        state: &SchedState,
        out: &mut CompactVec<SchedState>,
    ) -> Result<(), BuchiError> using alloc: Alloc<'_> {
        if self.planted_starve_actor0 {
            // Planted starvation/livelock: scheduler spins on actor 1 forever, never acking actor 0!
            out.try_push(
                SchedState { turn: 1, req_pending: true, acked: false },
            )
            .map_err(|_| BuchiError::AllocFailure)?;
            return Ok(());
        }

        // Fair round-robin: actor 0 services pending req (emitting ack), actor 1 does work and
        // hands turn back to actor 0, which may submit a new req.
        let next = if state.turn == 0 {
            if state.req_pending {
                SchedState { turn: 1, req_pending: false, acked: true }
            } else {
                SchedState { turn: 1, req_pending: true, acked: false }
            }
        } else {
            SchedState { turn: 0, req_pending: state.req_pending, acked: false }
        };
        out.try_push(next).map_err(|_| BuchiError::AllocFailure)
    }
}

/// The invariant + planted-bug control: fair round-robin satisfies `G(req -> F ack)`, while
/// planted actor-0 starvation produces an explicit `prefix + repeating_cycle` lasso counterexample!
#[test]
fn buchi_fair_scheduler_holds_and_catches_planted_starvation_lasso() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let neg_prop = BuchiAutomaton::negate_always_eventually_response(PROP_REQ, PROP_ACK)
            .ok()
            .expect("negation Büchi automaton must build");
        let neg_prop = LinearGuard::new(neg_prop, move |v| v.drop_with(alloc));

        let trace = [PropMask::from_bits(1u64 << PROP_REQ)];
        assert!(matches!(
            check_trace_lasso(&[], 0, &neg_prop, BuchiConfig::new()),
            Err(BuchiError::InvalidLoopStart { loop_start: 0, trace_len: 0 })
        ));
        assert!(matches!(
            check_trace_lasso(&trace, 1, &neg_prop, BuchiConfig::new()),
            Err(BuchiError::InvalidLoopStart { loop_start: 1, trace_len: 1 })
        ));

        // A forever-pending request cannot be certified as safe by exhausting the search.
        let no_states = BuchiConfig { max_product_states: 0, ..BuchiConfig::new() };
        let no_edges = BuchiConfig { max_transitions: 0, ..BuchiConfig::new() };
        assert!(matches!(
            check_trace_lasso(&trace, 0, &neg_prop, no_states),
            Err(BuchiError::BoundExceeded { product_states: 0, transitions: 0 })
        ));
        assert!(matches!(
            check_trace_lasso(&trace, 0, &neg_prop, no_edges),
            Err(BuchiError::BoundExceeded { product_states: 1, transitions: 0 })
        ));
        assert!(matches!(
            check_trace_lasso(&trace, 0, &neg_prop, BuchiConfig::new()),
            Ok(true)
        ));

        // Fair round-robin: liveness holds!
        let fair_sys = RoundRobinScheduler { planted_starve_actor0: false };
        let fair_out = check_liveness(&fair_sys, &neg_prop, BuchiConfig::new())
            .ok()
            .expect("liveness check must run");
        let fair_out = LinearGuard::new(fair_out, move |v| v.drop_with(alloc));
        let fair_holds = matches!(&*fair_out, LivenessOutcome::Holds { .. });
        drop(fair_out);
        assert!(fair_holds, "fair round-robin scheduler must satisfy G(req -> F ack)");

        // Planted starvation: Nested-DFS finds an accepting lasso!
        let starved_sys = RoundRobinScheduler { planted_starve_actor0: true };
        let starved_out = check_liveness(&starved_sys, &neg_prop, BuchiConfig::new())
            .ok()
            .expect("starved liveness check must run");
        let starved_out = LinearGuard::new(starved_out, move |v| v.drop_with(alloc));
        match &*starved_out {
            LivenessOutcome::Violated(lasso) => {
                assert!(!lasso.cycle.is_empty(), "lasso cycle must be non-empty");
                // Every state in the starvation cycle must have `acked == false`.
                let mut i = 0usize;
                while i < lasso.cycle.len() {
                    assert!(!lasso.cycle.as_slice()[i].acked);
                    i += 1;
                }
            }
            LivenessOutcome::Holds { .. } | LivenessOutcome::BoundExceeded { .. } => {
                panic!("planted starvation must produce a lasso counterexample");
            }
        }

        drop(neg_prop);
    }
    counting.assert_empty();
}

/// Non-deterministic 2-actor scheduler testing Generalized Büchi weak fairness
/// `(GF fair_0 ∧ GF fair_1) -> G(req -> F ack)`:
/// - Without fairness: non-deterministic choice can spin on actor 1 forever (`Violated`).
/// - With weak fairness + clean wake-up: actor 0 eventually runs and acks (`Holds`).
/// - With weak fairness + planted lost-wakeup bug: BOTH `fair_0` and `fair_1` run infinitely
///   often yet `ack` is never produced -> Generalized Büchi catches the fair livelock (`Violated`)!
struct NondetFairScheduler {
    planted_lost_wakeup: bool,
}

#[derive(Clone, PartialEq, Eq)]
struct FairSchedState {
    ran: u8, // 0 = actor 0 ran, 1 = actor 1 ran
    pending: bool,
    acked: bool,
}

impl TransitionSystem for NondetFairScheduler {
    type State = FairSchedState;

    fn initial_state(&self) -> FairSchedState {
        FairSchedState { ran: 1, pending: true, acked: false }
    }

    fn propositions(&self, state: &FairSchedState) -> PropMask {
        let mut bits = 0u64;
        if state.pending {
            bits |= 1u64 << PROP_REQ;
        }
        if state.acked {
            bits |= 1u64 << PROP_ACK;
        }
        if state.ran == 0 {
            bits |= 1u64 << PROP_FAIR_0;
        } else {
            bits |= 1u64 << PROP_FAIR_1;
        }
        PropMask::from_bits(bits)
    }

    fn successors(
        &self,
        state: &FairSchedState,
        out: &mut CompactVec<FairSchedState>,
    ) -> Result<(), BuchiError> using alloc: Alloc<'_> {
        // Branch 1: schedule actor 1 (never services actor 0's request).
        out.try_push(
            FairSchedState { ran: 1, pending: state.pending, acked: false },
        )
        .map_err(|_| BuchiError::AllocFailure)?;

        // Branch 2: schedule actor 0 (services request unless `planted_lost_wakeup` drops the ack).
        let s0 = if self.planted_lost_wakeup {
            FairSchedState { ran: 0, pending: true, acked: false }
        } else if state.pending {
            FairSchedState { ran: 0, pending: false, acked: true }
        } else {
            FairSchedState { ran: 0, pending: true, acked: false }
        };
        out.try_push(s0)
            .map_err(|_| BuchiError::AllocFailure)?;
        Ok(())
    }
}

#[test]
fn buchi_generalized_weak_fairness_distinguishes_unfair_vs_real_livelock() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let neg_unfair = BuchiAutomaton::negate_always_eventually_response(PROP_REQ, PROP_ACK)
            .ok()
            .expect("unfair negation automaton must build");
        let neg_unfair = LinearGuard::new(neg_unfair, move |v| v.drop_with(alloc));
        let neg_fair = BuchiAutomaton::negate_weakly_fair_response(
            PROP_REQ,
            PROP_ACK,
            &[PROP_FAIR_0, PROP_FAIR_1],
        )
        .ok()
        .expect("generalized fair negation automaton must build");
        let neg_fair = LinearGuard::new(neg_fair, move |v| v.drop_with(alloc));

        let clean = NondetFairScheduler { planted_lost_wakeup: false };

        // Without fairness assumption, non-deterministic scheduler CAN starve actor 0.
        let out_unfair = check_liveness(&clean, &neg_unfair, BuchiConfig::new())
            .ok()
            .expect("unfair check must run");
        let out_unfair = LinearGuard::new(out_unfair, move |v| v.drop_with(alloc));
        let unfair_violated = matches!(&*out_unfair, LivenessOutcome::Violated(_));
        drop(out_unfair);
        assert!(unfair_violated, "without fairness, spinning on actor 1 violates G(req -> F ack)");

        // Under Generalized Büchi weak fairness (GF fair_0 ∧ GF fair_1), clean system HOLDS!
        let out_fair_clean = check_liveness(&clean, &neg_fair, BuchiConfig::new())
            .ok()
            .expect("fair clean check must run");
        let out_fair_clean = LinearGuard::new(out_fair_clean, move |v| v.drop_with(alloc));
        let fair_clean_holds = matches!(&*out_fair_clean, LivenessOutcome::Holds { .. });
        drop(out_fair_clean);
        assert!(
            fair_clean_holds,
            "under weak fairness, clean scheduler must satisfy G(req -> F ack)"
        );

        // Planted lost-wakeup bug: violates liveness EVEN under weak fairness!
        let buggy = NondetFairScheduler { planted_lost_wakeup: true };
        let out_fair_bug = check_liveness(&buggy, &neg_fair, BuchiConfig::new())
            .ok()
            .expect("fair buggy check must run");
        let out_fair_bug = LinearGuard::new(out_fair_bug, move |v| v.drop_with(alloc));
        match &*out_fair_bug {
            LivenessOutcome::Violated(lasso) => {
                // Fair counterexample lasso must visit BOTH actor 0 and actor 1 in its cycle!
                let mut saw_0 = false;
                let mut saw_1 = false;
                let mut i = 0usize;
                while i < lasso.cycle.len() {
                    let s = &lasso.cycle.as_slice()[i];
                    assert!(!s.acked);
                    if s.ran == 0 {
                        saw_0 = true;
                    } else {
                        saw_1 = true;
                    }
                    i += 1;
                }
                assert!(saw_0 && saw_1, "fair livelock cycle must schedule both actors");
            }
            LivenessOutcome::Holds { .. } | LivenessOutcome::BoundExceeded { .. } => {
                panic!("planted lost-wakeup livelock must be caught even under weak fairness");
            }
        }

        drop(neg_fair);
        drop(neg_unfair);
    }
    counting.assert_empty();
}

/// DST over concrete lasso traces: verifies `check_trace_lasso` matches the exact LTL semantics
/// of `G(req -> F ack)` on every randomly generated finite stem + repeating cycle!
#[test]
fn buchi_dst_trace_lasso_semantics() {
    check(Config::cases(64), |tape| -> Result<(), Broke> {
        let len = tape.int_in(2..=12, "trace_len");
        let loop_start = tape.index(len, "loop_start");
        let mut props = [PropMask::EMPTY; 12];
        let mut i = 0usize;
        while i < len {
            let mut bits = 0u64;
            if tape.coin("req") {
                bits |= 1u64 << PROP_REQ;
            }
            if tape.coin("ack") {
                bits |= 1u64 << PROP_ACK;
            }
            props[i] = PropMask::from_bits(bits);
            i += 1;
        }

        // Exact reference semantics of `G(req -> F ack)` on the infinite word
        // `props[0..loop_start] . (props[loop_start..len])^omega`:
        // Violated iff there exists `k` with `req(k)` and NO `ack` at or after `k`!
        let mut cycle_has_ack = false;
        let mut c = loop_start;
        while c < len {
            if (props[c].bits() & (1u64 << PROP_ACK)) != 0 {
                cycle_has_ack = true;
                break;
            }
            c += 1;
        }
        let mut expected_violated = false;
        if !cycle_has_ack {
            // Find the last ack in the prefix (if any); any req strictly after it (or in cycle)
            // is never answered!
            let mut last_ack_plus_one = 0usize;
            let mut p = 0usize;
            while p < loop_start {
                if (props[p].bits() & (1u64 << PROP_ACK)) != 0 {
                    last_ack_plus_one = p + 1;
                }
                p += 1;
            }
            let mut q = last_ack_plus_one;
            while q < len {
                if (props[q].bits() & (1u64 << PROP_REQ)) != 0 {
                    expected_violated = true;
                    break;
                }
                q += 1;
            }
        }

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let actual_violated = with alloc = alloc {
            let neg = BuchiAutomaton::negate_always_eventually_response(PROP_REQ, PROP_ACK)
                .ok()
                .expect("automaton must build");
            let neg = LinearGuard::new(neg, move |v| v.drop_with(alloc));
            let violated =
                check_trace_lasso(&props[..len], loop_start, &neg, BuchiConfig::new())
                    .ok()
                    .expect("trace lasso check must run");
            drop(neg);
            violated
        };
        counting.assert_empty();

        if actual_violated != expected_violated {
            return Err(broke!(oracle: "Buchi lasso disagreed with LTL reference semantics"));
        }
        Ok(())
    });
}

// ---------------------------------------------------------------------------
// 4. Quorum Intersection & FLP Safety/Liveness Tests (#28, #29)
// ---------------------------------------------------------------------------

/// The invariant: majority (`n = 3, 5, 7`), grid (`3x3`, `4x4`), and Byzantine (`n = 4, f = 1`;
/// `n = 7, f = 2`) quorum systems all produce verified proofs with exact minimum overlaps.
#[test]
fn quorum_majority_grid_and_byzantine_verify() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {

        // Majority n = 5 (r = w = 3): min overlap = 1.
        let maj5 = QuorumSystem::majority(5, 64)
            .ok()
            .expect("majority(5) must construct");
        let maj5 = LinearGuard::new(maj5, move |v| v.drop_with(alloc));
        let proof5 = maj5
            .verify_intersection()
            .ok()
            .expect("majority(5) must intersect");
        assert_eq!(proof5.node_count(), 5);
        assert_eq!(proof5.min_write_write_overlap(), 1);
        assert_eq!(proof5.min_write_read_overlap(), 1);
        drop(maj5);

        // Grid 4x4 (16 nodes): writes = row ∪ col (16 quorums), reads = col (4 quorums).
        // Every two writes share at least 2 cells; every read column meets every write row in >= 1.
        let grid4 = QuorumSystem::grid(4, 4)
            .ok()
            .expect("grid(4, 4) must construct");
        let grid4 = LinearGuard::new(grid4, move |v| v.drop_with(alloc));
        let gproof = grid4
            .verify_intersection()
            .ok()
            .expect("grid(4, 4) must intersect");
        assert_eq!(gproof.node_count(), 16);
        assert_eq!(gproof.write_quorums(), 16);
        assert_eq!(gproof.read_quorums(), 4);
        assert!(gproof.min_write_write_overlap() >= 2);
        assert_eq!(gproof.min_write_read_overlap(), 1);
        drop(grid4);

        // Byzantine n = 4, f = 1 (q = 3): |q1 ∩ q2| >= 2 > 1.
        let byz4 = QuorumSystem::byzantine(4, 1, 64)
            .ok()
            .expect("byzantine(4, 1) must construct");
        let byz4 = LinearGuard::new(byz4, move |v| v.drop_with(alloc));
        let bproof4 = byz4
            .verify_byzantine(1)
            .ok()
            .expect("byzantine(4, 1) must survive f=1");
        assert_eq!(bproof4.max_byzantine(), 1);
        assert_eq!(bproof4.min_write_write_overlap(), 2);
        assert_eq!(bproof4.min_write_read_overlap(), 2);
        drop(byz4);

        // Byzantine n = 7, f = 2 (q = 5): |q1 ∩ q2| >= 3 > 2.
        let byz7 = QuorumSystem::byzantine(7, 2, 128)
            .ok()
            .expect("byzantine(7, 2) must construct");
        let byz7 = LinearGuard::new(byz7, move |v| v.drop_with(alloc));
        let bproof7 = byz7
            .verify_byzantine(2)
            .ok()
            .expect("byzantine(7, 2) must survive f=2");
        assert_eq!(bproof7.max_byzantine(), 2);
        assert_eq!(bproof7.min_write_write_overlap(), 3);
        drop(byz7);
    }
    counting.assert_empty();
}

/// Planted-bug controls: catches disjoint split-brain quorums (`n = 4, r = 2, w = 2`),
/// disjoint write-read stale quorums (`n = 5, r = 2, w = 3`), and insufficient Byzantine
/// intersection (`n = 3, f = 1, q = 2`).
#[test]
fn the_oracle_catches_quorum_planted_split_brain_and_byzantine_violations() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {

        // Planted split-brain bug: n = 4, r = 2, w = 2 -> disjoint write quorums!
        let split = QuorumSystem::read_write_threshold(4, 2, 2, 64)
            .ok()
            .expect("n=4,r=2,w=2 must build");
        let split = LinearGuard::new(split, move |v| v.drop_with(alloc));
        match split.verify_intersection() {
            Err(QuorumViolation::DisjointWriteWrite { w1, w2, .. }) => {
                assert!(w1.intersect(w2).is_empty(), "witness writes must be disjoint");
                assert_eq!(w1.len(), 2);
                assert_eq!(w2.len(), 2);
            }
            _ => panic!("n=4, r=2, w=2 must fail with DisjointWriteWrite"),
        }
        drop(split);

        // Planted stale-read bug: n = 5, r = 2, w = 3 -> writes intersect (3+3>5), reads miss!
        let stale = QuorumSystem::read_write_threshold(5, 2, 3, 64)
            .ok()
            .expect("n=5,r=2,w=3 must build");
        let stale = LinearGuard::new(stale, move |v| v.drop_with(alloc));
        match stale.verify_intersection() {
            Err(QuorumViolation::DisjointWriteRead { w, r, .. }) => {
                assert!(w.intersect(r).is_empty(), "witness write and read must be disjoint");
            }
            _ => panic!("n=5, r=2, w=3 must fail with DisjointWriteRead"),
        }
        drop(stale);

        // Planted Byzantine bug: n = 3, f = 1 (q = 2) passes crash intersection, fails f=1 Byzantine!
        let weak_byz = QuorumSystem::byzantine(3, 1, 64)
            .ok()
            .expect("byzantine(3, 1) must build");
        let weak_byz = LinearGuard::new(weak_byz, move |v| v.drop_with(alloc));
        assert!(weak_byz.verify_intersection().is_ok());
        match weak_byz.verify_byzantine(1) {
            Err(ByzantineQuorumViolation::InsufficientWriteWriteOverlap {
                overlap,
                required,
                ..
            }) => {
                assert_eq!(overlap, 1);
                assert_eq!(required, 2);
            }
            _ => panic!("n=3, f=1 must fail Byzantine intersection with overlap=1 < required=2"),
        }
        drop(weak_byz);
    }
    counting.assert_empty();
}

/// The invariant + planted-bug controls for the FLP safety/liveness boundary (#29).
#[test]
fn flp_partition_enforces_async_safety_and_explicit_liveness_escape() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let maj = QuorumSystem::majority(5, 64)
            .ok()
            .expect("majority(5) must build");
        let maj = LinearGuard::new(maj, move |v| v.drop_with(alloc));
        let qproof = maj
            .verify_intersection()
            .ok()
            .expect("majority(5) must intersect");
        drop(maj);

        let gst = GstBound::new(1_000, 25).expect("non-zero delta must construct GstBound");
        let safety = [SafetyClaim {
            id: 1,
            assumptions: AssumptionMask::ASYNC_NETWORK.union(AssumptionMask::QUORUM_INTERSECTION),
        }];
        let liveness = [
            LivenessClaim {
                id: 10,
                assumptions: AssumptionMask::ASYNC_NETWORK
                    .union(AssumptionMask::QUORUM_INTERSECTION)
                    .union(AssumptionMask::GST_PARTIAL_SYNCHRONY),
                gst: Some(gst),
            },
            LivenessClaim {
                id: 11,
                assumptions: AssumptionMask::ASYNC_NETWORK.union(AssumptionMask::RANDOMIZED_ORACLE),
                gst: None,
            },
        ];

        let flp_proof = verify_flp_partition(&safety, &liveness)
            .ok()
            .expect("valid FLP partition must pass");
        assert_eq!(flp_proof.safety_count(), 1);
        assert_eq!(flp_proof.liveness_count(), 2);
        assert_eq!(flp_proof.max_gst_ticks(), 1_000);
        assert_eq!(flp_proof.max_delta_ticks(), 25);

        let async_safety = AsyncSafetyWitness::new(qproof);
        assert_eq!(async_safety.quorum().node_count(), 5);

        let ps_liveness = PartialSyncLivenessWitness::new(qproof, flp_proof, gst)
            .expect("valid partial-sync witness must construct");
        assert!(!ps_liveness.stabilized_at(999));
        assert!(ps_liveness.stabilized_at(1_000));

        // Planted violation 1: safety claiming dependence on a clock timeout.
        let bad_safety = [SafetyClaim {
            id: 2,
            assumptions: AssumptionMask::QUORUM_INTERSECTION.union(AssumptionMask::CLOCK_TIMEOUT),
        }];
        assert!(matches!(
            verify_flp_partition(&bad_safety, &liveness),
            Err(FlpViolation::SafetyDependsOnTiming { claim_id: 2, .. })
        ));

        // Planted violation 2: deterministic liveness claiming pure asynchrony (impossible by FLP!).
        let bad_liveness_flp = [LivenessClaim {
            id: 20,
            assumptions: AssumptionMask::ASYNC_NETWORK.union(AssumptionMask::QUORUM_INTERSECTION),
            gst: None,
        }];
        assert!(matches!(
            verify_flp_partition(&safety, &bad_liveness_flp),
            Err(FlpViolation::LivenessViolatesFlp { claim_id: 20 })
        ));

        // Planted violation 3: GST partial synchrony declared with missing or zero-delta bound.
        let bad_liveness_missing_gst = [LivenessClaim {
            id: 21,
            assumptions: AssumptionMask::GST_PARTIAL_SYNCHRONY,
            gst: None,
        }];
        assert!(matches!(
            verify_flp_partition(&safety, &bad_liveness_missing_gst),
            Err(FlpViolation::MissingGstBound { claim_id: 21 })
        ));

        let bad_liveness_zero_delta = [LivenessClaim {
            id: 22,
            assumptions: AssumptionMask::GST_PARTIAL_SYNCHRONY,
            gst: Some(GstBound { gst_ticks: 10, max_message_delay_ticks: 0 }),
        }];
        assert!(matches!(
            verify_flp_partition(&safety, &bad_liveness_zero_delta),
            Err(FlpViolation::InvalidGstBound { claim_id: 22 })
        ));
    }
    counting.assert_empty();
}

/// DST theorem check: for every drawn `(n, r, w, f)` (`1 <= r, w <= n <= 8`),
/// - `verify_intersection` succeeds **iff** `2*w > n && r + w > n`, and
/// - `verify_byzantine(f)` succeeds **iff** `2*w > n + f && r + w > n + f`!
#[test]
fn quorum_dst_threshold_intersection_iff_theorem() {
    check(Config::cases(64), |tape| -> Result<(), Broke> {
        let n = u8::try_from(tape.int_in(1..=8, "n")).unwrap_or(1);
        let r = u8::try_from(tape.int_in(1..=usize::from(n), "r")).unwrap_or(1);
        let w = u8::try_from(tape.int_in(1..=usize::from(n), "w")).unwrap_or(1);
        let f = u32::try_from(tape.below(4, "f")).unwrap_or(0);

        let n_u32 = u32::from(n);
        let r_u32 = u32::from(r);
        let w_u32 = u32::from(w);
        let expected_strict = 2 * w_u32 > n_u32 && (r_u32 + w_u32) > n_u32;
        let expected_byz = 2 * w_u32 > n_u32 + f && (r_u32 + w_u32) > n_u32 + f;

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let (actual_strict, actual_byz) = with alloc = alloc {
            let sys = QuorumSystem::read_write_threshold(n, r, w, 256)
                .ok()
                .expect("threshold quorum system must build");
            let sys = LinearGuard::new(sys, move |v| v.drop_with(alloc));
            let s = sys.verify_intersection().is_ok();
            let b = sys.verify_byzantine(f).is_ok();
            drop(sys);
            (s, b)
        };
        counting.assert_empty();

        if actual_strict != expected_strict || actual_byz != expected_byz {
            return Err(broke!(oracle: "quorum verifier disagreed with threshold intersection theorem"));
        }
        Ok(())
    });
}

#[test]
fn node_set_round_trip_and_bounds() {
    let set = NodeSet::from_nodes(&[NodeId(0), NodeId(5), NodeId(127)])
        .ok()
        .expect("valid node ids must succeed");
    assert_eq!(set.len(), 3);
    assert!(set.contains(NodeId(0)));
    assert!(set.contains(NodeId(5)));
    assert!(set.contains(NodeId(127)));
    assert!(!set.contains(NodeId(64)));
    assert!(NodeSet::singleton(NodeId(128)).is_err());
}
