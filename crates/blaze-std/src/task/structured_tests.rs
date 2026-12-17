//! Conformance and multi-worker tests for Kotlin-grade structured concurrency in `bstd::task`:
//! - [`super::SupervisorScope`] (`Cx::supervisor_scope`, `Cx::supervisor_scope_with`)
//! - [`super::join_all`] (deterministic input-order collection + lowest-index fail-fast)
//! - [`super::race`] & [`super::race2`] (cooperative cancellation + guaranteed loser cleanup before return)

use alloc::{boxed::Box, sync::Arc};
use core::{
    sync::atomic::{AtomicBool, AtomicU32, Ordering},
    time::Duration,
};
use std::time::Instant;

use blaze_own::{DropWith, Erased, LinearGuard, testing::TestHeap};

use super::{
    CancelSource, Race2, RaceWinner, TaskError, TaskWhy, join_all, race, race2,
    tests::{all_parked, flat, root_on, stopped},
};
use crate::{
    Cx, Stopped,
    io::{Io, Limits, SimWorld},
    mem::TASK_FRAME,
};

fn sim_cx(seed: u64) -> Cx {
    let io = Io::simulated(SimWorld::new(seed, Limits::USUAL));
    io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx")
}

/// Drop guard proving cooperative unwind/cleanup completed before a scope or race returned.
struct CleanupMark<'a> {
    ran: &'a AtomicBool,
}

impl Drop for CleanupMark<'_> {
    fn drop(&mut self) {
        self.ran.store(true, Ordering::Release);
    }
}

#[test]
fn supervisor_scope_isolates_failing_and_panicking_child_while_siblings_complete() {
    // 1. Inline layout: child #1 returns Err, healthy children #0 and #2 complete with exact values.
    let inline_cx = sim_cx(101);
    let (r0, r1, r2) = inline_cx
        .supervisor_scope_with(|sup| {
            let t0 = sup.may_overlap("child_0", TASK_FRAME, |cx| -> Result<u32, &'static str> {
                assert!(!cx.cancelled(), "healthy child 0 must not be cancelled");
                Ok(100)
            });
            let t1 = sup.may_overlap("child_1", TASK_FRAME, |_cx| -> Result<u32, &'static str> {
                Err("child 1 failed")
            });
            let t2 = sup.may_overlap("child_2", TASK_FRAME, |cx| -> Result<u32, &'static str> {
                assert!(
                    !cx.cancelled(),
                    "healthy child 2 must NOT be cancelled by sibling child 1 failure"
                );
                Ok(300)
            });
            (t0.join(&inline_cx), t1.join(&inline_cx), t2.join(&inline_cx))
        })
        .expect("supervisor_scope itself settles cleanly when children are isolated");

    assert_eq!(r0, Ok(100));
    assert!(
        matches!(r1, Err(TaskError { task: "child_1", why: TaskWhy::Failed(_), .. })),
        "child 1 error captured cleanly: {r1:?}"
    );
    assert_eq!(r2, Ok(300));

    // 2. Multi-worker Threads pool: child #1 panics while children #0 and #2 succeed without cancel.
    let running = flat(4);
    let io = Io::simulated(SimWorld::new(102, Limits::USUAL));
    let cx = root_on(&io, running.pool());

    let (p0, p1, p2) = cx
        .supervisor_scope_with(|sup| {
            let t0 = sup.may_overlap("sup_0", TASK_FRAME, |cx| -> Result<u32, &'static str> {
                assert!(!cx.cancelled());
                Ok(10)
            });
            let t1 = sup.may_overlap("sup_1", TASK_FRAME, |_cx| -> Result<u32, &'static str> {
                panic!("isolated supervisor child panic");
            });
            let t2 = sup.may_overlap("sup_2", TASK_FRAME, |cx| -> Result<u32, &'static str> {
                assert!(!cx.cancelled());
                Ok(30)
            });
            (t0.join(&cx), t1.join(&cx), t2.join(&cx))
        })
        .expect("supervisor_scope settles after isolated child panic");

    assert_eq!(p0, Ok(10));
    assert!(
        matches!(p1, Err(TaskError { task: "sup_1", why: TaskWhy::Panicked(_), .. })),
        "panicking child 1 captured as TaskWhy::Panicked: {p1:?}"
    );
    assert_eq!(p2, Ok(30));

    drop(cx);
    stopped(running);
}

#[test]
fn supervisor_scope_propagates_parent_and_explicit_cancellation_to_children() {
    // 1. Parent CancelToken propagates cooperatively into SupervisorScope children.
    let root = sim_cx(103);
    let parent_src = CancelSource::new();
    let parent_cx = root.with_cancel_token(&parent_src.token());

    let sup = parent_cx.supervisor_scope();
    let child_before = sup.may_overlap("before", TASK_FRAME, |cx| cx.check().map(|()| 1u32));
    assert_eq!(child_before.join(&parent_cx), Ok(1));

    parent_src.cancel();
    assert!(sup.cx().cancelled(), "parent cancel must propagate into supervisor scope");

    let child_after = sup.may_overlap("after", TASK_FRAME, |cx| cx.check().map(|()| 2u32));
    let after_res = child_after.join(&parent_cx);
    assert!(
        matches!(after_res, Err(TaskError { task: "after", why: TaskWhy::Failed(_), .. })),
        "child under cancelled parent must observe Stopped::Cancelled: {after_res:?}"
    );
    sup.join(&parent_cx).expect("supervisor scope settles cleanly");

    // 2. Explicit `supervisor.cancel()` cancels children without cancelling enclosing parent.
    let outer_src = CancelSource::new();
    let outer_cx = root.with_cancel_token(&outer_src.token());
    let sup2 = outer_cx.supervisor_scope();
    sup2.cancel();
    assert!(sup2.cx().cancelled());
    assert!(!outer_cx.cancelled(), "supervisor.cancel() must NOT cancel parent");
    assert!(!outer_src.is_cancelled());

    let stopped_child = sup2.may_overlap("cancelled_child", TASK_FRAME, |cx| cx.check().map(|()| 3u32));
    assert!(stopped_child.join(&outer_cx).is_err());
    sup2.join(&outer_cx).expect("supervisor scope settles cleanly");
}

#[test]
fn join_all_collects_in_input_order_and_preserves_lowest_index_error() {
    // Empty input returns empty Vec cleanly.
    let inline = sim_cx(104);
    let empty_fns: [(&'static str, fn(&Cx) -> Result<u32, Stopped>); 0] = [];
    let storage = Erased::new(TestHeap);
    let alloc = storage.handle();
    let empty_out = LinearGuard::new(
        with alloc = alloc { join_all(&inline, TASK_FRAME, empty_fns).expect("empty join_all") },
        move |v| v.drop_with(alloc),
    );
    assert!(empty_out.is_empty());

    // Deterministic input index ordering under 1, 2, and 4 workers.
    let io = Io::simulated(SimWorld::new(105, Limits::USUAL));
    for workers in [1u32, 2, 4] {
        let running = flat(workers);
        let cx = root_on(&io, running.pool());

        let tasks = [0u32, 1, 2, 3, 4, 5].into_iter().map(|idx| {
            let name = match idx {
                0 => "j0",
                1 => "j1",
                2 => "j2",
                3 => "j3",
                4 => "j4",
                _ => "j5",
            };
            (name, move |_cx: &Cx| -> Result<u32, &'static str> { Ok(idx * 10 + 7) })
        });
        let got = LinearGuard::new(
            with alloc = alloc { join_all(&cx, TASK_FRAME, tasks).expect("join_all ok") },
            move |v| v.drop_with(alloc),
        );
        assert_eq!(got.as_slice(), &[7, 17, 27, 37, 47, 57], "{workers} workers: input index order");

        // Fail-fast lowest-index error semantics: both task #2 and task #4 fail; task #2 wins!
        let fail_tasks = [0u32, 1, 2, 3, 4].into_iter().map(|idx| {
            let name = match idx {
                0 => "f0",
                1 => "f1",
                2 => "f2",
                3 => "f3",
                _ => "f4",
            };
            (name, move |_cx: &Cx| -> Result<u32, &'static str> {
                match idx {
                    2 => Err("lowest index failure"),
                    4 => Err("higher index failure"),
                    other => Ok(other),
                }
            })
        });
        let err = with alloc = alloc {
            match join_all(&cx, TASK_FRAME, fail_tasks) {
                Err(err) => err,
                Ok(unexpected) => {
                    unexpected.free();
                    panic!("join_all must fail when tasks fail");
                }
            }
        };
        assert_eq!(err.task, "f2", "{workers} workers: lowest-index failure must be preserved");
        assert!(matches!(err.why, TaskWhy::Failed(_)));

        drop(cx);
        stopped(running);
    }
}

#[test]
fn race2_cancels_loser_cooperatively_and_runs_loser_cleanup_before_returning() {
    // 1. Multi-worker Threads pool: loser starts running on worker A, signals `loser_started`,
    //    and loops cooperatively checking `cx.cancelled()`. Winner waits for `loser_started`,
    //    finishes first, triggers cooperative cancellation, and `race2` MUST NOT return until
    //    the loser's Drop cleanup guard has executed!
    let running = flat(4);
    all_parked(running.pool());
    let io = Io::simulated(SimWorld::new(106, Limits::USUAL));
    let cx = root_on(&io, running.pool());

    let loser_started = AtomicBool::new(false);
    let loser_saw_cancel = AtomicBool::new(false);
    let loser_cleaned_up = AtomicBool::new(false);
    let spins = AtomicU32::new(0);

    let outcome = race2(
        &cx,
        TASK_FRAME,
        ("slow_loser", |task_cx| -> Result<u32, Stopped> {
            let _cleanup = CleanupMark { ran: &loser_cleaned_up };
            loser_started.store(true, Ordering::Release);
            // Bounded cooperative wait for winner's cancellation signal.
            let limit = Instant::now() + Duration::from_secs(2);
            while Instant::now() < limit {
                if task_cx.cancelled() {
                    loser_saw_cancel.store(true, Ordering::Release);
                    return Err(Stopped::Cancelled { span: task_cx.name() });
                }
                spins.fetch_add(1, Ordering::Relaxed);
                std::thread::yield_now();
            }
            Ok(999)
        }),
        ("fast_winner", |task_cx| -> Result<u32, Stopped> {
            // Wait (bounded) until the losing task is actively executing on another worker so we
            // test live concurrent cancellation rather than pre-start cancellation.
            let limit = Instant::now() + Duration::from_secs(2);
            while Instant::now() < limit {
                if loser_started.load(Ordering::Acquire) {
                    break;
                }
                std::thread::yield_now();
            }
            task_cx.check()?;
            Ok(42)
        }),
    );

    // IMMEDIATELY upon `race2` returning, loser cleanup MUST ALREADY have completed!
    assert!(
        loser_cleaned_up.load(Ordering::Acquire),
        "loser cleanup MUST have completed BEFORE race2 returned (zero leaked tasks)"
    );
    assert!(
        loser_saw_cancel.load(Ordering::Acquire),
        "loser MUST have observed cooperative cancellation from winner"
    );
    assert_eq!(outcome, Ok(Race2::Second(42)));

    drop(cx);
    stopped(running);

    // 2. Inline layout: first task wins, second task sees cancellation and runs cleanup before return.
    let inline_cx = sim_cx(107);
    let inline_loser_cleaned = AtomicBool::new(false);
    let inline_loser_saw_cancel = AtomicBool::new(false);
    let inline_out = race2(
        &inline_cx,
        TASK_FRAME,
        ("inline_winner", |_cx| -> Result<u32, Stopped> { Ok(7) }),
        ("inline_loser", |task_cx| -> Result<u32, Stopped> {
            let _cleanup = CleanupMark { ran: &inline_loser_cleaned };
            if task_cx.cancelled() {
                inline_loser_saw_cancel.store(true, Ordering::Release);
                return Err(Stopped::Cancelled { span: task_cx.name() });
            }
            Ok(8)
        }),
    );
    assert!(inline_loser_cleaned.load(Ordering::Acquire));
    assert!(inline_loser_saw_cancel.load(Ordering::Acquire));
    assert_eq!(inline_out, Ok(Race2::First(7)));
}

#[test]
fn race_n_tasks_cancels_losers_runs_cleanup_and_refuses_too_few_tasks() {
    // 1. Refuses < 2 tasks loudly (rule 3 no-fallback).
    let inline = sim_cx(108);
    let single = [("only", |_cx: &Cx| -> Result<u32, Stopped> { Ok(1) })];
    let err = race(&inline, TASK_FRAME, TestHeap, single).err().expect("race with 1 task must fail");
    assert_eq!(err.task, "race");
    assert!(matches!(err.why, TaskWhy::Failed(_)));

    // 2. Multi-worker 3-way race: winner finishes, both losers observe cancel & run cleanup before return.
    let running = flat(4);
    all_parked(running.pool());
    let io = Io::simulated(SimWorld::new(109, Limits::USUAL));
    let cx = root_on(&io, running.pool());

    let cleaned_0 = Arc::new(AtomicBool::new(false));
    let cleaned_2 = Arc::new(AtomicBool::new(false));
    let started_0 = Arc::new(AtomicBool::new(false));
    let started_2 = Arc::new(AtomicBool::new(false));

    let c0 = Arc::clone(&cleaned_0);
    let s0 = Arc::clone(&started_0);
    let c2 = Arc::clone(&cleaned_2);
    let s2 = Arc::clone(&started_2);
    let w_s0 = Arc::clone(&started_0);
    let w_s2 = Arc::clone(&started_2);

    type BoxTask = Box<dyn FnOnce(&Cx) -> Result<u32, Stopped> + Send>;
    let tasks: [(&'static str, BoxTask); 3] = [
        (
            "loser_0",
            Box::new(move |task_cx: &Cx| {
                let _cleanup = CleanupMark { ran: &c0 };
                s0.store(true, Ordering::Release);
                let limit = Instant::now() + Duration::from_secs(2);
                while Instant::now() < limit {
                    if task_cx.cancelled() {
                        return Err(Stopped::Cancelled { span: task_cx.name() });
                    }
                    std::thread::yield_now();
                }
                Ok(0)
            }),
        ),
        (
            "winner_1",
            Box::new(move |task_cx: &Cx| {
                let limit = Instant::now() + Duration::from_secs(2);
                while Instant::now() < limit {
                    if w_s0.load(Ordering::Acquire) && w_s2.load(Ordering::Acquire) {
                        break;
                    }
                    std::thread::yield_now();
                }
                task_cx.check()?;
                Ok(111)
            }),
        ),
        (
            "loser_2",
            Box::new(move |task_cx: &Cx| {
                let _cleanup = CleanupMark { ran: &c2 };
                s2.store(true, Ordering::Release);
                let limit = Instant::now() + Duration::from_secs(2);
                while Instant::now() < limit {
                    if task_cx.cancelled() {
                        return Err(Stopped::Cancelled { span: task_cx.name() });
                    }
                    std::thread::yield_now();
                }
                Ok(2)
            }),
        ),
    ];

    let won = race(&cx, TASK_FRAME, TestHeap, tasks).expect("race_3 succeeded");
    assert!(cleaned_0.load(Ordering::Acquire), "loser_0 cleanup must finish before race returns");
    assert!(cleaned_2.load(Ordering::Acquire), "loser_2 cleanup must finish before race returns");
    assert_eq!(won, RaceWinner { index: 1, name: "winner_1", value: 111 });

    // 3. First-to-finish panic still cancels loser, waits for loser cleanup, and returns TaskWhy::Panicked.
    let panic_loser_cleaned = Arc::new(AtomicBool::new(false));
    let plc = Arc::clone(&panic_loser_cleaned);
    let panic_tasks: [(&'static str, BoxTask); 2] = [
        (
            "panicker",
            Box::new(|_cx: &Cx| -> Result<u32, Stopped> {
                panic!("race winner panicked");
            }),
        ),
        (
            "clean_loser",
            Box::new(move |task_cx: &Cx| {
                let _cleanup = CleanupMark { ran: &plc };
                let limit = Instant::now() + Duration::from_secs(2);
                while Instant::now() < limit {
                    if task_cx.cancelled() {
                        return Err(Stopped::Cancelled { span: task_cx.name() });
                    }
                    std::thread::yield_now();
                }
                Ok(9)
            }),
        ),
    ];
    let panic_res = race(&cx, TASK_FRAME, TestHeap, panic_tasks);
    assert!(
        panic_loser_cleaned.load(Ordering::Acquire),
        "loser cleanup must finish before panicked race returns"
    );
    assert!(
        matches!(panic_res, Err(TaskError { task: "panicker", why: TaskWhy::Panicked(_), .. })),
        "panicking first finisher returns TaskWhy::Panicked: {panic_res:?}"
    );

    drop(cx);
    stopped(running);
}
