//! `isolate`: a job's panic caught as a typed `Panicked` (rule 20), a process's exit passed on;
//! `Cx::worker_id`: a typed refusal off the pool, and on a pool's worker the index whose thread
//! name is the one the pool started the thread with.

use std::{
    panic::{AssertUnwindSafe, catch_unwind, resume_unwind},
    time::Duration,
};

use alloc::{boxed::Box, sync::Arc};

use blaze_core::wait::Deadline;
use blaze_mem::{Frame, Tag};

use super::{NotAWorker, PoolWorker, TaskWhy, THREAD_PREFIX, isolate, threads::{Plants, Topology}};
use crate::{
    Cx,
    host::Exit,
    io::{Io, Limits, NativeWorld},
    mem::TASK_FRAME,
    rt::pool,
};

fn sim_cx() -> Cx {
    Io::sim(7).cx(Duration::from_secs(5), TASK_FRAME).expect("a root context")
}

/// A job that returns gives its result.
#[test]
fn a_job_that_returns_gives_its_result() {
    let cx = sim_cx();
    assert_eq!(isolate(&cx, |_| 7).ok(), Some(7));
}

/// A panic is the job's typed failure: its span, its text read in place, and the scope's form.
#[test]
fn a_panic_fails_only_its_job_naming_it() {
    let cx = sim_cx();
    let job = cx.span("job");
    let caught = isolate(&job, |_| -> u32 { panic!("boom") }).err().expect("the panic, caught");
    assert_eq!(caught.task(), "job");
    assert_eq!(caught.said(), "boom");
    let n = 3;
    let formatted = isolate(&job, |_| -> u32 { panic!("n = {n}") }).err().expect("caught");
    assert_eq!(formatted.said(), "n = 3");
    assert_eq!(formatted.into_why(), TaskWhy::Panicked(alloc::string::String::from("n = 3")));
    // The context goes on: a job after the panic runs.
    assert_eq!(isolate(&job, |_| 1).ok(), Some(1));
    std::println!("isolate: {caught}");
}

/// A payload that is not text says so.
#[test]
fn a_payload_that_is_not_text_says_so() {
    let cx = sim_cx();
    let caught = isolate(&cx, |_| -> () { resume_unwind(Box::new(5u8)) }).err().expect("caught");
    assert_eq!(caught.said(), "a payload that is not text");
}

/// A process's exit is not a panic: it unwinds past `isolate`. Removing that arm (the cause)
/// would make this `Ok(Err(..))`.
#[test]
fn an_exit_is_passed_on() {
    let cx = sim_cx();
    let outer = catch_unwind(AssertUnwindSafe(|| isolate(&cx, |_| -> () { resume_unwind(Box::new(Exit { status: 4 })) })));
    let payload = outer.err().expect("the exit unwound past isolate");
    assert_eq!(payload.downcast_ref::<Exit>().map(|exit| exit.status), Some(4));
}

/// A caught panic resumed unwinds with its own payload.
#[test]
fn a_resumed_panic_keeps_its_payload() {
    let cx = sim_cx();
    let caught = isolate(&cx, |_| -> () { panic!("again") }).err().expect("caught");
    let outer = catch_unwind(AssertUnwindSafe(|| caught.resume()));
    let payload = outer.err().expect("resumed");
    assert_eq!(payload.downcast_ref::<&str>().copied(), Some("again"));
}

/// Off the pool there is no worker: the refusal names the span.
#[test]
fn an_inline_root_is_not_a_worker() {
    let cx = sim_cx();
    assert_eq!(cx.worker_id(), Err(NotAWorker::Outside { span: "main" }));
}

/// The thread name of worker 12, and its `Show`.
#[test]
fn a_thread_name_is_the_prefix_and_the_index() {
    let worker = PoolWorker::new(12);
    assert_eq!(worker.thread_name().as_str(), "runtime-worker-12");
    assert_eq!(PoolWorker::new(u32::MAX).thread_name().as_str(), "runtime-worker-4294967295");
    assert!(worker.thread_name().as_str().starts_with(THREAD_PREFIX));
}

fn native() -> Io {
    let root = std::env::temp_dir();
    let world = NativeWorld {
        root: &root,
        threads: 2,
        env: crate::env::Vars::given(std::vec::Vec::new()),
        args: crate::args::ArgList::given(std::vec::Vec::new()),
        host_name: Arc::from(""),
        seed: Some(7),
        above: 0,
        limits: Limits::USUAL,
    };
    let heap = crate::mem::Heap::of(blaze_own::testing::heap());
    Io::native_in_heap(blaze_core::testing::os(), world, heap).expect("a native world")
}

/// On a pool of two, a task handed to a worker reads that worker, and the thread it runs on
/// carries the name `thread_name` gives: the name is the pool's, not made up.
#[test]
fn a_task_on_a_worker_reads_its_worker_and_its_threads_name() {
    let running = pool::start(&Topology::flat(2), Plants::NONE).expect("the pool starts");
    let io = native();
    let frame = Frame::with_reserve(TASK_FRAME, Tag::Frames).expect("a root frame");
    let cx = Cx::root_on(Deadline::after(io.now(), Duration::from_secs(60)), frame, io.clone(), running.pool().clone());
    let until = std::time::Instant::now() + Duration::from_secs(5);
    while running.pool().arrived() != running.pool().workers() || running.pool().parked() != running.pool().workers() {
        assert!(std::time::Instant::now() < until, "the pool's workers did not all park within 5 s");
        std::thread::yield_now();
    }
    assert!(matches!(cx.worker_id(), Err(NotAWorker::Outside { .. })), "the root runs outside the pool");
    let scope = cx.scope();
    let task = scope.must_overlap("on a worker", TASK_FRAME, |cx| -> Result<(u32, bool), NotAWorker> {
        let worker = cx.worker_id()?;
        let thread = std::thread::current();
        Ok((worker.index(), thread.name() == Some(worker.thread_name().as_str())))
    });
    let task = match task {
        Ok(task) => task,
        Err(refused) => panic!("two parked workers, and must_overlap refused: {refused}"),
    };
    let (index, named) = task.join(&cx).expect("the task ran on a worker");
    scope.join(&cx).expect("the scope ends");
    assert!(index < 2, "worker {index} of a pool of two");
    assert!(named, "the worker's thread carries its thread_name");
    drop(cx);
    if let Err(hung) = running.stop(Duration::from_secs(5)) {
        panic!("the pool did not stop: {hung}");
    }
}
