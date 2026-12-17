//! A running model: its threads, objects and path, and the operations the shims do on them.
//!
//! Every shim operation is [`op`]: name the operation (its object, and whether it is a load, a
//! store, a read-modify-write or a lock), let the explorer pick the thread that runs next (the
//! schedule point, loom's `branch`), and when this thread runs again, do it. The runtime lives
//! in a thread-local `RefCell` and is borrowed only inside the explorer's own code, never across
//! a switch or a call into the program, so all of it is safe code.

use core::{
    any::Any,
    cell::RefCell,
    panic::Location,
    sync::atomic::{AtomicU64, Ordering::Relaxed},
};
use std::{collections::VecDeque, rc::Rc, sync::Arc};

use crate::{
    clock::{Clock, MAX_THREADS, Tid},
    coro,
    path::{Mark, Path, Stuck},
};

pub(crate) mod locks;
pub(crate) mod memory;

pub(crate) type At = &'static Location<'static>;

thread_local! {
    static RT: RefCell<Option<Box<Runtime>>> = const { RefCell::new(None) };
}

/// Executions of every model, so an object's id from an earlier execution never matches.
static EPOCHS: AtomicU64 = AtomicU64::new(1);

/// Object ids: the execution's epoch above, the object's index plus one below.
const INDEX_BITS: u32 = 24;

/// How an operation depends on others of its object (loom's `Action`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    Load,
    Store,
    Rmw,
    /// Depends on every other operation of the object.
    Opaque,
    /// Also touches a second object (SC order or a mutex released by a wait).
    Also(u32),
    /// A read lock: blocked by a writer.
    Read,
    /// A lock or a write lock: blocked by any holder.
    Write,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Op {
    pub(crate) obj: u32,
    pub(crate) kind: Kind,
}

/// The last access of an object, for DPOR: where in the path, and the accessing thread's DPOR
/// clock then.
#[derive(Clone, Copy, Debug)]
struct Access {
    /// One past the last safe scheduling point, or zero before the first.
    point: u32,
    dpor: Clock,
}

/// What a blocked thread waits for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Wait {
    /// A lock, or a once cell being initialized, to be released.
    Object(u32),
    /// A condition variable's notification.
    Notify(u32),
    Join(u8),
    Park,
    /// The timeout becomes runnable after the first handoff.
    TimedPark,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum State {
    Runnable,
    Blocked(Wait),
    /// Runnable, but lets others run first (loom's `Yield`).
    Yield,
    Terminated,
}

pub(crate) struct Thread {
    pub(crate) state: State,
    /// The operation it waits at, at its schedule point.
    pub(crate) op: Option<Op>,
    /// What happens before its next event.
    pub(crate) clock: Clock,
    /// What a relaxed load read, to be acquired by an acquire fence (Miri's `fence_acquire`).
    pub(crate) fence_acquire: Clock,
    /// Its clock at its last release fence (Miri's `fence_release`).
    pub(crate) fence_release: Clock,
    /// DPOR's clock: its dependent accesses' order (loom's `dpor_vv`).
    dpor: Clock,
    /// Its own clock at its last yield.
    pub(crate) last_yield: Option<u32>,
    yields: u32,
    /// The threads that could run at its last yield and have not run since, a bit each: it
    /// stays `Yield` while any of them can run (CHESS's fair schedule, Musuvathi and Qadeer,
    /// PLDI 2008), so two spinners cannot hand the run to each other forever past the thread
    /// both wait for.
    behind: u32,
    /// An unpark not yet consumed by a park, and what the unparkers knew.
    token: bool,
    park_spurious: bool,
    unparked: Clock,
    /// Its `thread_local!` values, by key. An `Rc`, so a value lent to `LocalKey::with` stays
    /// alive while the runtime is not borrowed.
    // dyn: a key's value of the test's own type, made once per thread and key.
    pub(crate) locals: Vec<(usize, Rc<dyn Any>)>,
    pub(crate) dropping_locals: bool,
    /// Where its last operation was, and what it was, for reports.
    at: Option<At>,
    what: &'static str,
    pub(crate) name: Option<Arc<str>>,
}

impl Thread {
    fn new() -> Thread {
        Thread {
            state: State::Runnable,
            op: None,
            clock: Clock::ZERO,
            fence_acquire: Clock::ZERO,
            fence_release: Clock::ZERO,
            dpor: Clock::ZERO,
            last_yield: None,
            yields: 0,
            behind: 0,
            token: false,
            park_spurious: false,
            unparked: Clock::ZERO,
            // alloc: none until the thread's first `thread_local!` (`Vec::new` is free)
            locals: Vec::new(),
            dropping_locals: false,
            at: None,
            what: "start",
            name: None,
        }
    }

    fn runnable(&self) -> bool {
        self.state == State::Runnable
    }

    /// It can run, now or once the threads it yielded to have.
    fn can_run(&self) -> bool {
        matches!(self.state, State::Runnable | State::Yield)
    }
}

const _: () = assert!(MAX_THREADS <= core::mem::size_of::<u32>() * 8, "`Thread::behind` holds a bit a thread");

/// The threads in `threads` that can run, now or after their yield, a bit each.
fn can_run(threads: &[Thread]) -> u32 {
    threads.iter().enumerate().filter(|(_, it)| it.can_run()).fold(0, |all, (at, _)| all | 1 << at)
}

pub(crate) enum Object {
    /// Object 0 orders SC operations for DPOR without synchronizing their clocks.
    Fence,
    /// Objects `1..=MAX_THREADS`: each thread's park token.
    Park,
    Atomic(memory::Atomic),
    Cell(memory::Cell),
    Mutex(locks::Mutex),
    RwLock(locks::RwLock),
    Condvar(locks::Condvar),
    Once(locks::Once),
}

pub(crate) struct Entry {
    pub(crate) obj: Object,
    last: Option<Access>,
}

impl Op {
    fn objects(self) -> impl Iterator<Item = u32> {
        let second = match self.kind {
            Kind::Also(obj) => Some(obj),
            Kind::Load | Kind::Store | Kind::Rmw | Kind::Opaque | Kind::Read | Kind::Write => None,
        };
        core::iter::once(self.obj).chain(second)
    }
}

pub(crate) const FENCE: u32 = 0;

pub(crate) fn park_object(thread: Tid) -> u32 {
    1 + u32::from(thread_id(thread))
}

pub(crate) fn thread_id(thread: Tid) -> u8 {
    match u8::try_from(thread) {
        Ok(id) if thread < MAX_THREADS => id,
        Ok(_) | Err(_) => crate::fail(format!("blaze-check: invalid thread {thread}")),
    }
}

pub(crate) struct Runtime {
    pub(crate) threads: Vec<Thread>,
    pub(crate) active: Option<Tid>,
    /// An execution is under way and the active thread runs its program.
    running: bool,
    pub(crate) objects: Vec<Entry>,
    pub(crate) path: Path,
    epoch: u64,
    /// Threads spawned since the explorer last looked, with their bodies.
    pub(crate) spawned: Vec<(Tid, coro::Job)>,
    pub(crate) finding: Option<String>,
    max_threads: usize,
    /// Per thread, the path position plus one of the access its pending operation last asked
    /// DPOR to backtrack to (0: none). Within an execution that call does the same thing each
    /// time it is repeated (a past branch's marks and runs don't change), so it is made once.
    backtracked: [u32; MAX_THREADS],
    /// Loads and spurious choices may advance the path without allowing a switch.
    safe_point: u32,
    /// A load's candidate stores, reused.
    pub(crate) candidates: Vec<usize>,
    /// Each atomic's stores in modification order, by object index. Kept across executions:
    /// the object at an index is most often the same atomic in the next execution (they differ
    /// only past the branch that changed), so its history's capacity is reused and a warm store
    /// allocates nothing.
    pub(crate) histories: Vec<VecDeque<memory::Store>>,
    /// Raw bytes tracked by `cell::read`, `write` and `free`.
    pub(crate) bytes: memory::ByteMap,
}

impl Runtime {
    pub(crate) fn new(path: Path, max_threads: usize) -> Runtime {
        Runtime {
            threads: Vec::with_capacity(MAX_THREADS),
            active: None,
            running: false,
            // alloc: none until used; kept across executions
            objects: Vec::new(),
            path,
            epoch: 0,
            // alloc: none until used; kept across executions
            spawned: Vec::new(),
            finding: None,
            max_threads: max_threads.clamp(1, MAX_THREADS),
            backtracked: [0; MAX_THREADS],
            safe_point: 0,
            candidates: Vec::with_capacity(memory::HISTORY),
            // alloc: none until used; kept across executions
            histories: Vec::new(),
            bytes: memory::ByteMap::default(),
        }
    }

    /// Readies an execution: one thread, the reserved objects, nothing seen.
    pub(crate) fn begin(&mut self) {
        self.epoch = EPOCHS.fetch_add(1, Relaxed);
        if self.epoch >= 1 << (64 - INDEX_BITS) {
            crate::fail("blaze-check: execution ids exhausted");
        }
        self.threads.clear();
        self.threads.push(Thread::new());
        self.active = Some(0);
        self.running = true;
        self.objects.clear();
        let reserved = core::iter::once(Object::Fence).chain((0..MAX_THREADS).map(|_| Object::Park));
        for obj in reserved {
            self.objects.push(Entry { obj, last: None });
        }
        self.spawned.clear();
        self.finding = None;
        self.backtracked = [0; MAX_THREADS];
        self.safe_point = 0;
        self.bytes.clear();
    }

    /// Ends an execution. Its objects hold nothing on the heap (histories stay in
    /// `histories`, cleared when their index is next made), so they go with the next `begin`.
    pub(crate) fn end(&mut self) {
        self.running = false;
        self.active = None;
    }

    pub(crate) fn current(&self) -> Tid {
        match self.active {
            Some(thread) => thread,
            None => crate::fail("blaze-check: an operation with no thread running"),
        }
    }

    pub(crate) fn thread(&self, thread: Tid) -> Result<&Thread, String> {
        self.threads.get(thread).ok_or_else(|| format!("blaze-check: unknown thread {thread}"))
    }

    pub(crate) fn thread_mut(&mut self, thread: Tid) -> Result<&mut Thread, String> {
        self.threads.get_mut(thread).ok_or_else(|| format!("blaze-check: unknown thread {thread}"))
    }

    fn object_mut(&mut self, obj: u32) -> Result<&mut Object, String> {
        self.objects.get_mut(crate::index(obj)).map(|entry| &mut entry.obj)
            .ok_or_else(|| format!("blaze-check: unknown object {obj}"))
    }

    fn record_failure(&mut self, found: String) {
        self.finding.get_or_insert(found);
    }

    /// The index of the object `id` names in this execution, made by `make` if it names none.
    pub(crate) fn object(
        &mut self,
        id: &AtomicU64,
        make: impl FnOnce(&mut Runtime) -> Object,
    ) -> u32 {
        let raw = id.load(Relaxed);
        if raw >> INDEX_BITS == self.epoch {
            let encoded = raw & ((1 << INDEX_BITS) - 1);
            return match u32::try_from(encoded) {
                Ok(0) | Err(_) => crate::fail("blaze-check: malformed object id"),
                Ok(index) => index - 1,
            };
        }
        let obj = make(self);
        let index = match u32::try_from(self.objects.len()) {
            Ok(index) if index < (1 << INDEX_BITS) - 1 => index,
            Ok(_) | Err(_) => crate::fail("blaze-check: more than 2^24 objects in one execution"),
        };
        self.objects.push(Entry { obj, last: None });
        id.store(self.epoch << INDEX_BITS | (u64::from(index) + 1), Relaxed);
        index
    }

    pub(crate) fn note(&mut self, at: At, what: &'static str) {
        let thread = self.current();
        match self.thread_mut(thread) {
            Ok(th) => {
                th.at = Some(at);
                th.what = what;
            }
            Err(found) => self.record_failure(found),
        }
    }

    /// The running thread's next event: its clock moves on.
    pub(crate) fn tick(&mut self) -> Tid {
        let thread = self.current();
        match self.thread_mut(thread) {
            Ok(th) => { th.clock.tick(thread); }
            Err(found) => self.record_failure(found),
        }
        thread
    }

    pub(crate) fn stuck(&self, stuck: Stuck) -> String {
        match stuck {
            // alloc: a finding's or an error's text, made once, when the model stops
            Stuck::TooLong(max) => format!(
                "an execution passed {max} branches: a loop that waits for another thread \
                 without `thread::yield_now` or `hint::spin_loop`, or a model too long for \
                 `max_branches`"
            ),
            // alloc: a finding's or an error's text, made once, when the model stops
            Stuck::Nondeterministic(at, what) => format!(
                "the model is not deterministic: at branch {at}, {what} (does it read a clock, \
                 a random number, or a static an earlier execution changed?)"
            ),
            // alloc: a finding's or an error's text, made once, when the model stops
            Stuck::BadReplay(at, what) => {
                format!("the replayed schedule does not fit: at branch {at}, {what}")
            }
        }
    }

    /// Picks the thread to run next, as loom's `Execution::schedule`: first DPOR's backtrack
    /// points for every thread whose next operation depends on an access it is not ordered
    /// after, then the branch. Says whether the running thread changes.
    pub(crate) fn schedule(&mut self) -> Result<bool, String> {
        let current = self.active;
        for (thread, th) in self.threads.iter().enumerate() {
            let Some(op) = th.op else { continue };
            for obj in op.objects() {
                let entry = self.objects.get(crate::index(obj))
                    .ok_or_else(|| format!("blaze-check: unknown scheduled object {obj}"))?;
                let Some(access) = entry.last else { continue };
                let last = self.backtracked.get_mut(thread).ok_or("too many threads")?;
                if access.point != 0 && *last != access.point
                    && !access.dpor.le(&th.dpor)
                {
                    *last = access.point;
                    self.path.backtrack(crate::index(access.point - 1), thread);
                }
            }
        }
        // The panic state belongs to the host thread. Destructors still conflict
        // with pending operations, but form one run with the last safe choice.
        if std::thread::panicking() {
            let me = self.current();
            if !self.thread(me)?.can_run() {
                return Err(format!("{} cannot block during unwinding", self.describe(me)));
            }
            self.record_access(me)?;
            return Ok(false);
        }
        if let Some(found) = self.finding.take() {
            return Err(found);
        }
        let initial = match current {
            Some(it) if self.thread(it)?.runnable() => Some(it),
            Some(_) | None => self.threads.iter().enumerate()
                .filter(|(_, th)| th.runnable())
                .min_by_key(|(_, th)| th.yields)
                .map(|(it, _)| it),
        };
        let mut marks = [Mark::Disabled; MAX_THREADS];
        for (thread, th) in self.threads.iter().enumerate() {
            *marks.get_mut(thread).ok_or("too many threads")? = if Some(thread) == initial {
                Mark::Active
            } else if th.state == State::Yield {
                Mark::Yield
            } else if th.runnable() {
                Mark::Skip
            } else {
                Mark::Disabled
            };
        }
        let next = self.path.branch_thread(marks).map_err(|stuck| self.stuck(stuck))?;
        let Some(next) = next else {
            if self.threads.iter().all(|it| it.state == State::Terminated) {
                self.active = None;
                return Ok(true);
            }
            return Err(self.deadlock());
        };
        self.active = Some(next);
        self.safe_point = u32::try_from(self.path.pos())
            .map_err(|error| format!("blaze-check: DPOR schedule position exhausted: {error}"))?;
        self.record_access(next)?;
        if let Some(previous) = current {
            let th = self.thread_mut(previous)?;
            if th.state == State::Blocked(Wait::TimedPark) {
                th.state = State::Runnable;
            }
        }
        let live = can_run(&self.threads);
        for (thread, th) in self.threads.iter_mut().enumerate() {
            th.behind &= !(1 << next);
            if th.state == State::Yield && (thread == next || th.behind & live == 0) {
                th.state = State::Runnable;
            }
        }
        Ok(current != Some(next))
    }

    fn record_access(&mut self, next: Tid) -> Result<(), String> {
        let th = self.threads.get_mut(next).ok_or("unknown scheduled thread")?;
        if let Some(op) = th.op {
            // Serialize reads conservatively too. Otherwise the last load can
            // hide another thread's concurrent load from a subsequent writer.
            for obj in op.objects() {
                if let Some(access) = self.objects.get(crate::index(obj)).ok_or("unknown DPOR object")?.last {
                    th.dpor.join(&access.dpor);
                }
            }
            th.dpor.tick(next);
            let access = Access { point: self.safe_point, dpor: th.dpor };
            for obj in op.objects() {
                self.objects.get_mut(crate::index(obj)).ok_or("unknown DPOR object")?.last = Some(access);
            }
        }
        Ok(())
    }

    fn deadlock(&self) -> String {
        // alloc: a finding's or an error's text, made once, when the model stops
        let mut out = String::from("deadlock: no thread can run and not every thread has ended");
        for (thread, th) in self.threads.iter().enumerate() {
            let state = match th.state {
                State::Terminated => continue,
                State::Blocked(Wait::Object(_)) => "waits for a lock or a once cell",
                State::Blocked(Wait::Notify(_)) => "waits on a condition variable",
                State::Blocked(Wait::Join(_)) => "joins a thread",
                State::Blocked(Wait::Park | Wait::TimedPark) => "is parked",
                State::Runnable | State::Yield => "can run",
            };
            // alloc: a finding's or an error's text, made once, when the model stops
            out.push_str(&format!("\n  {}: {state}", self.describe(thread)));
        }
        out
    }

    /// A thread for reports: its index, its name, and its last operation and where.
    pub(crate) fn describe(&self, thread: Tid) -> String {
        let Some(th) = self.threads.get(thread) else {
            return format!("unknown thread {thread}");
        };
        // alloc: a finding's or an error's text, made once, when the model stops
        let name = th.name.as_deref().map(|it| format!(" ({it})")).unwrap_or_default();
        match th.at {
            // alloc: a finding's or an error's text, made once, when the model stops
            Some(at) => format!("thread {thread}{name}, last at {at} ({})", th.what),
            // alloc: a finding's or an error's text, made once, when the model stops
            None => format!("thread {thread}{name}, before its first operation"),
        }
    }

    /// Makes runnable every thread blocked on `wait`.
    pub(crate) fn wake(&mut self, wait: Wait) {
        for th in &mut self.threads {
            if th.state == State::Blocked(wait) {
                th.state = State::Runnable;
            }
        }
    }

    /// Blocks every other thread waiting at an operation of `obj` that `blocks` says cannot go
    /// on now (loom's `post_acquire`).
    pub(crate) fn block_others(&mut self, obj: u32, blocks: impl Fn(Kind) -> bool) {
        let me = self.current();
        for (thread, th) in self.threads.iter_mut().enumerate() {
            if thread != me && th.runnable()
                && th.op.is_some_and(|op| op.obj == obj && blocks(op.kind))
            {
                th.state = State::Blocked(Wait::Object(obj));
            }
        }
    }
}

/// `f` on the runtime of the model running this thread; `None` outside a model (or between
/// its executions, or on the explorer's own stack).
pub(crate) fn with<R>(f: impl FnOnce(&mut Runtime) -> R) -> Option<R> {
    if !coro::inside() {
        return None;
    }
    explorer(|rt| match rt {
        Some(rt) if rt.running && rt.active.is_some() => Some(f(rt)),
        Some(_) | None => None,
    })
}

/// Borrow the explorer's runtime slot only for the duration of `f`.
pub(crate) fn explorer<R>(f: impl FnOnce(&mut Option<Box<Runtime>>) -> R) -> R {
    RT.with(|cell| f(&mut cell.borrow_mut()))
}

/// Records a finding and leaves the running thread for good: the explorer stops the execution
/// and never resumes it.
pub(crate) fn stop(found: String) -> ! {
    // A failed operation requiring a result (e.g. a contended lock in
    // Drop) cannot fabricate a guard or suspend the host's unwinding stack.
    if std::thread::panicking() || !coro::inside() {
        crate::fail(found);
    }
    explorer(|rt| {
        if let Some(rt) = rt {
            if rt.finding.is_none() {
                rt.finding = Some(found);
            }
        }
    });
    coro::suspend();
    crate::fail("blaze-check: a thread resumed after a finding")
}

/// Switches away if the schedule said so, or stops at a finding. When all the explorer would
/// do is resume the thread the schedule picked (no new thread to start), the switch goes
/// straight to it.
fn go_on(switch: Result<bool, String>) {
    match switch {
        Ok(true) => {
            let next = with(|rt| if rt.spawned.is_empty() { rt.active } else { None }).flatten();
            if !next.is_some_and(coro::switch_to) {
                coro::suspend();
            }
        }
        Ok(false) => {}
        Err(found) => stop(found),
    }
}

/// One operation of the running model thread; `None` outside a model, where the caller does
/// the plain one. `prepare` names it (making its object), and may block the thread; after the
/// schedule point `act` does it, with the thread's clock moved on.
pub(crate) fn op<R>(
    at: At,
    what: &'static str,
    prepare: impl FnOnce(&mut Runtime) -> Result<Op, String>,
    act: impl FnOnce(&mut Runtime) -> Result<R, String>,
) -> Option<R> {
    let switch = with(|rt| {
        rt.note(at, what);
        let op = prepare(rt)?;
        let thread = rt.current();
        rt.thread_mut(thread)?.op = Some(op);
        rt.schedule()
    })?;
    go_on(switch);
    let done = with(|rt| {
        let thread = rt.tick();
        let done = act(rt);
        rt.thread_mut(thread)?.op = None;
        if !std::thread::panicking() {
            if let Some(found) = rt.finding.take() {
                return Err(found);
            }
        }
        done
    })
    .unwrap_or_else(|| Err(String::from("blaze-check: a model thread resumed outside its model")));
    match done {
        Ok(done) => Some(done),
        Err(found) => stop(found),
    }
}

/// A wait or yield. Return false when a destructor tried to block. Report
/// that finding once the host can leave this stack without a second panic.
fn reschedule(f: impl FnOnce(&mut Runtime)) -> bool {
    let switch = with(|rt| {
        let thread = rt.current();
        let state = match rt.thread(thread) {
            Ok(th) => th.state,
            Err(found) => return Some(Err(found)),
        };
        f(rt);
        let th = match rt.thread_mut(thread) {
            Ok(th) => th,
            Err(found) => return Some(Err(found)),
        };
        th.op = None;
        if std::thread::panicking() && matches!(th.state, State::Blocked(_)) {
            th.state = state;
            if rt.finding.is_none() {
                rt.finding = Some(format!("{} cannot block during unwinding", rt.describe(thread)));
            }
            return None;
        }
        Some(rt.schedule())
    })
    .unwrap_or_else(|| Some(Err(String::from("blaze-check: a model thread outside its model"))));
    let Some(switch) = switch else { return false };
    go_on(switch);
    true
}

/// Returns false if the wait was rejected during unwinding.
pub(crate) fn block(wait: Wait) -> bool {
    reschedule(|rt| {
        let thread = rt.current();
        match rt.thread_mut(thread) {
            Ok(th) => th.state = State::Blocked(wait),
            Err(found) => rt.record_failure(found),
        }
    })
}

/// A predicate loop must let the destructor return so the explorer can
/// report a rejected wait, even if the predicate still holds.
pub(crate) fn wait_rejected() -> bool {
    with(|rt| rt.finding.is_some()).unwrap_or(false)
}

pub(crate) fn yield_now(at: At) -> Option<()> {
    with(|_| ())?;
    if std::thread::panicking() {
        return Some(());
    }
    reschedule(|rt| {
        rt.note(at, "yield");
        let thread = rt.current();
        let behind = can_run(&rt.threads) & !(1 << thread);
        let th = match rt.thread_mut(thread) {
            Ok(th) => th,
            Err(found) => return rt.record_failure(found),
        };
        th.state = State::Yield;
        th.behind = behind;
        th.last_yield = Some(th.clock.get(thread));
        match th.yields.checked_add(1) {
            Some(count) => th.yields = count,
            None => rt.record_failure(String::from("blaze-check: yield count exhausted")),
        }
    });
    Some(())
}

/// A new model thread running `body`; its index and its execution's epoch.
pub(crate) fn spawn(at: At, name: Option<Arc<str>>, body: coro::Job) -> Option<(Tid, u64)> {
    let spawned = with(move |rt| {
        rt.note(at, "spawn");
        let parent = rt.current();
        let thread = rt.threads.len();
        if thread >= rt.max_threads {
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "{} spawns a thread past the model's {} (the most is {MAX_THREADS})",
                rt.describe(parent),
                rt.max_threads
            ));
        }
        let mut th = Thread::new();
        th.name = name;
        let source = rt.thread_mut(parent)?;
        th.clock = source.clock;
        th.dpor = source.dpor;
        th.clock.tick(thread);
        source.clock.tick(parent);
        rt.threads.push(th);
        rt.spawned.push((thread, body));
        Ok((thread, rt.epoch))
    })?;
    match spawned {
        Ok(spawned) => Some(spawned),
        Err(found) => stop(found),
    }
}

/// The running thread's body returned: its `thread_local!` values are dropped (on its own
/// stack: their destructors may do operations), then it ends.
pub(crate) fn thread_end() {
    let locals = with(|rt| {
        let thread = rt.current();
        let th = match rt.thread_mut(thread) {
            Ok(th) => th,
            Err(found) => {
                rt.record_failure(found);
                return Vec::new();
            }
        };
        th.dropping_locals = true;
        core::mem::take(&mut th.locals)
    });
    let mut locals = locals.unwrap_or_default();
    while let Some((_, value)) = locals.pop() {
        drop(value);
    }
    let switch = with(|rt| {
        let thread = rt.current();
        let th = rt.thread_mut(thread)?;
        th.state = State::Terminated;
        th.op = None;
        th.what = "end";
        rt.wake(Wait::Join(thread_id(thread)));
        rt.schedule()
    })
    .unwrap_or_else(|| Err(String::from("blaze-check: a model thread ended outside its model")));
    if let Err(found) = switch {
        stop(found);
    }
}

/// Waits for `thread` to end; its events happen before the caller's next.
/// A rejected wait cannot acquire the unfinished thread's clock.
pub(crate) fn join(at: At, thread: Tid) -> Option<()> {
    with(|rt| rt.note(at, "join"))?;
    let joined = reschedule(|rt| {
        let me = rt.current();
        match rt.thread(thread) {
            Ok(th) if th.state == State::Terminated => {}
            Ok(_) => match rt.thread_mut(me) {
                Ok(th) => th.state = State::Blocked(Wait::Join(thread_id(thread))),
                Err(found) => rt.record_failure(found),
            },
            Err(found) => rt.record_failure(found),
        }
    });
    if !joined {
        return None;
    }
    with(|rt| {
        let me = rt.tick();
        let source = rt.thread(thread)?;
        let (clock, dpor) = (source.clock, source.dpor);
        let dest = rt.thread_mut(me)?;
        dest.clock.join(&clock);
        dest.dpor.join(&dpor);
        Ok::<(), String>(())
    })?.unwrap_or_else(|found| stop(found));
    Some(())
}

/// A timed park races with unpark directly. Untimed parks explore one
/// spurious return per thread, then require an actual token.
pub(crate) fn park(at: At, timed: bool) -> Option<()> {
    let me = with(|rt| rt.current())?;
    let parked = op(
        at,
        "park",
        |_| Ok(Op { obj: park_object(me), kind: Kind::Opaque }),
        |rt| {
            let th = rt.thread_mut(me)?;
            if th.token {
                th.token = false;
                let unparked = th.unparked;
                th.clock.join(&unparked);
                return Ok(false);
            }
            if timed {
                // Expire now, or give another runnable thread a free turn
                // before the timeout becomes eligible to consume a token.
                if !rt.threads.iter().enumerate().any(|(id, other)| id != me && other.runnable()) {
                    return Ok(false);
                }
                return rt.path.branch_spurious().map(|expire| !expire).map_err(|s| rt.stuck(s));
            }
            if !rt.thread(me)?.park_spurious {
                let spur = rt.path.branch_spurious().map_err(|stuck| rt.stuck(stuck))?;
                if spur {
                    rt.thread_mut(me)?.park_spurious = true;
                    return Ok(false);
                }
            }
            Ok(true)
        },
    )?;
    if parked {
        if !block(if timed { Wait::TimedPark } else { Wait::Park }) {
            return Some(());
        }
        // A second unpark can coalesce with the first or arrive after
        // consumption and supply a token to the next park.
        let consumed = op(
            at,
            "park (consume)",
            |_| Ok(Op { obj: park_object(me), kind: Kind::Opaque }),
            |rt| {
                let th = rt.thread_mut(me)?;
                if !th.token {
                    if !timed {
                        return Err(String::from("blaze-check: resumed park without a token"));
                    }
                    return Ok(());
                }
                th.token = false;
                th.clock.join(&th.unparked);
                Ok(())
            },
        );
        if consumed.is_none() {
            stop(String::from("blaze-check: a parked thread left its model"));
        }
    }
    Some(())
}

/// `Thread::unpark` of model thread `thread` of the execution `epoch`.
pub(crate) fn unpark(at: At, thread: Tid, epoch: u64) -> Option<()> {
    let current = with(|rt| rt.epoch == epoch && thread < rt.threads.len())?;
    if !current {
        stop(String::from("unpark of a thread from another execution"));
    }
    op(
        at,
        "unpark",
        |_| Ok(Op { obj: park_object(thread), kind: Kind::Opaque }),
        |rt| {
            let me = rt.current();
            let clock = rt.thread(me)?.clock;
            let th = rt.thread_mut(thread)?;
            th.unparked.join(&clock);
            match th.state {
                State::Blocked(Wait::Park | Wait::TimedPark) => {
                    th.token = true;
                    th.state = State::Runnable;
                }
                State::Terminated => {}
                State::Runnable | State::Yield
                | State::Blocked(Wait::Object(_) | Wait::Notify(_) | Wait::Join(_)) => th.token = true,
            }
            Ok(())
        },
    )
}

/// The running model thread and its execution's epoch.
pub(crate) fn current() -> Option<(Tid, u64)> {
    with(|rt| (rt.current(), rt.epoch))
}

/// The name the running model thread was spawned with.
pub(crate) fn current_name() -> Option<Option<Arc<str>>> {
    with(|rt| {
        let thread = rt.current();
        // clone: a reference count, for `thread::current().name()`
        rt.threads.get(thread).and_then(|th| th.name.clone())
    })
}

/// Whether the caller is a thread of a running model.
pub(crate) fn in_model() -> bool {
    with(|_| ()).is_some()
}
