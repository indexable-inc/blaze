//! Hosted driver for detached Send futures. A worker runs one poll at a time.
//! Timers and work share one condition variable, so changing the earliest
//! deadline or waking a task can never race a worker going to sleep.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::future::Future;
use std::io;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, Weak};
use std::task::{Context, Poll, Wake, Waker};
use std::thread;
use std::time::Instant;

pub(crate) fn lock<T>(value: &Mutex<T>) -> MutexGuard<'_, T> {
    value.lock().unwrap_or_else(|e| e.into_inner())
}

pub(crate) trait Job: Send + Sync {
    fn run(self: Arc<Self>);
    fn cancel(&self);
}

#[derive(Default)]
struct State {
    closed: bool,
    active: HashMap<usize, Arc<dyn Job>>,
    ready: VecDeque<usize>,
    timers: BTreeMap<(Instant, usize), Waker>,
}

#[derive(Default)]
pub(crate) struct Queue {
    state: Mutex<State>,
    changed: Condvar,
}

impl Queue {
    pub(crate) fn start(&self, id: usize, job: Arc<dyn Job>) {
        let mut state = lock(&self.state);
        if state.closed {
            drop(state);
            job.cancel();
            return;
        }
        state.active.insert(id, job);
        state.ready.push_back(id);
        self.changed.notify_one();
    }

    pub(crate) fn ready(&self, id: usize) {
        let mut state = lock(&self.state);
        if state.active.contains_key(&id) {
            state.ready.push_back(id);
            self.changed.notify_one();
        }
    }

    pub(crate) fn finish(&self, id: usize) {
        let job = lock(&self.state).active.remove(&id);
        drop(job);
    }

    pub(crate) fn register(&self, key: (Instant, usize), waker: Waker) {
        let mut state = lock(&self.state);
        if state.closed {
            return;
        }
        let previous = state.timers.insert(key, waker);
        if previous.is_none() && state.timers.first_key_value().is_some_and(|(&first, _)| first == key) {
            self.changed.notify_one();
        }
        drop(state);
        drop(previous);
    }

    pub(crate) fn unregister(&self, key: (Instant, usize)) {
        let old = lock(&self.state).timers.remove(&key);
        drop(old);
    }

    fn work(&self) {
        let mut state = lock(&self.state);
        while !state.closed {
            let wait = state.timers.first_key_value().map(|(&(when, _), _)| when.saturating_duration_since(Instant::now()));
            if wait.is_some_and(|d| d.is_zero()) {
                if let Some((_, waker)) = state.timers.pop_first() {
                    drop(state);
                    waker.wake();
                    state = lock(&self.state);
                }
            } else if let Some(id) = state.ready.pop_front() {
                if let Some(job) = state.active.get(&id).cloned() {
                    drop(state);
                    job.run();
                    state = lock(&self.state);
                }
            } else {
                state = match wait {
                    Some(delay) => self.changed.wait_timeout(state, delay).unwrap_or_else(|e| e.into_inner()).0,
                    None => self.changed.wait(state).unwrap_or_else(|e| e.into_inner()),
                };
            }
        }
    }
}

thread_local! {
    static CURRENT: RefCell<Weak<Queue>> = RefCell::new(Weak::new());
}

pub struct Handle(pub(crate) Arc<Queue>);

impl Handle {
    pub fn try_current() -> io::Result<Self> {
        CURRENT.with(|slot| slot.borrow().upgrade()).map(Self).ok_or_else(|| io::Error::other("no task runtime on this thread"))
    }

    pub(crate) fn enter<R>(&self, run: impl FnOnce() -> R) -> R {
        struct Restore(Weak<Queue>);
        impl Drop for Restore {
            fn drop(&mut self) {
                CURRENT.with(|slot| slot.replace(self.0.clone()));
            }
        }
        let _restore = Restore(CURRENT.with(|slot| slot.replace(Arc::downgrade(&self.0))));
        run()
    }

    pub fn block_on<F: Future>(&self, future: F) -> F::Output {
        self.enter(|| {
            let parker = Arc::new(Parker::default());
            let waker = Waker::from(parker.clone());
            let mut cx = Context::from_waker(&waker);
            let mut future = std::pin::pin!(future);
            loop {
                if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
                    return output;
                }
                let mut ready = parker.changed.wait_while(lock(&parker.ready), |ready| !*ready).unwrap_or_else(|e| e.into_inner());
                *ready = false;
            }
        })
    }
}

#[derive(Default)]
struct Parker {
    ready: Mutex<bool>,
    changed: Condvar,
}

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        *lock(&self.ready) = true;
        self.changed.notify_one();
    }
}

pub struct Runtime {
    handle: Handle,
    workers: Vec<thread::JoinHandle<()>>,
}

impl Runtime {
    pub fn new() -> io::Result<Self> {
        let mut runtime = Self { handle: Handle(Arc::new(Queue::default())), workers: Vec::new() };
        for _ in 0..4 {
            let worker = Handle(runtime.handle.0.clone());
            runtime.workers.push(thread::Builder::new().spawn(move || worker.enter(|| worker.0.work()))?);
        }
        Ok(runtime)
    }

    pub fn block_on<F: Future>(&self, future: F) -> F::Output {
        self.handle.block_on(future)
    }
}

impl Drop for Runtime {
    fn drop(&mut self) {
        let queue = &self.handle.0;
        let mut state = lock(&queue.state);
        state.closed = true;
        let active = std::mem::take(&mut state.active);
        let timers = std::mem::take(&mut state.timers);
        drop(state);
        queue.changed.notify_all();
        drop(timers);
        for worker in self.workers.drain(..) {
            if worker.thread().id() != thread::current().id() {
                if let Err(payload) = worker.join() {
                    std::panic::resume_unwind(payload);
                }
            }
        }
        for job in active.into_values() {
            job.cancel();
        }
    }
}
