//! A dropped join handle detaches. Aborting asks the worker to drop the future
//! before delivering cancellation, so awaiting the handle also waits for cleanup.

use crate::runtime::{Handle, Job, Queue, lock};
use std::any::Any;
use std::fmt;
use std::future::Future;
use std::io;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::task::{Context, Poll, Wake, Waker};

#[derive(Debug)]
pub enum JoinError {
    Panic(Box<dyn Any + Send>),
    Cancelled,
    Start(io::Error),
}

impl JoinError {
    pub fn is_cancelled(&self) -> bool {
        matches!(self, Self::Cancelled)
    }
}

impl fmt::Display for JoinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Panic(_) => f.write_str("task panicked"),
            Self::Cancelled => f.write_str("task cancelled"),
            Self::Start(e) => write!(f, "could not start task: {e}"),
        }
    }
}

impl std::error::Error for JoinError {}

struct ResultSlot<T> {
    waiter: Option<Waker>,
    output: Option<Result<T, JoinError>>,
}

struct Join<T> {
    result: Mutex<ResultSlot<T>>,
    aborted: AtomicBool,
}

impl<T> Join<T> {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            result: Mutex::new(ResultSlot { waiter: None, output: None }),
            aborted: AtomicBool::new(false),
        })
    }

    fn finish(&self, result: Result<T, JoinError>) {
        let mut slot = lock(&self.result);
        slot.output = Some(result);
        let waiter = slot.waiter.take();
        drop(slot);
        if let Some(waker) = waiter {
            waker.wake();
        }
    }
}

pub struct JoinHandle<T> {
    join: Arc<Join<T>>,
    task: Option<Weak<Task<T>>>,
}

impl<T> JoinHandle<T> {
    /// Tie this job's lifetime to its owner, including cancellation of that owner.
    pub fn abort_on_drop(self) -> Scoped<T> {
        Scoped(self)
    }

    /// A blocking closure already running must return on its own.
    pub fn abort(&self) {
        self.join.aborted.store(true, Ordering::Release);
        if let Some(task) = self.task.as_ref().and_then(Weak::upgrade) {
            task.schedule();
        }
    }

    fn failed(error: io::Error) -> Self {
        let join = Join::new();
        join.finish(Err(JoinError::Start(error)));
        Self { join, task: None }
    }
}

#[must_use = "dropping this handle cancels the job"]
pub struct Scoped<T>(JoinHandle<T>);

impl<T> Future for Scoped<T> {
    type Output = Result<T, JoinError>;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        Pin::new(&mut self.0).poll(cx)
    }
}

impl<T> Drop for Scoped<T> {
    fn drop(&mut self) {
        self.0.abort();
    }
}

impl<T> Future for JoinHandle<T> {
    type Output = Result<T, JoinError>;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let mut slot = lock(&self.join.result);
        match slot.output.take() {
            Some(output) => Poll::Ready(output),
            None => {
                slot.waiter = Some(cx.waker().clone());
                Poll::Pending
            }
        }
    }
}

struct Task<T> {
    id: usize,
    queue: Weak<Queue>,
    queued: AtomicBool,
    future: Mutex<Option<Pin<Box<dyn Future<Output = T> + Send>>>>,
    join: Arc<Join<T>>,
}

impl<T> Task<T> {
    fn schedule(&self) {
        if !self.queued.swap(true, Ordering::AcqRel) {
            if let Some(queue) = self.queue.upgrade() {
                queue.ready(self.id);
            }
        }
    }
}

impl<T: Send + 'static> Wake for Task<T> {
    fn wake(self: Arc<Self>) {
        self.schedule();
    }
}

impl<T: Send + 'static> Job for Task<T> {
    fn run(self: Arc<Self>) {
        let mut slot = lock(&self.future);
        let Some(future) = slot.as_mut() else { return };
        // A concurrent wake may have found this task queued already. Acquire
        // its writes (including abort) before polling on that wake's behalf.
        self.queued.swap(false, Ordering::Acquire);
        let waker = Waker::from(self.clone());
        let outcome = if self.join.aborted.load(Ordering::Acquire) {
            Err(JoinError::Cancelled)
        } else {
            match catch_unwind(AssertUnwindSafe(|| future.as_mut().poll(&mut Context::from_waker(&waker)))) {
                Ok(Poll::Ready(value)) => Ok(value),
                Ok(Poll::Pending) => return,
                Err(payload) => Err(JoinError::Panic(payload)),
            }
        };
        let completed = slot.take();
        drop(slot);
        if let Some(queue) = self.queue.upgrade() {
            queue.finish(self.id);
        }
        let dropped = catch_unwind(AssertUnwindSafe(|| drop(completed)));
        self.join.finish(dropped.map_err(JoinError::Panic).and(outcome));
    }

    fn cancel(&self) {
        let future = lock(&self.future).take();
        if let Some(future) = future {
            let dropped = catch_unwind(AssertUnwindSafe(|| drop(future)));
            self.join.finish(dropped.map_err(JoinError::Panic).and(Err(JoinError::Cancelled)));
        }
    }
}

pub fn spawn<F>(future: F) -> JoinHandle<F::Output>
where
    F: Future + Send + 'static,
    F::Output: Send + 'static,
{
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let runtime = match Handle::try_current() {
        Ok(runtime) => runtime,
        Err(error) => return JoinHandle::failed(error),
    };
    let task = Arc::new(Task {
        id: NEXT.fetch_add(1, Ordering::Relaxed),
        queue: Arc::downgrade(&runtime.0),
        queued: AtomicBool::new(true),
        future: Mutex::new(Some(Box::pin(future))),
        join: Join::new(),
    });
    let handle = JoinHandle { join: task.join.clone(), task: Some(Arc::downgrade(&task)) };
    runtime.0.start(task.id, task);
    handle
}

pub fn try_spawn_blocking<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> io::Result<JoinHandle<T>> {
    let runtime = Handle::try_current()?;
    let join = Join::new();
    let worker = join.clone();
    std::thread::Builder::new().spawn(move || {
        if worker.aborted.load(Ordering::Acquire) {
            worker.finish(Err(JoinError::Cancelled));
        } else {
            worker.finish(catch_unwind(AssertUnwindSafe(|| runtime.enter(run))).map_err(JoinError::Panic));
        }
    })?;
    Ok(JoinHandle { join, task: None })
}

pub fn spawn_blocking<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> JoinHandle<T> {
    try_spawn_blocking(run).unwrap_or_else(JoinHandle::failed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::Runtime;

    #[test]
    fn cancelling_owner_also_stops_its_child() {
        let runtime = Runtime::new().unwrap();
        runtime.block_on(async {
            let (sender, mut done) = crate::sync::mpsc::channel::<()>(1);
            let child = spawn(async move {
                std::future::pending::<()>().await;
                drop(sender);
            }).abort_on_drop();
            let owner = spawn(child);
            owner.abort();
            assert!(owner.await.unwrap_err().is_cancelled());
            assert_eq!(crate::time::timeout(std::time::Duration::from_secs(2), done.recv()).await, Ok(None));
        });
    }

    #[test]
    fn abort_drops_before_join() {
        let runtime = Runtime::new().unwrap();
        runtime.block_on(async {
            let guard = Arc::new(());
            let held = guard.clone();
            let job = spawn(async move {
                std::future::pending::<()>().await;
                drop(held);
            });
            job.abort();
            assert!(job.await.unwrap_err().is_cancelled());
            assert_eq!(Arc::strong_count(&guard), 1);
        });
    }

    #[test]
    fn blocking_thread_inherits_runtime() {
        let runtime = Runtime::new().unwrap();
        runtime.block_on(async {
            let job = spawn_blocking(|| Handle::try_current().unwrap().block_on(spawn(async { 42 })));
            assert_eq!(job.await.unwrap().unwrap(), 42);
        });
    }

    #[test]
    fn self_wake_during_poll_schedules_the_next_poll() {
        let runtime = Runtime::new().unwrap();
        runtime.block_on(async {
            let mut first = true;
            let job = spawn(std::future::poll_fn(move |cx| {
                if first {
                    first = false;
                    cx.waker().wake_by_ref();
                    Poll::Pending
                } else {
                    Poll::Ready(7)
                }
            }));
            assert_eq!(job.await.unwrap(), 7);
        });
    }
}
