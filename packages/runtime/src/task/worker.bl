//! Which worker of the pool a task runs on ([`crate::cx::Cx::worker_id`]), and the name its
//! thread carries for diagnostics (a debugger's, a profiler's, a crash report's).
//!
//! A task's worker is a fact of where it was placed (std.md, "Layouts": a started task never
//! changes its thread), so it is read from the task's placement, never from the thread. Code off
//! the pool (the entry's thread, an `Inline` root, a test's) gets the typed refusal
//! [`super::NotAWorker::Outside`] that [`super::PerWorker`] gives, never a made-up index.

use blaze_own::FixedString;
use blaze_text::{Put, Show, Writes as _};

/// What every pool worker's thread name starts with; the worker's index follows in decimal.
pub const THREAD_PREFIX: &str = "runtime-worker-";

/// The most bytes a thread name holds: the prefix and the ten digits of a `u32`.
const NAME_MOST: usize = THREAD_PREFIX.len() + 10;

/// A worker of a `Threads` pool: its index, below the pool's [`crate::cx::Cx::workers`].
/// Meaningful only with the pool it came from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PoolWorker(u32);

/// A worker thread's name, `runtime-worker-<index>`, held inline (no allocation).
#[derive(Clone, Copy)]
pub struct ThreadName(FixedString<NAME_MOST>);

impl PoolWorker {
    /// Worker `index` of the pool: only the task's placement makes one.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) const fn new(index: u32) -> PoolWorker {
        PoolWorker(index)
    }

    /// Its index in the pool. Free.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn index(self) -> u32 {
        self.0
    }

    /// The name its thread is started with ([`THREAD_PREFIX`] and its index): a few bytes
    /// written inline, no allocation; it always fits, so nothing is refused.
    #[blaze::nopanic(trusted = "FixedString<NAME_MOST> holds THREAD_PREFIX plus up to 10 u32 digits; copy_from_slice only copies equal-length slices")]
    #[blaze::noalloc(trusted = "FixedString<NAME_MOST> writes inline to a stack buffer without allocating")]
    #[blaze::nonblocking(trusted = "FixedString<NAME_MOST> writes inline to a stack buffer without blocking")]
    pub fn thread_name(self) -> ThreadName {
        let mut name = FixedString::new();
        name.str(THREAD_PREFIX).int(self.0);
        ThreadName(name)
    }
}

impl ThreadName {
    /// The name as text. Free.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

/// `worker <index>`.
impl Show for PoolWorker {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("worker ").int(self.0);
    }
}

/// The name as it is.
impl Show for ThreadName {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.as_str());
    }
}

impl core::fmt::Debug for ThreadName {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}
