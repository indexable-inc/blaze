use blaze_own::{Alloc, SharedAlloc};

/// Scoped scheduling and worker allocation for file splitting and outlining.
///
/// The driver owns the worker pool. A worker can reuse its frame for successive
/// jobs and reset it once a callback returns. Results use the shared allocator
/// so they can be returned to the calling thread.
pub trait OutlinePar {
    /// Storage for intermediate results that outlive a worker callback.
    fn shared_alloc(&self) -> SharedAlloc<'_>;

    /// Invoke work once for each job and join all callbacks before returning.
    /// Jobs may run in any order. The scratch allocator is local to the callback
    /// and must be usable until the callback returns.
    fn for_each_mut<T: Send>(&self, jobs: &mut [T], work: impl Fn(&mut T, Alloc<'_>) + Sync);
}
