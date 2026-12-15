//! Host-only scheduling. All workers return before the borrowed inputs change.

use blaze_bootstrap::codegen::EmitWorker;
use blaze_bootstrap::front::{BodyRunner, BodySlot, FrozenBodies, SerialRunner};
use blaze_bootstrap::guarded::Buffer;
use blaze_own::HeapArena;
use core::sync::atomic::{AtomicUsize, Ordering};

mod export;
mod outline;

pub use export::BootstrapExportRunner;
pub use outline::BootstrapPar;

pub fn jobs() -> usize {
    if let Ok(value) = std::env::var("BLAZE_BOOTSTRAP_JOBS") {
        if let Ok(n) = value.as_str().parse::<usize>() {
            return n.max(1);
        }
    }
    let n = cpu_count();
    if n == 0 { 4 } else { n.min(12) }
}

#[cfg(mblaze)]
unsafe extern "C" {
    fn mb_std_cpu_count() -> usize;
    fn mb_std_run_workers(base: *mut u8, count: usize, stride: usize, run: extern "C" fn(*mut u8));
}

#[cfg(mblaze)]
fn cpu_count() -> usize {
    // SAFETY: sysconf takes no borrowed data and returns zero here on failure.
    unsafe { mb_std_cpu_count() }
}

#[cfg(mblaze)]
struct Task<'s, T, F> {
    slot: &'s mut T,
    run: &'s F,
}

#[cfg(mblaze)]
extern "C" fn run_task<T: Send, F: Fn(&mut T) + Sync>(ptr: *mut u8) {
    // SAFETY: dispatch pairs this specialization with a live, aligned Task<T, F>
    // array. The shim invokes the callback exactly once per distinct element.
    let task = unsafe { &mut *(ptr as *mut Task<'_, T, F>) };
    (task.run)(task.slot);
}

#[cfg(mblaze)]
fn dispatch<T: Send, F: Fn(&mut T) + Sync>(slots: &mut [T], f: F) {
    if slots.len() <= 1 {
        for slot in slots {
            f(slot);
        }
        return;
    }
    // The C99 host's std Vec lacks drop glue. One right-sized arena block
    // owns the task descriptors until all callbacks have joined.
    let arena = HeapArena::with_chunk(0);
    let mut tasks: Buffer<'_, Task<'_, T, F>> = Buffer::with_capacity_in(slots.len(), arena.alloc());
    for slot in slots {
        tasks.push(Task { slot, run: &f });
    }
    let entries = tasks.as_mut_slice();
    // SAFETY: the shim strides by Task size and joins before tasks or f drop.
    // Each task owns a disjoint mutable borrow and shares only the Sync function.
    unsafe {
        mb_std_run_workers(
            entries.as_mut_ptr() as *mut u8, entries.len(),
            core::mem::size_of::<Task<'_, T, F>>(), run_task::<T, F>,
        );
    }
}

#[cfg(not(mblaze))]
fn cpu_count() -> usize {
    std::thread::available_parallelism().map_or(0, |n| n.get())
}

struct SharedBodies<'s, 'w, 'a>(&'s FrozenBodies<'w, 'a>);

// SAFETY: FrozenBodies is constructed only around owned, immutable type
// columns and a world with the signature map moved out of its RefCell.
// Its sole operation reads cached environments, never the source provider,
// and uses local scratch even on path lookup and coroutine misses. No arena
// handle from the world is used. The dispatcher joins before thawing.
unsafe impl Sync for SharedBodies<'_, '_, '_> {}

impl SharedBodies<'_, '_, '_> {
    fn lower(&self, lane: &mut BodyLane<'_, '_>) {
        let mut arena = HeapArena::new();
        let mut edge = HeapArena::new();
        loop {
            // The counter only grants ownership. Dispatch publishes the input
            // before spawn and joins before the coordinator consumes output.
            let row = lane.next.fetch_add(1, Ordering::Relaxed);
            if row >= lane.len { break; }
            // SAFETY: all lanes share one counter, each claims at most one
            // out-of-bounds ticket, and both lane and slot counts are bounded
            // by the batch window. No wrap or overlapping mutable slices.
            // The original slice is exclusively lent until dispatch joins.
            let slot = unsafe { &mut *lane.base.add(row) };
            self.0.lower_slot(slot, &mut arena, &mut edge);
        }
    }
}

struct BodyLane<'s, 'b> {
    base: *mut BodySlot<'b>,
    len: usize,
    next: &'s AtomicUsize,
}

// SAFETY: The batch privately constructs each slot over a distinct HeapArena.
// Its cursor cells have no thread affinity and its chunks use the process
// heap. A runner cannot duplicate slots or extract their allocator handles.
// Each lane touches only its claimed rows, and dispatch joins before the
// coordinator reads results or touches those arenas again.
unsafe impl Send for BodyLane<'_, '_> {}

impl BodyRunner for BootstrapPar<'_> {
    fn jobs(&self) -> usize {
        self.jobs
    }

    fn run<'a, 'b>(&self, input: &FrozenBodies<'_, 'a>, slots: &mut [BodySlot<'b>]) {
        let count = self.jobs.min(slots.len());
        if count <= 1 {
            SerialRunner.run(input, slots);
            return;
        }
        let shared = SharedBodies(input);
        let arena = HeapArena::with_chunk(0);
        let next = AtomicUsize::new(0);
        let mut lanes: Buffer<'_, BodyLane<'_, 'b>> = Buffer::with_capacity_in(count, arena.alloc());
        let len = slots.len();
        let base = slots.as_mut_ptr();
        for _ in 0..count {
            lanes.push(BodyLane { base, len, next: &next });
        }
        dispatch(lanes.as_mut_slice(), |lane| shared.lower(lane));
    }
}

struct ScopedWorker<'s, 'p, 'a>(&'s mut EmitWorker<'p, 'a>);

// SAFETY: the only operation in the scope is EmitWorker::run. Its declaration
// maps and original LIR are frozen, including their non-Sync arena handles,
// which are never used to allocate. Only the process heap backs the exclusive
// result vector and its contents. Scratch is constructed on the worker.
unsafe impl Send for ScopedWorker<'_, '_, '_> {}

pub fn run(workers: &mut [EmitWorker<'_, '_>]) {
    let arena = HeapArena::with_chunk(0);
    let mut slots: Buffer<'_, ScopedWorker<'_, '_, '_>> =
        Buffer::with_capacity_in(workers.len(), arena.alloc());
    for worker in workers {
        slots.push(ScopedWorker(worker));
    }
    dispatch(slots.as_mut_slice(), |worker| worker.0.run());
}

#[cfg(not(mblaze))]
fn dispatch<T: Send, F: Fn(&mut T) + Sync>(slots: &mut [T], f: F) {
    let Some((first, rest)) = slots.split_first_mut() else { return };
    let run = &f;
    std::thread::scope(|scope| {
        for slot in rest {
            std::thread::Builder::new().stack_size(16 << 20)
                .spawn_scoped(scope, move || run(slot))
                .expect("blaze-bootstrap: spawning worker");
        }
        run(first);
    });
}
