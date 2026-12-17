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
    let n = cpu_count();
    // The serial shim reports one CPU and aborts on multi-slot dispatch.
    // A single online CPU is indistinguishable from that configuration.
    #[cfg(mblaze)]
    if n == 1 {
        return 1;
    }
    if let Ok(value) = std::env::var("BLAZE_BOOTSTRAP_JOBS") {
        if let Ok(n) = value.as_str().parse::<usize>() {
            return n.max(1);
        }
    }
    if n == 0 { 4 } else { n.min(12) }
}

#[cfg(mblaze)]
// SAFETY: mblaze_std_shim.c uses size_t for counts and strides and
// uint8_t * for the base and the C callback's sole argument.
unsafe extern "C" {
    fn mb_std_cpu_count() -> usize;
    fn mb_std_run_workers(base: *mut u8, count: usize, stride: usize, run: unsafe extern "C" fn(*mut u8));
}

#[cfg(mblaze)]
fn cpu_count() -> usize {
    // SAFETY: no arguments or caller preconditions. The shim returns one
    // without parallel support and zero if the CPU query fails.
    unsafe { mb_std_cpu_count() }
}

#[cfg(mblaze)]
struct Task<'s, T, F> {
    slot: &'s mut T,
    run: &'s F,
}

/// # Safety
/// `ptr` must point to an initialized, aligned Task<T, F> exclusively
/// borrowed for this invocation, with both referents live through return.
#[cfg(mblaze)]
unsafe extern "C" fn run_task<T: Send, F: Fn(&mut T) + Sync>(ptr: *mut u8) {
    // SAFETY: the callback contract permits this reborrow. Only the Send
    // slot and a shared reference to the Sync function cross threads.
    let task = unsafe { &mut *ptr.cast::<Task<'_, T, F>>() };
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
    // SAFETY: entries is a contiguous, initialized Task<T, F> slice. Each
    // descriptor contains two references, so even for ZST slots its stride
    // is nonzero and preserves alignment. The shim runs index 0 here and
    // each remaining index once in a new pthread. Creation publishes the
    // descriptors and every thread joins (or the process aborts) before
    // entries, slots, f or the arena can be reused or dropped.
    // mblaze panics abort, so no unwind crosses the C callback boundary.
    unsafe {
        mb_std_run_workers(
            entries.as_mut_ptr().cast::<u8>(), entries.len(),
            core::mem::size_of::<Task<'_, T, F>>(), run_task::<T, F>,
        );
    }
}

#[cfg(not(mblaze))]
fn cpu_count() -> usize {
    std::thread::available_parallelism().map_or(0, |n| n.get())
}

struct SharedBodies<'s, 'w, 'a>(&'s FrozenBodies<'w, 'a>);

// SAFETY: Batch::next freezes signatures outside the pending RefCell until
// dispatch joins. World, checked body and ground types use owned columns,
// so PortableTys::over never touches Stable's lease Cell or RefCell index.
// lower_slot reads cached environments (never SourceTexts), checked bodies,
// constants and known keys without allocating through their stored handles.
// Type overlays, callee maps, path and coroutine scratch are lane-local.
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
            // SAFETY: one counter starts at zero. There are len valid
            // tickets and at most one terminal fetch per lane. Since
            // count <= len and BodySlot is nonzero-sized, the slice bounds
            // len <= isize::MAX, so len + count <= usize::MAX. No wrap
            // can reissue a row. The exclusive slice stays live until join.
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

// SAFETY: Batch::next assigns a distinct HeapArena by slot index. Only
// the winning lane uses its cursor cells and process-heap chunks. Built,
// Delta and the key buffer use slot.output, never scratch. No allocator
// handle escapes the private slot into another lane. The coordinator
// reads results and resets arenas only after dispatch joins.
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

// SAFETY: EmitWorker::run reads preplanned shapes, world rows, source
// indexes, symbol maps and original LIR without using their arena handles.
// Inline trap cells and emission scratch are local. FnCodeCache is Sync
// and encode_function checks allocator identity on hits. Each stripe owns
// its heap-backed records and diagnostics until the caller drains them
// after join.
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
    // Claim work only after spawn succeeds. A failed spawn leaves its
    // slot in the queue for the caller, with no duplicate execution.
    let count = rest.len();
    let queue = std::sync::Mutex::new(rest.iter_mut());
    let next = || queue.lock().unwrap_or_else(|err| err.into_inner()).next();
    std::thread::scope(|scope| {
        let mut inline = 0;
        for index in 0..count {
            if let Err(err) = std::thread::Builder::new().stack_size(16 << 20)
                .spawn_scoped(scope, || {
                    if let Some(slot) = next() { f(slot); }
                })
            {
                inline = count - index;
                drop(super::write_err(&format!("blaze-bootstrap: spawning worker failed ({err}), finishing inline\n")));
                break;
            }
        }
        f(first);
        for _ in 0..inline {
            if let Some(slot) = next() { f(slot); }
        }
    });
}
