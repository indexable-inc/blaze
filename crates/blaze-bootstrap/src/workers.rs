//! Host-only scheduling. All workers return before the borrowed inputs change.

use blaze_bootstrap::codegen::EmitWorker;

pub fn jobs() -> usize {
    if let Ok(value) = std::env::var("BLAZE_BOOTSTRAP_JOBS") {
        if let Ok(n) = value.as_str().parse::<usize>() {
            return n.max(1);
        }
    }
    let n = cpu_count();
    if n == 0 { 4 } else { n.min(8) }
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
extern "C" fn run_slot(slot: *mut u8) {
    // SAFETY: run passes a live, aligned slice. Each slot has one exclusive callback.
    let worker = unsafe { &mut *(slot as *mut EmitWorker<'_, '_>) };
    worker.run();
}

#[cfg(mblaze)]
pub fn run(workers: &mut [EmitWorker<'_, '_>]) {
    // SAFETY: the shim partitions the slice by its element size and joins before
    // returning. The shared data obeys the same invariants as ScopedWorker below.
    unsafe {
        mb_std_run_workers(
            workers.as_mut_ptr() as *mut u8, workers.len(),
            core::mem::size_of::<EmitWorker<'_, '_>>(), run_slot,
        );
    }
}

#[cfg(not(mblaze))]
fn cpu_count() -> usize {
    std::thread::available_parallelism().map_or(0, |n| n.get())
}

#[cfg(not(mblaze))]
struct ScopedWorker<'s, 'p, 'a>(&'s mut EmitWorker<'p, 'a>);

// SAFETY: the only operation in the scope is EmitWorker::run. Its declaration
// maps and original LIR are frozen, including their non-Sync arena handles,
// which are never used to allocate. Only the process heap backs the exclusive
// result vector and its contents. Scratch is constructed on the worker.
#[cfg(not(mblaze))]
unsafe impl Send for ScopedWorker<'_, '_, '_> {}

#[cfg(not(mblaze))]
pub fn run(workers: &mut [EmitWorker<'_, '_>]) {
    fn execute(worker: ScopedWorker<'_, '_, '_>) {
        worker.0.run();
    }
    let Some((first, rest)) = workers.split_first_mut() else { return };
    std::thread::scope(|scope| {
        for slot in rest {
            let worker = ScopedWorker(slot);
            std::thread::Builder::new().stack_size(16 << 20)
                .spawn_scoped(scope, move || execute(worker))
                .expect("blaze-bootstrap: spawning codegen worker");
        }
        first.run();
    });
}
