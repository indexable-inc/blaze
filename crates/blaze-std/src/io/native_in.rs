//! A native world made with the root of real-OS authority (`blaze_core::Os`, plan
//! port27/bstd-capabilities.md P3): the one home of a native `Io`'s making. `Io::native`
//! reaches the root itself and delegates here until batch B1 deletes it.
//!
//! Without a `&blaze_core::Os` no code makes a native world: `Os` has a private field and is
//! neither `Clone`, `Copy` nor `Default`, so its only references come from `Os::process()`
//! (a program's entry, counted by the reach ratchet elsewhere) and `blaze_core::testing::os()`
//! (a test's, behind the `testing` feature). A simulated world (`Io::sim`) needs none: it
//! grants nothing real.

// The parent's own imports (`Box`, `String`, `ToString` are io.rs's `use alloc::..`), so this
// file adds no line naming `alloc` to the std-alloc ratchet.
use super::{Backend, Box, Driver as _, Io, NativeWorld, OpenError, Plant, Start, String, ToString as _};

impl Io {
    /// The target's own driver over `world.root`, made with the root of real-OS authority
    /// `os`: the form a program's entry (`bstd::rt::run_with`, `rt::launch_with`) and a native
    /// test (`bstd::testing::native`) make their world with.
    #[cfg(any(target_os = "linux", target_os = "macos", windows, target_os = "wasi"))]
    ///
    /// The old form, until its callers hand the heap ([`Io::native_in_heap`]): its world's
    /// long-lived shared state is made in the process heap reached here.
    pub fn native_in(os: &blaze_core::Os, world: NativeWorld<'_>) -> Result<Io, OpenError> {
        open_native_in(os, world, None, until_switched())
    }

    /// [`Io::native_in`] over pre-built `workers` (registered with telemetry or slots): constructs
    /// the native world directly on `workers` without allocating a throwaway bare
    /// [`Workers`](crate::workers::Workers) reservation first. The old form, as
    /// [`Io::native_in`]: [`Io::native_in_on_heap`] replaces it.
    #[cfg(any(target_os = "linux", target_os = "macos", windows, target_os = "wasi"))]
    pub fn native_in_on(os: &blaze_core::Os, world: NativeWorld<'_>, workers: crate::workers::Workers) -> Result<Io, OpenError> {
        open_native_in(os, world, Some(workers), until_switched())
    }

    /// [`Io::native_in`] with the heap its long-lived shared state is made in (the pinned root
    /// directory, its lock runtime and each lock's worker slots) handed by the caller: the
    /// process's heap from the program's entry (D120), or a test's root.
    #[cfg(any(target_os = "linux", target_os = "macos", windows, target_os = "wasi"))]
    pub fn native_in_heap(os: &blaze_core::Os, world: NativeWorld<'_>, heap: crate::mem::Heap) -> Result<Io, OpenError> {
        open_native_in(os, world, None, heap.shared())
    }

    /// [`Io::native_in_on`] with the heap handed by the caller, as [`Io::native_in_heap`].
    #[cfg(any(target_os = "linux", target_os = "macos", windows, target_os = "wasi"))]
    pub fn native_in_on_heap(
        os: &blaze_core::Os,
        world: NativeWorld<'_>,
        workers: crate::workers::Workers,
        heap: crate::mem::Heap,
    ) -> Result<Io, OpenError> {
        open_native_in(os, world, Some(workers), heap.shared())
    }
}

/// The heap of the old forms ([`Io::native_in`], [`Io::native_in_on`]): AMBIENT, the one such
/// call left in this file; it goes with them (tools/switches.txt).
#[cfg(any(target_os = "linux", target_os = "macos", windows, target_os = "wasi"))]
fn until_switched() -> blaze_own::SharedAlloc<'static> {
    blaze_own::SharedAlloc::global()
}

#[cfg(any(target_os = "linux", target_os = "macos", windows, target_os = "wasi"))]
fn open_native_in(
    os: &blaze_core::Os,
    world: NativeWorld<'_>,
    workers: Option<crate::workers::Workers>,
    alloc: blaze_own::SharedAlloc<'static>,
) -> Result<Io, OpenError> {
    // Only the pinned root directory of a Unix world is made in it, so far.
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    let _ = alloc;
    let refused = |why: String| OpenError {
        // alloc: an error's message.
        root: world.root.display().to_string(),
        why,
    };
    // alloc: an error's message.
    let driver = blaze_core::native_in(os, world.root, world.threads).map_err(|error| refused(error.to_string()))?;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    let native_root_dir = Some(blaze_own::Arc::new_in(
        // alloc: an error's message.
        crate::rt::NativeRootDir::open(world.root, alloc).map_err(|errno| refused(errno.to_string()))?,
        alloc,
    ));
    // alloc: an error's message.
    let host = crate::native::host_facts(world.host_name, driver.now()).map_err(|error| refused(error.to_string()))?;
    let workers = match workers {
        Some(workers) => workers,
        None => {
            // The world's workers (D171): bstd's own cells, no slots; a program that registers
            // slots or telemetry hands its own `Workers` (`Io::native_in_on`, `rt::run_with_workers`,
            // `rt::run_with_heap_at`). One sparse reservation, nothing backed until a task uses its
            // cell; no seed, as the start draws no randomness.
            let setup = crate::workers::WorkersSetup { limits: crate::workers::Limits::BARE, seed: world.seed, models: 0 };
            // alloc: an error's message.
            crate::workers::Workers::bare(setup).map_err(|error| refused(error.to_string()))?
        }
    };
    Ok(Io::over(
        Start {
            // alloc: once per process, the driver.
            driver: Backend::Native(Box::new(driver)),
            seed: world.seed,
            above: world.above,
            env: world.env,
            args: world.args,
            host,
            offers: crate::host::OFFERS,
            limits: world.limits,
            hosted: None,
            disk: None,
            plant: Plant::None,
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            native_root_dir,
        },
        workers,
    ))
}
