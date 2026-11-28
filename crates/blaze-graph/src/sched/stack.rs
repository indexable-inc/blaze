//! The scheduler's one stack-switching layer: every fiber of [`super::fiber`]'s driver and of
//! [`super::host`]'s pool jobs is made, resumed and suspended through it, and the target picks
//! its implementation here, in one place (docs/future/bootstrap.md, "Fibers in the seed"):
//!
//! - native targets: corosensei, a machine stack per fiber with a guard page below it;
//! - wasm ([`wasm`]): the host's fibers, through the seed's own calls (`blaze_seed.fiber_*`):
//!   the seed's runner runs each fiber on a native stack of Wasmtime's, and switches
//!   `__stack_pointer` to the fiber's shadow stack, a region of linear memory, while it runs. A
//!   host without those calls refuses the module at instantiation, naming them.
//!
//! Above this layer nothing differs by target: one scheduler, one pool, one wait graph. Its
//! `Yielder::suspend` is the one call that parks a fiber on every target, and the root
//! hir-ty-suspend finds by this path (`blaze_graph::sched::stack::Yielder::suspend`).

#[cfg(not(target_family = "wasm"))]
#[allow(unsafe_code)]
mod native;
#[cfg(target_family = "wasm")]
#[allow(unsafe_code)]
mod wasm;

#[cfg(not(target_family = "wasm"))]
pub(super) use native::{Stack, Stackful, Yielder, give_back_below_here};
#[cfg(target_family = "wasm")]
pub(super) use wasm::{Stack, Stackful, Yielder};

/// wasm: a thread's stack is the host's, outside linear memory, and linear memory gives no
/// page back: nothing is advised, and nothing is said to be.
#[cfg(target_family = "wasm")]
pub(super) fn give_back_below_here() -> Result<usize, StackError> {
    Ok(0)
}

/// Why a fiber's stack could not be made, or the pages of a thread's own stack could not be
/// given back ([`give_back_below_here`]): each names the stack's size or the range.
#[derive(Debug)]
pub enum StackError {
    /// The address space of a stack of `bytes` (its guard included) could not be reserved.
    #[cfg(unix)]
    Reserve { bytes: usize, why: blaze_mem::MemError },
    /// The guard of `bytes` at `at`, below a stack, could not be made inaccessible.
    #[cfg(unix)]
    Guard { at: usize, bytes: usize, errno: blaze_sys::Errno },
    /// The top `bytes` of a new stack, what every fiber's first call touches, could not be
    /// counted.
    #[cfg(unix)]
    Standing { bytes: usize, why: blaze_mem::MemError },
    /// corosensei's own stack of `bytes` could not be made (a target that is neither Unix nor
    /// wasm: Windows, out of scope).
    #[cfg(all(not(unix), not(target_family = "wasm")))]
    Default { bytes: usize, why: std::io::Error },
    /// A shadow stack of `bytes` has no layout (wasm).
    #[cfg(target_family = "wasm")]
    Layout { bytes: usize, why: core::alloc::LayoutError },
    /// A shadow stack of 0 bytes was asked for (wasm).
    #[cfg(target_family = "wasm")]
    Empty,
    /// Linear memory has no room for a shadow stack of `bytes` (wasm).
    #[cfg(target_family = "wasm")]
    OutOfMemory { bytes: usize },
    /// The calling thread's own stack range could not be read: `call` refused with `errno`.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    ThreadStack { call: &'static str, errno: blaze_sys::Errno },
    /// The calling frame at `here` is outside the thread's stack `[low, high)`.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    Outside { here: usize, low: usize, high: usize },
    /// `sysconf(_SC_PAGESIZE)` gave no power of two.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    PageSize,
    /// The kernel refused the advice on `[from, to)` of the thread's stack `[low, high)`.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    Advise { from: usize, to: usize, low: usize, high: usize, errno: blaze_sys::Errno },
    /// A test failed the driver's next fiber on purpose (`fiber`'s `fail_fibers`).
    #[cfg(test)]
    Planted,
}

impl core::fmt::Display for StackError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            #[cfg(unix)]
            StackError::Reserve { bytes, why } => {
                write!(f, "reserving a fiber stack of {bytes} B: {why}")
            }
            #[cfg(unix)]
            StackError::Guard { at, bytes, errno } => {
                write!(f, "mprotect of a fiber stack's guard at {at:#x} ({bytes} B): {errno}")
            }
            #[cfg(unix)]
            StackError::Standing { bytes, why } => {
                write!(f, "counting the top {bytes} B of a fiber stack: {why}")
            }
            #[cfg(all(not(unix), not(target_family = "wasm")))]
            StackError::Default { bytes, why } => write!(f, "a fiber stack of {bytes} B: {why}"),
            #[cfg(target_family = "wasm")]
            StackError::Layout { bytes, why } => write!(f, "a fiber's stack of {bytes} bytes: {why}"),
            #[cfg(target_family = "wasm")]
            StackError::Empty => f.write_str("a fiber's stack of 0 bytes"),
            #[cfg(target_family = "wasm")]
            StackError::OutOfMemory { bytes } => {
                write!(f, "a fiber's stack of {bytes} bytes: linear memory is out of room")
            }
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            StackError::ThreadStack { call, errno } => write!(f, "{call} of this thread: {errno}"),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            StackError::Outside { here, low, high } => {
                write!(f, "this frame at {here:#x} is outside the thread's stack {low:#x}..{high:#x}")
            }
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            StackError::PageSize => f.write_str("sysconf(_SC_PAGESIZE) gave no page size"),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            StackError::Advise { from, to, low, high, errno } => write!(
                f,
                "madvise of this thread's stack {from:#x}..{to:#x} (of {low:#x}..{high:#x}): {errno}"
            ),
            #[cfg(test)]
            StackError::Planted => f.write_str("a test failed the driver's next fiber"),
        }
    }
}

impl core::error::Error for StackError {}

/// The bytes every live fiber's stack was seen to hold ([`resident`]), each counted to the page
/// of the deepest frame it switched out from, and taken off as its stack is unmapped.
static RESIDENT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Bytes the live fibers' stacks hold, each to the deepest page it was seen at as it switched
/// out (native's `Yielder::suspend`): what the memory breakdown's `stack bytes` row says, the
/// part of the footprint past the heaps that fibers hold. A lower bound: a recursion that
/// returned before a suspend is not seen, and the threads' own stacks are not counted. wasm
/// counts nothing (its shadow stacks are linear memory, taken whole). One relaxed load.
pub fn resident() -> u64 {
    RESIDENT.load(core::sync::atomic::Ordering::Relaxed)
}

/// The bytes of each fiber's stack, both drivers' ([`super::host`]'s pool fibers and
/// [`super::fiber`]'s `Config::for_cores`), chosen here per target.
///
/// Native: 16 MiB above a guard page, reserved and committed as touched: the front end's
/// deepest recursion runs on it, and `stdx::ensure_sufficient_stack` grows past it.
#[cfg(not(target_family = "wasm"))]
pub const FIBER_STACK: usize = 16 << 20;
/// wasm: the fiber's shadow stack, 4 MiB of linear memory taken whole when the fiber is made
/// (wasm reserves nothing). It holds only a frame's address-taken memory: every other local is a
/// wasm local, on the host's native stack for the fiber (the runner's async stack size).
/// docs/future/bootstrap.md's "Stack in the seed" puts the trait solver's deepest recursion (512
/// levels) at about 3 MiB of whole native frames, an upper bound for its shadow-stack share, and
/// the debug red zone of `ensure_sufficient_stack` is 1 MiB, so 4 MiB holds both; past it that
/// check stops with its error (which aborts the seed: panic=abort), never an overflow.
#[cfg(target_family = "wasm")]
pub const FIBER_STACK: usize = 4 << 20;

/// What a [`Stackful::resume`] came to: the fiber suspended with a value, or its body returned.
pub(super) enum Resumed<O> {
    Yield(O),
    Return,
}

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
#[allow(unsafe_code, reason = "reads the page size from the system (`sysconf`)")]
mod tests {
    /// Recurses `depth` frames of 16 KiB each, writing every one, and returns: the stack is
    /// committed that deep below the caller.
    #[inline(never)]
    fn touch_deep(depth: usize) -> u8 {
        let mut frame = [0u8; 16 << 10];
        core::hint::black_box(&mut frame).fill(depth as u8);
        if depth == 0 {
            return frame[0];
        }
        let below = touch_deep(depth - 1);
        core::hint::black_box(&frame)[100].wrapping_add(below)
    }

    /// The pages of `[from, to)` (page-aligned) resident now, by `mincore`.
    #[cfg(target_os = "linux")]
    fn resident_pages(from: usize, to: usize, page: usize) -> usize {
        let mut held = vec![0u8; (to - from) / page]; // alloc: a test's
        // SAFETY: `[from, to)` is whole pages of this thread's mapped stack; `held` has a byte
        // a page, which the call writes.
        let at = unsafe { core::ptr::NonNull::new_unchecked(core::ptr::without_provenance_mut(from)) };
        let result = unsafe { blaze_sys::posix::io::mincore(at, to - from, &mut held) };
        assert!(result.is_ok(), "mincore of {from:#x}..{to:#x}: {result:?}");
        held.iter().filter(|it| **it & 1 != 0).count()
    }

    /// Invariant: a worker that parks after an idle daemon's ask gives back its own
    /// stack's pages below its frame: 4 MiB a deep call left committed under the calling frame
    /// are out of the resident set once `give_back_below_here` returns, and it says it advised
    /// at least them. Linux reads residency with `mincore`; macOS, whose `MADV_FREE_REUSABLE`
    /// leaves a page resident until the kernel takes it, checks the advice is accepted on a
    /// live thread stack (macos-private-apis: the advice exists and works here). The control,
    /// the call removed: the pages stay resident.
    #[test]
    fn a_parked_worker_gives_its_stack_pages_back() {
        const DEEP: usize = 4 << 20;
        // Kept clear of the frames at the two ends: this one's, and the advice's own room.
        const MARGIN: usize = 64 << 10;
        for give in [true, false] {
            let seen = std::thread::Builder::new()
                .name("a parked worker's stack test".to_owned()) // alloc: a test's
                .stack_size(4 * DEEP)
                .spawn(move || {
                    touch_deep(DEEP / (16 << 10));
                    let marker = 0u8;
                    let here = core::ptr::from_ref(core::hint::black_box(&marker)).addr();
                    // SAFETY: reads a constant of the system.
                    let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) })
                        .expect("a page size");
                    let to = (here - MARGIN) & !(page - 1);
                    let from = (here - DEEP + MARGIN) & !(page - 1);
                    let pages = (to - from) / page;
                    #[cfg(target_os = "linux")]
                    let before = resident_pages(from, to, page);
                    let advised = if give {
                        super::give_back_below_here().expect("the advice on this thread's stack")
                    } else {
                        0
                    };
                    #[cfg(target_os = "linux")]
                    let after = resident_pages(from, to, page);
                    // Not read on macOS: the advised pages stay resident until taken.
                    #[cfg(not(target_os = "linux"))]
                    let (before, after) = (pages, 0);
                    (before, after, advised, pages)
                })
                .expect("the test's thread starts")
                .join()
                .expect("the test's thread");
            let (before, after, advised, pages) = seen;
            assert!(
                before * 10 >= pages * 9,
                "the deep call committed the range: {before} of {pages} pages"
            );
            match give {
                true => {
                    assert!(
                        advised >= DEEP - 2 * MARGIN,
                        "advised {advised} bytes, under the {DEEP} touched"
                    );
                    assert!(after <= 2, "{after} of {pages} pages resident after the give-back");
                }
                #[cfg(target_os = "linux")]
                false => assert!(
                    after * 10 >= pages * 9,
                    "control: with no give-back the pages stay, yet {after} of {pages} are resident"
                ),
                #[cfg(not(target_os = "linux"))]
                false => {}
            }
        }
    }
}
