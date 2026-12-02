//! The calling thread's return addresses, by its frame-pointer chain: what a fault report, a
//! panic's report or an allocation profile records, without the C library's `backtrace` and
//! without an unwinder. The walk is the sampler's ([`crate::sample::walk_with`]), so a frame
//! here and a frame in a sample are found by the same rules; this file adds only reading the
//! calling thread's own registers and its own stack.
//!
//! What it can see is what the chain holds: blaze is built with frame pointers
//! (`.cargo/config.toml`, `-C force-frame-pointers=yes`), so every blaze frame has its record;
//! a frame of code built without them (a C library's leaf, a vendored object) is skipped or
//! ends the chain, and the [`Captured::stop`] says which rule ended it. No other source is
//! tried (no unwind tables, no guess): that is the "best effort" and the only one.
//!
//! aarch64 and x86-64, Linux and macOS (AAPCS64 and System V x86-64 records: the caller's
//! frame pointer, then the return address). No system call, no allocation, no panic.

use crate::posix::thread::StackRange;
use crate::sample::{SamplePlant, Stack, Stop, walk_with};

/// What a [`capture`] took: `into[..depth]` are return addresses, nearest caller first, and
/// why the walk stopped there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Captured {
    /// How many of the slice's entries were written, from its start.
    pub depth: usize,
    /// Why no more were: [`Stop::Ended`] at the chain's own end, [`Stop::Depth`] when the
    /// slice was full, and the others where a record broke a rule (outside `stack`,
    /// unaligned, not above the last).
    pub stop: Stop,
}

// A return address is a 64-bit word on both architectures, and the slice is of `usize`.
const _: () = assert!(size_of::<usize>() == size_of::<u64>());

/// The calling thread's frame pointer and stack pointer as this function's body sees them:
/// the frame pointer is this function's own record (frame pointers are forced), whose return
/// address is [`capture`]'s caller's.
#[inline(always)]
#[blaze::noalloc(trusted = "inline register read touches no memory and never allocates")]
#[blaze::nopanic(trusted = "inline register read never panics")]
#[blaze::nonblocking(trusted = "inline register read never blocks")]
fn registers() -> (u64, u64) {
    let fp: u64;
    let sp: u64;
    #[cfg(target_arch = "aarch64")]
    // SAFETY: two register moves; no memory is touched and no flag changed.
    unsafe {
        core::arch::asm!("mov {fp}, x29", "mov {sp}, sp", fp = out(reg) fp, sp = out(reg) sp, options(nomem, nostack, preserves_flags));
    }
    #[cfg(target_arch = "x86_64")]
    // SAFETY: two register moves; no memory is touched and no flag changed.
    unsafe {
        core::arch::asm!("mov {fp}, rbp", "mov {sp}, rsp", fp = out(reg) fp, sp = out(reg) sp, options(nomem, nostack, preserves_flags));
    }
    (fp, sp)
}

/// The calling thread's return addresses into `into`, nearest caller first (`into[0]` is in the
/// function that called `capture`), by the frame-pointer chain from `capture`'s own record. At
/// most `into.len()` are written; a chain longer than that stops at [`Stop::Depth`].
///
/// `stack` is the calling thread's stack: [`crate::posix::thread::this_thread_stack`] on macOS;
/// on Linux the range its creator gave the thread (the kernel has no call that says it: see
/// `StackRange`). Only words between the current stack pointer and `stack.high` are read, each
/// record checked against those bounds first, so a corrupt or foreign chain ends the walk and
/// is never followed out of the stack. A `stack` that does not hold the current stack pointer
/// ends it at once with [`Stop::Bounds`] and depth 0.
///
/// Cost: two 8-byte loads a frame, no system call; never allocates, never panics. On failure
/// there is no error to give: the [`Captured::stop`] names the rule that ended the walk, and
/// nothing else is tried.
/// replaces libc::backtrace
/// replaces std::backtrace::Backtrace::capture (the addresses only: symbolizing is the reader's)
#[inline(never)]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn capture(stack: StackRange, into: &mut [usize]) -> Captured {
    let (fp, sp) = registers();
    let (Ok(low), Ok(high)) = (u64::try_from(stack.low), u64::try_from(stack.high)) else {
        return Captured { depth: 0, stop: Stop::Bounds };
    };
    if sp < low || sp >= high {
        return Captured { depth: 0, stop: Stop::Bounds };
    }
    // From the stack pointer up: nothing below it is a live frame.
    let bounds = Stack { low: sp, high };
    let room = into.len();
    let read = |at: u64| {
        // SAFETY: `walk_with` asks only for the two words of a record wholly inside `bounds`
        // (`Stack::holds_record`, `SamplePlant::None`), that is inside `[sp, high)` of the
        // calling thread's own stack, mapped readable while the thread runs; the frames there
        // are this thread's live callers, which nothing writes during the read. Volatile: a
        // read of words no Rust reference covers.
        unsafe { core::ptr::read_volatile(core::ptr::with_exposed_provenance::<u64>(at as usize)) }
    };
    let (depth, stop) = walk_with(fp, bounds, read, SamplePlant::None, room, |at, ret| {
        if let Some(slot) = into.get_mut(at) {
            *slot = ret as usize;
        }
    });
    Captured { depth, stop }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The calling thread's stack by the oracle: macOS's own call; on Linux glibc's record
    /// through the `libc` dev-dependency (`pthread_getattr_np`).
    fn own_stack() -> StackRange {
        #[cfg(target_os = "macos")]
        return crate::posix::thread::this_thread_stack().expect("this_thread_stack");
        #[cfg(target_os = "linux")]
        {
            // SAFETY: zero bytes are a valid attribute the call fills; it is destroyed below.
            let mut attr: libc::pthread_attr_t = unsafe { core::mem::zeroed() };
            let (mut low, mut size) = (core::ptr::null_mut(), 0usize);
            // SAFETY: the calling thread and live out-parameters.
            unsafe {
                assert_eq!(libc::pthread_getattr_np(libc::pthread_self(), &raw mut attr), 0);
                assert_eq!(libc::pthread_attr_getstack(&raw const attr, &raw mut low, &raw mut size), 0);
                libc::pthread_attr_destroy(&raw mut attr);
            }
            StackRange { low: low.addr(), high: low.addr() + size }
        }
    }

    #[inline(never)]
    fn two_deep(stack: StackRange, into: &mut [usize]) -> Captured {
        core::hint::black_box(one_deep(stack, into))
    }

    #[inline(never)]
    fn one_deep(stack: StackRange, into: &mut [usize]) -> Captured {
        core::hint::black_box(capture(stack, into))
    }

    /// A capture from two named frames finds at least those and the test's own; each is a
    /// nonzero address; a slice of one stops at the depth; a range that does not hold the
    /// stack pointer is refused at once.
    #[test]
    fn the_chain_is_walked_within_the_slice_and_the_stack() {
        let stack = own_stack();
        let mut room = [0usize; 64];
        let took = two_deep(stack, &mut room);
        assert!(took.depth >= 3, "{took:?}");
        assert!(room[..took.depth].iter().all(|it| *it != 0), "{room:?}");
        assert!(room[took.depth..].iter().all(|it| *it == 0), "past the depth: {room:?}");
        assert_ne!(took.stop, Stop::Depth, "64 frames is more than a test thread's chain");

        let mut one = [0usize; 1];
        assert_eq!(two_deep(stack, &mut one), Captured { depth: 1, stop: Stop::Depth });
        assert_eq!(one[0], room[0], "the nearest caller is the same frame both times");

        let mut none: [usize; 0] = [];
        assert_eq!(two_deep(stack, &mut none), Captured { depth: 0, stop: Stop::Depth });

        let elsewhere = StackRange { low: 0x1000, high: 0x2000 };
        assert_eq!(two_deep(elsewhere, &mut room), Captured { depth: 0, stop: Stop::Bounds });
    }
}
