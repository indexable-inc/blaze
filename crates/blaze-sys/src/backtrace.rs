//! The calling thread's return addresses, by its frame-pointer chain: what a fault report, a
//! panic's report or an allocation profile records, without the C library's `backtrace` and
//! without an unwinder. The walk is the sampler's, so a frame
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
//! frame pointer, then the return address). One checked record per frame, no allocation.

use core::mem::size_of;
use crate::posix::thread::StackRange;
use crate::sample::{SamplePlant, Stack, Stop, walk_with_records};

/// Both ABIs store the next FP first and the return PC second. On Linux the
/// caller supplies the current thread's live range starting at its saved SP.
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn read_frame(stack: Stack, at: u64) -> Option<(u64, u64)> {
    if at == 0 || at & (crate::sample::ALIGN - 1) != 0 || !stack.holds_record(at) {
        return None;
    }
    if !cfg!(any(target_os = "linux", target_os = "macos")) {
        return None;
    }
    let mut bytes = [0u8; 16];
    #[cfg(target_os = "linux")]
    {
        use crate::linux::{IoSliceMut, getpid, task::{RemoteSlice, process_vm_readv}};
        let remote = RemoteSlice { base: usize::from_ne_bytes(at.to_ne_bytes()), len: bytes.len() };
        // StackRange has public numeric bounds. They cannot prove that an
        // aligned address is mapped, even when the kernel denies self-reads.
        match process_vm_readv(getpid(), &mut [IoSliceMut::new(&mut bytes)], &[remote]) {
            Ok(16) => {}
            Ok(_) | Err(_) => return None,
        }
    }
    #[cfg(target_os = "macos")]
    {
        use crate::posix::thread::{KERN_SUCCESS, mach_task_self};
        let mut copied = 0;
        let dest = crate::usize_to_u64(bytes.as_mut_ptr().expose_provenance());
        // SAFETY: Mach validates the source in this task. The distinct 16-byte
        // destination and size output stay writable throughout the synchronous copy.
        let status = unsafe {
            crate::macos::cold::mach_vm_read_overwrite()(mach_task_self(), at, 16, dest, &mut copied)
        };
        if status != KERN_SUCCESS || copied != 16 {
            return None;
        }
    }
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = bytes;
    Some((u64::from_le_bytes([a, b, c, d, e, f, g, h]), u64::from_le_bytes([i, j, k, l, m, n, o, p])))
}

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
/// Cost: one checked 16-byte copy per frame. A denied or incomplete kernel
/// copy ends the walk at [`Stop::Bounds`]. Never allocates, never panics. On failure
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
    let (depth, stop) = walk_with_records(fp, bounds, |at| read_frame(bounds, at), SamplePlant::None, room, |at, ret| {
        if let Some(slot) = into.get_mut(at) {
            *slot = usize::from_ne_bytes(ret.to_ne_bytes());
        }
    });
    Captured { depth, stop }
}

#[cfg(test)]
mod tests {
    use super::{Captured, Stack, StackRange, Stop, capture, read_frame};

    /// The calling thread's stack by the oracle: macOS's own call; on Linux glibc's record
    /// through the `libc` dev-dependency (`pthread_getattr_np`).
    fn own_stack() -> StackRange {
        #[cfg(target_os = "macos")]
        return crate::test_support::ok(crate::posix::thread::this_thread_stack());
        #[cfg(target_os = "linux")]
        {
            let mut attr = core::mem::MaybeUninit::<libc::pthread_attr_t>::uninit();
            let (mut low, mut size) = (core::ptr::null_mut(), 0usize);
            // SAFETY: getattr initializes the aligned storage on success. Only
            // then query it into live outputs and destroy it even if the query fails.
            unsafe {
                assert_eq!(libc::pthread_getattr_np(libc::pthread_self(), attr.as_mut_ptr()), 0);
                let status = libc::pthread_attr_getstack(attr.as_ptr(), &raw mut low, &raw mut size);
                assert_eq!(libc::pthread_attr_destroy(attr.as_mut_ptr()), 0);
                assert_eq!(status, 0);
            }
            let low = low.addr();
            StackRange { low, high: low + size }
        }
    }

    #[test]
    fn out_of_stack_frame_is_rejected_even_when_kernel_reads_are_denied() {
        let stack = own_stack();
        let bounds = Stack { low: crate::usize_to_u64(stack.low), high: crate::usize_to_u64(stack.high) };
        assert_eq!(read_frame(bounds, u64::MAX - 31), None);
        assert_eq!(read_frame(bounds, bounds.high), None);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn numeric_bounds_do_not_authorize_a_local_frame_load() {
        let bounds = Stack { low: 0, high: u64::MAX };
        let at = u64::MAX - 31;
        assert!(bounds.holds_record(at));
        assert_eq!(read_frame(bounds, at), None);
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
        #[cfg(target_os = "linux")]
        {
            use crate::linux::{IoSliceMut, getpid, task::{RemoteSlice, process_vm_readv}};
            // Probe a separate, known-readable word to distinguish a sandbox
            // refusal from a broken frame chain.
            let word = [1u8; 16];
            let remote = RemoteSlice { base: word.as_ptr().expose_provenance(), len: word.len() };
            let mut copy = [0u8; 16];
            let result = process_vm_readv(getpid(), &mut [IoSliceMut::new(&mut copy)], &[remote]);
            if matches!(result, Err(crate::Errno::Perm | crate::Errno::NoSys)) {
                assert_eq!(took, Captured { depth: 0, stop: Stop::Bounds });
                assert_eq!(room, [0; 64]);
                return;
            }
            assert_eq!(result, Ok(16));
            assert_eq!(copy, word);
        }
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
