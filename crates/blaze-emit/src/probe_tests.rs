//! Stack probes (pass/probe.rs; THREADS.md D3). The rule, from the pinned library
//! (std/src/sys/pal/unix/stack_overflow/handler_signal.rs, 19-20 and 109): "We've got guard
//! pages (unmapped pages) at the end of every thread's stack, so if a thread ends up running
//! into the guard page it'll trigger" ...; "Even for panic=immediate-abort, installing the
//! guard pages is important for soundness." So no frame may move `sp` past a guard without
//! writing inside it: every untouched stretch on the way down is under 4096 bytes, the
//! smallest page among the hosts.
//!
//! Three tests: the tail's words field by field (`the_probe_words`); the prologue and the
//! tail decoded and walked for frames each side of the bound
//! (`a_1_mib_frame_touches_each_4096_bytes`); and the cause itself, natively, in a child
//! process whose thread runs on a stack with a guard and a canary under it
//! (`the_guard_stops_a_320_kib_frame`).

use crate::test_support::{must_ok, must_ok_msg, must_some_msg};
use std::alloc::Global;

use blaze_lir::{
    Builder, Full,
    builder::Variadic,
    func::{BlockKind, Conv, Func, SlotKind},
};

use crate::{
    enc::{self, Cond, SP, Size, ZR},
    enc_probe::{self, X17},
    tests::emitted,
};

/// The step and bound of pass/probe.rs's `PROBE_STEP` (that constant is private to the pass).
const STEP: u64 = 4096;

/// The words the tail uses that src/enc.rs had no form for, against the Arm ARM's fields, and
/// the enc.rs forms the tail takes, against the words the module doc's text assembles to.
#[test]
fn the_probe_words() {
    // `nop`: HINT #0.
    assert_eq!(enc_probe::NOP, 0xd503_201f, "nop");
    // `sub sp, sp, x17` (extended, UXTX): sf=1 op=1 S=0 01011 00 1 Rm=10001 011 000 11111 11111.
    assert_eq!(enc_probe::sub_ext_uxtx(SP, SP, X17), 0b1_1_0_01011_00_1_10001_011_000_11111_11111, "sub sp, sp, x17, uxtx");
    assert_eq!(enc_probe::sub_ext_uxtx(SP, SP, X17), 0xcb31_63ff, "sub sp, sp, x17, uxtx");
    // `cmp x17, #1, lsl #12`: sf=1 op=1 S=1 100010 sh=1 imm12=1 Rn=10001 Rd=11111.
    assert_eq!(enc_probe::cmp_imm_lsl12(X17, 1), 0b1_1_1_100010_1_000000000001_10001_11111, "cmp x17, #1, lsl #12");
    assert_eq!(enc_probe::cmp_imm_lsl12(X17, 1), 0xf140_063f, "cmp x17, #1, lsl #12");
    // enc.rs's forms, as the tail calls them.
    assert_eq!(enc::sub_imm(SP, SP, 1, true), 0xd140_07ff, "sub sp, sp, #1, lsl #12");
    assert_eq!(enc::sub_imm(X17, X17, 1, true), 0xd140_0631, "sub x17, x17, #1, lsl #12");
    assert_eq!(enc::str(Size::X, ZR, SP, 0), 0xf900_03ff, "str xzr, [sp]");
    assert_eq!(enc::movz(X17, 0x1234, 0), 0xd282_4691, "movz x17, #0x1234");
    assert_eq!(enc::movk(X17, 0x10, 1), 0xf2a0_0211, "movk x17, #0x10, lsl #16");
    assert_eq!(enc::b_cond(Cond::Hs, -4), 0x54ff_ff82, "b.hs .-16");
    println!("the probe tail's words hold their Arm ARM fields");
}

/// `f() = ret`, with one 16-aligned stack slot of `slot` bytes and nothing else: its frame is
/// one 16-byte cell (the `ret`) and the slot, `(16 + slot)` rounded up to 16
/// (pass.rs, `run` and `settle`).
fn framed(slot: u32) -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let _slot = b.slot(slot, 4, SlotKind::Temp);
    b.ret(&[]);
    must_ok_msg(b.finish_checked(), "a hand-built function builds")
}

fn word(code: &[u8], at: u64) -> u32 {
    let at = must_ok(usize::try_from(at));
    u32::from_le_bytes([code[at], code[at + 1], code[at + 2], code[at + 3]])
}

/// The prologue's frame words: `stp`, `add fp`, then the two at this offset.
const FRAME_AT: u64 = 8;

/// What running the tail from `b tail` back to `frame_at + 8` did, from `sp = entry`.
struct Walk {
    /// Each write's address, in order: the `stp` at `entry - 16` first.
    touched: Vec<u64>,
    /// `sp` where the tail branches back.
    sp: u64,
    /// Whether a `b.hs` went back (the tail holds a loop that ran).
    looped: bool,
}

/// Runs the words from `FRAME_AT` on (`b tail` there) until the branch back to `FRAME_AT + 8`,
/// on `sp` and `x17` alone; any word the tail of pass/probe.rs does not hold is refused by its
/// value. Bounded: a frame under 16 MiB takes at most 4096 turns of the loop.
fn walk(code: &[u8], entry: u64) -> Walk {
    let mut touched = vec![entry - 16];
    let (mut sp, mut x17, mut hs, mut looped) = (entry - 16, 0u64, false, false);
    let mut pc = FRAME_AT;
    for _ in 0..(8 * 4096 + 64) {
        let w = word(code, pc);
        let mut next = pc + 4;
        if w & 0xfc00_0000 == 0x1400_0000 {
            // `b`: a signed 26-bit word offset.
            let to = pc.wrapping_add_signed(i64::from((w << 6).cast_signed() >> 6) * 4);
            if to == FRAME_AT + 8 {
                return Walk { touched, sp, looped };
            }
            next = to;
        } else if w & 0xffe0_001f == 0xd280_0011 {
            x17 = u64::from((w >> 5) & 0xffff);
        } else if w & 0xffe0_001f == 0xf2a0_0011 {
            x17 = (x17 & !0xffff_0000) | (u64::from((w >> 5) & 0xffff) << 16);
        } else if w & 0xffc0_03ff == 0xd140_03ff {
            sp -= u64::from((w >> 10) & 0xfff) << 12;
        } else if w == 0xf900_03ff {
            touched.push(sp);
        } else if w & 0xffc0_03ff == 0xd140_0231 {
            x17 = must_some_msg(x17.checked_sub(u64::from((w >> 10) & 0xfff) << 12), "the tail's count never goes below zero");
        } else if w & 0xffc0_03ff == 0xf140_023f {
            hs = x17 >= u64::from((w >> 10) & 0xfff) << 12;
        } else if w & 0xff00_001f == 0x5400_0002 {
            // `b.hs`: a signed 19-bit word offset in 5..24.
            if hs {
                next = pc.wrapping_add_signed(i64::from((w << 8).cast_signed() >> 13) * 4);
                looped = true;
            }
        } else if w == 0xcb31_63ff {
            sp -= x17;
        } else {
            panic!("a word the probe tail does not hold at {pc}: {w:#010x}");
        }
        pc = next;
    }
    panic!("the probe tail ran past its bound without branching back");
}

/// A frame at the bound keeps its two `sub`s; past it, the prologue's frame word is a `b` to a
/// tail that moves `sp` by exactly the frame and leaves no stretch of 4096 bytes untouched on
/// the way down (the `stp`'s write, each probe, and the frame's lowest byte, from an entry `sp`
/// on a page boundary: the case where a whole untouched 4 KiB is a whole guard). The 8 KiB
/// frame is a multiple of the step: D3's `b.hi` leaves 4096 bytes untouched there and fails.
/// Prints "a 1 MiB frame touches each 4096 bytes".
#[test]
fn a_1_mib_frame_touches_each_4096_bytes() {
    // 4080: frame 4080 (`ret` takes 0 cell bytes), 16 + 4080 = 4096, at the bound: no probe.
    let code = must_ok_msg(emitted(framed(4080).view(), &[]), "emits");
    let bytes = &code.bytes;
    assert_eq!(word(bytes, FRAME_AT), enc::sub_imm(SP, SP, 0, true), "a 4080-byte frame keeps its first `sub`");
    assert_eq!(word(bytes, FRAME_AT + 4), enc::sub_imm(SP, SP, 4080, false), "a 4080-byte frame keeps its second `sub`");

    let entry: u64 = 1 << 40;
    for slot in [4096u32, 8192, (1 << 20) - 16, 1 << 20] {
        let frame = must_some_msg(crate::scalar::align_u64(u64::from(slot), 16), "a u32 slot fits a u64 frame");
        let code = must_ok_msg(emitted(framed(slot).view(), &[]), "emits");
        let bytes = &code.bytes;
        let first = word(bytes, FRAME_AT);
        assert_eq!(first & 0xfc00_0000, 0x1400_0000, "a {frame}-byte frame's prologue word is a `b`: {first:#010x}");
        assert_eq!(word(bytes, FRAME_AT + 4), enc_probe::NOP, "a {frame}-byte frame's second word is a `nop`");
        let walk = walk(bytes, entry);
        assert!(walk.looped || frame < 2 * STEP, "a {frame}-byte frame's tail holds a loop that ran");
        assert_eq!(walk.sp, entry - 16 - frame, "a {frame}-byte frame's tail moves `sp` by the frame");
        for pair in walk.touched.windows(2) {
            let (above, below) = (pair[0], pair[1]);
            assert!(below < above, "a {frame}-byte frame's writes go down");
            let gap = above - (below + 8);
            assert!(gap < STEP, "a {frame}-byte frame leaves {gap} bytes untouched between writes at {above:#x} and {below:#x}");
        }
        let last = *must_some_msg(walk.touched.last(), "the `stp` wrote");
        let rest = last - walk.sp;
        assert!(rest < STEP, "a {frame}-byte frame leaves {rest} bytes untouched under its last write");
        assert!(must_ok(u64::try_from(walk.touched.len())) >= frame / STEP, "a {frame}-byte frame touches each step");
    }
    println!("a 1 MiB frame touches each 4096 bytes");
}

/// The child's switch: the canary file's path.
#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
const PROBE_CHILD: &str = "BLAZE_EMIT_PROBE_CHILD";

/// The cause, natively. A child process (this test binary again) maps, low to high, [canary
/// 64 KiB, shared with a file the parent reads][guard 16 KiB, `PROT_NONE`][stack 256 KiB],
/// shrinking the stack to keep its top fixed if a larger guard page is needed. It starts a
/// thread on the stack (`pthread_attr_setstack`) and calls an emitted function with a
/// 320 KiB frame that stores 1 to its lowest slot. With probes, the walk down faults in the
/// guard and the child dies by SIGSEGV or SIGBUS with the canary all zero; without them, the
/// frame steps over the guard, the store lands in the canary and the child exits 0: the test
/// fails both ways. Prints "the guard stops a 320 KiB frame: child killed by signal, canary
/// untouched".
#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn the_guard_stops_a_320_kib_frame() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    if let Some(path) = std::env::var_os(PROBE_CHILD) {
        native::child(&path);
        return;
    }
    struct Canary(std::path::PathBuf);

    impl Drop for Canary {
        fn drop(&mut self) {
            if let Err(error) = std::fs::remove_file(&self.0) {
                // A failed diagnostic must not cause another panic during unwinding.
                use std::io::Write;
                let _ = writeln!(std::io::stderr(), "remove probe canary {:?}: {error}", self.0);
            }
        }
    }

    let path = std::env::temp_dir().join(format!("blaze-emit-probe-canary-{}", std::process::id()));
    let file = must_ok_msg(std::fs::File::create_new(&path), "a fresh canary file");
    let canary_file = Canary(path);
    must_ok_msg(file.set_len(must_ok(u64::try_from(native::CANARY))), "zero-filled canary");
    drop(file);
    let exe = must_ok_msg(std::env::current_exe(), "the test binary's path");
    let mut child = must_ok_msg(Command::new(&exe)
        .args(["--exact", "probe_tests::the_guard_stops_a_320_kib_frame", "--test-threads=1"])
        .env(PROBE_CHILD, &canary_file.0)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn(), "the child starts");
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(status) = must_ok_msg(child.try_wait(), "the child is waited on") {
            break status;
        }
        if Instant::now() > deadline {
            must_ok_msg(child.kill(), "stop the overdue child");
            must_ok_msg(child.wait(), "reap the overdue child");
            panic!("the probe child ran past its 60 s deadline");
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let canary = must_ok_msg(std::fs::read(&canary_file.0), "the canary file reads back");
    drop(canary_file);
    let written = canary.iter().filter(|&&b| b != 0).count();
    assert_eq!(written, 0, "{written} bytes of the mapping under the guard were written (the frame stepped over it); the child ended {status:?}");
    assert!(
        matches!(status.signal(), Some(native::SIGSEGV | native::SIGBUS)),
        "the child ended {status:?}, not by SIGSEGV or SIGBUS at the guard"
    );
    println!("the guard stops a 320 KiB frame: child killed by signal, canary untouched");
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
mod native {
    use crate::test_support::{must_ok, must_ok_msg};
    use core::ffi::{c_int, c_void};
    use core::ptr;
    use std::alloc::Global;
    use std::os::fd::AsRawFd;

    use blaze_lir::{Flags, Ty, builder::MemAttrs, func::{Func, SlotKind}};

    use crate::tests::{emitted, one, run};

    pub(super) const CANARY: usize = 64 << 10;
    const GUARD: usize = 16 << 10;
    const STACK: usize = 256 << 10;
    /// The frame extends 48 KiB into the canary, leaving 16 KiB for thread startup.
    const SLOT: u32 = 320 << 10;
    /// The handler's own stack, which the faulting thread needs: its `sp` is in the guard.
    const ALT_STACK: usize = 64 << 10;

    pub(super) const SIGSEGV: i32 = 11;
    #[cfg(target_os = "macos")]
    pub(super) const SIGBUS: i32 = 10;
    #[cfg(target_os = "linux")]
    pub(super) const SIGBUS: i32 = 7;

    const PROT_NONE: c_int = 0;
    const PROT_RW: c_int = 1 | 2;
    const MAP_SHARED: c_int = 1;
    const MAP_PRIVATE: c_int = 2;
    const MAP_FIXED: c_int = 0x10;
    #[cfg(target_os = "macos")]
    const MAP_ANON: c_int = 0x1000;
    #[cfg(target_os = "linux")]
    const MAP_ANON: c_int = 0x20;

    /// `pthread_attr_t`: 64 bytes on both hosts (macOS: `long __sig; char __opaque[56]`;
    /// glibc on aarch64: `__SIZEOF_PTHREAD_ATTR_T` 64), set up by `pthread_attr_init` only.
    #[repr(C, align(16))]
    struct Attr(core::mem::MaybeUninit<[u8; 64]>);

    /// `stack_t`, whose field order differs between the hosts.
    #[cfg(target_os = "macos")]
    #[repr(C)]
    struct AltStack {
        sp: *mut c_void,
        size: usize,
        flags: c_int,
    }
    #[cfg(target_os = "linux")]
    #[repr(C)]
    struct AltStack {
        sp: *mut c_void,
        flags: c_int,
        size: usize,
    }

    #[cfg(any(target_os = "macos", target_env = "musl"))]
    type Thread = *mut c_void;
    #[cfg(all(target_os = "linux", not(target_env = "musl")))]
    type Thread = usize;

    // SAFETY: Darwin and Linux arm64 use 64-bit size_t and off_t. Thread and
    // AltStack above account for the platform-specific pthread_t and stack_t.
    unsafe extern "C" {
        fn getpagesize() -> c_int;
        fn munmap(addr: *mut c_void, len: usize) -> c_int;
        fn pthread_attr_destroy(attr: *mut Attr) -> c_int;
        fn mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, offset: i64) -> *mut c_void;
        fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
        fn sigaltstack(new: *const AltStack, old: *mut AltStack) -> c_int;
        fn pthread_attr_init(attr: *mut Attr) -> c_int;
        fn pthread_attr_setstack(attr: *mut Attr, addr: *mut c_void, size: usize) -> c_int;
        fn pthread_create(
            thread: *mut Thread,
            attr: *const Attr,
            start: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
            arg: *mut c_void,
        ) -> c_int;
        fn pthread_join(thread: Thread, out: *mut *mut c_void) -> c_int;
    }

    struct Region {
        base: *mut c_void,
        len: usize,
    }

    impl Drop for Region {
        fn drop(&mut self) {
            // SAFETY: the child owns this reservation, including any MAP_FIXED
            // replacement of its low pages. A started worker has already joined.
            if unsafe { munmap(self.base, self.len) } != 0 {
                std::process::abort();
            }
        }
    }

    struct InitializedAttr<'a>(&'a mut Attr);

    impl Drop for InitializedAttr<'_> {
        fn drop(&mut self) {
            // SAFETY: constructed only on successful init. pthread_create never
            // retains the initialized attributes, even on creation failure.
            if unsafe { pthread_attr_destroy(&mut *self.0) } != 0 {
                std::process::abort();
            }
        }
    }

    /// `f() = { *slot(320 KiB) = 1; 0 }`: the store at the slot's first byte, the frame's
    /// lowest stretch above the cells.
    fn storing() -> Func<Global> {
        one(&[], Ty::I64, |b, _| {
            let slot = b.slot(SLOT, 4, SlotKind::Temp);
            let at = b.slot_addr(slot);
            let value = b.iconst(Ty::I64, 1);
            b.store(Flags::NONE, value, at, 0, MemAttrs::default());
            b.iconst(Ty::I64, 0)
        })
    }

    struct Start {
        alternate: *mut c_void,
        run: extern "C" fn() -> u64,
    }

    /// # Safety
    /// The argument must point to a live Start with exclusive use of its alternate stack.
    unsafe extern "C" fn enter(arg: *mut c_void) -> *mut c_void {
        // SAFETY: child passes a shared Start that remains live until pthread_join.
        let start = unsafe { &*arg.cast::<Start>() };
        let stack = AltStack { sp: start.alternate, size: ALT_STACK, flags: 0 };
        // SAFETY: the alternate region is disjoint from the stack and remains mapped
        // through thread exit, including signal handling with sp inside the guard.
        assert_eq!(unsafe { sigaltstack(&stack, ptr::null_mut()) }, 0, "the alternate signal stack is set");
        (start.run)();
        ptr::null_mut()
    }

    /// The child's work (see the test's doc). Returns only if the function returned: no fault.
    pub(super) fn child(path: &std::ffi::OsStr) {
        let file = must_ok_msg(std::fs::OpenOptions::new().read(true).write(true).open(path), "the canary file opens");
        assert_eq!(must_ok_msg(file.metadata(), "canary size").len(), must_ok(u64::try_from(CANARY)));
        // SAFETY: getpagesize takes no arguments and has no preconditions.
        let page = unsafe { getpagesize() };
        assert!(matches!(page, 4096 | 16384 | 65536), "unsupported page size {page}");
        // A 64 KiB Linux page would round mprotect up into the bottom of the stack.
        // Keep the stack top fixed so an unprobed store still falls in the canary.
        let guard_len = GUARD.max(must_ok(usize::try_from(page)));
        let stack_len = STACK + GUARD - guard_len;
        let total = CANARY + GUARD + STACK + ALT_STACK;
        let code = must_ok_msg(emitted(storing().view(), &[]), "emits");
        let exec = run::place(&code, |_| unreachable!());
        // SAFETY: anonymous private mapping of a fresh range, without a fixed address.
        let base = unsafe { mmap(ptr::null_mut(), total, PROT_RW, MAP_PRIVATE | MAP_ANON, -1, 0) };
        assert_ne!(base.addr(), usize::MAX, "the region maps");
        let _region = Region { base, len: total };
        assert!(!base.is_null(), "the mapping must be non-null for pointer arithmetic");
        // SAFETY: these offsets are inside the fresh mapping. Guard and stack start
        // on page boundaries. The alternate stack needs only ABI alignment (16 bytes).
        // Derive all three before MAP_FIXED replaces the disjoint low canary pages.
        let (guard, stack, alternate) = unsafe {
            (base.byte_add(CANARY), base.byte_add(CANARY + guard_len), base.byte_add(total - ALT_STACK))
        };
        // SAFETY: only the reserved low 64 KiB are replaced. The file covers that range.
        let canary = unsafe { mmap(base, CANARY, PROT_RW, MAP_SHARED | MAP_FIXED, file.as_raw_fd(), 0) };
        assert_eq!(canary, base, "the canary maps over the region's low end");
        // SAFETY: the page-aligned guard ends at the stack base and is still unused.
        assert_eq!(unsafe { mprotect(guard, guard_len, PROT_NONE) }, 0, "the guard is made inaccessible");
        // Opaque pthread storage can contain uninitialized padding even after init.
        let mut attr = Attr(core::mem::MaybeUninit::uninit());
        // SAFETY: attr has sufficient storage and alignment on both hosts.
        assert_eq!(unsafe { pthread_attr_init(&mut attr) }, 0, "the thread's attributes start");
        let attr = InitializedAttr(&mut attr);
        // SAFETY: the writable stack starts on a page boundary and ends at the
        // separate alternate stack, 16-byte aligned even with 64 KiB Linux pages.
        // Both regions remain mapped through join.
        assert_eq!(unsafe { pthread_attr_setstack(&mut *attr.0, stack, stack_len) }, 0, "the thread's stack is set");
        // SAFETY: storing emits a C function () -> i64. Its mapping lives through join.
        let start = Start { alternate, run: unsafe { exec.as_fn() } };
        let mut thread = core::mem::MaybeUninit::<Thread>::uninit();
        // SAFETY: the output is writable and enter receives a live, immutable Start.
        let made = unsafe { pthread_create(thread.as_mut_ptr(), &*attr.0, enter, (&raw const start).cast_mut().cast()) };
        assert_eq!(made, 0, "the thread starts");
        // SAFETY: successful creation initialized thread. Never unwind past Start or
        // unmap the code/stack if the thread might still be running.
        if unsafe { pthread_join(thread.assume_init(), ptr::null_mut()) } != 0 {
            std::process::abort();
        }
    }
}
