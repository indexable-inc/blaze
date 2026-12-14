//! [`Code`] on the machine: code written through the write view runs through the run view,
//! is rewritten and runs again; the data after the code is in PC-relative reach; a decommit
//! gives the memory back and keeps the rest running; a forked child runs its code and holds
//! no write view.

#![cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]

use super::{Code, Data, Handoff, page};
#[cfg(unix)]
use super::retry_interrupted;

/// The code of `extern "C" fn() -> u32 { n }`: `mov w0, #n; ret`.
#[cfg(target_arch = "aarch64")]
fn returns(n: u16) -> [u8; 8] {
    let mov = 0x5280_0000u32 | (u32::from(n) << 5);
    let ret = 0xd65f_03c0u32;
    let [a, b, c, d] = mov.to_le_bytes();
    let [e, f, g, h] = ret.to_le_bytes();
    [a, b, c, d, e, f, g, h]
}

/// The code of `extern "C" fn() -> u32 { n }`: `mov eax, n; ret`.
#[cfg(target_arch = "x86_64")]
fn returns(n: u16) -> [u8; 6] {
    let [a, b, c, d] = u32::from(n).to_le_bytes();
    [0xb8, a, b, c, d, 0xc3]
}

/// The code, placed at `at`, of a function returning the `u32` at `data`, which it reaches
/// PC-relatively.
fn loads(at: usize, data: usize) -> [u8; 12] {
    let (at, data) = (i128::from(crate::wide(at)), i128::from(crate::wide(data)));
    #[cfg(target_arch = "x86_64")]
    {
        // mov eax, [rip + disp32]; ret
        let disp = i32::try_from(data - (at + 6)).expect("the data in reach");
        let [a, b, c, d] = disp.to_le_bytes();
        [0x8b, 0x05, a, b, c, d, 0xc3, 0, 0, 0, 0, 0]
    }
    #[cfg(target_arch = "aarch64")]
    {
        // adrp x1, data; ldr w0, [x1, #lo12]; ret
        let pages = (data >> 12) - (at >> 12);
        assert!((-(1 << 20)..1 << 20).contains(&pages), "the data in reach");
        let pages = i32::try_from(pages).expect("signed page offset").cast_unsigned();
        let adrp = 0x9000_0001 | ((pages & 3) << 29) | (((pages >> 2) & 0x7_ffff) << 5);
        let lo12 = u32::try_from(data & 0xfff).expect("twelve bits");
        let ldr = 0xb940_0020 | ((lo12 / 4) << 10);
        let [a, b, c, d] = adrp.to_le_bytes();
        let [e, f, g, h] = ldr.to_le_bytes();
        let [i, j, k, l] = 0xd65f_03c0u32.to_le_bytes();
        [a, b, c, d, e, f, g, h, i, j, k, l]
    }
}

/// Calls the function at `at`.
fn call(at: usize) -> u32 {
    // SAFETY: every caller passes the run-view address of code this file wrote, a function
    // `extern "C" fn() -> u32`, in a mapping that is never unmapped (`Code`).
    let function: extern "C" fn() -> u32 = unsafe { core::mem::transmute(at) };
    function()
}

#[test]
fn code_written_through_one_view_runs_through_the_other_and_is_rewritten() {
    let page = page().expect("a page size");
    let mut code = Code::map(page).expect("a mapping");
    assert_ne!(code.write.addr().get(), code.base(), "two views, at two addresses");
    code.write(0, &returns(42)).expect("the first body");
    assert_eq!(call(code.base()), 42);
    // Rewritten in place, after it ran: the cache maintenance of `write` is what makes the
    // second call run the new instructions.
    code.write(0, &returns(7)).expect("the second body");
    assert_eq!(call(code.base()), 7);
    // A word stored through the write view is read through the run view.
    code.store(64, 0x5eed).expect("a word");
    // SAFETY: offset 64 of the run view, mapped readable, 8-aligned, never unmapped.
    let word = unsafe { core::ptr::read_volatile(core::ptr::with_exposed_provenance::<u64>(code.base() + 64)) };
    assert_eq!(word, 0x5eed);
}

#[cfg(all(windows, target_arch = "aarch64"))]
#[test]
fn arm64_run_views_commit_only_written_chunks_and_keep_their_permissions() {
    use blaze_sys::windows::Handle;
    use blaze_sys::windows::memory::{
        MEMORY_BASIC_INFORMATION, MEM_COMMIT, MEM_RESERVE, PAGE_EXECUTE_READ, PAGE_READWRITE, VirtualQueryEx,
    };
    use super::RUN_CHUNK;

    let mut code = Code::map_run(6 * RUN_CHUNK, 8).expect("reserved JIT mapping");
    let run = code.base();
    let write = code.write.addr().get();
    assert_ne!(run, write);
    let check = |offset: usize, committed: bool| {
        for (base, protect) in [(run, PAGE_EXECUTE_READ), (write, PAGE_READWRITE)] {
            let mut info = MEMORY_BASIC_INFORMATION::default();
            let size = core::mem::size_of::<MEMORY_BASIC_INFORMATION>();
            // SAFETY: query this process's own mapped address into a full result buffer.
            let got = unsafe {
                VirtualQueryEx(Handle::INVALID, (base + offset) as *const core::ffi::c_void, &mut info, size)
            };
            assert_eq!(got, size);
            assert_eq!(info.AllocationBase as usize, base);
            assert_eq!(info.State, if committed { MEM_COMMIT } else { MEM_RESERVE });
            if committed {
                assert_eq!(info.Protect, protect);
            }
        }
    };
    check(0, true);
    check(RUN_CHUNK, false);
    check(2 * RUN_CHUNK, false);
    let at = 2 * RUN_CHUNK - 4;
    code.write(at, &returns(42)).expect("function crossing the chunk boundary");
    check(at, true);
    check(at + 4, true);
    assert_eq!(call(run + at), 42);
    // Step::Copy uses copy_raw for read-only .pdata/.xdata before Register.
    code.copy_raw(3 * RUN_CHUNK, &7u64.to_le_bytes()).expect("metadata");
    code.store(5 * RUN_CHUNK, 11).expect("distant slot");
    check(3 * RUN_CHUNK, true);
    check(4 * RUN_CHUNK, false);
    check(5 * RUN_CHUNK, true);
    // SAFETY: the two aligned words are committed and no writer is active.
    unsafe {
        assert_eq!(((run + 3 * RUN_CHUNK) as *const u64).read(), 7);
        assert_eq!(((run + 5 * RUN_CHUNK) as *const u64).read(), 11);
        code.release();
    }
}

/// No `mprotect` makes the run view writable or the write view executable: their maximum
/// protection was lowered when they were made.
#[cfg(target_os = "macos")]
#[test]
fn neither_view_can_gain_the_others_protection() {
    use blaze_sys::posix::io::{Prot, mprotect};

    let page = page().expect("a page size");
    let code = Code::map(page).expect("a mapping");
    let (run, write) = (code.exec, code.write);
    let rw = Prot::READ | Prot::WRITE;
    let rx = Prot::READ | Prot::EXEC;
    for (view, protection, what) in [
        (run, rw, "the run view writable"),
        (run, rw | Prot::EXEC, "the run view writable and executable"),
        (write, rx, "the write view executable"),
        (write, rw | Prot::EXEC, "the write view writable and executable"),
    ] {
        // SAFETY: a protection change of a page of `code`'s own views, which the kernel is
        // expected to refuse; no reference needs a permission the call could take away.
        let changed = unsafe { mprotect(view, page, protection) };
        assert!(changed.is_err(), "mprotect made {what}");
    }
}

#[test]
fn the_data_follows_the_code_in_pc_relative_reach() {
    let page = page().expect("a page size");
    let mut code = Code::map_with_data(page, 2 * page).expect("a mapping");
    assert_eq!(code.data_base(), code.base() + page);
    assert_eq!(code.data_len(), 2 * page);
    let at = code.data_base() + page + 12;
    code.write(0, &loads(code.base(), at)).expect("the load");
    assert_eq!(call(code.base()), 0, "the data starts zeroed");
    // SAFETY: `at` is 4-aligned and inside the data, which is readable and writable and never
    // unmapped; the only reader is the call below, on this thread.
    unsafe { core::ptr::write_volatile(core::ptr::with_exposed_provenance_mut::<u32>(at), 0x5eed_f00d) };
    assert_eq!(call(code.base()), 0x5eed_f00d);
    assert!(code.write(page, &[0; 4]).is_err(), "the data is not code: a write is refused");
}

#[test]
fn a_decommitted_page_leaves_the_others_running() {
    let page = page().expect("a page size");
    let mut code = Code::map(3 * page).expect("a mapping");
    code.write(0, &returns(1)).expect("the first page's body");
    code.write(page, &returns(2)).expect("the second page's body");
    code.write(2 * page, &returns(3)).expect("the third page's body");
    code.decommit(page, page).expect("the second page given back");
    assert_eq!((call(code.base()), call(code.base() + 2 * page)), (1, 3));
    assert!(code.decommit(page / 2, page).is_err(), "a decommit of part of a page");
    assert!(code.write(page, &[1]).is_err());
    assert!(code.store(page, 0).is_err());
    assert!(code.write_window(page - 1, 2).is_err());
    assert!(code.write_window(0, 3 * page).is_err());
    assert!(code.write_window(usize::MAX, 2).is_err());
    let mut batch = code.begin_patch_batch();
    batch.write_exec(page - 1, &[1]).expect("before hole");
    batch.write_exec(2 * page, &[1]).expect("after hole");
    assert_eq!(batch.finish().expect("flush disjoint ranges"), 2);
    // SAFETY: the test is single-threaded and all calls and patch borrows ended.
    unsafe { code.release() };
}

#[test]
fn invalid_reservations_do_not_advance_data() {
    let len = page().expect("page size");
    assert!(Data::map(usize::MAX).is_err());
    assert!(Code::layout(len, usize::MAX).is_err());
    let mut data = Data::map(len).expect("data mapping");
    assert!(data.reserve(1, 0).is_err());
    assert!(data.reserve(1, 3).is_err());
    assert!(data.reserve(usize::MAX, 8).is_err());
    assert_eq!(data.used(), 0);
    let at = data.reserve(len, 8).expect("whole mapping");
    assert!(data.fill(at + len, &[0]).is_err());
    assert!(data.add_u64_le(usize::MAX, 1).is_err());
    // SAFETY: no pointers to this private data escape the test.
    unsafe { data.release() };
}

#[test]
fn handoff_moves_after_first_use_and_wakes_a_waiter() {
    let handoff = Handoff::new();
    handoff.put(1);
    let moved = Box::new(handoff);
    assert_eq!(moved.take(), 1);
    std::thread::scope(|scope| {
        scope.spawn(|| moved.put(2));
        assert_eq!(moved.take(), 2);
    });
}

/// The process's footprint, as macOS counts it (`TASK_VM_INFO`'s `phys_footprint`).
#[cfg(target_os = "macos")]
fn footprint() -> u64 {
    // SAFETY: Darwin task_info uses 32-bit task, flavor and count fields and
    // returns an array of integer_t words via the caller-provided buffer.
    unsafe extern "C" {
        /// `<mach/task.h>`.
        fn task_info(task: u32, flavor: u32, out: *mut i32, count: *mut u32) -> i32;
    }
    const TASK_VM_INFO: u32 = 22;
    // `task_vm_info_data_t` up to `phys_footprint` (revision 1): 152 bytes, the footprint at
    // byte 144 (`offsetof`, from the SDK's header).
    let mut info = [0u64; 19];
    let mut count = 38u32;
    // SAFETY: `info` has `count` writable 4-byte units, which the call fills at most.
    let asked = unsafe { task_info(super::macos::task(), TASK_VM_INFO, info.as_mut_ptr().cast(), &raw mut count) };
    assert_eq!(asked, 0, "task_info(TASK_VM_INFO)");
    assert_eq!(count, 38, "task_info returned a truncated revision");
    info[18]
}

/// The cause test of `Code::decommit` on macOS: pages written through the write view count in
/// the footprint, and stop counting once decommitted (what `madvise` on two views did not do).
#[cfg(target_os = "macos")]
#[test]
fn a_decommit_takes_its_pages_out_of_the_footprint() {
    let page = page().expect("a page size");
    let len = 64 << 20;
    let mut code = Code::map(len).expect("a mapping");
    let before = footprint();
    for at in (0..len).step_by(page) {
        code.write(at, &[1]).expect("a byte of each page");
    }
    let written = footprint();
    code.decommit(0, len).expect("given back");
    let after = footprint();
    let mib = |bytes: u64| bytes >> 20;
    assert!(
        written.saturating_sub(before) >= 48 << 20,
        "64 MiB written counted {} MiB",
        mib(written.saturating_sub(before))
    );
    assert!(
        after.saturating_sub(before) <= 8 << 20,
        "64 MiB decommitted still count {} MiB of the {} MiB written",
        mib(after.saturating_sub(before)),
        mib(written.saturating_sub(before))
    );
}

/// The fork rule: a child forked from the program runs its code at the same address, with no
/// step after the fork, and holds no write view. The parent rewrites the code after the fork:
/// a macOS child runs its snapshot (the run view is inherited as a copy), a Linux child the
/// parent's new code (the memfd's pages are shared).
#[cfg(unix)]
#[test]
fn a_forked_child_runs_its_code_and_holds_no_write_view() {
    use blaze_sys::posix::{io, proc, signal};

    let page = page().expect("a page size");
    let mut code = Code::map(page).expect("a mapping");
    code.write(0, &returns(42)).expect("the body");
    let (run, write) = (code.base(), code.write);
    // Probe before fork too, so Darwin resolves the mincore symbol in the parent.
    // SAFETY: write points at one page-aligned page. mincore writes one byte per page.
    unsafe { io::mincore(write, page, &mut [0]) }.expect("write view in parent");
    let replacement = returns(7);
    #[cfg(target_os = "linux")]
    let (reader, writer) = io::pipe2(io::PipeFlags::CLOSE_ON_EXEC).expect("pipe2");
    #[cfg(target_os = "macos")]
    let (reader, writer) = io::pipe().expect("pipe");
    #[cfg(target_os = "macos")]
    for fd in [reader.fd(), writer.fd()] {
        io::set_close_on_exec(fd, true).expect("fcntl(FD_CLOEXEC)");
    }
    #[cfg(target_os = "macos")]
    let pid = {
        // SAFETY: child uses direct descriptor IO, pre-resolved mincore and pure
        // machine code, then exits immediately without running destructors.
        let pid = unsafe { proc::fork() };
        assert!(pid >= 0, "fork: {}", std::io::Error::last_os_error());
        pid
    };
    // SAFETY: the child only uses raw descriptor IO, mincore, pure machine code, and exit_now,
    // touching no C-library state (no allocator, stdio, or locks).
    #[cfg(target_os = "linux")]
    let pid = match unsafe { proc::fork() }.expect("fork") {
        blaze_sys::linux::Cloned::Child => 0,
        blaze_sys::linux::Cloned::Parent(pid) => pid,
    };
    if pid == 0 {
        if io::close(writer).is_err() {
            signal::exit_now(201);
        }
        if retry_interrupted(|| io::read(reader.fd(), &mut [0])) != Ok(1) {
            signal::exit_now(202);
        }
        // SAFETY: mincore probes exactly one aligned page, even if absent, and
        // the output slice has the required one byte. No mapped byte is read.
        let probe = unsafe { io::mincore(write, page, &mut [0]) };
        if probe != Err(blaze_sys::Errno::NoMem) {
            signal::exit_now(200);
        }
        let got = call(run);
        signal::exit_now(got.cast_signed());
    }
    // Close the writer even on failure so the child sees EOF instead of
    // waiting forever. Reap before reporting any parent-side failure.
    let rewritten = code.write(0, &replacement);
    let sent = rewritten.is_ok().then(|| retry_interrupted(|| io::write(writer.fd(), &[0])));
    let closed = io::close(writer);
    let reader_closed = io::close(reader);
    let (waited, proc::WaitStatus(status)) = retry_interrupted(|| proc::wait_pid(pid, proc::WaitFlags::NONE))
        .unwrap_or_else(|err| panic!("waitpid: {}", std::io::Error::from_raw_os_error(err.raw().into())))
        .expect("waitpid with no WNOHANG returns a child");
    assert_eq!(waited, pid, "waitpid");
    rewritten.expect("the parent's new body");
    assert_eq!(sent, Some(Ok(1)), "write to the pipe");
    closed.expect("close synchronization writer");
    reader_closed.expect("close synchronization reader");
    let expected = if cfg!(target_os = "macos") { 42 } else { 7 };
    assert!(
        proc::WIFEXITED(status) && proc::WEXITSTATUS(status) == expected,
        "the child ended with status {status:#x} (signal {}; 200 is a write view it should not \
         hold), not by returning {expected} from its code",
        if proc::WIFSIGNALED(status) { proc::WTERMSIG(status) } else { 0 },
    );
    assert_eq!(call(run), 7, "the parent runs its new body");
}
