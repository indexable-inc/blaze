//! What the launcher asks of the OS: memory that code runs from and that one thread writes, a
//! thread's stack bounds and its frame pointer.
//!
//! [`Code`] is one reservation: a launcher has one, which holds its slot words, its lazy stubs
//! and its code area (`drive` says why they are one), then, in the same reservation, read and
//! write data that code reaches PC-relatively ([`Code::data_base`]).
//!
//! On both systems the code is **two views of the same pages**: read and execute at the code
//! address, where every thread runs and loads, and read and write at an address only [`Code`]
//! holds, which only [`Code`]'s owner writes through. No page is ever writable and executable
//! at one address, no thread's state decides which it is, and nothing is `mprotect`ed after
//! the views are made. (The JITs of V8, JavaScriptCore and LuaJIT document the same layout.)
//!
//! Writes to code go through [`WxWriteGuard`] / [`TypedCodeWindow`], which enforces the W^X
//! typestate transition `Writable -> flush_icache() -> Executable` at compile time so un-flushed
//! bytes cannot be exposed as executable and executable windows cannot be written without
//! transitioning state.
//!
//! - **Linux**: a `memfd` mapped twice, `MAP_SHARED`. On AArch64 a write is followed by the
//!   cache maintenance (`dc cvau`, `ic ivau`) and by `membarrier(PRIVATE_EXPEDITED_SYNC_CORE)`,
//!   so no core runs stale instructions once [`Code::write`] returns.
//! - **macOS**: anonymous memory (`mach_vm_allocate`) is the write view, and `mach_vm_remap`
//!   with `copy = FALSE` aliases its pages read and execute at the code address. Each view's
//!   *maximum* protection is lowered (`mach_vm_protect` with `set_maximum`), so no `mprotect`
//!   of the process can make the run view writable or the write view executable. After a
//!   write, `sys_icache_invalidate` on the run view's range. Not `MAP_JIT` with
//!   `pthread_jit_write_protect_np`: that switch is per thread and covers every `MAP_JIT` page
//!   of the process, so a program that itself embeds a JIT and calls it would flip the
//!   launcher's pages for its own thread too. Why `mach_vm_remap` and not a Mach memory entry
//!   (`mach_make_memory_entry_64`, as `blaze-inproc`'s memory object is) mapped twice: see
//!   [`Code::map_with_data`]. The calls are declared here rather than taken from the `libc`
//!   crate so that [`SYMBOLS`] lists exactly what this file calls, and a test resolves each at
//!   run time (rule `macos-private-apis`).
//!
//! **Code signing (macOS)**: the pages carry no code signature, so they run only in a process
//! that does not enforce code signing on its map (`CS_ENFORCEMENT` clear). Measured on macOS
//! 27.0.1, Apple silicon, 2026-11-15, with a C probe of this exact sequence: a binary signed
//! ad hoc by the linker runs it; the same binary with the hardened runtime is killed
//! (`SIGKILL`) at the first instruction fetch, with `com.apple.security.cs.allow-jit` too
//! (that entitlement admits only `MAP_JIT` memory); with
//! `com.apple.security.cs.allow-unsigned-executable-memory` it runs. [`Code::map_with_data`]
//! asks `csops` first and refuses with that reason rather than be killed.
//!
//! **Fork**: what a child forked from the program holds of a [`Code`]:
//!
//! | | the run view | the write view | the data |
//! |---|---|---|---|
//! | macOS | `VM_INHERIT_COPY`: a copy-on-write snapshot of the code as it was at the fork; nothing the parent writes or decommits later reaches it | `VM_INHERIT_NONE`: absent | a private copy |
//! | Linux | `MAP_SHARED`: the same pages as the parent's, so the parent's later writes and decommits reach it | `MADV_DONTFORK`: absent | a private copy |
//!
//! So on both a child keeps a run view at the same address and needs no step after the fork
//! (no thread switch to set, nothing to map again), and no child can write the parent's code.
//! The child has no control thread, so it never writes code; `table` stops a child that
//! reaches a function the parent had not placed. What Linux does not give: a child running a
//! body the parent decommits after the fork reads zeros there. A snapshot on Linux needs the
//! written ranges copied into a new memfd before the fork (a `pthread_atfork` prepare handler,
//! as makepad/relax's `fork_prepare` does); not done here.
//!
//! The invariant every `unsafe` block here rests on, kept by [`Code`]'s owner (the `Driver`,
//! which the control thread owns): **one thread writes a mapping, and it writes only bytes no
//! thread can be running or reading as code** (a range the core handed out and no word names
//! yet), or one aligned word through an atomic store ([`Code::store`]). Program threads only
//! execute and load.

extern crate alloc;

use self::alloc::boxed::Box;
use self::alloc::collections::BTreeMap;
use core::ptr::NonNull;
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_own::perm_token::{Executable, TypedCodeWindow, WindowBoundsError, Writable};
use blaze_sys::Errno;
#[cfg(unix)]
use blaze_sys::posix::thread;

#[cfg(test)]
mod tests;

/// A call of the OS that failed: which, its `errno`, and the bytes of the mapping it was about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SysError {
    pub call: &'static str,
    pub errno: i32,
    pub at: usize,
    pub len: usize,
}

impl core::fmt::Display for SysError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let SysError { call, errno, at, len } = *self;
        // A Mach call (macOS) answers a `kern_return_t`, which `errno` then holds.
        let code = if call.starts_with("mach_") { "kern_return" } else { "errno" };
        write!(f, "{call} failed with {code} {errno} (offset {at}, {len} bytes)")
    }
}

impl core::error::Error for SysError {}

/// The error of `call`, from `errno`.
#[cfg(target_os = "macos")]
fn failed(call: &'static str, at: usize, len: usize) -> SysError {
    SysError { call, errno: errno(), at, len }
}

/// The calling thread's `errno`, as a C library call that returned -1 left it: the crate's one
/// reader of it outside a signal handler's save and restore (`signals.rs`, `sample/linux.rs`).
/// macOS by blaze-sys (`__error`), Linux by the C library's `__errno_location` (the process's
/// own libc set it: a raw system call of blaze-sys returns its error instead).
pub(crate) fn errno() -> i32 {
    #[cfg(target_os = "macos")]
    let at = i32::from(blaze_sys::posix::signal::errno().raw());
    // SAFETY: the calling thread's own `errno` cell, live and aligned for the thread's life.
    #[cfg(target_os = "linux")]
    let at = unsafe { *blaze_sys::posix::signal::__errno_location() };
    #[cfg(target_os = "windows")]
    let at = blaze_sys::windows::WinError::last().code().cast_signed();
    at
}

/// Retry only operations that report an interruption without partial progress.
#[cfg(any(target_os = "linux", all(test, unix)))]
fn retry_interrupted<T>(mut operation: impl FnMut() -> Result<T, Errno>) -> Result<T, Errno> {
    loop {
        match operation() {
            Err(Errno::Intr) => {}
            Ok(value) => return Ok(value),
            Err(error) => return Err(error),
        }
    }
}

/// Maps a [`WindowBoundsError`] onto [`SysError`] (`EFAULT`).
fn window_bounds_err(call: &'static str, base_at: usize, err: WindowBoundsError) -> SysError {
    SysError {
        call,
        errno: Errno::Fault.raw().into(),
        at: base_at.saturating_add(err.offset),
        len: err.write_len,
    }
}

/// The page size.
pub fn page() -> Result<usize, SysError> {
    #[cfg(unix)]
    let size = thread::sysconf(thread::_SC_PAGESIZE);
    #[cfg(unix)]
    if size < 0 {
        return Err(SysError { call: CALL, errno: errno(), at: 0, len: 0 });
    }
    #[cfg(target_os = "windows")]
    let size = blaze_sys::windows::system::get_system_info().dwPageSize;
    #[cfg(target_os = "windows")]
    const CALL: &str = "GetSystemInfo(dwPageSize)";
    #[cfg(not(target_os = "windows"))]
    const CALL: &str = "sysconf(_SC_PAGESIZE)";
    match usize::try_from(size) {
        Ok(bytes) if bytes.is_power_of_two() && bytes >= 4096 => Ok(bytes),
        Ok(_) | Err(_) => Err(SysError { call: CALL, errno: Errno::Inval.raw().into(), at: 0, len: 0 }),
    }
}

/// Scoped W^X write guard over a sub-range `at..at + len` of a [`Code`] mapping.
///
/// Wraps [`TypedCodeWindow<'a, Writable>`] so bytes may only be mutated through the read/write
/// view while this guard is live. Transitioning to [`TypedCodeWindow<'a, Executable>`] requires
/// calling [`WxWriteGuard::flush_to_exec`] (or [`WxWriteGuard::flush_icache_only`] before a
/// batched [`Code::settle`]), which runs the platform instruction-cache maintenance on the
/// aliased run view. Dropping the guard without flushing leaves the bytes written for
/// non-executable data or a later batched [`Code::flush_range`].
pub struct WxWriteGuard<'a> {
    call: &'static str,
    at: usize,
    window: TypedCodeWindow<'a, Writable>,
}

impl<'a> WxWriteGuard<'a> {
    /// Length of this write window in bytes.
    #[inline]
    pub const fn len(&self) -> usize {
        self.window.len()
    }

    /// Returns `true` if the window covers zero bytes.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.window.is_empty()
    }

    /// Shared view of the bytes currently in the writable window.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8] {
        self.window.as_bytes()
    }

    /// Exclusive view of the bytes in the writable window.
    #[inline]
    pub const fn as_mut_bytes(&mut self) -> &mut [u8] {
        self.window.as_mut_bytes()
    }

    /// Copies `bytes` to `offset` inside this writable window without flushing instruction caches.
    #[inline]
    pub fn write_at(&mut self, offset: usize, bytes: &[u8]) -> Result<(), SysError> {
        self.window
            .write_at(offset, bytes)
            .map_err(|err| window_bounds_err(self.call, self.at, err))
    }

    /// Adds `delta` (wrapping) to the little-endian 64-bit word at `offset` (supports unaligned
    /// offsets such as `.eh_frame` `ABSPTR` fields).
    #[inline]
    pub fn add_u64_le(&mut self, offset: usize, delta: u64) -> Result<(), SysError> {
        self.window
            .add_u64_le(offset, delta)
            .map_err(|err| window_bounds_err(self.call, self.at, err))
    }

    /// Invalidates instruction caches over this window's run view and settles all cores,
    /// transitioning the typestate from [`Writable`] to [`Executable`].
    #[inline]
    pub fn flush_to_exec(self) -> Result<TypedCodeWindow<'a, Executable>, SysError> {
        self.window.flush_icache(flush_exec_and_settle)
    }

    /// Invalidates instruction caches over this window's run view without issuing a core-sync
    /// barrier (caller calls [`Code::settle`] after a batch), transitioning to [`Executable`].
    #[inline]
    pub fn flush_icache_only(self) -> Result<TypedCodeWindow<'a, Executable>, SysError> {
        self.window.flush_icache(flush_exec_icache)
    }

    /// Unwraps the underlying [`TypedCodeWindow<'a, Writable>`].
    #[inline]
    pub fn into_window(self) -> TypedCodeWindow<'a, Writable> {
        self.window
    }
}

/// Invalidates instruction caches over `exec..exec + len` without a core-sync barrier.
/// Flushes the instruction cache for `exec..exec + len` without a cross-thread membarrier.
pub(crate) fn flush_exec_icache(exec: NonNull<u8>, len: usize) -> Result<(), SysError> {
    if len == 0 {
        return Ok(());
    }
    #[cfg(target_os = "macos")]
    macos::invalidate_icache(exec, len);
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    linux::icache(exec.addr().get(), len);
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let _ = exec;
    #[cfg(target_os = "windows")]
    // SAFETY: `exec..exec + len` is a live mapped executable code range owned by this process.
    unsafe {
        blaze_sys::windows::diagnostics::flush_current_instruction_cache(exec.as_ptr().cast(), len)
    }
    .map_err(|err| SysError {
        call: "FlushInstructionCache",
        errno: err.code().cast_signed(),
        at: exec.addr().get(),
        len,
    })?;
    Ok(())
}

/// Issues the core-serializing barrier so no core runs stale fetched instructions.
fn settle_cores() -> Result<(), SysError> {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    blaze_sys::linux::membarrier(blaze_sys::linux::Membarrier::PrivateExpeditedSyncCore)
        .map(|_| ())
        .map_err(|err| SysError {
            call: "membarrier(PRIVATE_EXPEDITED_SYNC_CORE)",
            errno: err.raw().into(),
            at: 0,
            len: 0,
        })?;
    Ok(())
}

/// Invalidates instruction caches over `exec..exec + len` and settles all cores.
fn flush_exec_and_settle(exec: NonNull<u8>, len: usize) -> Result<(), SysError> {
    if len == 0 {
        return Ok(());
    }
    flush_exec_icache(exec, len)?;
    settle_cores()
}

/// One reservation that code runs from, code then data. See the module's documentation for
/// who may write it.
///
/// ```text
/// | code: the run view (read, execute); its pages also at `write` (read, write) | data (read, write) |
/// base                                                                           base + len            base + len + data
/// ```
///
/// **A mapping is never unmapped**: there is no `Drop`. A launcher's code lives as long as
/// its process, and a thread may be in it, or hold an address of it, at any time; so an
/// address in a mapping is good for the life of the process whatever happens to the `Code`
/// that made it, and nothing has to prove that every thread left before a value is dropped.
/// What a `Code` gives back is memory ([`Code::decommit`]), never addresses.
pub struct Code {
    /// Where code runs: the reservation's first byte.
    exec: NonNull<u8>,
    /// Where the same pages are writable: an address only this `Code` holds.
    write: NonNull<u8>,
    /// The memfd, open for the life of the process, as its mappings are.
    #[cfg(target_os = "linux")]
    fd: blaze_sys::linux::OwnedFd,
    /// Only placeholder mappings reserve data separately from the run view.
    #[cfg(target_os = "windows")]
    separate_data: Option<NonNull<core::ffi::c_void>>,
    /// Sorted disjoint half-open ranges. Record before changing either protection.
    retired: BTreeMap<usize, usize>,
    /// One bit per MiB of the append-only Windows run area. Other maps
    /// retain their normal commit policy, including mappings with data.
    #[cfg(all(windows, target_arch = "aarch64"))]
    run_committed: Option<[u64; RUN_BITMAP]>,
    /// The code's bytes, a whole number of pages.
    len: usize,
    /// The data's bytes, from `exec + len`.
    data: usize,
}

// SAFETY: a `Code` is the sole owner of its mappings (and its descriptor); nothing in it is
// tied to the thread that made it: which view is writable is the view's, not a thread's.
unsafe impl Send for Code {}

impl Code {
    /// Maps `len` bytes (a whole number of pages) that code can run from, and no data.
    /// Nothing is committed until written.
    pub fn map(len: usize) -> Result<Code, SysError> {
        Code::map_with_data(len, 0)
    }

    /// Where code runs: the address of offset 0.
    pub fn base(&self) -> usize {
        self.exec.as_ptr().expose_provenance()
    }

    /// The code's bytes: what [`Code::write`], [`Code::store`] and [`Code::decommit`] take
    /// offsets in.
    pub fn len(&self) -> usize {
        self.len
    }

    /// The address of the data's first byte: right after the code's last page, in the same
    /// reservation, so code reaches it PC-relatively (`adrp`, `[rip + disp32]`) whatever the
    /// system placed the reservation at. Readable and writable by every thread, never
    /// executable, zero until written; its owner writes it as [`Data`]'s owner writes that.
    pub fn data_base(&self) -> usize {
        #[cfg(windows)]
        if let Some(data) = self.separate_data {
            return data.as_ptr().expose_provenance();
        }
        self.base() + self.len
    }

    /// The data's bytes.
    pub fn data_len(&self) -> usize {
        self.data
    }

    /// `len` and `data` are whole pages, and the reservation's length is a `usize`: the views
    /// must cover exactly the code's pages, or the run view would reach over the data.
    fn layout(len: usize, data: usize) -> Result<usize, SysError> {
        let page = page()?;
        let whole = len.checked_add(data);
        match whole {
            Some(whole) if len != 0 && whole <= isize::MAX.cast_unsigned()
                && len % page == 0 && data % page == 0 => Ok(whole),
            Some(_) | None => Err(SysError { call: "mapping code", errno: Errno::Inval.raw().into(), at: 0, len }),
        }
    }

    /// `at..at + len` must be in the mapping.
    fn within(&self, call: &'static str, at: usize, len: usize) -> Result<(), SysError> {
        match at.checked_add(len) {
            Some(end) if end <= self.len => {
                if self.intersects_retired(at, end) {
                    return Err(SysError { call, errno: Errno::Fault.raw().into(), at, len });
                }
                Ok(())
            }
            // EFAULT, as the kernel would say of an address outside a mapping.
            Some(_) | None => Err(SysError { call, errno: Errno::Fault.raw().into(), at, len }),
        }
    }

    fn intersects_retired(&self, start: usize, end: usize) -> bool {
        // Disjoint ranges have increasing ends. If the last range starting
        // before end stops at or before start, so do all its predecessors.
        start < end && self.retired.range(..end).next_back().is_some_and(|(_, &hi)| start < hi)
    }

    /// Retire immediately after the first OS mutation, even if the second view fails.
    fn retire(&mut self, at: usize, len: usize) {
        let previous = self.retired.insert(at, at + len);
        debug_assert!(previous.is_none());
    }

    fn open_write_window(
        &mut self,
        call: &'static str,
        at: usize,
        len: usize,
    ) -> Result<WxWriteGuard<'_>, SysError> {
        self.within(call, at, len)?;
        #[cfg(all(windows, target_arch = "aarch64"))]
        self.commit_run(at, len)?;
        // A decommit may have replaced pages between the base and this live window.
        let write_ptr = self.write.as_ptr().wrapping_add(at);
        let exec_ptr = self.exec_at(at)?;
        // SAFETY: `write_ptr..write_ptr + len` is inside the writable view (`within` checked
        // above), never unmapped, exclusively owned by `&mut self`, and no program thread reads
        // or executes these bytes while written (the module's invariant).
        let write_slice = unsafe { core::slice::from_raw_parts_mut(write_ptr, len) };
        Ok(WxWriteGuard {
            call,
            at,
            window: TypedCodeWindow::from_dual_view(write_slice, exec_ptr),
        })
    }

    /// Opens a [`WxWriteGuard`] over `at..at + len` in the [`Writable`] typestate.
    pub fn write_window(&mut self, at: usize, len: usize) -> Result<WxWriteGuard<'_>, SysError> {
        self.open_write_window("write", at, len)
    }

    /// Opens a [`WxWriteGuard`] over `at..at + len`, runs `f` to write bytes through the RW view,
    /// and transitions `Writable -> flush_icache() -> Executable` (invalidating instruction caches
    /// and settling all cores) before returning.
    pub fn with_write_window<R>(
        &mut self,
        at: usize,
        len: usize,
        f: impl FnOnce(&mut WxWriteGuard<'_>) -> Result<R, SysError>,
    ) -> Result<R, SysError> {
        let mut guard = self.open_write_window("write", at, len)?;
        let out = f(&mut guard)?;
        let _exec: TypedCodeWindow<'_, Executable> = guard.flush_to_exec()?;
        Ok(out)
    }

    /// Stores `word` at `at`, which is a multiple of 8, as one atomic store: the flag of a
    /// gate, which program threads load while this runs.
    pub fn store(&mut self, at: usize, word: u64) -> Result<(), SysError> {
        self.within("store", at, 8)?;
        if at % 8 != 0 {
            return Err(SysError { call: "store", errno: Errno::Inval.raw().into(), at, len: 8 });
        }
        #[cfg(all(windows, target_arch = "aarch64"))]
        self.commit_run(at, 8)?;
        let slot = self.write.as_ptr().wrapping_add(at);
        // SAFETY: `slot` is in the write view (`within`), aligned for a `u64` (the view is page
        // aligned and `at` a multiple of 8), writable, and lives as long as `self` (never
        // unmapped). Other threads only load the word, through the run view, as machine code
        // does: one aligned 8-byte load of the same physical bytes, which an atomic store is
        // sound against.
        let cell = unsafe { AtomicU64::from_ptr(slot.cast::<u64>()) };
        cell.store(word, Ordering::SeqCst);
        Ok(())
    }

    /// Copies `bytes` to `at` through the write view, without telling the instruction caches.
    fn put(&mut self, at: usize, bytes: &[u8]) -> Result<(), SysError> {
        let mut guard = self.open_write_window("write", at, bytes.len())?;
        guard.write_at(0, bytes)
    }

    /// Copies `bytes` to `at` through the write view WITHOUT invalidating instruction caches or
    /// issuing a core-sync barrier. Use for non-executable data (`relro`, `.eh_frame`, read-only
    /// datums, TLS descriptor rows) or for batched executable writes followed by a single
    /// [`Code::flush_range`] call before any slot word names the code.
    pub fn copy_raw(&mut self, at: usize, bytes: &[u8]) -> Result<(), SysError> {
        self.put(at, bytes)
    }

    /// Adds `delta` (wrapping) to the little-endian 64-bit word at `at` through the write view
    /// without invalidating instruction caches (supports unaligned offsets such as `.eh_frame`
    /// `ABSPTR` fields). Caller upholds the module's single-writer invariant: no thread reads
    /// these bytes until published.
    pub fn add_u64_raw(&mut self, at: usize, delta: u64) -> Result<(), SysError> {
        let mut guard = self.open_write_window("add_u64_raw", at, 8)?;
        guard.add_u64_le(0, delta)
    }

    /// Copies `bytes` to `at` and makes them runnable. The bytes are ones no thread can be
    /// running (the module's invariant).
    pub fn write(&mut self, at: usize, bytes: &[u8]) -> Result<(), SysError> {
        self.with_write_window(at, bytes.len(), |w| w.write_at(0, bytes))
    }

    /// [`Code::write`] without its last step: the bytes are in memory and the instruction
    /// caches were told, and (on AArch64 Linux) no core has yet been made to drop what it
    /// fetched before. For several writes of one edit, each of bytes nothing names: the caller
    /// calls [`Code::settle`] once after the last, before any word names what was written.
    pub fn copy(&mut self, at: usize, bytes: &[u8]) -> Result<(), SysError> {
        let mut guard = self.open_write_window("write", at, bytes.len())?;
        guard.write_at(0, bytes)?;
        let _exec = guard.flush_icache_only()?;
        Ok(())
    }

    /// Every core runs what [`Code::copy`] wrote from here on: on AArch64 Linux,
    /// `membarrier(PRIVATE_EXPEDITED_SYNC_CORE)`; on macOS and x86-64 Linux nothing is needed.
    pub fn settle(&mut self) -> Result<(), SysError> {
        settle_cores()
    }

    /// Invalidates the instruction cache over `start..start + len` and settles all cores in one
    /// batch, after one or more [`Code::copy_raw`] writes of executable code. No-op when
    /// `len == 0`.
    pub fn flush_range(&mut self, start: usize, len: usize) -> Result<(), SysError> {
        flush_exec_and_settle(self.flush_address(start, len)?, len)
    }

    // Gaps in a coalesced span may contain live code or atomic slots. Cache
    // maintenance must never borrow the whole span as an exclusive byte slice.
    fn flush_address(&self, at: usize, len: usize) -> Result<NonNull<u8>, SysError> {
        self.within("flush_range", at, len)?;
        self.exec_at(at)
    }

    fn exec_at(&self, at: usize) -> Result<NonNull<u8>, SysError> {
        let addr = self.exec.addr().checked_add(at).ok_or(SysError {
            call: "executable address", errno: Errno::Fault.raw().into(), at, len: self.len,
        })?;
        Ok(self.exec.with_addr(addr))
    }

    /// Opens a linear [`CodePatchBatch`] guard that stages executable writes via `copy_raw` and
    /// performs coalesced `sys_icache_invalidate` + ONE `settle_cores` on [`CodePatchBatch::finish`].
    pub fn begin_patch_batch(&mut self) -> CodePatchBatch<'_> {
        CodePatchBatch {
            code: self,
            spans: [(0, 0); PATCH_BATCH_CAP],
            len: 0,
            flushes: 0,
            finished: false,
        }
    }
}

/// Fixed stack capacity of disjoint executable spans tracked by [`CodePatchBatch`] (Rule 18).
pub(crate) const PATCH_BATCH_CAP: usize = 16;

/// Maximum live byte gap across which two executable writes share a cache flush.
pub(crate) const PATCH_COALESCE_GAP: usize = 4096;

/// `NativeMemory` stages writes in a fresh mapping that never decommits pages.
pub(crate) fn coalesce_exec_span(
    spans: &mut [(usize, usize); PATCH_BATCH_CAP],
    len: &mut usize,
    start: usize,
    end: usize,
) -> Option<(usize, usize)> {
    coalesce_live_span(spans, len, start, end, |_, _| true)
}

/// Keep spans sorted, merging only across live gaps within [`PATCH_COALESCE_GAP`].
/// Return the first pending span for immediate flushing if the array fills up.
fn coalesce_live_span(
    spans: &mut [(usize, usize); PATCH_BATCH_CAP],
    len: &mut usize,
    start: usize,
    end: usize,
    gap_is_live: impl Fn(usize, usize) -> bool,
) -> Option<(usize, usize)> {
    if start >= end {
        return None;
    }
    let mut lo = start;
    let mut hi = end;
    let mut write_idx = 0usize;
    for read_idx in 0..*len {
        let Some(&(s_lo, s_hi)) = spans.get(read_idx) else { break };
        let prev_end = hi.min(s_hi);
        let next_start = lo.max(s_lo);
        if next_start <= prev_end
            || (next_start - prev_end <= PATCH_COALESCE_GAP && gap_is_live(prev_end, next_start))
        {
            lo = lo.min(s_lo);
            hi = hi.max(s_hi);
        } else {
            // write_idx never exceeds the checked read_idx.
            if write_idx != read_idx {
                spans.swap(write_idx, read_idx);
            }
            write_idx += 1;
        }
    }
    *len = write_idx;
    let evicted = if *len == PATCH_BATCH_CAP {
        let [first, ..] = *spans;
        spans.rotate_left(1);
        *len -= 1;
        Some(first)
    } else {
        None
    };
    // Eviction above always leaves one spare slot. Carry the displaced
    // span to its successor until we reach that slot.
    let mut pending = (lo, hi);
    for (at, span) in spans.iter_mut().enumerate() {
        if at == *len {
            *span = pending;
            break;
        }
        if pending.0 < span.0 {
            core::mem::swap(span, &mut pending);
        }
    }
    *len += 1;
    evicted
}

/// Linear / must-use guard for batched executable code-page writes on [`Code`] (Rule 16, Rule 54).
///
/// All executable writes staged through [`CodePatchBatch::write_exec`] (or already copied via
/// `copy_raw` and recorded via [`CodePatchBatch::record_exec_range`]) are coalesced within
/// [`PATCH_COALESCE_GAP`] bytes and flushed together in [`CodePatchBatch::finish`] with at most
/// 1 `sys_icache_invalidate` per coalesced region and 1 `settle_cores()` total.
#[must_use = "CodePatchBatch must be explicitly finalized via finish() to invalidate instruction caches"]
pub struct CodePatchBatch<'a> {
    code: &'a mut Code,
    spans: [(usize, usize); PATCH_BATCH_CAP],
    len: usize,
    flushes: usize,
    finished: bool,
}

impl<'a> CodePatchBatch<'a> {
    /// Copies executable `bytes` at `at` without issuing an immediate icache flush, staging
    /// `[at, at + bytes.len())` into this batch's coalesced flush set.
    pub fn write_exec(&mut self, at: usize, bytes: &[u8]) -> Result<(), SysError> {
        if bytes.is_empty() {
            return Ok(());
        }
        self.code.copy_raw(at, bytes)?;
        self.record_span(at, at + bytes.len())
    }

    /// Copies non-executable read-only data (`relro`, `.eh_frame`, datums) at `at` with zero
    /// instruction-cache invalidation.
    pub fn write_data(&mut self, at: usize, bytes: &[u8]) -> Result<(), SysError> {
        self.code.copy_raw(at, bytes)
    }

    /// Records an already-`copy_raw`'d executable byte range `[start, start + len)` into this batch.
    pub fn record_exec_range(&mut self, start: usize, len: usize) -> Result<(), SysError> {
        if len == 0 {
            return Ok(());
        }
        self.code.within("patch_batch", start, len)?;
        self.record_span(start, start + len)
    }

    fn record_span(&mut self, start: usize, end: usize) -> Result<(), SysError> {
        let code = &*self.code;
        let evicted = coalesce_live_span(&mut self.spans, &mut self.len, start, end, |lo, hi| {
            !code.intersects_retired(lo, hi)
        });
        if let Some((ev_lo, ev_hi)) = evicted {
            self.flush_span(ev_lo, ev_hi)?;
            self.flushes += 1;
        }
        Ok(())
    }

    fn flush_span(&self, lo: usize, hi: usize) -> Result<(), SysError> {
        let len = hi - lo;
        flush_exec_icache(self.code.flush_address(lo, len)?, len)
    }

    /// Flushes every coalesced executable span in this batch (`sys_icache_invalidate` once per
    /// coalesced span) followed by ONE `settle_cores()`, returning the exact number of
    /// `sys_icache_invalidate` calls performed (causal counter, Rule 23).
    pub fn finish(mut self) -> Result<usize, SysError> {
        self.finished = true;
        for &(lo, hi) in self.spans.iter().take(self.len) {
            if hi > lo {
                self.flush_span(lo, hi)?;
                self.flushes += 1;
            }
        }
        self.len = 0;
        if self.flushes > 0 {
            settle_cores()?;
        }
        Ok(self.flushes)
    }
}

impl Drop for CodePatchBatch<'_> {
    fn drop(&mut self) {
        if !self.finished && self.len > 0 {
            // A later write can fail after earlier spans were staged. Preserve
            // the caller's error and still drain those spans on every build.
            for &(lo, hi) in self.spans.iter().take(self.len) {
                if hi > lo {
                    let _ = self.flush_span(lo, hi);
                }
            }
            let _ = settle_cores();
            self.len = 0;
        }
    }
}

#[cfg(target_os = "macos")]
mod macos {
    use core::ffi::{c_int, c_void};
    use core::ptr::NonNull;

    use super::{Errno, SysError, thread};

    /// A Mach port name (`mach_port_t`).
    pub(super) type Port = u32;
    pub(super) const KERN_SUCCESS: c_int = 0;
    pub(super) const MACH_PORT_NULL: Port = 0;
    /// `vm_prot_t` bits (`<mach/vm_prot.h>`).
    pub(super) const VM_PROT_NONE: c_int = 0;
    pub(super) const VM_PROT_READ: c_int = 1;
    pub(super) const VM_PROT_WRITE: c_int = 2;
    pub(super) const VM_PROT_EXECUTE: c_int = 4;
    /// `<mach/vm_statistics.h>`.
    pub(super) const VM_FLAGS_FIXED: c_int = 0;
    pub(super) const VM_FLAGS_ANYWHERE: c_int = 1;
    pub(super) const VM_FLAGS_OVERWRITE: c_int = 0x4000;
    /// `vm_inherit_t` (`<mach/vm_inherit.h>`).
    pub(super) const VM_INHERIT_COPY: u32 = 1;
    pub(super) const VM_INHERIT_NONE: u32 = 2;
    /// `csops` (`<sys/codesign.h>`): the status operation and its enforcement flag.
    pub(super) const CS_OPS_STATUS: u32 = 0;
    pub(super) const CS_ENFORCEMENT: u32 = 0x1000;

    // SAFETY: Darwin Mach ports and inheritance are 32-bit, addresses and sizes
    // 64-bit. csops and sys_icache_invalidate use native size_t buffer lengths.
    unsafe extern "C" {
        /// `<mach/mach_vm.h>`: zero-filled anonymous memory.
        pub(super) fn mach_vm_allocate(task: Port, address: *mut u64, size: u64, flags: c_int) -> c_int;
        /// `<mach/mach_vm.h>`: unmaps a range.
        pub(super) fn mach_vm_deallocate(task: Port, address: u64, size: u64) -> c_int;
        /// `<mach/mach_vm.h>`: maps the pages of `source_address..` again at `address`;
        /// `copy` = 0 shares them, and the new mapping's current and maximum protection are
        /// the source's, given back through the two pointers.
        pub(super) fn mach_vm_remap(
            target: Port,
            address: *mut u64,
            size: u64,
            mask: u64,
            flags: c_int,
            source: Port,
            source_address: u64,
            copy: c_int,
            current: *mut c_int,
            maximum: *mut c_int,
            inheritance: u32,
        ) -> c_int;
        /// `<mach/mach_vm.h>`: sets a range's current protection, or with `set_maximum` its
        /// maximum (which also lowers the current to it).
        pub(super) fn mach_vm_protect(
            task: Port,
            address: u64,
            size: u64,
            set_maximum: c_int,
            protection: c_int,
        ) -> c_int;
        /// `<mach/mach_vm.h>`: what a child forked from this task gets of a range.
        pub(super) fn mach_vm_inherit(task: Port, address: u64, size: u64, inheritance: u32) -> c_int;
        /// `<mach/mach_vm.h>`: maps a memory object, or with `MACH_PORT_NULL` fresh anonymous
        /// memory, here with `VM_FLAGS_FIXED | VM_FLAGS_OVERWRITE` over what is at `address`.
        pub(super) fn mach_vm_map(
            target: Port,
            address: *mut u64,
            size: u64,
            mask: u64,
            flags: c_int,
            object: Port,
            offset: u64,
            copy: c_int,
            current: c_int,
            maximum: c_int,
            inheritance: u32,
        ) -> c_int;
        /// libsystem_kernel's code-signing status call (`<sys/codesign.h>`, not in the public
        /// SDK's documentation, stable since 10.5; what `codesign` and the kernel's own tests
        /// ask): whether this process enforces code signing on its map.
        pub(super) fn csops(pid: c_int, ops: u32, out: *mut c_void, size: usize) -> c_int;
        /// `<libkern/OSCacheControl.h>`: the instruction cache sees what was written
        /// (`dc cvau`, `dsb ish`, `ic ivau`, `dsb ish`, `isb`; nothing on x86-64).
        pub(super) fn sys_icache_invalidate(start: *mut c_void, len: usize);
    }

    pub(super) fn task() -> Port {
        thread::mach_task_self()
    }

    /// The `kern_return_t` `code` of `call` about `at..at + len`, as a result.
    pub(super) fn kern(call: &'static str, code: c_int, at: usize, len: usize) -> Result<(), SysError> {
        if code == KERN_SUCCESS { Ok(()) } else { Err(SysError { call, errno: code, at, len }) }
    }

    /// RAII guard over a fresh, unexposed `mach_vm_allocate` reservation.
    ///
    /// Automatically deallocates on drop unless disarmed into a live [`super::Code`], and
    /// restricts `mach_vm_remap`, `mach_vm_protect`, and `mach_vm_inherit` to owned unexposed
    /// mappings during setup.
    pub(super) struct VmGuard {
        address: u64,
        size: u64,
    }

    impl VmGuard {
        pub(super) fn allocate(call: &'static str, len: usize) -> Result<Self, SysError> {
            let size = crate::wide(len);
            let mut address = 0u64;
            // SAFETY: anonymous memory anywhere (`VM_FLAGS_ANYWHERE`) replaces nothing of this
            // process; `address` is a live out-pointer read only on `KERN_SUCCESS`.
            let code = unsafe { mach_vm_allocate(task(), &raw mut address, size, VM_FLAGS_ANYWHERE) };
            kern(call, code, 0, len)?;
            Ok(Self { address, size })
        }

        pub(super) const fn address(&self) -> u64 {
            self.address
        }

        /// Remaps `source`'s `len` bytes as a shared alias (`copy = 0`) over `self`'s prefix.
        pub(super) fn remap_prefix_from(&mut self, source: &VmGuard, len: usize) -> Result<(), SysError> {
            let call = "mach_vm_remap(the run view)";
            let size = crate::wide(len);
            if size > self.size || size > source.size {
                return Err(SysError { call, errno: Errno::Inval.raw().into(), at: 0, len });
            }
            let (mut run, mut current, mut maximum) = (self.address, 0, 0);
            // SAFETY: `self.address..self.address + size` is the prefix of an unexposed
            // reservation owned exclusively by `&mut self`, so overwriting it replaces nothing
            // live; `source` is a live unexposed write view; the out-pointers are live locals.
            let code = unsafe {
                mach_vm_remap(
                    task(),
                    &raw mut run,
                    size,
                    0,
                    VM_FLAGS_FIXED | VM_FLAGS_OVERWRITE,
                    task(),
                    source.address,
                    0,
                    &raw mut current,
                    &raw mut maximum,
                    VM_INHERIT_COPY,
                )
            };
            kern(call, code, 0, len)?;
            if run != self.address {
                return Err(SysError { call, errno: Errno::Fault.raw().into(), at: 0, len });
            }
            Ok(())
        }

        /// Sets current or maximum protection on the first `len` bytes of this unexposed view.
        pub(super) fn protect_prefix(
            &mut self,
            len: usize,
            ceiling: bool,
            protection: c_int,
            call: &'static str,
        ) -> Result<(), SysError> {
            let size = crate::wide(len);
            if size > self.size {
                return Err(SysError { call, errno: Errno::Inval.raw().into(), at: 0, len });
            }
            // SAFETY: `self.address..self.address + size` belongs exclusively to this unexposed
            // guard that nothing runs or names yet; changing its protection touches no other map.
            let code = unsafe { mach_vm_protect(task(), self.address, size, c_int::from(ceiling), protection) };
            kern(call, code, 0, len)
        }

        /// Sets fork inheritance on this unexposed view.
        pub(super) fn set_inherit(&mut self, len: usize, inheritance: u32) -> Result<(), SysError> {
            let call = "mach_vm_inherit(the write view)";
            let size = crate::wide(len);
            if size > self.size {
                return Err(SysError { call, errno: Errno::Inval.raw().into(), at: 0, len });
            }
            // SAFETY: `self` is an unexposed view owned exclusively by `&mut self`; changes only
            // what a fork gives the child.
            let code = unsafe { mach_vm_inherit(task(), self.address, size, inheritance) };
            kern(call, code, 0, len)
        }

        /// Disarms automatic deallocation once ownership transfers into [`super::Code`].
        pub(super) fn disarm(self) -> u64 {
            core::mem::ManuallyDrop::new(self).address
        }
    }

    impl Drop for VmGuard {
        fn drop(&mut self) {
            // SAFETY: `self.address..self.address + self.size` was allocated by `VmGuard::allocate`
            // and never disarmed, so nothing has run, written, or named it.
            unsafe { mach_vm_deallocate(task(), self.address, self.size) };
        }
    }

    /// Cleans data cache lines and invalidates instruction cache lines for `exec..exec + len`.
    pub(super) fn invalidate_icache(exec: NonNull<u8>, len: usize) {
        // SAFETY: each caller supplies a checked range of its live execution mapping.
        // `sys_icache_invalidate` changes no bytes. Apple silicon's
        // caches are physically indexed and tagged, so cleaning via the run view cleans the
        // aliased write view's cache lines too.
        unsafe { sys_icache_invalidate(exec.as_ptr().cast(), len) };
    }

    /// Replaces `len` bytes at `address` with fresh anonymous memory no access reaches
    /// (`VM_PROT_NONE`, not inherited): the pages that were there go back to the system, and
    /// the addresses stay taken, so the system places nothing else there.
    pub(super) fn cover(call: &'static str, address: u64, at: usize, len: usize) -> Result<(), SysError> {
        let size = crate::wide(len);
        let mut placed = address;
        // SAFETY: a fixed mapping over `address..address + len`, which the caller owns and in
        // which nothing is live (`Code::decommit`'s contract); `placed` is a live in-out
        // pointer; anonymous memory (`MACH_PORT_NULL`) replaces only those pages.
        let code = unsafe {
            mach_vm_map(
                task(),
                &raw mut placed,
                size,
                0,
                VM_FLAGS_FIXED | VM_FLAGS_OVERWRITE,
                MACH_PORT_NULL,
                0,
                0,
                VM_PROT_NONE,
                VM_PROT_NONE,
                VM_INHERIT_NONE,
            )
        };
        kern(call, code, at, len)?;
        if placed != address {
            return Err(SysError { call, errno: Errno::Fault.raw().into(), at, len });
        }
        Ok(())
    }

    /// This process does not enforce code signing on its map, so pages with no signature run
    /// in it (the module's documentation says what was measured). Refused with the reason,
    /// rather than the kernel killing the process at the first instruction it fetches.
    pub(super) fn unsigned_code_runs(len: usize) -> Result<(), SysError> {
        let mut flags: u32 = 0;
        let pid = thread::getpid();
        // SAFETY: `CS_OPS_STATUS` writes this process's 4-byte status to `flags`, which is a
        // live local of that size.
        let asked = unsafe { csops(pid, CS_OPS_STATUS, (&raw mut flags).cast(), size_of::<u32>()) };
        if asked != 0 {
            return Err(super::failed("csops(CS_OPS_STATUS)", 0, len));
        }
        if flags & CS_ENFORCEMENT != 0 {
            return Err(SysError {
                call: "csops: this process enforces code signing (the hardened runtime), so the kernel \
                       would kill it at the code area's first unsigned page; sign the launcher ad hoc \
                       without the hardened runtime, or with \
                       com.apple.security.cs.allow-unsigned-executable-memory (allow-jit admits only \
                       MAP_JIT memory)",
                errno: Errno::Perm.raw().into(),
                at: 0,
                len,
            });
        }
        Ok(())
    }
}

/// The symbols this file calls on macOS beyond POSIX, each with why. All are public Mach or
/// libSystem calls but `csops`, which the public SDK declares without documenting; each is
/// specific to macOS or to a version of it, so `tests::every_macos_symbol_resolves` looks
/// each up at run time and fails naming the one that is gone.
#[cfg(target_os = "macos")]
pub const SYMBOLS: [(&core::ffi::CStr, &str); 11] = [
    (c"mach_task_self", "the task whose map the code's views are made in"),
    (c"mach_vm_allocate", "the reservation (code, then data) and the code's write view"),
    (c"mach_vm_deallocate", "takes back views made when a later step of making them fails"),
    (
        c"mach_vm_remap",
        "aliases the write view's pages read and execute at the code address: two views of \
         one memory, where MAP_JIT's per-thread switch would also be flipped by a JIT the \
         program itself runs",
    ),
    (c"mach_vm_protect", "lowers each view's maximum protection, so neither can gain the other's"),
    (c"mach_vm_inherit", "a forked child gets no write view"),
    (c"mach_vm_map", "decommit: fresh inaccessible memory over both views of freed pages"),
    (c"csops", "whether this process may run unsigned pages, asked before mapping them"),
    (c"sys_icache_invalidate", "the instruction cache sees new code before a word names it"),
    (c"pthread_get_stackaddr_np", "the bounds a safepoint's walk of its own stack stays in"),
    (c"pthread_get_stacksize_np", "as pthread_get_stackaddr_np"),
];

#[cfg(target_os = "macos")]
impl Code {
    /// Reserves `len` bytes of code then `data` bytes of data (each a whole number of pages),
    /// and makes the code's two views. Nothing is committed until written.
    ///
    /// 1. `mach_vm_allocate` reserves code and data together, anywhere: anonymous, readable
    ///    and writable, inherited by a fork as a copy. The data stays as it is.
    /// 2. `mach_vm_allocate` makes the write view, anywhere.
    /// 3. `mach_vm_remap` (`copy` = 0, `VM_FLAGS_FIXED | VM_FLAGS_OVERWRITE`) maps the write
    ///    view's pages again over the reservation's code part: the run view, inherited by a
    ///    fork as a copy (the child's snapshot, see the module's table).
    /// 4. `mach_vm_protect` sets the run view's maximum, then current, protection to read and
    ///    execute, and the write view's maximum to read and write; `mach_vm_inherit` keeps the
    ///    write view from a child.
    ///
    /// Why `mach_vm_remap` of anonymous memory and not a Mach memory entry
    /// (`mach_make_memory_entry_64` with `MAP_MEM_NAMED_CREATE`) mapped twice with
    /// `mach_vm_map`: both run and rewrite code correctly, but the entry's object keeps every
    /// page it was given until the whole object goes. Measured on macOS 27.0.1, Apple silicon,
    /// 2026-11-15 (a C probe of both, 2 GiB written, 1 GiB then replaced in both views): the
    /// entry gave back nothing (`mach_memory_entry_get_page_counts` still counted every page),
    /// the remapped anonymous memory gave back the 1 GiB. A code area freed a page at a time
    /// ([`Code::decommit`]) needs the second. (`blaze-inproc`'s memory object is an entry
    /// because it is handed to another process as a port; this memory never leaves the
    /// process.) Adapted from makepad/relax (MIT), libs/relax/compiler/src/os/mem.rs, whose
    /// macOS code memory is the same alias; here the fork keeps the run view as a copy where
    /// relax maps it again in a `pthread_atfork` child handler.
    pub fn map_with_data(len: usize, data: usize) -> Result<Code, SysError> {
        use macos::{VM_INHERIT_NONE, VM_PROT_EXECUTE, VM_PROT_READ, VM_PROT_WRITE, VmGuard};

        let whole = Code::layout(len, data)?;
        macos::unsigned_code_runs(len)?;
        let mut base_guard = VmGuard::allocate("mach_vm_allocate(code and data)", whole)?;
        let mut write_guard = VmGuard::allocate("mach_vm_allocate(the write view)", len)?;

        base_guard.remap_prefix_from(&write_guard, len)?;
        // The maximum first: it is the run view's own, and the source's (read, write and
        // execute) was given to it by the remap.
        base_guard.protect_prefix(
            len,
            true,
            VM_PROT_READ | VM_PROT_EXECUTE,
            "mach_vm_protect(the run view's maximum)",
        )?;
        base_guard.protect_prefix(
            len,
            false,
            VM_PROT_READ | VM_PROT_EXECUTE,
            "mach_vm_protect(the run view)",
        )?;
        write_guard.protect_prefix(
            len,
            true,
            VM_PROT_READ | VM_PROT_WRITE,
            "mach_vm_protect(the write view's maximum)",
        )?;
        write_guard.set_inherit(len, VM_INHERIT_NONE)?;

        let (Ok(base_usize), Ok(write_usize)) =
            (usize::try_from(base_guard.address()), usize::try_from(write_guard.address()))
        else {
            return Err(SysError { call: "mach_vm_allocate", errno: Errno::Fault.raw().into(), at: 0, len });
        };
        let (Some(exec), Some(write)) = (
            NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(base_usize)),
            NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(write_usize)),
        ) else {
            return Err(SysError { call: "mach_vm_allocate", errno: Errno::Fault.raw().into(), at: 0, len });
        };
        let _ = base_guard.disarm();
        let _ = write_guard.disarm();
        Ok(Code { exec, write, len, data, retired: BTreeMap::new() })
    }

    /// Gives the memory of whole pages back to the system: both views of `at..at + len` are
    /// replaced with fresh memory no access reaches. Their addresses stay taken and are never
    /// used again (the core hands an offset out once); a fetch there faults.
    ///
    /// Not `madvise`: with the pages mapped twice, `MADV_FREE_REUSABLE`, `MADV_FREE` and
    /// `MADV_DONTNEED` on the write view all left the footprint as it was (measured with the
    /// probe `map_with_data` names: 64 MiB written, 64 MiB still counted after each), as XNU
    /// takes back only pages of an object mapped once.
    pub fn decommit(&mut self, at: usize, len: usize) -> Result<(), SysError> {
        self.within("decommit", at, len)?;
        let page = page()?;
        if at % page != 0 || len % page != 0 {
            return Err(SysError { call: "decommit", errno: Errno::Inval.raw().into(), at, len });
        }
        if len == 0 {
            return Ok(());
        }
        let exec_addr = crate::wide(self.base() + at);
        let write_addr = crate::wide(self.write.addr().get() + at);
        // The run view first: once it is covered, no thread could run the pages even were the
        // core wrong about them.
        macos::cover("mach_vm_map(over the run view)", exec_addr, at, len)?;
        self.retire(at, len);
        macos::cover("mach_vm_map(over the write view)", write_addr, at, len)
    }

    /// Unmaps both the run view (+ trailing data suffix) and the write view, returning all
    /// virtual address space and physical pages to the OS.
    ///
    /// # Safety
    /// Caller guarantees no thread is currently executing inside, unwinding through, or holding
    /// live pointers into this mapping (`EmbeddedRuntime::drop` after settling all epochs).
    // SAFETY: only the owner may release the mapping after all users have stopped.
    pub(crate) unsafe fn release(self) {
        // Drop cannot report teardown failures. Attempt each release once to avoid freeing a reused address.
        let task = macos::task();
        // SAFETY: `self.exec..self.exec + self.len + self.data` and `self.write..self.write + self.len`
        // were allocated in `Code::map_with_data` and are exclusively owned by `self`; caller
        // guarantees no thread can reference either view after this point.
        unsafe {
            let _ = macos::mach_vm_deallocate(
                task,
                crate::wide(self.exec.addr().get()),
                crate::wide(self.len + self.data),
            );
            let _ = macos::mach_vm_deallocate(
                task,
                crate::wide(self.write.addr().get()),
                crate::wide(self.len),
            );
        }
    }
}

/// What AArch64 needs after a write and x86-64 does not (there, code that was never run is
/// in no cache that needs telling, and a word is data).
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
mod linux {
    /// The instruction cache of every core sees `start..start + len` as it is in memory.
    pub(super) fn icache(start: usize, len: usize) {
        use core::arch::asm;

        let ctr: u64;
        // SAFETY: Linux lets EL0 read CTR_EL0.
        unsafe { asm!("mrs {}, ctr_el0", out(reg) ctr, options(nomem, nostack, preserves_flags)) };
        let (data, instruction) = (4usize << ((ctr >> 16) & 0xf), 4usize << (ctr & 0xf));
        let end = start.saturating_add(len);
        let mut line = start & !(data - 1);
        while line < end {
            // SAFETY: a cache clean of a mapped, readable address.
            unsafe { asm!("dc cvau, {}", in(reg) line, options(nostack, preserves_flags)) };
            line += data;
        }
        // SAFETY: a barrier.
        unsafe { asm!("dsb ish", options(nostack, preserves_flags)) };
        let mut line = start & !(instruction - 1);
        while line < end {
            // SAFETY: an instruction cache invalidate of a mapped address.
            unsafe { asm!("ic ivau, {}", in(reg) line, options(nostack, preserves_flags)) };
            line += instruction;
        }
        // SAFETY: barriers.
        unsafe { asm!("dsb ish", "isb", options(nostack, preserves_flags)) };
    }
}

#[cfg(target_os = "linux")]
mod linux_map {
    use core::ptr::NonNull;

    use blaze_sys::Fd;
    use blaze_sys::linux::{Advice, MapFlags, Prot, madvise, mmap, munmap};

    use super::{Errno, SysError};

    /// RAII guard over an unexposed Linux `mmap` region; automatically `munmap`s on drop unless
    /// disarmed into a live [`super::Code`].
    pub(super) struct MmapGuard {
        base: NonNull<u8>,
        len: usize,
    }

    impl MmapGuard {
        /// Maps a fresh region at a kernel-chosen address (`addr = None`, no `MAP_FIXED`).
        pub(super) fn map_fresh(
            call: &'static str,
            len: usize,
            prot: Prot,
            flags: MapFlags,
            fd: Option<Fd>,
        ) -> Result<Self, SysError> {
            // SAFETY: no fixed address (`None`) replaces no live mapping; `fd`, when present, is
            // the freshly created private memfd owned exclusively by `Code::map_with_data`.
            let base = unsafe { mmap(None, len, prot, flags, fd, 0) }
                .map_err(|err| SysError { call, errno: err.raw().into(), at: 0, len })?;
            Ok(Self { base, len })
        }

        /// Overwrites `0..len` of this unexposed reservation with an RX mapping of `fd`.
        pub(super) fn overwrite_prefix_exec(
            &mut self,
            call: &'static str,
            len: usize,
            fd: Fd,
        ) -> Result<NonNull<u8>, SysError> {
            if len > self.len {
                return Err(SysError { call, errno: Errno::Inval.raw().into(), at: 0, len });
            }
            let flags = MapFlags::SHARED | MapFlags::FIXED;
            let prot = Prot::READ | Prot::EXEC;
            // SAFETY: `self.base..self.base + len` is the prefix of an unexposed reservation owned
            // exclusively by `&mut self`, so `MAP_FIXED` replaces nothing live; only the owning
            // `Code` writes the memfd through its write view (the module invariant).
            unsafe { mmap(Some(self.base), len, prot, flags, Some(fd), 0) }
                .map_err(|err| SysError { call, errno: err.raw().into(), at: 0, len })
        }

        /// Marks this unexposed view `MADV_DONTFORK` so children inherit no write view.
        pub(super) fn dont_fork(&mut self) -> Result<(), SysError> {
            // SAFETY: `self.base..self.base + self.len` is this unexposed write view; changes only
            // what a fork gives the child.
            unsafe { madvise(self.base, self.len, Advice::DontFork) }.map_err(|err| SysError {
                call: "madvise(MADV_DONTFORK)",
                errno: err.raw().into(),
                at: 0,
                len: self.len,
            })
        }

        /// Disarms automatic `munmap` once ownership transfers into [`super::Code`].
        pub(super) fn disarm(self) -> NonNull<u8> {
            core::mem::ManuallyDrop::new(self).base
        }
    }

    impl Drop for MmapGuard {
        fn drop(&mut self) {
            // Rollback must preserve the original mapping error even if munmap fails.
            // SAFETY: `self.base..self.base + self.len` was mapped by `MmapGuard::map_fresh` and
            // never disarmed, so nothing has run, written, or named it.
            let _ = unsafe { munmap(self.base, self.len) };
        }
    }
}

#[cfg(target_os = "linux")]
impl Code {
    /// Reserves `len` bytes of code then `data` bytes of data (each a whole number of pages),
    /// and makes the code's two views. Nothing is committed until written.
    ///
    /// 1. A memfd of `len` bytes, sparse.
    /// 2. An anonymous private mapping of code and data together, anywhere (`MAP_NORESERVE`):
    ///    the reservation, and the data as it stays.
    /// 3. The memfd read and execute over the reservation's code part (`MAP_FIXED`), the run
    ///    view; the memfd read and write anywhere, the write view, which a fork does not give
    ///    the child (`MADV_DONTFORK`).
    pub fn map_with_data(len: usize, data: usize) -> Result<Code, SysError> {
        use blaze_sys::Path;
        use blaze_sys::linux::{MapFlags, Prot, ftruncate};
        use blaze_sys::linux::fdctl::{MemfdFlags, memfd_create};
        use blaze_sys::posix::types::off_t;
        use linux_map::MmapGuard;

        let whole = Code::layout(len, data)?;
        let fd = memfd_create(Path::new(c"blaze-launch"), MemfdFlags::CLOSE_ON_EXEC)
            .map_err(|err| SysError { call: "memfd_create", errno: err.raw().into(), at: 0, len })?;
        let Ok(length) = off_t::try_from(len) else {
            return Err(SysError { call: "ftruncate", errno: Errno::FBig.raw().into(), at: 0, len });
        };
        let trunc_len = u64::try_from(length)
            .map_err(|_| SysError { call: "ftruncate", errno: Errno::FBig.raw().into(), at: 0, len })?;
        retry_interrupted(|| ftruncate(fd.fd(), trunc_len))
            .map_err(|err| SysError { call: "ftruncate", errno: err.raw().into(), at: 0, len })?;

        let reservation_flags = MapFlags::PRIVATE | MapFlags::ANONYMOUS | MapFlags::NO_RESERVE;
        let mut reservation = MmapGuard::map_fresh(
            "mmap(code and data)",
            whole,
            Prot::READ | Prot::WRITE,
            reservation_flags,
            None,
        )?;
        let exec = reservation.overwrite_prefix_exec(
            "mmap(memfd, read and execute)",
            len,
            fd.fd(),
        )?;
        let mut write_guard = MmapGuard::map_fresh(
            "mmap(memfd, read and write)",
            len,
            Prot::READ | Prot::WRITE,
            MapFlags::SHARED,
            Some(fd.fd()),
        )?;
        write_guard.dont_fork()?;

        // A process registers once before it may ask for the barrier; again is harmless.
        #[cfg(target_arch = "aarch64")]
        blaze_sys::linux::membarrier(blaze_sys::linux::Membarrier::RegisterPrivateExpeditedSyncCore)
            .map_err(|err| SysError {
                call: "membarrier(REGISTER_PRIVATE_EXPEDITED_SYNC_CORE)",
                errno: err.raw().into(),
                at: 0,
                len,
            })?;

        let _ = reservation.disarm();
        let write = write_guard.disarm();
        Ok(Code { exec, write, fd, len, data, retired: BTreeMap::new() })
    }

    /// Gives the memory of whole pages back to the system: a hole in the memfd, which takes
    /// the pages out of both mappings. (`MADV_DONTNEED` would not: the pages of a shared
    /// mapping belong to the file.) Their addresses stay reserved and are never used again.
    pub fn decommit(&mut self, at: usize, len: usize) -> Result<(), SysError> {
        use blaze_sys::linux::fdctl::{FallocateFlags, fallocate};

        self.within("fallocate(PUNCH_HOLE)", at, len)?;
        // Whole pages only: a hole in part of a page would zero bytes of a body still live.
        let page = page()?;
        if at % page != 0 || len % page != 0 {
            return Err(SysError { call: "fallocate(PUNCH_HOLE)", errno: Errno::Inval.raw().into(), at, len });
        }
        let at_u64 = crate::wide(at);
        let len_u64 = crate::wide(len);
        if len == 0 {
            return Ok(());
        }
        let mode = FallocateFlags::PUNCH_HOLE | FallocateFlags::KEEP_SIZE;
        retry_interrupted(|| fallocate(self.fd.fd(), mode, at_u64, len_u64))
            .map_err(|err| SysError { call: "fallocate(PUNCH_HOLE)", errno: err.raw().into(), at, len })?;
        self.retire(at, len);
        Ok(())
    }

    /// Unmaps both the run view (+ trailing data suffix) and the write view, and closes the
    /// backing `memfd` descriptor.
    ///
    /// # Safety
    /// Caller guarantees no thread is currently executing inside, unwinding through, or holding
    /// live pointers into this mapping (`EmbeddedRuntime::drop` after settling all epochs).
    // SAFETY: only the owner may release the mapping after all users have stopped.
    pub(crate) unsafe fn release(self) {
        // Drop cannot report teardown failures. Attempt each release once to avoid freeing a reused address.
        use blaze_sys::linux::munmap;

        // SAFETY: `self.exec` (`len + data`) and `self.write` (`len`) came from `mmap` in
        // `Code::map_with_data`, owned exclusively by `self`; `self.fd` (`OwnedFd`) closes on drop.
        unsafe {
            let _ = munmap(self.exec, self.len + self.data);
            let _ = munmap(self.write, self.len);
        }
        drop(self.fd);
    }
}

// Cover the run's fixed ADRP reach without a heap allocation. A cold body,
// a distant hot body and the word table can grow independently.
#[cfg(all(windows, target_arch = "aarch64"))]
const RUN_CHUNK: usize = 1 << 20;
#[cfg(all(windows, target_arch = "aarch64"))]
const RUN_BITMAP: usize = (crate::drive::REACH as usize).div_ceil(64 * RUN_CHUNK);

#[cfg(all(windows, target_arch = "aarch64"))]
impl Code {
    /// Only for the append-only run mapping. A section made with SEC_RESERVE
    /// can commit pages on demand but cannot individually release them.
    pub(crate) fn map_run(len: usize, words_end: usize) -> Result<Code, SysError> {
        if len > crate::drive::REACH as usize || words_end > len || RUN_CHUNK % page()? != 0 {
            return Err(SysError { call: "run mapping geometry", errno: Errno::Inval.raw().into(), at: 0, len });
        }
        let mut code = Self::map_section(len, 0, true)?;
        if let Err(why) = code.commit_run(0, words_end) {
            // SAFETY: no address has been exposed and neither view is in use.
            unsafe { code.release() };
            return Err(why);
        }
        Ok(code)
    }

    /// The caller bounds-checked the range. Commit before constructing a
    /// Rust slice or atomic, and before the run-side address can be published.
    fn commit_run(&mut self, at: usize, len: usize) -> Result<(), SysError> {
        use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};

        let Some(bits) = self.run_committed.as_mut() else { return Ok(()) };
        if len == 0 { return Ok(()); }
        for chunk in at / RUN_CHUNK..=(at + len - 1) / RUN_CHUNK {
            let word = &mut bits[chunk / 64];
            let bit = 1u64 << (chunk % 64);
            if *word & bit != 0 { continue; }
            let start = chunk * RUN_CHUNK;
            let size = RUN_CHUNK.min(self.len - start);
            // Both mappings start at section offset zero. Keep each view at
            // its original protection, even where code and .xdata share pages.
            for (base, protect) in [(self.write, Protect::ReadWrite), (self.exec, Protect::ExecuteRead)] {
                // SAFETY: this page-aligned chunk belongs to the reserved
                // section and the single writer has not published it yet.
                let address = unsafe { base.add(start).cast::<core::ffi::c_void>() };
                let committed = unsafe { virtual_alloc(address.as_ptr(), size, Allocation::COMMIT, protect) }
                    .map_err(|why| SysError {
                        call: "VirtualAlloc(run section)",
                        errno: why.code().cast_signed(),
                        at: start,
                        len: size,
                    })?;
                if committed != address {
                    return Err(SysError {
                        call: "VirtualAlloc(run section base)", errno: Errno::Fault.raw().into(), at: start, len: size,
                    });
                }
            }
            *word |= bit;
        }
        Ok(())
    }
}

#[cfg(target_os = "windows")]
impl Code {
    /// Reserves `len` bytes of code then `data` bytes of data (each a whole number of pages),
    /// and makes the code's two W^X views over one anonymous pagefile-backed section.
    ///
    /// - `data == 0`: maps the run view with `FILE_MAP_READ | FILE_MAP_EXECUTE` (RX-only ceiling)
    ///   and the write view with `FILE_MAP_READ | FILE_MAP_WRITE` (RW-only ceiling).
    /// - `data > 0` and `len` is aligned to `dwAllocationGranularity` (64 KiB, true for every
    ///   `Driver` reservation): reserves a `len + data` placeholder with `VirtualAlloc2`, splits
    ///   it at `len` with `VirtualFreeEx(MEM_RELEASE | MEM_PRESERVE_PLACEHOLDER)`, maps the run
    ///   view (`PAGE_EXECUTE_READ`) into the code placeholder via `MapViewOfFile3`, and commits
    ///   the data placeholder (`PAGE_READWRITE`) via `VirtualAlloc2` — never creating an RWX page.
    /// - `data > 0` with sub-granularity `len` (e.g. single-page unit tests): maps the combined
    ///   `len + data` view from the section and immediately tightens `0..len` to
    ///   `PAGE_EXECUTE_READ` and `len..len + data` to `PAGE_READWRITE` before returning `Code`.
    pub fn map_with_data(len: usize, data: usize) -> Result<Code, SysError> {
        Self::map_section(len, data, false)
    }

    fn map_section(len: usize, data: usize, reserve: bool) -> Result<Code, SysError> {
        use blaze_sys::windows::Handle;
        use blaze_sys::windows::foundation::close_handle;
        use blaze_sys::windows::memory::{
            FILE_MAP_EXECUTE, FILE_MAP_READ, FILE_MAP_WRITE, MEM_COMMIT,
            MEM_PRESERVE_PLACEHOLDER, MEM_RELEASE, MEM_REPLACE_PLACEHOLDER, MEM_RESERVE,
            MEM_RESERVE_PLACEHOLDER, MapViewOfFile3, PAGE_EXECUTE_READ, PAGE_NOACCESS,
            PAGE_READWRITE, Protect, VirtualAlloc2, VirtualFreeEx, create_pagefile_mapping,
            map_view_with_access, unmap_view, virtual_protect,
        };
        use blaze_sys::windows::system::get_system_info;

        struct SectionGuard(Handle);
        impl Drop for SectionGuard {
            fn drop(&mut self) {
                // Drop cannot report a close failure. A second close could target a reused handle.
                // SAFETY: this guard is the sole owner of the section handle.
                let _closed = unsafe { close_handle(self.0) };
            }
        }
        struct ViewGuard(NonNull<core::ffi::c_void>);
        impl ViewGuard {
            fn into_inner(self) -> NonNull<core::ffi::c_void> {
                core::mem::ManuallyDrop::new(self).0
            }
        }
        impl Drop for ViewGuard {
            fn drop(&mut self) {
                // Rollback must preserve the original mapping error even if unmapping fails.
                // SAFETY: `self.0` was mapped in `map_with_data` and never exposed.
                let _unmapped = unsafe { unmap_view(self.0) };
            }
        }

        let whole = Code::layout(len, data)?;
        let gran = usize::try_from(get_system_info().dwAllocationGranularity)
            .map_err(|_err| SysError {
                call: "GetSystemInfo(dwAllocationGranularity)",
                errno: Errno::Inval.raw().into(),
                at: 0,
                len: whole,
            })?
            .max(1);
        let use_placeholder = data > 0 && len % gran == 0 && whole % gran == 0;
        let section_len = if data == 0 || use_placeholder { len } else { whole };

        let section_raw = if reserve {
            use blaze_sys::windows::memory::CreateFileMappingW;

            const SEC_RESERVE: u32 = 0x0400_0000; // winnt.h
            let low = u32::try_from(section_len).map_err(|_| SysError {
                call: "reserved section length", errno: Errno::Inval.raw().into(), at: 0, len: section_len,
            })?;
            // SAFETY: anonymous pagefile section, no name or inherited handle.
            // ExecuteReadWrite is the section ceiling. Neither view is RWX.
            let section = unsafe {
                CreateFileMappingW(
                    Handle::INVALID, core::ptr::null(), Protect::ExecuteReadWrite.bits() | SEC_RESERVE,
                    0, low, core::ptr::null(),
                )
            };
            if section.is_null() { Err(blaze_sys::windows::WinError::last()) } else { Ok(section) }
        } else {
            create_pagefile_mapping(section_len, Protect::ExecuteReadWrite)
        }.map_err(|err| SysError {
            call: "CreateFileMappingW(code and data)",
            errno: err.code().cast_signed(),
            at: 0,
            len: section_len,
        })?;
        let section = SectionGuard(section_raw);

        let write_raw = map_view_with_access(section_raw, FILE_MAP_READ | FILE_MAP_WRITE, 0, len)
            .map_err(|err| SysError {
                call: "MapViewOfFile(the write view)",
                errno: err.code().cast_signed(),
                at: 0,
                len,
            })?;
        let write_guard = ViewGuard(write_raw);
        let mut separate_data = None;
        let exec_raw = if data == 0 {
            map_view_with_access(section_raw, FILE_MAP_READ | FILE_MAP_EXECUTE, 0, len).map_err(
                |err| SysError {
                    call: "MapViewOfFile(the run view)",
                    errno: err.code().cast_signed(),
                    at: 0,
                    len,
                },
            )?
        } else if use_placeholder {
            let current = Handle::INVALID;
            // SAFETY: null base reserves a fresh uncommitted placeholder of `whole` bytes.
            let placeholder = unsafe {
                VirtualAlloc2(
                    current,
                    core::ptr::null(),
                    whole,
                    MEM_RESERVE | MEM_RESERVE_PLACEHOLDER,
                    PAGE_NOACCESS,
                    core::ptr::null_mut(),
                    0,
                )
            };
            let Some(placeholder) = NonNull::new(placeholder) else {
                let err = blaze_sys::windows::WinError::last();
                return Err(SysError {
                    call: "VirtualAlloc2(placeholder)",
                    errno: err.code().cast_signed(),
                    at: 0,
                    len: whole,
                });
            };
            // SAFETY: `len` is a nonzero multiple of `dwAllocationGranularity` strictly inside
            // `placeholder..placeholder + whole`, splitting it into `[0..len)` and `[len..whole)`.
            let split_ok = unsafe {
                VirtualFreeEx(
                    current,
                    placeholder.as_ptr(),
                    len,
                    MEM_RELEASE | MEM_PRESERVE_PLACEHOLDER,
                )
            };
            if !split_ok.is_true() {
                let err = blaze_sys::windows::WinError::last();
                // SAFETY: split failed, so the whole unexposed placeholder is still ours.
                let _freed = unsafe { VirtualFreeEx(current, placeholder.as_ptr(), 0, MEM_RELEASE) };
                return Err(SysError {
                    call: "VirtualFreeEx(split placeholder)",
                    errno: err.code().cast_signed(),
                    at: 0,
                    len,
                });
            }
            // After splitting, the suffix is a distinct reservation. Compute its OS
            // address without in-bounds arithmetic on the prefix.
            let data_ph = placeholder.as_ptr().cast::<u8>().wrapping_add(len).cast();
            // SAFETY: replaces the `[0..len)` placeholder with an RX view of `section_raw`.
            let view = unsafe {
                MapViewOfFile3(
                    section_raw,
                    current,
                    placeholder.as_ptr(),
                    0,
                    len,
                    MEM_REPLACE_PLACEHOLDER,
                    PAGE_EXECUTE_READ,
                    core::ptr::null_mut(),
                    0,
                )
            };
            let Some(exec_ptr) = NonNull::new(view.Value) else {
                let err = blaze_sys::windows::WinError::last();
                // SAFETY: replacement failed, leaving both split reservations owned here.
                unsafe {
                    let _freed_code = VirtualFreeEx(current, placeholder.as_ptr(), 0, MEM_RELEASE);
                    let _freed_data = VirtualFreeEx(current, data_ph, 0, MEM_RELEASE);
                }
                return Err(SysError {
                    call: "MapViewOfFile3(the run view)",
                    errno: err.code().cast_signed(),
                    at: 0,
                    len,
                });
            };
            // SAFETY: replaces the `[len..whole)` placeholder with committed zeroed RW data.
            let data_mem = unsafe {
                VirtualAlloc2(
                    current,
                    data_ph,
                    data,
                    MEM_RESERVE | MEM_COMMIT | MEM_REPLACE_PLACEHOLDER,
                    PAGE_READWRITE,
                    core::ptr::null_mut(),
                    0,
                )
            };
            separate_data = NonNull::new(data_mem);
            if separate_data.is_none() {
                let err = blaze_sys::windows::WinError::last();
                // SAFETY: only the prefix was replaced, and neither region escaped.
                unsafe {
                    let _unmapped = unmap_view(exec_ptr);
                    let _freed = VirtualFreeEx(current, data_ph, 0, MEM_RELEASE);
                }
                return Err(SysError {
                    call: "VirtualAlloc2(the code data suffix)",
                    errno: err.code().cast_signed(),
                    at: len,
                    len: data,
                });
            }
            exec_ptr
        } else {
            let combined = map_view_with_access(
                section_raw,
                FILE_MAP_READ | FILE_MAP_WRITE | FILE_MAP_EXECUTE,
                0,
                whole,
            )
            .map_err(|err| SysError {
                call: "MapViewOfFile(code and data)",
                errno: err.code().cast_signed(),
                at: 0,
                len: whole,
            })?;
            let guard = ViewGuard(combined);
            // SAFETY: `combined` is brand-new and unexposed; tighten `0..len` to RX and
            // `len..whole` to RW before returning `Code`.
            unsafe { virtual_protect(combined, len, Protect::ExecuteRead) }.map_err(|err| {
                SysError {
                    call: "VirtualProtect(the run view)",
                    errno: err.code().cast_signed(),
                    at: 0,
                    len,
                }
            })?;
            // SAFETY: len is strictly inside the combined mapping since data is nonzero.
            let data_ptr = unsafe { combined.cast::<u8>().add(len).cast() };
            // SAFETY: this unexposed suffix occupies whole pages disjoint from the RX prefix.
            unsafe { virtual_protect(data_ptr, data, Protect::ReadWrite) }.map_err(|err| {
                SysError {
                    call: "VirtualProtect(the code data suffix)",
                    errno: err.code().cast_signed(),
                    at: len,
                    len: data,
                }
            })?;
            guard.into_inner()
        };
        // Both views pin the section. Close its handle now because callers
        // may drop Code without explicitly releasing the mappings.
        drop(section);
        let exec = exec_raw.cast::<u8>();
        let write = write_guard.into_inner().cast::<u8>();
        Ok(Code {
            exec, write, separate_data, len, data, retired: BTreeMap::new(),
            #[cfg(target_arch = "aarch64")]
            run_committed: reserve.then_some([0; RUN_BITMAP]),
        })
    }

    /// Marks retired whole pages `PAGE_NOACCESS` in both views so any stray fetch or write faults.
    pub fn decommit(&mut self, at: usize, len: usize) -> Result<(), SysError> {
        use blaze_sys::windows::memory::{Protect, virtual_protect};

        self.within("VirtualProtect(PAGE_NOACCESS)", at, len)?;
        let pg = page()?;
        if at % pg != 0 || len % pg != 0 {
            return Err(SysError {
                call: "VirtualProtect(PAGE_NOACCESS)",
                errno: Errno::Inval.raw().into(),
                at,
                len,
            });
        }
        if len == 0 {
            return Ok(());
        }
        // SAFETY: `at + len <= self.len` (`within` checked above); no thread executes or writes
        // retired ranges (the core's invariant). Protect the run view first.
        let exec_at = unsafe { self.exec.add(at) }.cast();
        // SAFETY: retirement excludes all future access to these whole RX pages.
        unsafe { virtual_protect(exec_at, len, Protect::NoAccess) }.map_err(|err| SysError {
            call: "VirtualProtect(retire run view)",
            errno: err.code().cast_signed(),
            at,
            len,
        })?;
        self.retire(at, len);
        // SAFETY: within validated the same offset in the equal-sized write view.
        let write_at = unsafe { self.write.add(at) }.cast();
        // SAFETY: the guard requires exclusive access and these pages are retired.
        unsafe { virtual_protect(write_at, len, Protect::NoAccess) }.map_err(|err| SysError {
            call: "VirtualProtect(retire write view)",
            errno: err.code().cast_signed(),
            at,
            len,
        })?;
        Ok(())
    }

    /// Unmaps both code views and releases any separate data reservation.
    ///
    /// # Safety
    /// Caller guarantees no thread is currently executing inside, unwinding through, or holding
    /// live pointers into this mapping (`EmbeddedRuntime::drop` after settling all epochs).
    // SAFETY: only the owner may release the mapping after all users have stopped.
    pub(crate) unsafe fn release(self) {
        // Drop cannot report teardown failures. Attempt each release once to avoid freeing a reused address.
        use blaze_sys::windows::memory::{MemFree, unmap_view, virtual_free};

        // SAFETY: the mappings were created in `map_with_data`
        // and belong exclusively to `self`; caller guarantees no thread references them.
        unsafe {
            let _ = unmap_view(self.write.cast());
            let _ = unmap_view(self.exec.cast());
            if let Some(data_ptr) = self.separate_data {
                let _ = virtual_free(data_ptr, MemFree::Release);
            }
        }
    }
}

/// The calling thread's stack: its low and its high end.
pub fn stack() -> Result<(usize, usize), SysError> {
    #[cfg(target_os = "windows")]
    {
        let (low, high) = blaze_sys::windows::threading::current_thread_stack_limits();
        if high <= low {
            return Err(SysError {
                call: "GetCurrentThreadStackLimits",
                errno: 0,
                at: high,
                len: 0,
            });
        }
        return Ok((low, high));
    }
    #[cfg(unix)]
    {
        #[cfg(target_os = "macos")]
        const CALL: &str = "pthread_get_stackaddr_np";
        #[cfg(target_os = "linux")]
        const CALL: &str = "this_thread_stack";
        let range = thread::this_thread_stack().map_err(|err| SysError {
            call: CALL,
            errno: err.raw().into(),
            at: 0,
            len: 0,
        })?;
        if range.high <= range.low {
            return Err(SysError {
                call: CALL,
                errno: 0,
                at: range.high,
                len: 0,
            });
        }
        Ok((range.low, range.high))
    }
}

/// The frame pointer of the function this is inlined into: the address of its frame record
/// (the caller's frame pointer, then the return address), when the code keeps one.
#[inline(always)]
pub fn frame_pointer() -> usize {
    let at: usize;
    // SAFETY: copies one register; touches no memory, no stack, no flags.
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("mov {}, x29", out(reg) at, options(nomem, nostack, preserves_flags))
    };
    // SAFETY: copies one register; touches no memory, no stack, no flags.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("mov {}, rbp", out(reg) at, options(nomem, nostack, preserves_flags))
    };
    at
}

/// Memory the program's data lives in: the constants its code refers to and its statics.
/// Address space reserved once and handed out from its end, as the code area is; readable
/// and writable by every thread, never executable.
///
/// The invariant every `unsafe` block of it rests on, kept by its owner (the records, which
/// the control thread owns): **a range is written only between [`Data::reserve`] handing it
/// out and the first store of a word or a pool cell that names it**, so no program thread
/// can be reading it; after that it is the program's own memory, as a linked image's data
/// is. A range is never handed out twice and the mapping is never unmapped (no `Drop`): the
/// program may keep an address into it for as long as it runs.
pub struct Data {
    base: NonNull<u8>,
    len: usize,
    /// The offset the next range begins at or after.
    end: usize,
    /// Windows commits pages inside the reservation on demand as `reserve` advances.
    #[cfg(windows)]
    committed: usize,
}

// SAFETY: a `Data` is the sole owner of its mapping, and nothing in it is tied to a thread.
unsafe impl Send for Data {}

impl Data {
    /// Reserves `len` bytes. Nothing is committed until written.
    pub fn map(len: usize) -> Result<Data, SysError> {
        if len == 0 || len > isize::MAX.cast_unsigned() {
            return Err(SysError { call: "mapping data", errno: Errno::Inval.raw().into(), at: 0, len });
        }
        #[cfg(unix)]
        {
            use blaze_sys::posix::io::{MapFlags, Prot, mmap};

            #[cfg(target_os = "linux")]
            let flags = MapFlags::PRIVATE | MapFlags::ANONYMOUS | MapFlags::NO_RESERVE;
            #[cfg(target_os = "macos")]
            let flags = MapFlags::PRIVATE | MapFlags::ANONYMOUS;
            let protection = Prot::READ | Prot::WRITE;
            // SAFETY: an anonymous private mapping at no fixed address replaces nothing live.
            let base = unsafe { mmap(None, len, protection, flags, None, 0) }
                .map_err(|err| SysError { call: "mmap(the program's data)", errno: err.raw().into(), at: 0, len })?;
            Ok(Data { base, len, end: 0 })
        }
        #[cfg(windows)]
        {
            use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
            // SAFETY: null base reserves fresh uncommitted address space; pages commit in `reserve`.
            let base = unsafe {
                virtual_alloc(core::ptr::null_mut(), len, Allocation::RESERVE, Protect::NoAccess)
            }
            .map_err(|err| SysError {
                call: "VirtualAlloc(the program's data)",
                errno: err.code().cast_signed(),
                at: 0,
                len,
            })?
            .cast::<u8>();
            Ok(Data { base, len, end: 0, committed: 0 })
        }
    }

    /// The address of the mapping's first byte.
    pub fn base(&self) -> usize {
        self.base.as_ptr().expose_provenance()
    }

    /// How many bytes were handed out, alignment's gaps included.
    pub fn used(&self) -> usize {
        self.end
    }

    /// Hands out `size` bytes aligned to `align` (a power of two), zeroed, and gives their
    /// address. ENOMEM when the reservation has no room: the program is started again.
    pub fn reserve(&mut self, size: usize, align: usize) -> Result<usize, SysError> {
        let full = SysError { call: "reserving the program's data", errno: Errno::NoMem.raw().into(), at: self.end, len: size };
        // The base is page aligned, so an aligned offset is an aligned address up to a page;
        // a larger alignment is taken of the address itself.
        let base = self.base();
        if !align.is_power_of_two() {
            return Err(SysError { errno: Errno::Inval.raw().into(), ..full });
        }
        let address = base.checked_add(self.end).and_then(|v| v.div_ceil(align).checked_mul(align)).ok_or(full)?;
        let at = address - base;
        let end = at.checked_add(size.max(1)).filter(|end| *end <= self.len).ok_or(full)?;
        #[cfg(windows)]
        if end > self.committed {
            use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
            let pg = page()?;
            let want = end.div_ceil(pg).checked_mul(pg).ok_or(full)?.min(self.len);
            let commit_bytes = want - self.committed;
            let ptr = self.base.as_ptr().wrapping_add(self.committed).cast();
            // SAFETY: the page-aligned suffix is still reserved by this Data and unexposed.
            unsafe { virtual_alloc(ptr, commit_bytes, Allocation::COMMIT, Protect::ReadWrite) }
                .map_err(|err| SysError {
                    call: "VirtualAlloc(commit program data)",
                    errno: err.code().cast_signed(),
                    at: self.committed,
                    len: commit_bytes,
                })?;
            self.committed = want;
        }
        self.end = end;
        Ok(address)
    }

    /// Copies `bytes` to `address`, a range [`Data::reserve`] handed out that nothing the
    /// program can reach names yet (the type's invariant).
    pub fn fill(&mut self, address: usize, bytes: &[u8]) -> Result<(), SysError> {
        let base = self.base.addr().get();
        let Some(at) = address.checked_sub(base) else {
            return Err(SysError { call: "filling the program's data", errno: Errno::Fault.raw().into(), at: address, len: bytes.len() });
        };
        if at.checked_add(bytes.len()).is_none_or(|end| end > self.end) {
            return Err(SysError { call: "filling the program's data", errno: Errno::Fault.raw().into(), at: address, len: bytes.len() });
        }
        // SAFETY: `at + bytes.len() <= self.end <= self.len` (checked above), so `self.base + at`
        // stays within the live, never-unmapped data allocation.
        let dst_ptr = unsafe { self.base.add(at) };
        // SAFETY: `dst_ptr..dst_ptr + bytes.len()` is inside what `reserve` handed out, in a
        // mapping that is readable, writable and never unmapped; `bytes` cannot overlap it (the
        // mapping is never borrowed as a slice); no thread reads the range yet (`Data`'s
        // invariant).
        let dst = unsafe { core::slice::from_raw_parts_mut(dst_ptr.as_ptr(), bytes.len()) };
        dst.copy_from_slice(bytes);
        Ok(())
    }

    /// Adds `delta` (wrapping) to the little-endian 64-bit word at byte offset `offset` within
    /// the reserved prefix of this data mapping (used during `BZEX01` load-time rebasing before
    /// any guest thread executes).
    pub(crate) fn add_u64_le(&mut self, offset: usize, delta: u64) -> Result<(), SysError> {
        if offset.checked_add(8).is_none_or(|end| end > self.end) {
            return Err(SysError {
                call: "rebasing the program's data",
                errno: Errno::Fault.raw().into(),
                at: offset,
                len: 8,
            });
        }
        // SAFETY: `offset + 8 <= self.end <= self.len` (checked above), exclusively owned by
        // `&mut self` before any guest code reads it.
        unsafe {
            let ptr = self.base.add(offset).as_ptr();
            let mut raw = [0u8; 8];
            core::ptr::copy_nonoverlapping(ptr, raw.as_mut_ptr(), 8);
            let updated = u64::from_le_bytes(raw).wrapping_add(delta).to_le_bytes();
            core::ptr::copy_nonoverlapping(updated.as_ptr(), ptr, 8);
        }
        Ok(())
    }

    /// Unmaps the entire data reservation back to the OS.
    ///
    /// # Safety
    /// Caller guarantees no thread holds live pointers into this data mapping.
    // SAFETY: only the owner may release the mapping after all users have stopped.
    pub(crate) unsafe fn release(self) {
        // Drop cannot report teardown failures. Attempt each release once to avoid freeing a reused address.
        #[cfg(unix)]
        // SAFETY: `self.base..self.base + self.len` came from `mmap` in `Data::map` and belongs
        // exclusively to `self`.
        let _ = unsafe { blaze_sys::posix::io::munmap(self.base, self.len) };
        #[cfg(windows)]
        // SAFETY: `self.base` came from `VirtualAlloc(MEM_RESERVE)` in `Data::map` and belongs
        // exclusively to `self`.
        let _ = unsafe {
            blaze_sys::windows::memory::virtual_free(
                self.base.cast(),
                blaze_sys::windows::memory::MemFree::Release,
            )
        };
    }
}

#[cfg(unix)]
use blaze_sys::posix::thread as os_pthread;

/// One value handed from a thread to another that waits for it, with nothing of the Rust
/// runtime under it: a pthread mutex and condition variable on Unix, or `SRWLOCK` +
/// `CONDITION_VARIABLE` on Windows.
///
/// Why not a channel or `std::sync`: a program thread waits here (a stub's wait for its
/// code) and says things to the control thread at any point of its life, its end included,
/// where the launcher's own thread-locals for that thread may be gone. A channel finds a
/// waiting receiver through the sender's thread id, which lives in a thread-local, and
/// `std::thread::current()` panics once that is destroyed (found on Linux: a function
/// first called while a thread was ending aborted the program). OS primitives need
/// no thread-local.
pub struct Handoff<T> {
    // Native synchronization objects must stay at their original addresses after use.
    sync: Box<HandoffSync>,
    /// Read and written only with `sync.lock` held.
    value: core::cell::UnsafeCell<Option<T>>,
}

struct HandoffSync {
    #[cfg(unix)]
    lock: core::cell::UnsafeCell<os_pthread::pthread_mutex_t>,
    #[cfg(unix)]
    cond: core::cell::UnsafeCell<os_pthread::pthread_cond_t>,
    #[cfg(windows)]
    lock: core::cell::UnsafeCell<blaze_sys::windows::threading::SRWLOCK>,
    #[cfg(windows)]
    cond: core::cell::UnsafeCell<blaze_sys::windows::threading::CONDITION_VARIABLE>,
}

// SAFETY: `value` is touched only under the OS mutex/SRWLOCK, which makes a `Handoff<T>` a
// lock around an `Option<T>`: shared between threads when `T` may be sent between them.
unsafe impl<T: Send> Send for Handoff<T> {}
// SAFETY: successful lock acquisition serializes access, and no borrow of T
// survives a wait or unlock. Only owned T values cross threads.
unsafe impl<T: Send> Sync for Handoff<T> {}

// The infallible handoff cannot return a value or safely unwind once OS lock
// ownership or notification is uncertain. This also runs during TLS teardown.
#[cold]
fn handoff_failed(call: &str, status: i32) -> ! {
    crate::stub_wait::Line::new()
        .text("blaze: handoff ")
        .text(call)
        .text(" failed with status ")
        .text(if status < 0 { "-" } else { "" })
        .number(u64::from(status.unsigned_abs()))
        .text("\n")
        .stop()
}

/// RAII mutex guard for [`Handoff`]; unlocks automatically on drop (including unwind).
struct HandoffGuard<'a, T> {
    handoff: &'a Handoff<T>,
    thread_bound: core::marker::PhantomData<*mut ()>,
}

impl<T> HandoffGuard<'_, T> {
    fn value_mut(&mut self) -> &mut Option<T> {
        // SAFETY: `HandoffGuard` is constructed only after locking `self.handoff.sync.lock` and
        // unlocks on `Drop`, so this thread exclusively touches `self.handoff.value`.
        unsafe { &mut *self.handoff.value.get() }
    }

    fn wait(&mut self) {
        #[cfg(unix)]
        // SAFETY: the mutex is held by this guard and both `cond` and `lock` are statically
        // initialized at fixed addresses (`Handoff::new`'s contract); `pthread_cond_wait`
        // releases the mutex while sleeping and returns with it held.
        let status = unsafe {
            os_pthread::pthread_cond_wait(self.handoff.sync.cond.get(), self.handoff.sync.lock.get())
        };
        #[cfg(unix)]
        if status != 0 {
            handoff_failed("pthread_cond_wait", status);
        }
        #[cfg(windows)]
        // SAFETY: `lock` is held exclusively by this guard and both `cond` and `lock` live at
        // fixed addresses; `SleepConditionVariableSRW` releases and re-acquires `lock`.
        let slept = unsafe {
            blaze_sys::windows::threading::SleepConditionVariableSRW(
                self.handoff.sync.cond.get(),
                self.handoff.sync.lock.get(),
                blaze_sys::windows::threading::INFINITE,
                0,
            )
        };
        #[cfg(windows)]
        if !slept.is_true() {
            handoff_failed("SleepConditionVariableSRW", errno());
        }
    }
}

impl<T> Drop for HandoffGuard<'_, T> {
    fn drop(&mut self) {
        #[cfg(unix)]
        // SAFETY: held by this thread, acquired in `Handoff::lock`.
        let status = unsafe { os_pthread::pthread_mutex_unlock(self.handoff.sync.lock.get()) };
        #[cfg(unix)]
        if status != 0 {
            handoff_failed("pthread_mutex_unlock", status);
        }
        #[cfg(windows)]
        // SAFETY: held exclusively by this thread, acquired in `Handoff::lock`.
        unsafe { blaze_sys::windows::threading::ReleaseSRWLockExclusive(self.handoff.sync.lock.get()) };
    }
}

impl<T> Handoff<T> {
    /// Allocate the native lock pair once, before any program thread uses it.
    pub fn new() -> Handoff<T> {
        let sync = Box::new(HandoffSync {
            #[cfg(unix)]
            lock: core::cell::UnsafeCell::new(os_pthread::PTHREAD_MUTEX_INITIALIZER),
            #[cfg(unix)]
            cond: core::cell::UnsafeCell::new(os_pthread::PTHREAD_COND_INITIALIZER),
            #[cfg(windows)]
            lock: core::cell::UnsafeCell::new(blaze_sys::windows::threading::SRWLOCK_INIT),
            #[cfg(windows)]
            cond: core::cell::UnsafeCell::new(blaze_sys::windows::threading::CONDITION_VARIABLE_INIT),
        });
        Handoff { sync, value: core::cell::UnsafeCell::new(None) }
    }

    /// Acquires the lock and returns an RAII guard that unlocks on drop.
    fn lock(&self) -> HandoffGuard<'_, T> {
        #[cfg(unix)]
        // SAFETY: the mutex was statically initialized and is at a fixed address (`new`'s
        // contract); locking it is sound from any thread.
        let status = unsafe { os_pthread::pthread_mutex_lock(self.sync.lock.get()) };
        #[cfg(unix)]
        if status != 0 {
            handoff_failed("pthread_mutex_lock", status);
        }
        #[cfg(windows)]
        // SAFETY: `SRWLOCK_INIT` is statically initialized at a fixed address.
        unsafe { blaze_sys::windows::threading::AcquireSRWLockExclusive(self.sync.lock.get()) };
        HandoffGuard { handoff: self, thread_bound: core::marker::PhantomData }
    }

    /// Hands `value` over, replacing one not yet taken, and wakes a thread that waits.
    pub fn put(&self, value: T) {
        let previous = {
            let mut guard = self.lock();
            guard.value_mut().replace(value)
        };
        #[cfg(unix)]
        // SAFETY: a statically initialized condition variable at a fixed address.
        let status = unsafe { os_pthread::pthread_cond_signal(self.sync.cond.get()) };
        #[cfg(unix)]
        if status != 0 {
            handoff_failed("pthread_cond_signal", status);
        }
        #[cfg(windows)]
        // SAFETY: a statically initialized Windows `CONDITION_VARIABLE` at a fixed address.
        unsafe { blaze_sys::windows::threading::WakeConditionVariable(self.sync.cond.get()) };
        // A destructor can re-enter this handoff or unwind. Publish and unlock first.
        drop(previous);
    }

    /// Waits for a value and takes it. The wait has no clock: it ends when another thread
    /// calls [`Handoff::put`], which every user arranges (the control thread answers every
    /// stub, with code or with why none can come).
    pub fn take(&self) -> T {
        let mut guard = self.lock();
        loop {
            if let Some(value) = guard.value_mut().take() {
                return value;
            }
            guard.wait();
        }
    }
}

impl<T> core::fmt::Debug for Handoff<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // What it holds is behind its mutex: not read for a debug line.
        f.write_str("Handoff")
    }
}

impl<T> Default for Handoff<T> {
    fn default() -> Handoff<T> {
        Handoff::new()
    }
}
