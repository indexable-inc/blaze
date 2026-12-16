//! Async-signal-safe path remapping for compile-time `env!("CARGO_BIN_EXE_<name>")` guest paths
//! (`/target/debug/bin/<package>/<name>`) to the test run's host launcher stubs (`test.md` piece 17).
//!
//! On Linux, `/target/debug/bin` is physically bind-mounted read-only inside the sandbox's private
//! mount namespace (`pivot_root_with_bins`), so every process sees real files at the guest path
//! without needing `BLAZE_LAUNCH_BIN_MAP`.
//!
//! On macOS, root `/` is an immutable APFS Sealed System Volume (SIP) with no unprivileged mount
//! namespaces, so `/target` cannot be created by an unprivileged test runner. Instead, `BinServer`
//! places launcher stubs in a short, shell-token-safe user-private directory
//! `/tmp/bzb-<nonce>-r<suite>-<row>/<package>/<name>` (strictly `[a-zA-Z0-9/_.-]`, never spaces or
//! shell metacharacters regardless of `$HOME`), sets runtime `CARGO_BIN_EXE_<name>` to that path,
//! and this table remaps compile-time `/target/debug/bin/<package>/<name>` literals across
//! `open`/`openat`/`fopen`/`stat*`/`access*`/`realpath`/`readlink*` AND across every
//! process-launching entry point (`execv`/`execve`/`execvp`/`execvpe`/`execvP`/`execl`/`execlp`/
//! `execle`/`posix_spawn`/`posix_spawnp`/`system`/`popen`).
//!
//! Installed once on the launcher's main thread before any guest thread starts (from
//! `BLAZE_LAUNCH_BIN_MAP`, which is removed from the process environment immediately after).
//! Pre-allocates a demand-paged anonymous scratch pool ONCE at `install()` time (before any thread
//! or `fork()` exists) so every wrapper is strictly POSIX async-signal-safe between `fork()` and
//! `exec*` (zero `malloc`, zero `mmap`/`munmap`, zero mutexes), keeps stack frames tiny (safe on
//! 16 KiB `PTHREAD_STACK_MIN` thread stacks), and supports full `ARG_MAX` (256 KiB) argument and
//! environment vectors.

use core::ffi::{CStr, c_char, c_int};
#[cfg(not(target_os = "macos"))]
use core::ffi::c_uint;
use core::mem::{align_of, size_of};
use core::ptr::{self, NonNull};
use core::slice;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use blaze_own::{Alloc, cap};
use crate::guarded::{Guarded, guard};
use blaze_sys::Errno;
use blaze_sys::posix::types::{mode_t, pid_t, size_t, ssize_t};
use blaze_sys::posix::{io, proc, signal};

use crate::libc_interpose;

/// Fixed compile-time guest prefix emitted by `blaze_scope::crate_env::bin_exe`.
const GUEST_PREFIX: &[u8] = b"/target/debug/bin/";

/// Fixed guest prefix without trailing slash (for `execvP` `search_path` matching).
const GUEST_ROOT: &[u8] = b"/target/debug/bin";

/// Small stack fast-path pointer count for variadic `execl*` collection (256 bytes on stack;
/// spills into a pre-allocated async-signal-safe scratch slot when > 31 arguments are passed).
const EXECL_STACK_PTRS: usize = 32;

/// Number of pre-allocated lock-free scratch slots reserved at `install()` time.
const SCRATCH_SLOTS: usize = 16;

/// Byte capacity per pre-allocated scratch slot (256 KiB = macOS `ARG_MAX`; demand-paged so
/// untouched pages consume 0 physical RSS).
const SCRATCH_SLOT_BYTES: usize = 256 * 1024;

struct Entry {
    // Break ties by input order without an allocating stable slice sort.
    source_line: usize,
    guest: Guarded<'static, cap::Vec<u8>>,
    /// NUL-terminated host stub path bytes.
    host: Guarded<'static, cap::Vec<u8>>,
}

struct ScratchSlot {
    in_use: AtomicBool,
    base: *mut u8,
    len: usize,
}

struct RemapTable {
    entries: Guarded<'static, cap::Vec<Entry>>,
    /// Parent directories derived from `entries` (`/target/debug/bin` and
    /// `/target/debug/bin/<package>`) mapped to NUL-terminated host directories so `chdir`,
    /// `opendir`, `stat`, and `posix_spawn_file_actions_addchdir_np` work seamlessly on parent
    /// paths derived from `env!("CARGO_BIN_EXE_*")`.
    dir_entries: Guarded<'static, cap::Vec<Entry>>,
    /// Common host root prefix corresponding to `/target/debug/bin` (without trailing slash),
    /// derived from `entries` when all stubs share `<host_root>/<package>/<bin>`.
    host_root: Guarded<'static, cap::Vec<u8>>,
    slots: &'static ScratchPool,
}

static MAP: AtomicPtr<RemapTable> = AtomicPtr::new(ptr::null_mut());

/// Why `BLAZE_LAUNCH_BIN_MAP` was refused before guest code started.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinRemapError {
    /// A line lacked the `<guest>\t<host>` tab separator or had an empty side.
    MalformedLine,
    /// The guest path did not begin with `/target/debug/bin/`.
    BadGuestPrefix,
    /// Either path contained an embedded NUL byte.
    NulByte,
    /// Pre-mapping the async-signal-safe scratch pool at startup failed.
    ScratchAllocFailed,
}

impl core::fmt::Display for BinRemapError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            BinRemapError::MalformedLine => f.write_str("BLAZE_LAUNCH_BIN_MAP holds a line without `<guest>\\t<host>`"),
            BinRemapError::BadGuestPrefix => f.write_str("BLAZE_LAUNCH_BIN_MAP guest path does not start with `/target/debug/bin/`"),
            BinRemapError::NulByte => f.write_str("BLAZE_LAUNCH_BIN_MAP holds a path with an embedded NUL byte"),
            BinRemapError::ScratchAllocFailed => f.write_str("BLAZE_LAUNCH_BIN_MAP failed to reserve scratch pool"),
        }
    }
}

/// Derives the common `<host_root>` (without trailing `/`) corresponding to `/target/debug/bin`
/// from `entries`, when every entry has the form `/target/debug/bin/<rel> -> <host_root>/<rel>`.
fn derive_host_root(entries: &[Entry], alloc: Alloc<'static>) -> Guarded<'static, cap::Vec<u8>> {
    let mut out = guard(cap::Vec::new(), alloc);
    let Some(first) = entries.first() else { return out };
    let Some(rel) = first.guest.get().0.strip_prefix(GUEST_PREFIX) else { return out };
    let host_no_nul = first.host.get().0.get(..first.host.get().0.len().saturating_sub(1)).unwrap_or(&[]);
    let Some(prefix_with_slash) = host_no_nul.strip_suffix(rel) else { return out };
    let Some(root) = prefix_with_slash.strip_suffix(b"/") else { return out };
    for entry in entries.iter().skip(1) {
        let Some(r) = entry.guest.get().0.strip_prefix(GUEST_PREFIX) else { return out };
        let h = entry.host.get().0.get(..entry.host.get().0.len().saturating_sub(1)).unwrap_or(&[]);
        let Some(p) = h.strip_suffix(r).and_then(|s| s.strip_suffix(b"/")) else { return out };
        if p != root {
            return out;
        }
    }
    with alloc = alloc { out.extend_from_slice(root); }
    out
}

fn alloc_scratch_slots() -> Result<[ScratchSlot; SCRATCH_SLOTS], BinRemapError> {
    let total = SCRATCH_SLOTS
        .checked_mul(SCRATCH_SLOT_BYTES)
        .ok_or(BinRemapError::ScratchAllocFailed)?;
    // SAFETY: called once single-threaded at launcher startup before any guest thread or `fork()`.
    let base = unsafe {
        io::mmap(
            None,
            total,
            io::Prot::READ | io::Prot::WRITE,
            io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS,
            None,
            0,
        )
    }
    .map_err(|_| BinRemapError::ScratchAllocFailed)?;
    let base_u8 = base.as_ptr();
    Ok(core::array::from_fn(|i| ScratchSlot {
        in_use: AtomicBool::new(false),
        // SAFETY: `i * SCRATCH_SLOT_BYTES < total` within the mapped region.
        base: unsafe { base_u8.add(i * SCRATCH_SLOT_BYTES) },
        len: SCRATCH_SLOT_BYTES,
    }))
}

/// Both workspace and binary remapping install the variadic exec wrappers.
/// Either can be installed alone, so neither owns the process-wide spill pool.
type ScratchPool = [ScratchSlot; SCRATCH_SLOTS];
static SCRATCH: AtomicPtr<ScratchPool> = AtomicPtr::new(ptr::null_mut());

fn install_scratch(alloc: Alloc<'static>) -> Result<&'static ScratchPool, BinRemapError> {
    let existing = SCRATCH.load(Ordering::Acquire);
    if !existing.is_null() {
        // SAFETY: published pools live for the rest of the process.
        return Ok(unsafe { &*existing });
    }
    let slots = alloc_scratch_slots()?;
    let mut pool = with alloc = alloc { guard(cap::Box::new(slots), alloc) };
    let ptr = ptr::from_mut(&mut *pool.get_mut().0);
    let published = match SCRATCH.compare_exchange(ptr::null_mut(), ptr, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => {
            core::mem::forget(pool);
            ptr
        }
        Err(existing) => {
            if let Some(base) = NonNull::new(pool.get().0[0].base) {
                // SAFETY: only the unpublished pool owns this scratch mapping.
                let _ = unsafe { io::munmap(base, SCRATCH_SLOTS * SCRATCH_SLOT_BYTES) };
            }
            existing
        }
    };
    // SAFETY: the winning installer keeps both the slots and mapping alive.
    Ok(unsafe { &*published })
}

/// Derives deduplicated parent directory entries (`/target/debug/bin` and
/// `/target/debug/bin/<package>`) from `entries` and `host_root`.
fn derive_dir_entries(entries: &[Entry], host_root: &[u8], alloc: Alloc<'static>) -> Guarded<'static, cap::Vec<Entry>> {
    let mut dirs = guard(cap::Vec::new(), alloc);
    if !host_root.is_empty() {
        let mut g = guard(with alloc = alloc { cap::Vec::with_capacity(GUEST_ROOT.len()) }, alloc);
        with alloc = alloc { g.get_mut().0.extend_from_slice(GUEST_ROOT); }
        let mut h = guard(with alloc = alloc { cap::Vec::with_capacity(host_root.len() + 1) }, alloc);
        with alloc = alloc { h.get_mut().0.extend_from_slice(host_root); }
        with alloc = alloc { h.get_mut().0.push(0); }
        with alloc = alloc { dirs.push(Entry { source_line: 0, guest: g, host: h }); }
    }
    // Sort borrowed directory names once, preserving the first usable mapping
    // for duplicate names. Avoid scanning every prior package for every binary.
    let mut parents = guard(with alloc = alloc { cap::Vec::with_capacity(entries.len()) }, alloc);
    for entry in entries.iter() {
        let Some(slash_g) = entry.guest.get().0.iter().rposition(|&b| b == b'/') else { continue };
        let Some(guest_dir) = entry.guest.get().0.get(..slash_g) else { continue };
        if guest_dir.len() <= GUEST_ROOT.len() {
            continue;
        }
        let host_no_nul = entry.host.get().0.get(..entry.host.get().0.len().saturating_sub(1)).unwrap_or(&[]);
        let Some(slash_h) = host_no_nul.iter().rposition(|&b| b == b'/') else { continue };
        let Some(host_dir) = host_no_nul.get(..slash_h) else { continue };
        if host_dir.is_empty() {
            continue;
        }
        with alloc = alloc { parents.push((guest_dir, entry.source_line, host_dir)); }
    }
    parents.sort_unstable();
    for &(guest_dir, source_line, host_dir) in parents.iter() {
        if dirs.last().is_some_and(|d| d.guest.as_slice() == guest_dir) {
            continue;
        }
        let mut g = guard(with alloc = alloc { cap::Vec::with_capacity(guest_dir.len()) }, alloc);
        with alloc = alloc { g.get_mut().0.extend_from_slice(guest_dir); }
        let mut h = guard(with alloc = alloc { cap::Vec::with_capacity(host_dir.len() + 1) }, alloc);
        with alloc = alloc { h.get_mut().0.extend_from_slice(host_dir); }
        with alloc = alloc { h.get_mut().0.push(0); }
        with alloc = alloc { dirs.push(Entry { source_line, guest: g, host: h }); }
    }
    dirs
}

/// Parses `raw` (`<guest>\t<host>\n` lines), reserves the demand-paged async-signal-safe scratch
/// pool, and installs the process-wide immutable remap table.
/// Returns `Ok(true)` if at least one mapping was installed, `Ok(false)` if `raw` was empty.
pub fn install(raw: &[u8], alloc: Alloc<'static>) -> Result<bool, BinRemapError> {
    let entries = parse_entries(raw, alloc)?;
    if entries.is_empty() {
        return Ok(false);
    }
    let host_root = derive_host_root(entries.as_slice(), alloc);
    let dir_entries = derive_dir_entries(entries.as_slice(), host_root.as_slice(), alloc);
    let slots = install_scratch(alloc)?;
    let mut table = with alloc = alloc {
        guard(cap::Box::new(RemapTable { entries, dir_entries, host_root, slots }), alloc)
    };
    let ptr = core::ptr::from_mut(&mut *table.get_mut().0);
    if MAP
        .compare_exchange(ptr::null_mut(), ptr, Ordering::Release, Ordering::Relaxed)
        .is_ok()
    {
        // The published table is read by the interposers for the life of this process.
        core::mem::forget(table);
    }
    Ok(true)
}

fn parse_entries(raw: &[u8], alloc: Alloc<'static>) -> Result<Guarded<'static, cap::Vec<Entry>>, BinRemapError> {
    let mut out = guard(cap::Vec::new(), alloc);
    for (source_line, line) in raw.split(|&b| b == b'\n').enumerate() {
        if line.is_empty() {
            continue;
        }
        let Some(tab) = line.iter().position(|&b| b == b'\t') else {
            return Err(BinRemapError::MalformedLine);
        };
        let Some(guest) = line.get(..tab) else {
            return Err(BinRemapError::MalformedLine);
        };
        let Some(host) = line.get(tab + 1..) else {
            return Err(BinRemapError::MalformedLine);
        };
        if guest.is_empty() || host.is_empty() {
            return Err(BinRemapError::MalformedLine);
        }
        if !guest.starts_with(GUEST_PREFIX) {
            return Err(BinRemapError::BadGuestPrefix);
        }
        if guest.contains(&0) || host.contains(&0) {
            return Err(BinRemapError::NulByte);
        }
        let mut guest_buf = guard(with alloc = alloc { cap::Vec::with_capacity(guest.len()) }, alloc);
        with alloc = alloc { guest_buf.get_mut().0.extend_from_slice(guest); }
        let mut host_buf = guard(with alloc = alloc { cap::Vec::with_capacity(host.len() + 1) }, alloc);
        with alloc = alloc { host_buf.get_mut().0.extend_from_slice(host); }
        with alloc = alloc { host_buf.get_mut().0.push(0); }
        with alloc = alloc { out.push(Entry { source_line, guest: guest_buf, host: host_buf }); }
    }
    out.sort_unstable_by(|a, b| {
        a.guest.as_slice().cmp(b.guest.as_slice()).then(a.source_line.cmp(&b.source_line))
    });
    Ok(out)
}

/// Lock-free RAII lease of one pre-allocated scratch slot (strictly POSIX async-signal-safe:
/// uses only `AtomicBool::compare_exchange` / `store`, zero syscalls, zero allocator calls).
/// Used exclusively by async-signal-safe `exec*` wrappers (`execv*`, `execl*`).
struct SlotGuard<'a> {
    slot: Option<&'a ScratchSlot>,
}

impl<'a> SlotGuard<'a> {
    const EMPTY: SlotGuard<'a> = SlotGuard { slot: None };

    fn acquire(slots: &'a [ScratchSlot], need: usize) -> Result<SlotGuard<'a>, ()> {
        for slot in slots.iter() {
            if slot.len < need {
                continue;
            }
            if slot
                .in_use
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                return Ok(SlotGuard { slot: Some(slot) });
            }
        }
        Err(())
    }

    fn base(&self) -> *mut u8 {
        self.slot.map_or(ptr::null_mut(), |s| s.base)
    }

    fn len(&self) -> usize {
        self.slot.map_or(0, |s| s.len)
    }
}

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        if let Some(slot) = self.slot {
            slot.in_use.store(false, Ordering::Release);
        }
    }
}

/// Heap-backed RAII scratch buffer (C `malloc`/`free`) used by non-async-signal-safe
/// wrappers (`system`, `popen`, `posix_spawn`, `posix_spawnp`) so arbitrary numbers of concurrent
/// guest threads can block inside `system()`/`popen()` or invoke `posix_spawn*()` without any
/// fixed process-wide concurrency cap and without starving `exec*` scratch slots.
struct MallocBuf {
    ptr: *mut u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RemapErr {
    TooBig,
    NoMem,
}

impl RemapErr {
    fn errno(self) -> c_int {
        match self {
            RemapErr::TooBig => c_int::from(Errno::TooBig.raw()),
            RemapErr::NoMem => c_int::from(Errno::NoMem.raw()),
        }
    }
}

impl MallocBuf {
    const EMPTY: MallocBuf = MallocBuf { ptr: ptr::null_mut() };

    fn alloc(bytes: usize) -> Result<MallocBuf, RemapErr> {
        let size = bytes.max(1);
        if size > isize::MAX as usize {
            return Err(RemapErr::TooBig);
        }
        // SAFETY: size is nonzero and the owner frees the allocation on drop.
        let ptr = unsafe { libc_interpose::malloc(size).cast::<u8>() };
        if ptr.is_null() {
            return Err(RemapErr::NoMem);
        }
        // SAFETY: initialize all size bytes before forming pointer or byte slices.
        unsafe { ptr.write_bytes(0, size) };
        Ok(MallocBuf { ptr })
    }

    fn base(&self) -> *mut u8 {
        self.ptr
    }
}

impl Drop for MallocBuf {
    fn drop(&mut self) {
        if !self.ptr.is_null() {
            // SAFETY: `self.ptr` came from `libc_interpose::malloc` and is freed once here.
            unsafe { libc_interpose::free(self.ptr.cast()) };
        }
    }
}

/// Returns whether byte `b` can continue a package/binary path component after `entry.guest`.
#[inline]
fn is_path_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/')
}

/// Finds the first index of `needle` in `haystack` starting at `from`.
fn find_subslice(haystack: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    if needle.is_empty() || from >= haystack.len() || haystack.len() - from < needle.len() {
        return None;
    }
    let last = haystack.len() - needle.len();
    let first_byte = *needle.first()?;
    let mut i = from;
    while i <= last {
        if haystack.get(i).copied() == Some(first_byte) && haystack.get(i..i + needle.len()) == Some(needle) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Both installed tables are sorted by guest path. Pick the first duplicate.
fn exact_entry<'a>(entries: &'a [Entry], path: &[u8]) -> Option<&'a Entry> {
    let i = entries.partition_point(|e| e.guest.as_slice() < path);
    entries.get(i).filter(|e| e.guest.as_slice() == path)
}

/// Narrow the sorted range by one byte at a time. A shorter exact prefix
/// sorts before its extensions. Remember only boundary-delimited matches.
fn embedded_entry<'a>(mut entries: &'a [Entry], input: &[u8]) -> Option<&'a Entry> {
    let mut matched = None;
    for (i, &byte) in input.iter().enumerate() {
        let lo = entries.partition_point(|e| e.guest.get().0.get(i).copied() < Some(byte));
        entries = &entries[lo..];
        let n = entries.partition_point(|e| e.guest.get().0.get(i) == Some(&byte));
        entries = &entries[..n];
        let Some(first) = entries.first() else { break };
        if first.guest.len() == i + 1 && input.get(i + 1).is_none_or(|&b| !is_path_cont(b)) {
            matched = Some(first);
        }
    }
    matched
}

enum MeasureResult {
    Unchanged,
    Exact(*const c_char),
    /// Exact number of bytes required including the trailing NUL byte.
    NeedsBytes(usize),
}

/// Measures whether `input` requires rewriting and, if embedded rewriting is needed, returns the
/// exact output byte count (including trailing NUL) without allocating.
fn measure_rewrite(input: &[u8], entries: &[Entry]) -> Result<MeasureResult, ()> {
    let Some(first_hit) = find_subslice(input, GUEST_PREFIX, 0) else {
        return Ok(MeasureResult::Unchanged);
    };
    if first_hit == 0 {
        if let Some(entry) = exact_entry(entries, input) {
            return Ok(MeasureResult::Exact(entry.host.get().0.as_ptr().cast::<c_char>()));
        }
    }
    let mut pos = 0usize;
    let mut out_len = 0usize;
    let mut changed = false;
    while pos < input.len() {
        let Some(hit) = find_subslice(input, GUEST_PREFIX, pos) else {
            break;
        };
        let prev_ok = hit == 0 || input.get(hit - 1).is_none_or(|&b| !is_path_cont(b));
        let matched = if prev_ok { embedded_entry(entries, &input[hit..]) } else { None };
        let Some(entry) = matched else {
            let copy_end = hit + GUEST_PREFIX.len();
            if changed {
                out_len = out_len.checked_add(copy_end - pos).ok_or(())?;
            }
            pos = copy_end;
            continue;
        };
        if !changed {
            changed = true;
            out_len = hit;
        } else {
            out_len = out_len.checked_add(hit - pos).ok_or(())?;
        }
        let host_len = entry.host.get().0.len().saturating_sub(1);
        out_len = out_len.checked_add(host_len).ok_or(())?;
        pos = hit + entry.guest.get().0.len();
    }
    if !changed {
        return Ok(MeasureResult::Unchanged);
    }
    out_len = out_len.checked_add(input.len() - pos).ok_or(())?;
    out_len = out_len.checked_add(1).ok_or(())?;
    Ok(MeasureResult::NeedsBytes(out_len))
}

enum RewriteResult {
    Unchanged,
    Exact(*const c_char),
    Rewritten { start: usize, end: usize },
}

/// Rewrites every boundary-delimited occurrence of an installed `entry.guest` inside `input` into
/// `scratch[*cursor..]` (NUL-terminated). Fails closed with `Err(())` on scratch overflow.
fn rewrite_bytes(
    input: &[u8],
    entries: &[Entry],
    scratch: &mut [u8],
    cursor: &mut usize,
) -> Result<RewriteResult, ()> {
    let Some(first_hit) = find_subslice(input, GUEST_PREFIX, 0) else {
        return Ok(RewriteResult::Unchanged);
    };
    if first_hit == 0 {
        if let Some(entry) = exact_entry(entries, input) {
            return Ok(RewriteResult::Exact(entry.host.get().0.as_ptr().cast::<c_char>()));
        }
    }
    let start = *cursor;
    let mut pos = 0usize;
    let mut changed = false;
    while pos < input.len() {
        let Some(hit) = find_subslice(input, GUEST_PREFIX, pos) else {
            break;
        };
        let prev_ok = hit == 0 || input.get(hit - 1).is_none_or(|&b| !is_path_cont(b));
        let matched = if prev_ok { embedded_entry(entries, &input[hit..]) } else { None };
        let Some(entry) = matched else {
            let copy_end = hit + GUEST_PREFIX.len();
            if changed {
                let seg = input.get(pos..copy_end).ok_or(())?;
                let dst = scratch.get_mut(*cursor..cursor.checked_add(seg.len()).ok_or(())?).ok_or(())?;
                dst.copy_from_slice(seg);
                *cursor += seg.len();
            }
            pos = copy_end;
            continue;
        };
        if !changed {
            changed = true;
            let prefix = input.get(..hit).ok_or(())?;
            let dst = scratch.get_mut(*cursor..cursor.checked_add(prefix.len()).ok_or(())?).ok_or(())?;
            dst.copy_from_slice(prefix);
            *cursor += prefix.len();
        } else {
            let gap = input.get(pos..hit).ok_or(())?;
            let dst = scratch.get_mut(*cursor..cursor.checked_add(gap.len()).ok_or(())?).ok_or(())?;
            dst.copy_from_slice(gap);
            *cursor += gap.len();
        }
        let host_bytes = entry.host.get().0.get(..entry.host.get().0.len().saturating_sub(1)).ok_or(())?;
        let dst = scratch.get_mut(*cursor..cursor.checked_add(host_bytes.len()).ok_or(())?).ok_or(())?;
        dst.copy_from_slice(host_bytes);
        *cursor += host_bytes.len();
        pos = hit + entry.guest.get().0.len();
    }
    if !changed {
        return Ok(RewriteResult::Unchanged);
    }
    let tail = input.get(pos..).ok_or(())?;
    let dst = scratch.get_mut(*cursor..cursor.checked_add(tail.len()).ok_or(())?).ok_or(())?;
    dst.copy_from_slice(tail);
    *cursor += tail.len();
    let nul = scratch.get_mut(*cursor).ok_or(())?;
    *nul = 0;
    *cursor += 1;
    Ok(RewriteResult::Rewritten { start, end: *cursor })
}

/// Rewrites colon-separated `PATH` / `execvP` `search_path` entries replacing `/target/debug/bin`
/// (or `/target/debug/bin/...`) with `<host_root>` (or `<host_root>/...`) into `scratch`.
fn rewrite_search_path(
    input: &[u8],
    host_root: &[u8],
    scratch: &mut [u8],
) -> Result<Option<usize>, ()> {
    if host_root.is_empty() || find_subslice(input, GUEST_ROOT, 0).is_none() {
        return Ok(None);
    }
    let mut cursor = 0usize;
    let mut changed = false;
    let mut first = true;
    for comp in input.split(|&b| b == b':') {
        if !first {
            *scratch.get_mut(cursor).ok_or(())? = b':';
            cursor += 1;
        }
        first = false;
        let replaced = if comp == GUEST_ROOT {
            changed = true;
            let dst = scratch.get_mut(cursor..cursor.checked_add(host_root.len()).ok_or(())?).ok_or(())?;
            dst.copy_from_slice(host_root);
            cursor += host_root.len();
            true
        } else if let Some(rest) = comp.strip_prefix(GUEST_PREFIX) {
            changed = true;
            let dst = scratch.get_mut(cursor..cursor.checked_add(host_root.len()).ok_or(())?).ok_or(())?;
            dst.copy_from_slice(host_root);
            cursor += host_root.len();
            *scratch.get_mut(cursor).ok_or(())? = b'/';
            cursor += 1;
            let dst2 = scratch.get_mut(cursor..cursor.checked_add(rest.len()).ok_or(())?).ok_or(())?;
            dst2.copy_from_slice(rest);
            cursor += rest.len();
            true
        } else {
            false
        };
        if !replaced {
            let dst = scratch.get_mut(cursor..cursor.checked_add(comp.len()).ok_or(())?).ok_or(())?;
            dst.copy_from_slice(comp);
            cursor += comp.len();
        }
    }
    if !changed {
        return Ok(None);
    }
    *scratch.get_mut(cursor).ok_or(())? = 0;
    Ok(Some(cursor + 1))
}

/// Rewrites a NUL-terminated `char* const*` list (`argv` or `envp`) using a pre-allocated
/// async-signal-safe scratch slot from `slots` ONLY when at least one entry needs remapping.
unsafe fn remap_cstr_list_with<'a>(
    list: *const *const c_char,
    entries: &[Entry],
    slots: &'a [ScratchSlot],
    guard: &mut SlotGuard<'a>,
) -> Result<*const *const c_char, ()> {
    if list.is_null() {
        return Ok(list);
    }
    let mut count = 0usize;
    let mut any_changed = false;
    let mut need_bytes = 0usize;
    loop {
        // SAFETY: caller passes a valid NUL-terminated `argv`/`envp` pointer array.
        let elem = unsafe { *list.add(count) };
        if elem.is_null() {
            break;
        }
        let bytes = unsafe { CStr::from_ptr(elem) }.to_bytes();
        match measure_rewrite(bytes, entries)? {
            MeasureResult::Unchanged => {}
            MeasureResult::Exact(_) => any_changed = true,
            MeasureResult::NeedsBytes(n) => {
                any_changed = true;
                need_bytes = need_bytes.checked_add(n).ok_or(())?;
            }
        }
        count = count.checked_add(1).ok_or(())?;
    }
    if !any_changed {
        return Ok(list);
    }
    let ptr_slots = count.checked_add(1).ok_or(())?;
    let ptr_bytes = ptr_slots.checked_mul(size_of::<*const c_char>()).ok_or(())?;
    let total = ptr_bytes.checked_add(need_bytes).ok_or(())?;
    *guard = SlotGuard::acquire(slots, total)?;
    // SAFETY: every slot base is page-aligned (>= `align_of::<*const c_char>()`), valid for
    // `total <= slot.len`, and exclusively leased by `guard`.
    let _ = align_of::<*const c_char>();
    let ptrs_slice = unsafe { slice::from_raw_parts_mut(guard.base().cast::<*const c_char>(), ptr_slots) };
    let b_ptr = unsafe { guard.base().add(ptr_bytes) };
    let scratch_slice = unsafe { slice::from_raw_parts_mut(b_ptr, need_bytes) };

    let mut cursor = 0usize;
    for i in 0..count {
        // SAFETY: `i < count`, valid elements of `list`.
        let elem = unsafe { *list.add(i) };
        let bytes = unsafe { CStr::from_ptr(elem) }.to_bytes();
        let out_ptr = match rewrite_bytes(bytes, entries, scratch_slice, &mut cursor)? {
            RewriteResult::Unchanged => elem,
            RewriteResult::Exact(host) => host,
            RewriteResult::Rewritten { start, .. } => {
                // SAFETY: `start < scratch_slice.len()` and string is NUL-terminated.
                unsafe { scratch_slice.as_ptr().add(start).cast::<c_char>() }
            }
        };
        *ptrs_slice.get_mut(i).ok_or(())? = out_ptr;
    }
    *ptrs_slice.get_mut(count).ok_or(())? = ptr::null();
    Ok(ptrs_slice.as_ptr())
}

unsafe fn remap_cstr_list<'a>(
    list: *const *const c_char,
    guard: &mut SlotGuard<'a>,
) -> Result<*const *const c_char, ()> {
    if list.is_null() {
        return Ok(list);
    }
    let map_ptr = MAP.load(Ordering::Acquire);
    if map_ptr.is_null() {
        return Ok(list);
    }
    // SAFETY: `map_ptr` was published once and never freed for the life of the process.
    let table: &'a RemapTable = unsafe { &*map_ptr };
    unsafe { remap_cstr_list_with(list, table.entries.get().0.as_slice(), table.slots, guard) }
}

/// Rewrites a NUL-terminated `char* const*` list (`argv` or `envp`) using `MallocBuf` (for
/// non-async-signal-safe `posix_spawn`/`posix_spawnp`) ONLY when at least one entry needs remapping.
unsafe fn remap_cstr_list_malloc_with(
    list: *const *const c_char,
    entries: &[Entry],
    buf_guard: &mut MallocBuf,
) -> Result<*const *const c_char, RemapErr> {
    if list.is_null() {
        return Ok(list);
    }
    let mut count = 0usize;
    let mut any_changed = false;
    let mut need_bytes = 0usize;
    loop {
        // SAFETY: caller passes a valid NUL-terminated `argv`/`envp` pointer array.
        let elem = unsafe { *list.add(count) };
        if elem.is_null() {
            break;
        }
        let bytes = unsafe { CStr::from_ptr(elem) }.to_bytes();
        match measure_rewrite(bytes, entries).map_err(|()| RemapErr::TooBig)? {
            MeasureResult::Unchanged => {}
            MeasureResult::Exact(_) => any_changed = true,
            MeasureResult::NeedsBytes(n) => {
                any_changed = true;
                need_bytes = need_bytes.checked_add(n).ok_or(RemapErr::TooBig)?;
            }
        }
        count = count.checked_add(1).ok_or(RemapErr::TooBig)?;
    }
    if !any_changed {
        return Ok(list);
    }
    let ptr_slots = count.checked_add(1).ok_or(RemapErr::TooBig)?;
    let ptr_bytes = ptr_slots.checked_mul(size_of::<*const c_char>()).ok_or(RemapErr::TooBig)?;
    let total = ptr_bytes.checked_add(need_bytes).ok_or(RemapErr::TooBig)?;
    *buf_guard = MallocBuf::alloc(total)?;
    // SAFETY: C `malloc` returns memory aligned for any fundamental type (including pointers),
    // valid for `total` bytes, and exclusively owned by `buf_guard`.
    let _ = align_of::<*const c_char>();
    let ptrs_slice = unsafe { slice::from_raw_parts_mut(buf_guard.base().cast::<*const c_char>(), ptr_slots) };
    let b_ptr = unsafe { buf_guard.base().add(ptr_bytes) };
    let scratch_slice = unsafe { slice::from_raw_parts_mut(b_ptr, need_bytes) };

    let mut cursor = 0usize;
    for i in 0..count {
        // SAFETY: `i < count`, valid elements of `list`.
        let elem = unsafe { *list.add(i) };
        let bytes = unsafe { CStr::from_ptr(elem) }.to_bytes();
        let out_ptr = match rewrite_bytes(bytes, entries, scratch_slice, &mut cursor).map_err(|()| RemapErr::TooBig)? {
            RewriteResult::Unchanged => elem,
            RewriteResult::Exact(host) => host,
            RewriteResult::Rewritten { start, .. } => {
                // SAFETY: `start < scratch_slice.len()` and string is NUL-terminated.
                unsafe { scratch_slice.as_ptr().add(start).cast::<c_char>() }
            }
        };
        *ptrs_slice.get_mut(i).ok_or(RemapErr::TooBig)? = out_ptr;
    }
    *ptrs_slice.get_mut(count).ok_or(RemapErr::TooBig)? = ptr::null();
    Ok(ptrs_slice.as_ptr())
}

unsafe fn remap_cstr_list_malloc(
    list: *const *const c_char,
    buf_guard: &mut MallocBuf,
) -> Result<*const *const c_char, RemapErr> {
    if list.is_null() {
        return Ok(list);
    }
    let map_ptr = MAP.load(Ordering::Acquire);
    if map_ptr.is_null() {
        return Ok(list);
    }
    // SAFETY: `map_ptr` was published once and never freed for the life of the process.
    let table = unsafe { &*map_ptr };
    unsafe { remap_cstr_list_malloc_with(list, table.entries.get().0.as_slice(), buf_guard) }
}

/// Rewrites a single shell command C string (for `system` / `popen`) lazily into a heap-backed
/// `MallocBuf` only when embedded rewriting is needed, imposing no process-wide concurrency cap.
unsafe fn remap_cmd_cstr_malloc_with(
    cmd: *const c_char,
    entries: &[Entry],
    buf_guard: &mut MallocBuf,
) -> Result<*const c_char, RemapErr> {
    if cmd.is_null() {
        return Ok(cmd);
    }
    let bytes = unsafe { CStr::from_ptr(cmd) }.to_bytes();
    match measure_rewrite(bytes, entries).map_err(|()| RemapErr::TooBig)? {
        MeasureResult::Unchanged => Ok(cmd),
        MeasureResult::Exact(host) => Ok(host),
        MeasureResult::NeedsBytes(need) => {
            *buf_guard = MallocBuf::alloc(need)?;
            // SAFETY: `buf_guard` owns `need` writable bytes.
            let buf = unsafe { slice::from_raw_parts_mut(buf_guard.base(), need) };
            let mut cursor = 0usize;
            match rewrite_bytes(bytes, entries, buf, &mut cursor).map_err(|()| RemapErr::TooBig)? {
                RewriteResult::Unchanged => Ok(cmd),
                RewriteResult::Exact(host) => Ok(host),
                RewriteResult::Rewritten { start, .. } => {
                    Ok(unsafe { buf.as_ptr().add(start).cast::<c_char>() })
                }
            }
        }
    }
}

unsafe fn remap_cmd_cstr_malloc(
    cmd: *const c_char,
    buf_guard: &mut MallocBuf,
) -> Result<*const c_char, RemapErr> {
    if cmd.is_null() {
        return Ok(cmd);
    }
    let map_ptr = MAP.load(Ordering::Acquire);
    if map_ptr.is_null() {
        return Ok(cmd);
    }
    // SAFETY: `map_ptr` was published once and never freed for the life of the process.
    let table = unsafe { &*map_ptr };
    unsafe { remap_cmd_cstr_malloc_with(cmd, table.entries.get().0.as_slice(), buf_guard) }
}

#[cfg(target_os = "macos")]
unsafe fn remap_search_path_cstr<'a>(
    search_path: *const c_char,
    guard: &mut SlotGuard<'a>,
) -> Result<*const c_char, ()> {
    if search_path.is_null() {
        return Ok(search_path);
    }
    let map_ptr = MAP.load(Ordering::Acquire);
    if map_ptr.is_null() {
        return Ok(search_path);
    }
    // SAFETY: `map_ptr` was published once and never freed for the life of the process.
    let table: &'a RemapTable = unsafe { &*map_ptr };
    if table.host_root.get().0.is_empty() {
        return Ok(search_path);
    }
    let bytes = unsafe { CStr::from_ptr(search_path) }.to_bytes();
    if find_subslice(bytes, GUEST_ROOT, 0).is_none() {
        return Ok(search_path);
    }
    *guard = SlotGuard::acquire(table.slots, SCRATCH_SLOT_BYTES)?;
    // SAFETY: `guard` exclusively leases `guard.len()` writable bytes.
    let buf = unsafe { slice::from_raw_parts_mut(guard.base(), guard.len()) };
    match rewrite_search_path(bytes, table.host_root.get().0.as_slice(), buf)? {
        None => Ok(search_path),
        Some(_) => Ok(buf.as_ptr().cast::<c_char>()),
    }
}

#[inline]
fn set_errno(val: c_int) {
    #[cfg(target_os = "linux")]
    // SAFETY: `__errno_location()` returns the calling thread's valid `errno` pointer.
    unsafe {
        *signal::__errno_location() = val;
    }
    #[cfg(target_os = "macos")]
    {
        let ptr = signal::errno_ptr();
        // SAFETY: `errno_ptr()` returns the calling thread's valid `errno` pointer.
        unsafe {
            *ptr = val;
        }
    }
}

/// The root a workspace member's compiled-in paths name (D96 (3): a member's
/// `env!("CARGO_MANIFEST_DIR")` is `/workspace/<member dir>`, nothing of the machine, so its keys
/// hold no machine path). A test reads its package's files under it.
const WORKSPACE_GUEST: &[u8] = b"/workspace";

/// The bytes one rewritten path may take with its NUL: the platform's `PATH_MAX`, which the
/// kernel refuses past anyway.
const PATH_BYTES: usize = proc::PATH_MAX as usize;

/// What a path too long for [`PATH_BYTES`] once rewritten is handed to the kernel as: one
/// component longer than any file system's `NAME_MAX` (255 on APFS and Linux), so the call fails
/// `ENAMETOOLONG`, the errno the host path itself would have met. Never a shorter, other path.
const TOO_LONG_NAME: usize = 256;

/// The checkout's folder on this machine that [`WORKSPACE_GUEST`] stands for, without a trailing
/// `/` or a NUL; installed once from `BLAZE_LAUNCH_WORKSPACE` before any guest thread starts.
struct WorkspaceRoot {
    host: Guarded<'static, cap::Vec<u8>>,
}

static WORKSPACE: AtomicPtr<WorkspaceRoot> = AtomicPtr::new(ptr::null_mut());

/// Why `BLAZE_LAUNCH_WORKSPACE` was refused before guest code started.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WorkspaceRemapError {
    /// The folder is not an absolute path.
    NotRooted,
    /// The folder holds a NUL byte.
    NulByte,
    /// The folder alone leaves no room under `PATH_MAX` for a path beneath it.
    TooLong { len: usize },
    /// The variadic exec wrappers need a preallocated spill pool.
    ScratchAllocFailed,
    /// A folder was installed already: one process, one checkout.
    Twice,
}

impl core::fmt::Display for WorkspaceRemapError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            WorkspaceRemapError::NotRooted => f.write_str("BLAZE_LAUNCH_WORKSPACE (the checkout `/workspace` names) is not an absolute path"),
            WorkspaceRemapError::NulByte => f.write_str("BLAZE_LAUNCH_WORKSPACE (the checkout `/workspace` names) holds a NUL byte"),
            WorkspaceRemapError::TooLong { len } => write!(f, "BLAZE_LAUNCH_WORKSPACE (the checkout `/workspace` names) is {len} bytes, past the {PATH_BYTES}-byte PATH_MAX"),
            WorkspaceRemapError::ScratchAllocFailed => f.write_str("BLAZE_LAUNCH_WORKSPACE failed to reserve exec scratch pool"),
            WorkspaceRemapError::Twice => f.write_str("BLAZE_LAUNCH_WORKSPACE was installed twice in one process"),
        }
    }
}

/// Installs `host` (the checkout's absolute folder, a trailing `/` dropped) as what the guest
/// root `/workspace` names, for every path the remapping wrappers see. The macOS half of serving
/// a test its package at the path its compiled-in `env!("CARGO_MANIFEST_DIR")` gives (D96 (3));
/// Linux mounts the checkout there instead, as it mounts `/target/debug/bin`.
pub fn install_workspace(host: &[u8], alloc: Alloc<'static>) -> Result<(), WorkspaceRemapError> {
    if !host.starts_with(b"/") {
        return Err(WorkspaceRemapError::NotRooted);
    }
    if host.contains(&0) {
        return Err(WorkspaceRemapError::NulByte);
    }
    let mut trimmed = host;
    while trimmed.len() > 1 && trimmed.last() == Some(&b'/') {
        trimmed = trimmed.get(..trimmed.len() - 1).unwrap_or(trimmed);
    }
    if trimmed == b"/" {
        trimmed = b"";
    }
    if trimmed.len() + 2 > PATH_BYTES {
        return Err(WorkspaceRemapError::TooLong { len: trimmed.len() });
    }
    install_scratch(alloc).map_err(|_| WorkspaceRemapError::ScratchAllocFailed)?;
    let mut bytes = guard(with alloc = alloc { cap::Vec::with_capacity(trimmed.len()) }, alloc);
    with alloc = alloc { bytes.get_mut().0.extend_from_slice(trimmed); }
    let mut root = with alloc = alloc { guard(cap::Box::new(WorkspaceRoot { host: bytes }), alloc) };
    let ptr = core::ptr::from_mut(&mut *root.get_mut().0);
    if WORKSPACE.compare_exchange(ptr::null_mut(), ptr, Ordering::Release, Ordering::Relaxed).is_err() {
        return Err(WorkspaceRemapError::Twice);
    }
    // The published root is read by the interposers for the life of this process.
    core::mem::forget(root);
    Ok(())
}

/// One rewritten path's room, on the wrapper's stack (no allocation, async-signal-safe): it
/// lives across the one libc call the rewritten pointer is passed to.
pub(crate) struct PathScratch {
    bytes: [u8; PATH_BYTES],
}

impl PathScratch {
    pub(crate) const fn new() -> PathScratch {
        PathScratch { bytes: [0; PATH_BYTES] }
    }
}

/// `input` rewritten into `out` when it is [`WORKSPACE_GUEST`] or beneath it (`/workspace` or
/// `/workspace/...`, never `/workspacex`): `host` then the rest, NUL-terminated. `None` when it
/// is not under the guest root. A result past `out` is written as `/` and [`TOO_LONG_NAME`]
/// bytes of `x`, which every call refuses `ENAMETOOLONG`.
fn workspace_rewrite(input: &[u8], host: &[u8], out: &mut [u8; PATH_BYTES]) -> Option<()> {
    let rest = input.strip_prefix(WORKSPACE_GUEST)?;
    if !(rest.is_empty() || rest.first() == Some(&b'/')) {
        return None;
    }
    // `/workspace` itself on a checkout at `/`: the root.
    let rest = if host.is_empty() && rest.is_empty() { &b"/"[..] } else { rest };
    if host.len() + rest.len() < PATH_BYTES {
        let whole = host.iter().chain(rest.iter()).chain(core::iter::once(&0u8));
        for (slot, byte) in out.iter_mut().zip(whole) {
            *slot = *byte;
        }
    } else {
        for (at, slot) in out.iter_mut().enumerate().take(TOO_LONG_NAME + 2) {
            *slot = match at {
                0 => b'/',
                at if at <= TOO_LONG_NAME => b'x',
                _ => 0,
            };
        }
    }
    Some(())
}

/// Maps `path` to what the guest path names on this machine: under `/workspace`, the checkout's
/// folder ([`install_workspace`], rewritten into `scratch`); a launcher stub (or stub parent
/// directory `/target/debug/bin[/<pkg>]`) when it matches an installed guest stub path;
/// otherwise `path` unchanged. The pointer returned is live while `scratch` is. Lock-free,
/// zero-allocation, and async-signal-safe.
#[inline]
pub(crate) unsafe fn remap_cstr(path: *const c_char, scratch: &mut PathScratch) -> *const c_char {
    if path.is_null() {
        return path;
    }
    // Fast-path exit for every relative path (single byte load).
    // SAFETY: caller passes a valid NUL-terminated C string pointer when non-null.
    if unsafe { *path.cast::<u8>() } != b'/' {
        return path;
    }
    let workspace = WORKSPACE.load(Ordering::Acquire);
    if !workspace.is_null() {
        // SAFETY: published once and never freed for the life of the process.
        let host = unsafe { &*workspace }.host.get().0.as_slice();
        // SAFETY: caller passes a valid NUL-terminated C string pointer.
        let bytes = unsafe { CStr::from_ptr(path) }.to_bytes();
        if workspace_rewrite(bytes, host, &mut scratch.bytes).is_some() {
            return scratch.bytes.as_ptr().cast::<c_char>();
        }
    }
    let ptr = MAP.load(Ordering::Acquire);
    if ptr.is_null() {
        return path;
    }
    // SAFETY: `ptr` was published once and never freed for the life of the process.
    let table = unsafe { &*ptr };
    // SAFETY: caller passes a valid NUL-terminated C string pointer.
    let bytes = unsafe { CStr::from_ptr(path) }.to_bytes();
    if !bytes.starts_with(GUEST_ROOT) {
        return path;
    }
    if bytes.starts_with(GUEST_PREFIX) {
        if let Some(entry) = exact_entry(table.entries.as_slice(), bytes) {
            return entry.host.as_ptr().cast::<c_char>();
        }
    }
    let mut trimmed = bytes;
    while trimmed.len() > 1 && trimmed.last().copied() == Some(b'/') {
        if let Some(shorter) = trimmed.get(..trimmed.len() - 1) {
            trimmed = shorter;
        } else {
            break;
        }
    }
    if let Some(dir) = exact_entry(table.dir_entries.as_slice(), trimmed) {
        return dir.host.as_ptr().cast::<c_char>();
    }
    path
}

pub(crate) extern "C" fn remap_execve(
    path: *const c_char,
    argv: *const *const c_char,
    envp: *const *const c_char,
) -> c_int {
    let mut argv_slot = SlotGuard::EMPTY;
    let mut envp_slot = SlotGuard::EMPTY;
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per POSIX `execve`.
    let Ok(new_argv) = (unsafe { remap_cstr_list(argv, &mut argv_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `envp` is a caller-supplied NULL-terminated C string vector per POSIX `execve`.
    let Ok(new_envp) = (unsafe { remap_cstr_list(envp, &mut envp_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `remap_cstr`, `new_argv`, and `new_envp` stay live across `execve`.
    unsafe { libc_interpose::execve(remap_cstr(path, &mut PathScratch::new()), new_argv, new_envp) }
}

pub(crate) extern "C" fn remap_execv(path: *const c_char, argv: *const *const c_char) -> c_int {
    let mut argv_slot = SlotGuard::EMPTY;
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per POSIX `execv`.
    let Ok(new_argv) = (unsafe { remap_cstr_list(argv, &mut argv_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `remap_cstr` and `new_argv` stay live across `execv`.
    unsafe { libc_interpose::execv(remap_cstr(path, &mut PathScratch::new()), new_argv) }
}

pub(crate) extern "C" fn remap_execvp(file: *const c_char, argv: *const *const c_char) -> c_int {
    let mut argv_slot = SlotGuard::EMPTY;
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per POSIX `execvp`.
    let Ok(new_argv) = (unsafe { remap_cstr_list(argv, &mut argv_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `remap_cstr` and `new_argv` stay live across `execvp`.
    unsafe { libc_interpose::execvp(remap_cstr(file, &mut PathScratch::new()), new_argv) }
}

#[cfg(target_os = "linux")]
pub(crate) extern "C" fn remap_execvpe(
    file: *const c_char,
    argv: *const *const c_char,
    envp: *const *const c_char,
) -> c_int {
    let mut argv_slot = SlotGuard::EMPTY;
    let mut envp_slot = SlotGuard::EMPTY;
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per `execvpe`.
    let Ok(new_argv) = (unsafe { remap_cstr_list(argv, &mut argv_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `envp` is a caller-supplied NULL-terminated C string vector per `execvpe`.
    let Ok(new_envp) = (unsafe { remap_cstr_list(envp, &mut envp_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `remap_cstr`, `new_argv`, and `new_envp` stay live across `execvpe`.
    unsafe { libc_interpose::execvpe(remap_cstr(file, &mut PathScratch::new()), new_argv, new_envp) }
}

#[cfg(target_os = "macos")]
#[expect(non_snake_case, reason = "matches Darwin libc symbol name `execvP`")]
pub(crate) extern "C" fn remap_execvP(
    file: *const c_char,
    search_path: *const c_char,
    argv: *const *const c_char,
) -> c_int {
    let mut path_slot = SlotGuard::EMPTY;
    let mut argv_slot = SlotGuard::EMPTY;
    // SAFETY: `search_path` is null or a NUL-terminated search-path C string per Darwin `execvP`.
    let Ok(new_path) = (unsafe { remap_search_path_cstr(search_path, &mut path_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per Darwin `execvP`.
    let Ok(new_argv) = (unsafe { remap_cstr_list(argv, &mut argv_slot) }) else {
        set_errno(c_int::from(Errno::TooBig.raw()));
        return -1;
    };
    // SAFETY: `remap_cstr`, `new_path`, and `new_argv` stay live across Darwin `execvP`.
    unsafe { libc_interpose::execvP(remap_cstr(file, &mut PathScratch::new()), new_path, new_argv) }
}

/// Collects variadic `execl`/`execlp`/`execle` arguments into a tiny 32-pointer stack buffer
/// (spilling into a pre-allocated async-signal-safe scratch slot when > 31 args), then invokes `f`.
unsafe fn collect_execl_args<F>(
    arg0: *const c_char,
    mut args: core::ffi::VaList<'_>,
    has_envp: bool,
    f: F,
) -> c_int
where
    F: FnOnce(*const *const c_char, *const *const c_char) -> c_int,
{
    let mut stack = [ptr::null::<c_char>(); EXECL_STACK_PTRS];
    let mut spill = SlotGuard::EMPTY;
    let mut spill_cap = 0usize;
    let mut count = 0usize;
    let mut cur = arg0;
    loop {
        if spill.base().is_null() {
            if count < EXECL_STACK_PTRS {
                if let Some(slot) = stack.get_mut(count) {
                    *slot = cur;
                }
            } else {
                let pool = SCRATCH.load(Ordering::Acquire);
                if pool.is_null() {
                    set_errno(c_int::from(Errno::TooBig.raw()));
                    return -1;
                }
                // SAFETY: the process-wide pool is never unpublished or freed.
                let slots = unsafe { &*pool };
                let Ok(leased) = SlotGuard::acquire(slots, SCRATCH_SLOT_BYTES) else {
                    set_errno(c_int::from(Errno::TooBig.raw()));
                    return -1;
                };
                spill_cap = leased.len() / size_of::<*const c_char>();
                if count >= spill_cap {
                    set_errno(c_int::from(Errno::TooBig.raw()));
                    return -1;
                }
                // SAFETY: `leased.base()` is page-aligned and holds `spill_cap` pointers.
                unsafe {
                    ptr::copy_nonoverlapping(stack.as_ptr(), leased.base().cast::<*const c_char>(), count);
                    *leased.base().cast::<*const c_char>().add(count) = cur;
                }
                spill = leased;
            }
        } else {
            if count >= spill_cap {
                set_errno(c_int::from(Errno::TooBig.raw()));
                return -1;
            }
            // SAFETY: `count < spill_cap`.
            unsafe {
                *spill.base().cast::<*const c_char>().add(count) = cur;
            }
        }
        if cur.is_null() {
            break;
        }
        count += 1;
        // SAFETY: POSIX `execl*` variadic arguments are `*const c_char` terminated by `NULL`.
        cur = unsafe { args.next_arg::<*const c_char>() };
    }
    let envp = if has_envp {
        // SAFETY: POSIX `execle` passes `envp: *const *const c_char` immediately after `NULL`.
        unsafe { args.next_arg::<*const *const c_char>() }
    } else {
        ptr::null()
    };
    let argv = if spill.base().is_null() {
        stack.as_ptr()
    } else {
        spill.base().cast::<*const c_char>()
    };
    f(argv, envp)
}

pub(crate) unsafe extern "C" fn remap_execl(
    path: *const c_char,
    arg0: *const c_char,
    args: ...
) -> c_int {
    unsafe { collect_execl_args(arg0, args, false, |argv, _| remap_execv(path, argv)) }
}

pub(crate) unsafe extern "C" fn remap_execlp(
    file: *const c_char,
    arg0: *const c_char,
    args: ...
) -> c_int {
    unsafe { collect_execl_args(arg0, args, false, |argv, _| remap_execvp(file, argv)) }
}

pub(crate) unsafe extern "C" fn remap_execle(
    path: *const c_char,
    arg0: *const c_char,
    args: ...
) -> c_int {
    unsafe { collect_execl_args(arg0, args, true, |argv, envp| remap_execve(path, argv, envp)) }
}

pub(crate) extern "C" fn remap_posix_spawn(
    pid: *mut pid_t,
    path: *const c_char,
    file_actions: *const libc_interpose::posix_spawn_file_actions_t,
    attrp: *const libc_interpose::posix_spawnattr_t,
    argv: *const *mut c_char,
    envp: *const *mut c_char,
) -> c_int {
    let mut argv_buf = MallocBuf::EMPTY;
    let mut envp_buf = MallocBuf::EMPTY;
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per `posix_spawn`.
    let new_argv = match unsafe { remap_cstr_list_malloc(argv.cast(), &mut argv_buf) } {
        Ok(v) => v,
        Err(err) => return err.errno(),
    };
    // SAFETY: `envp` is a caller-supplied NULL-terminated C string vector per `posix_spawn`.
    let new_envp = match unsafe { remap_cstr_list_malloc(envp.cast(), &mut envp_buf) } {
        Ok(v) => v,
        Err(err) => return err.errno(),
    };
    // SAFETY: POSIX `posix_spawn` never mutates `argv`/`envp` strings; buffers outlive the call.
    unsafe {
        libc_interpose::posix_spawn(
            pid,
            remap_cstr(path, &mut PathScratch::new()),
            file_actions,
            attrp,
            new_argv.cast::<*mut c_char>(),
            new_envp.cast::<*mut c_char>(),
        )
    }
}

pub(crate) extern "C" fn remap_posix_spawnp(
    pid: *mut pid_t,
    file: *const c_char,
    file_actions: *const libc_interpose::posix_spawn_file_actions_t,
    attrp: *const libc_interpose::posix_spawnattr_t,
    argv: *const *mut c_char,
    envp: *const *mut c_char,
) -> c_int {
    let mut argv_buf = MallocBuf::EMPTY;
    let mut envp_buf = MallocBuf::EMPTY;
    // SAFETY: `argv` is a caller-supplied NULL-terminated C string vector per `posix_spawnp`.
    let new_argv = match unsafe { remap_cstr_list_malloc(argv.cast(), &mut argv_buf) } {
        Ok(v) => v,
        Err(err) => return err.errno(),
    };
    // SAFETY: `envp` is a caller-supplied NULL-terminated C string vector per `posix_spawnp`.
    let new_envp = match unsafe { remap_cstr_list_malloc(envp.cast(), &mut envp_buf) } {
        Ok(v) => v,
        Err(err) => return err.errno(),
    };
    // SAFETY: POSIX `posix_spawnp` never mutates `argv`/`envp` strings; buffers outlive the call.
    unsafe {
        libc_interpose::posix_spawnp(
            pid,
            remap_cstr(file, &mut PathScratch::new()),
            file_actions,
            attrp,
            new_argv.cast::<*mut c_char>(),
            new_envp.cast::<*mut c_char>(),
        )
    }
}

pub(crate) extern "C" fn remap_posix_spawn_file_actions_addopen(
    file_actions: *mut libc_interpose::posix_spawn_file_actions_t,
    fildes: c_int,
    path: *const c_char,
    oflag: c_int,
    mode: mode_t,
) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe {
        libc_interpose::posix_spawn_file_actions_addopen(
            file_actions,
            fildes,
            remap_cstr(path, &mut PathScratch::new()),
            oflag,
            mode,
        )
    }
}

#[cfg(target_os = "macos")]
pub(crate) extern "C" fn remap_posix_spawn_file_actions_addchdir_np(
    file_actions: *mut libc_interpose::posix_spawn_file_actions_t,
    path: *const c_char,
) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub directory, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::posix_spawn_file_actions_addchdir_np(file_actions, remap_cstr(path, &mut PathScratch::new())) }
}

pub(crate) extern "C" fn remap_chdir(path: *const c_char) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub directory, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::chdir(remap_cstr(path, &mut PathScratch::new())) }
}

pub(crate) extern "C" fn remap_opendir(path: *const c_char) -> *mut libc_interpose::DIR {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub directory, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::opendir(remap_cstr(path, &mut PathScratch::new())) }
}

pub(crate) extern "C" fn remap_system(command: *const c_char) -> c_int {
    let mut buf = MallocBuf::EMPTY;
    // SAFETY: `command` is null or a NUL-terminated C string per POSIX `system`.
    let cmd = match unsafe { remap_cmd_cstr_malloc(command, &mut buf) } {
        Ok(c) => c,
        Err(err) => {
            set_errno(err.errno());
            return -1;
        }
    };
    // SAFETY: `cmd` is null or a valid NUL-terminated string live across `system`.
    unsafe { libc_interpose::system(cmd) }
}

pub(crate) extern "C" fn remap_popen(
    command: *const c_char,
    mode: *const c_char,
) -> *mut libc_interpose::FILE {
    let mut buf = MallocBuf::EMPTY;
    // SAFETY: `command` is null or a NUL-terminated C string per POSIX `popen`.
    let cmd = match unsafe { remap_cmd_cstr_malloc(command, &mut buf) } {
        Ok(c) => c,
        Err(err) => {
            set_errno(err.errno());
            return ptr::null_mut();
        }
    };
    // SAFETY: `cmd` and `mode` are valid NUL-terminated C strings live across `popen`.
    unsafe { libc_interpose::popen(cmd, mode) }
}

pub(crate) extern "C" fn remap_stat(path: *const c_char, buf: *mut proc::stat) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::stat(remap_cstr(path, &mut PathScratch::new()), buf) }
}

pub(crate) extern "C" fn remap_lstat(path: *const c_char, buf: *mut proc::stat) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::lstat(remap_cstr(path, &mut PathScratch::new()), buf) }
}

pub(crate) extern "C" fn remap_fstatat(
    dirfd: c_int,
    path: *const c_char,
    buf: *mut proc::stat,
    flags: c_int,
) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::fstatat(dirfd, remap_cstr(path, &mut PathScratch::new()), buf, flags) }
}

#[cfg(target_os = "linux")]
pub(crate) extern "C" fn remap_stat64(path: *const c_char, buf: *mut libc_interpose::stat64) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::stat64(remap_cstr(path, &mut PathScratch::new()), buf) }
}

#[cfg(target_os = "linux")]
pub(crate) extern "C" fn remap_lstat64(path: *const c_char, buf: *mut libc_interpose::stat64) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::lstat64(remap_cstr(path, &mut PathScratch::new()), buf) }
}

#[cfg(target_os = "linux")]
pub(crate) extern "C" fn remap_fstatat64(
    dirfd: c_int,
    path: *const c_char,
    buf: *mut libc_interpose::stat64,
    flags: c_int,
) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::fstatat64(dirfd, remap_cstr(path, &mut PathScratch::new()), buf, flags) }
}

#[cfg(target_os = "linux")]
pub(crate) extern "C" fn remap_statx(
    dirfd: c_int,
    path: *const c_char,
    flags: c_int,
    mask: c_uint,
    buf: *mut libc_interpose::statx,
) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::statx(dirfd, remap_cstr(path, &mut PathScratch::new()), flags, mask, buf) }
}

pub(crate) extern "C" fn remap_access(path: *const c_char, amode: c_int) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::access(remap_cstr(path, &mut PathScratch::new()), amode) }
}

pub(crate) extern "C" fn remap_faccessat(
    dirfd: c_int,
    path: *const c_char,
    amode: c_int,
    flags: c_int,
) -> c_int {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::faccessat(dirfd, remap_cstr(path, &mut PathScratch::new()), amode, flags) }
}

pub(crate) extern "C" fn remap_realpath(
    path: *const c_char,
    resolved: *mut c_char,
) -> *mut c_char {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::realpath(remap_cstr(path, &mut PathScratch::new()), resolved) }
}

pub(crate) extern "C" fn remap_readlink(
    path: *const c_char,
    buf: *mut c_char,
    bufsiz: size_t,
) -> ssize_t {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::readlink(remap_cstr(path, &mut PathScratch::new()), buf, bufsiz) }
}

pub(crate) extern "C" fn remap_readlinkat(
    dirfd: c_int,
    path: *const c_char,
    buf: *mut c_char,
    bufsiz: size_t,
) -> ssize_t {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::readlinkat(dirfd, remap_cstr(path, &mut PathScratch::new()), buf, bufsiz) }
}

pub(crate) extern "C" fn remap_fopen(
    path: *const c_char,
    mode: *const c_char,
) -> *mut libc_interpose::FILE {
    // SAFETY: `remap_cstr` returns `path`, a `'static` stub path, or its scratch's NUL-terminated rewrite, the scratch a temporary of this call's statement.
    unsafe { libc_interpose::fopen(remap_cstr(path, &mut PathScratch::new()), mode) }
}

/// Read a variadic mode exactly when libc will read one. Linux O_TMPFILE
/// includes O_DIRECTORY, whose bit by itself must not consume a vararg.
pub(crate) fn open_needs_mode(oflag: c_int) -> bool {
    #[cfg(target_os = "linux")]
    {
        // Linux UAPI __O_TMPFILE plus the architecture-specific O_DIRECTORY.
        let tmpfile = 0o20000000 | io::OpenFlags::DIRECTORY.bits() as c_int;
        if oflag & tmpfile == tmpfile {
            return true;
        }
    }
    oflag & io::OpenFlags::CREATE.bits() as c_int != 0
}

// Darwin's 16-bit mode_t undergoes C integer promotion. Linux mode_t is unsigned int.
#[cfg(target_os = "macos")]
type OpenModeArg = c_int;
#[cfg(not(target_os = "macos"))]
type OpenModeArg = c_uint;

pub(crate) unsafe extern "C" fn remap_open(
    path: *const c_char,
    oflag: c_int,
    mut args: ...
) -> c_int {
    // Named: the rewritten path lives in it across the `open` below.
    let mut scratch = PathScratch::new();
    // SAFETY: `path` is a caller-supplied C string per POSIX `open`.
    let remapped = unsafe { remap_cstr(path, &mut scratch) };
    if open_needs_mode(oflag) {
        // SAFETY: the flags require a promoted mode argument.
        let mode: OpenModeArg = unsafe { args.next_arg() };
        // SAFETY: `remapped` stays live across C-library `open`.
        unsafe { libc_interpose::open(remapped, oflag, mode) }
    } else {
        // SAFETY: `remapped` stays live across C-library `open`.
        unsafe { libc_interpose::open(remapped, oflag) }
    }
}

pub(crate) unsafe extern "C" fn remap_openat(
    dirfd: c_int,
    path: *const c_char,
    oflag: c_int,
    mut args: ...
) -> c_int {
    // Named: the rewritten path lives in it across the `openat` below.
    let mut scratch = PathScratch::new();
    // SAFETY: `path` is a caller-supplied C string per POSIX `openat`.
    let remapped = unsafe { remap_cstr(path, &mut scratch) };
    if open_needs_mode(oflag) {
        // SAFETY: the flags require a promoted mode argument.
        let mode: OpenModeArg = unsafe { args.next_arg() };
        // SAFETY: `remapped` stays live across C-library `openat`.
        unsafe { libc_interpose::openat(dirfd, remapped, oflag, mode) }
    } else {
        // SAFETY: `remapped` stays live across C-library `openat`.
        unsafe { libc_interpose::openat(dirfd, remapped, oflag) }
    }
}

#[cfg(test)]
mod tests {
    use core::ffi::{CStr, c_char};
    use core::ptr;

    use blaze_own::cap;
    use crate::guarded::guard;

    use super::{
        BinRemapError, MallocBuf, RewriteResult, SCRATCH_SLOTS, SCRATCH_SLOT_BYTES, SlotGuard,
        alloc_scratch_slots, derive_dir_entries, derive_host_root, parse_entries,
        remap_cmd_cstr_malloc_with, remap_cstr_list_with, rewrite_bytes, rewrite_search_path,
    };
    use super::{PATH_BYTES, TOO_LONG_NAME, workspace_rewrite};

    #[test]
    fn exec_spill_pool_is_available_without_binary_entries() {
        let alloc = blaze_own::testing::heap().alloc();
        let slots = super::install_scratch(alloc).expect("workspace spill pool");
        assert!(ptr::eq(slots, super::install_scratch(alloc).expect("same pool")));

        unsafe extern "C" fn collect(first: *const c_char, args: ...) -> super::c_int {
            // SAFETY: the test passes exactly 32 pointers followed by NULL.
            unsafe {
                super::collect_execl_args(first, args, false, |argv, _| {
                    for i in 0..32 {
                        if *argv.add(i) != first {
                            return -2;
                        }
                    }
                    if (*argv.add(32)).is_null() { 32 } else { -3 }
                })
            }
        }
        let a = c"arg".as_ptr();
        // SAFETY: all arguments are live pointers, terminated by a null pointer.
        let count = unsafe {
            collect(
                a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a,
                a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a,
                ptr::null::<c_char>(),
            )
        };
        assert_eq!(count, 32);
    }

    #[test]
    fn sorted_lookups_keep_first_duplicate_and_longest_delimited_match() {
        let alloc = blaze_own::testing::heap().alloc();
        let entries = parse_entries(
            b"/target/debug/bin/z/a\t/first/a\n/target/debug/bin/b/x\t/b/x\n/target/debug/bin/z/a\t/other/a\n/target/debug/bin/z/a+\t/other/a+\n/target/debug/bin/z/0\t/other/0\n",
            alloc,
        ).expect("entries");
        let dirs = derive_dir_entries(entries.as_slice(), &[], alloc);
        assert_eq!(dirs.len(), 2);
        assert_eq!(dirs[1].host.as_slice(), b"/first\0");
        let exact = super::exact_entry(entries.as_slice(), b"/target/debug/bin/z/a").expect("first");
        assert_eq!(exact.host.as_slice(), b"/first/a\0");
        let longest = super::embedded_entry(entries.as_slice(), b"/target/debug/bin/z/a+ --flag").expect("longest");
        assert_eq!(longest.host.as_slice(), b"/other/a+\0");
        assert!(super::embedded_entry(entries.as_slice(), b"/target/debug/bin/z/ab").is_none());
    }

    #[test]
    fn mode_vararg_matches_libc_flags() {
        use super::{c_int, io::OpenFlags, open_needs_mode};
        assert!(open_needs_mode(OpenFlags::CREATE.bits() as c_int));
        let directory = OpenFlags::DIRECTORY.bits() as c_int;
        assert!(!open_needs_mode(directory));
        #[cfg(target_os = "linux")]
        {
            assert!(!open_needs_mode(0o20000000));
            assert!(open_needs_mode(0o20000000 | directory | OpenFlags::READ_WRITE.bits() as c_int));
        }
    }

    #[test]
    fn spawn_scratch_is_initialized_before_forming_typed_slices() {
        assert!(matches!(MallocBuf::alloc(isize::MAX as usize + 1), Err(super::RemapErr::TooBig)));
        let buf = MallocBuf::alloc(32).expect("small spawn buffer");
        // SAFETY: the allocation owns 32 initialized bytes until buf drops.
        assert_eq!(unsafe { core::slice::from_raw_parts(buf.base(), 32) }, &[0; 32]);
    }

    /// The rewritten path, up to its NUL, in `out`.
    fn rewritten<'o>(input: &[u8], host: &[u8], out: &'o mut [u8; PATH_BYTES]) -> Option<&'o [u8]> {
        out.fill(0xAA);
        workspace_rewrite(input, host, out)?;
        let end = out.iter().position(|&b| b == 0).expect("a NUL ends the rewrite");
        Some(&out[..end])
    }

    /// D96 (3) on macOS: a test's `env!("CARGO_MANIFEST_DIR")` (`/workspace/<dir>`) and every
    /// path beneath it name the checkout's folder; a path that only starts with the same bytes
    /// (`/workspacex`) or lies elsewhere is not touched; a rewrite past `PATH_MAX` is one name
    /// longer than `NAME_MAX`, so the call fails `ENAMETOOLONG` as the host path would, never
    /// another path. Remove the boundary check in `workspace_rewrite` and the `/workspacex` row
    /// fails; remove the length check and the long row overruns into a wrong path.
    #[test]
    fn workspace_paths_name_the_checkout_and_nothing_else() {
        let host = b"/Volumes/Projects/blaze";
        let out = &mut [0u8; PATH_BYTES];
        assert_eq!(rewritten(b"/workspace", host, out), Some(&b"/Volumes/Projects/blaze"[..]));
        assert_eq!(rewritten(b"/workspace/", host, out), Some(&b"/Volumes/Projects/blaze/"[..]));
        assert_eq!(
            rewritten(b"/workspace/crates/blaze-std/src/tests/reach.rs", host, out),
            Some(&b"/Volumes/Projects/blaze/crates/blaze-std/src/tests/reach.rs"[..])
        );
        assert_eq!(rewritten(b"/workspacex/a", host, out), None, "a longer first component is another folder");
        assert_eq!(rewritten(b"/target/debug/bin/app/cli", host, out), None);
        assert_eq!(rewritten(b"/tmp/workspace/a", host, out), None, "only a path that starts at the guest root");
        assert_eq!(rewritten(b"/workspace", b"", out), Some(&b"/"[..]), "a checkout at the root");
        let mut long = [b'a'; PATH_BYTES];
        long[..b"/workspace/".len()].copy_from_slice(b"/workspace/");
        let refused = rewritten(&long, host, out).expect("under the guest root");
        assert_eq!(refused.len(), 1 + TOO_LONG_NAME);
        assert!(refused.starts_with(b"/x") && refused.iter().skip(1).all(|&b| b == b'x'));
    }

    #[test]
    fn parse_valid_and_rejects_malformed() {
        let alloc = blaze_own::testing::heap().alloc();
        let ok = parse_entries(b"/target/debug/bin/app/cli\t/tmp/stub/cli\n\n/target/debug/bin/app/srv\t/tmp/stub/srv\n", alloc)
            .expect("valid entries");
        assert_eq!(ok.len(), 2);
        assert_eq!(ok[0].guest.get().0.as_slice(), b"/target/debug/bin/app/cli");
        assert_eq!(ok[0].host.get().0.as_slice(), b"/tmp/stub/cli\0");
        assert_eq!(parse_entries(b"no-tab", alloc).err(), Some(BinRemapError::MalformedLine));
        assert_eq!(parse_entries(b"/usr/bin/foo\t/tmp/foo", alloc).err(), Some(BinRemapError::BadGuestPrefix));
        assert_eq!(parse_entries(b"/target/debug/bin/a/b\t/tmp/a\0b", alloc).err(), Some(BinRemapError::NulByte));
    }

    #[test]
    fn rewrite_bytes_and_search_path_handle_all_cases() {
        let alloc = blaze_own::testing::heap().alloc();
        let entries = parse_entries(
            b"/target/debug/bin/app/cli\t/tmp/bzb-0123-r0-0/app/cli\n/target/debug/bin/app/cli-v2\t/tmp/bzb-0123-r0-0/app/cli-v2\n",
            alloc,
        )
        .expect("entries");
        let host_root = derive_host_root(entries.as_slice(), alloc);
        assert_eq!(host_root.as_slice(), b"/tmp/bzb-0123-r0-0");

        let mut scratch = [0u8; 256];
        let mut cursor = 0usize;

        assert!(matches!(
            rewrite_bytes(b"--flag=value", entries.as_slice(), &mut scratch, &mut cursor),
            Ok(RewriteResult::Unchanged)
        ));
        assert_eq!(cursor, 0);

        let Ok(RewriteResult::Exact(ptr)) =
            rewrite_bytes(b"/target/debug/bin/app/cli", entries.as_slice(), &mut scratch, &mut cursor)
        else {
            panic!("expected exact match");
        };
        assert_eq!(unsafe { CStr::from_ptr(ptr) }.to_bytes(), b"/tmp/bzb-0123-r0-0/app/cli");

        let Ok(RewriteResult::Rewritten { start, end }) = rewrite_bytes(
            b"\"/target/debug/bin/app/cli\" && /target/debug/bin/app/cli-v2 --ok",
            entries.as_slice(),
            &mut scratch,
            &mut cursor,
        ) else {
            panic!("expected rewritten shell command");
        };
        assert_eq!(
            &scratch[start..end - 1],
            b"\"/tmp/bzb-0123-r0-0/app/cli\" && /tmp/bzb-0123-r0-0/app/cli-v2 --ok"
        );

        assert!(matches!(
            rewrite_bytes(b"/target/debug/bin/app/cli2", entries.as_slice(), &mut scratch, &mut cursor),
            Ok(RewriteResult::Unchanged)
        ));
        // Leading boundary must be enforced: path suffixes must NOT be rewritten.
        assert!(matches!(
            rewrite_bytes(b"prefix/target/debug/bin/app/cli", entries.as_slice(), &mut scratch, &mut cursor),
            Ok(RewriteResult::Unchanged)
        ));
        assert!(matches!(
            rewrite_bytes(b"./target/debug/bin/app/cli", entries.as_slice(), &mut scratch, &mut cursor),
            Ok(RewriteResult::Unchanged)
        ));
        // Valid leading delimiters (`=`, space) still rewrite only the delimited occurrence.
        let Ok(RewriteResult::Rewritten { start, end }) = rewrite_bytes(
            b"prefix/target/debug/bin/app/cli BIN=/target/debug/bin/app/cli",
            entries.as_slice(),
            &mut scratch,
            &mut cursor,
        ) else {
            panic!("expected delimited occurrence to rewrite");
        };
        assert_eq!(
            &scratch[start..end - 1],
            b"prefix/target/debug/bin/app/cli BIN=/tmp/bzb-0123-r0-0/app/cli"
        );

        let dirs = derive_dir_entries(entries.as_slice(), host_root.as_slice(), alloc);
        assert_eq!(dirs.len(), 2);
        assert_eq!(dirs[0].guest.get().0.as_slice(), b"/target/debug/bin");
        assert_eq!(dirs[0].host.get().0.as_slice(), b"/tmp/bzb-0123-r0-0\0");
        assert_eq!(dirs[1].guest.get().0.as_slice(), b"/target/debug/bin/app");
        assert_eq!(dirs[1].host.get().0.as_slice(), b"/tmp/bzb-0123-r0-0/app\0");

        let mut sp_buf = [0u8; 256];
        let sp_len = rewrite_search_path(
            b"/usr/bin:/target/debug/bin/app:/target/debug/bin:/bin",
            host_root.as_slice(),
            &mut sp_buf,
        )
        .expect("rewrite search_path")
        .expect("changed");
        assert_eq!(
            &sp_buf[..sp_len - 1],
            b"/usr/bin:/tmp/bzb-0123-r0-0/app:/tmp/bzb-0123-r0-0:/bin"
        );
    }

    #[test]
    fn remap_cstr_list_uses_preallocated_async_signal_safe_pool_for_large_vectors() {
        let alloc = blaze_own::testing::heap().alloc();
        let entries = parse_entries(
            b"/target/debug/bin/app/cli\t/tmp/bzb-0123-r0-0/app/cli\n",
            alloc,
        )
        .expect("entries");
        let slots = alloc_scratch_slots().expect("pre-allocated scratch pool");

        let plain = c"arg".as_ptr();
        let exact = c"/target/debug/bin/app/cli".as_ptr();
        let embedded = c"RUN=/target/debug/bin/app/cli --flag".as_ptr();
        let mut raw = guard(with alloc = alloc { cap::Vec::with_capacity(402) }, alloc);
        for i in 0..400usize {
            if i == 300 {
                with alloc = alloc { raw.get_mut().0.push(exact); }
            } else if i == 350 {
                with alloc = alloc { raw.get_mut().0.push(embedded); }
            } else {
                with alloc = alloc { raw.get_mut().0.push(plain); }
            }
        }
        with alloc = alloc { raw.get_mut().0.push(ptr::null()); }

        {
            let mut guard = SlotGuard::EMPTY;
            let out = unsafe { remap_cstr_list_with(raw.get().0.as_ptr(), entries.as_slice(), &slots, &mut guard) }
                .expect("400-element argv must succeed from pre-allocated pool");
            assert!(!guard.base().is_null());
            assert_eq!(unsafe { CStr::from_ptr(*out.add(0)) }.to_bytes(), b"arg");
            assert_eq!(unsafe { CStr::from_ptr(*out.add(300)) }.to_bytes(), b"/tmp/bzb-0123-r0-0/app/cli");
            assert_eq!(
                unsafe { CStr::from_ptr(*out.add(350)) }.to_bytes(),
                b"RUN=/tmp/bzb-0123-r0-0/app/cli --flag"
            );
            assert_eq!(unsafe { CStr::from_ptr(*out.add(399)) }.to_bytes(), b"arg");
            assert!(unsafe { *out.add(400) }.is_null());
        }
        // Dropping `guard` returns the slot so all slots are free again.
        assert!(!slots[0].in_use.load(core::sync::atomic::Ordering::Acquire));

        let unchanged_raw = [plain, plain, ptr::null()];
        let mut unused_guard = SlotGuard::EMPTY;
        let same = unsafe { remap_cstr_list_with(unchanged_raw.as_ptr(), entries.as_slice(), &slots, &mut unused_guard) }
            .expect("unchanged vector succeeds");
        assert_eq!(same, unchanged_raw.as_ptr());
        assert!(unused_guard.base().is_null());

        // Clean up the test's temporary pool mapping.
        if let Some(base) = core::ptr::NonNull::new(slots[0].base) {
            // SAFETY: `slots[0].base` came from `alloc_scratch_slots` above and is unmapped once here.
            let _ = unsafe { blaze_sys::posix::io::munmap(base, SCRATCH_SLOTS * SCRATCH_SLOT_BYTES) };
        }
    }

    #[test]
    fn remap_cmd_cstr_malloc_has_no_concurrency_cap() {
        let threads = SCRATCH_SLOTS + 8;
        let barrier = std::sync::Barrier::new(threads);
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| {
                    let alloc = blaze_own::testing::heap().alloc();
                    let entries = parse_entries(
                        b"/target/debug/bin/app/cli\t/tmp/bzb-0123-r0-0/app/cli\n",
                        alloc,
                    )
                    .expect("entries");
                    let mut buf = MallocBuf::EMPTY;
                    let cmd = c"\"/target/debug/bin/app/cli\" --concurrent";
                    let out = unsafe { remap_cmd_cstr_malloc_with(cmd.as_ptr(), entries.as_slice(), &mut buf) }
                        .expect("concurrent remapped system() command must never hit a process-wide slot cap");
                    assert!(!buf.base().is_null());
                    // Hold all `SCRATCH_SLOTS + 8` buffers alive simultaneously across the barrier.
                    barrier.wait();
                    assert_eq!(
                        unsafe { CStr::from_ptr(out) }.to_bytes(),
                        b"\"/tmp/bzb-0123-r0-0/app/cli\" --concurrent"
                    );
                });
            }
        });
    }
}
