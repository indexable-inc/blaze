//! The kernel's virtual memory: reserve address space, commit pages of it, give pages back,
//! release it. Linux and macOS through `mmap`/`mprotect`/`madvise`, Windows through
//! `VirtualAlloc`/`VirtualFree`. Every other function of the crate reaches the kernel through
//! these. Targets without a blaze-sys mapping backend (including other Unix targets)
//! take each reservation whole from the global allocator.
//!
//! A reservation costs address space and a mapping, no memory. On Linux and macOS it is readable
//! and writable from the start (`MAP_NORESERVE`, so nothing is charged before a page is touched),
//! and committing never calls `mprotect`: on Linux it prefaults large growths
//! (`MADV_POPULATE_WRITE`), and on macOS fresh growth needs no syscall at all (previously purged
//! ranges below `purged_hwm` issue `MADV_FREE_REUSE`). Windows uses `PAGE_NOACCESS` and
//! `MEM_RESERVE`, where committing makes a prefix readable and writable and
//! charges it to the commit limit. Every `mprotect`, `munmap` and `MAP_FIXED` takes the kernel's
//! map lock for writing: on 2026-11-05 a cold `blaze check` on 64-core Linux spent 99.7% of its
//! CPU in the fault handler behind those writers (each `madvise` and `mmap` taking 4 to 5 s),
//! every worker's first touch of the node column falling back to the lock its growth's `mprotect`
//! held. A populate and a decommit (`MADV_DONTNEED`) take Linux's `mmap_lock` for reading only,
//! and macOS's `MADV_FREE_REUSABLE` / `MADV_FREE_REUSE` drop and reclaim `phys_footprint` without
//! splitting VMAs. Every Unix reservation is aligned to [`HUGE_PAGE`](crate::HUGE_PAGE). On Linux
//! one made of transparent huge pages is advised `MADV_HUGEPAGE`, so the kernel backs each 2 MB
//! of it committed whole with one huge page; one made of the reserved pool commits its huge pages
//! with `MAP_HUGETLB` ([`commit_reserved`]). macOS has no huge pages for anonymous memory on
//! arm64, and Windows' large pages must be committed whole at reservation (`MEM_LARGE_PAGES`),
//! which commit-on-growth cannot do, so there a reservation is made of base pages
//! ([`crate::huge`]).
//!
//! A reservation can prefer a NUMA node for its pages ([`reserve_on`], [`bind`]): Linux's
//! `mbind`, Windows' `VirtualAllocExNuma` at reservation; macOS has one memory node.

use core::{ptr::NonNull, sync::atomic};

// Every kernel call's refusal here is a typed `OsError` over blaze-sys's codes, `MemError`'s
// OS cause.
use crate::error::OsError;
#[cfg(target_os = "linux")]
use crate::error::HugetlbStep;
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
use crate::error::SYSTEM;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::error::SysCode;

/// What a kernel call of this module gives: the value, or the typed refusal.
type OsResult<T> = Result<T, OsError>;

/// Windows' code of the last refused call (`GetLastError`), as the refusal of `call`.
#[cfg(windows)]
#[cold]
fn last_error(call: &'static str) -> OsError {
    // SAFETY: `GetLastError` reads the calling thread's last error; it takes nothing.
    let code = unsafe { blaze_sys::windows::foundation::GetLastError() };
    OsError::Call { call, code }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
use crate::syscalls::{Kind, timed};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use blaze_sys::posix::io::{Advice, MapFlags, Prot, madvise, mmap_anonymous, mprotect, munmap};

/// Alignment of every reservation: a huge page on Unix (so a huge region starts on one);
/// Windows' allocation granularity, which `VirtualAlloc` always gives.
#[cfg(unix)]
pub(crate) const RESERVE_ALIGN: usize = crate::HUGE_PAGE;
#[cfg(not(unix))]
pub(crate) const RESERVE_ALIGN: usize = 64 << 10;

static PAGE: atomic::AtomicUsize = atomic::AtomicUsize::new(0);

/// Why the page size could not be read: on Unix the process's facts' error
/// (`blaze_sys::facts::AuxError`, naming the source: `prctl(PR_GET_AUXV)`, `/proc/self/auxv`
/// or `sysconf`); elsewhere it is a constant and cannot fail.
#[cfg(unix)]
pub(crate) type PageSizeError = blaze_sys::facts::AuxError;
#[cfg(not(unix))]
pub(crate) type PageSizeError = core::convert::Infallible;

/// The base page size, read once and kept. A page size that cannot be read stops here with
/// the reason (rule no-fallback: a guessed 4096 is wrong on Apple silicon's 16 KiB pages and
/// on 16 or 64 KiB arm64 Linux kernels, and every region would commit and purge in it).
/// [`try_page_size`] is the form that returns the error.
pub(crate) fn page_size() -> usize {
    match try_page_size() {
        Ok(page) => page,
        Err(why) => panic!("blaze-mem (os.rs page_size): the page size could not be read: {why}"),
    }
}

/// The base page size, read once and kept, or why it could not be read. Nothing is kept on a
/// failure, and nothing else is tried.
pub(crate) fn try_page_size() -> Result<usize, PageSizeError> {
    let page = PAGE.load(atomic::Ordering::Relaxed);
    if page != 0 {
        return Ok(page);
    }
    let page = query_page_size()?;
    // Reservation bases and both ends of a huge page must also be host-page
    // aligned. This bound also makes the two-page eviction probe representable.
    #[cfg(unix)]
    if !page.is_power_of_two() || page > RESERVE_ALIGN {
        return Err(PageSizeError::Invalid { field: "page_size" });
    }
    PAGE.store(page, atomic::Ordering::Relaxed);
    Ok(page)
}

/// Linux: `AT_PAGESZ` of the process's auxiliary vector (`blaze_sys::facts::Aux`, checked a
/// power of two), from the source the kernel's own answer selects, as
/// `Aux::for_top_level(KernelFacts::get_auxv)` does: one zero-length `prctl(PR_GET_AUXV)` (the
/// probe `KernelFacts::get_auxv` makes) answers a size on 6.4 and later, and the vector is
/// then copied by `Aux::from_prctl`; `EINVAL` (a kernel before 6.4: the option is unknown)
/// selects `Aux::from_proc`; any other refusal is the error. A selection by the kernel's
/// fact before any read, not a second try after a failed one.
///
/// to remove: the end state is the driver's `Aux` handed to blaze-mem at its entry (facts.rs:
/// "no function looks any of them up"); blaze-mem has no entry that takes one yet.
#[cfg(target_os = "linux")]
fn query_page_size() -> Result<usize, PageSizeError> {
    use blaze_sys::facts::{Aux, AuxError};
    let aux = match blaze_sys::linux::auxv::prctl_get_auxv(&mut []) {
        Ok(_) => Aux::from_prctl(),
        Err(blaze_sys::Errno::Inval) => Aux::from_proc(),
        Err(errno) => Err(AuxError::Prctl(errno)),
    }?;
    Ok(aux.page_size())
}

/// macOS: `sysconf(_SC_PAGESIZE)` through `blaze_sys::facts::Aux::from_system` (libSystem,
/// checked a power of two).
#[cfg(target_os = "macos")]
fn query_page_size() -> Result<usize, PageSizeError> {
    blaze_sys::facts::Aux::from_system().map(|aux| aux.page_size())
}

// Other Unix ABIs have different sysconf selectors. Ask for the size directly
// and apply the same alignment checks as on Linux and macOS.
#[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
fn query_page_size() -> Result<usize, PageSizeError> {
    unsafe extern "C" {
        fn getpagesize() -> core::ffi::c_int;
    }
    // SAFETY: getpagesize takes no arguments and reads process configuration.
    usize::try_from(unsafe { getpagesize() })
        .map_err(|_negative| PageSizeError::Invalid { field: "page_size" })
}

/// Windows' page is 4 KB on every architecture it runs blaze on (x86-64, arm64); without
/// virtual memory (wasm32) it is only the unit regions commit in.
#[cfg(not(unix))]
fn query_page_size() -> Result<usize, PageSizeError> {
    Ok(4096)
}

/// A kernel reservation returned by [`reserve`], [`reserve_sparse`] or [`reserve_on`].
///
/// On Unix, aligning `base` to [`RESERVE_ALIGN`] over-reserves by `RESERVE_ALIGN` bytes of
/// untouched virtual address space (zero physical pages) and keeps the raw mapping
/// `(raw_base, raw_len)` so [`release`] unmaps it in a single `munmap` instead of trimming the
/// head and tail with two extra `munmap` syscalls (which on Linux also take the process's
/// `mmap_lock` for writing and trigger cross-core TLB shootdowns).
pub(crate) struct Reservation {
    /// The aligned usable start of the reservation.
    pub(crate) base: NonNull<u8>,
    /// The raw mapping start to pass to [`release`].
    raw_base: NonNull<u8>,
    /// The raw mapping length to pass to [`release`].
    raw_len: usize,
}

impl Drop for Reservation {
    fn drop(&mut self) {
        // SAFETY: only this module creates the unique owner of the raw mapping.
        // Its users retire all accesses before dropping it.
        unsafe { release(self) };
    }
}

impl Reservation {
    #[inline]
    fn exact(base: NonNull<u8>, len: usize) -> Reservation {
        Reservation { base, raw_base: base, raw_len: len }
    }
}

/// Reserves `bytes` (a multiple of [`page_size`]) of address space, aligned to
/// [`RESERVE_ALIGN`], none of it committed. With `huge`, the kernel is asked to back it with
/// transparent huge pages where it can.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn reserve(bytes: usize, huge: bool) -> OsResult<Reservation> {
    reserve_with(bytes, huge, Prot::READ | Prot::WRITE)
}

/// Whether a reservation is readable and writable from the start, so a commit issues no `mprotect`
/// and (on Linux) may come after the length that covers it is published: Linux and macOS.
pub(crate) const RESERVATION_WRITABLE: bool = cfg!(any(target_os = "linux", target_os = "macos"));

/// Reserves `bytes` (a multiple of [`page_size`]) of address space, aligned to
/// [`RESERVE_ALIGN`], readable and writable from the start and reading zeros: a sparse table's
/// (a page directory's), of which only the entries written ever cost memory. Linux and macOS
/// back a page on first touch and charge nothing before (`MAP_NORESERVE`); Linux is told not
/// to make it of transparent huge pages, which would turn the first entry written into 2 MiB
/// resident. Windows can make a range accessible only by committing it, so there it is
/// committed whole and charged ([`crate::Region::reserve_sparse`] counts it so); without
/// virtual memory it is [`reserve`], which reads zeros already.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn reserve_sparse(bytes: usize) -> OsResult<Reservation> {
    // Base pages, advised so by `reserve_with` (`advise_pages`).
    reserve_with(bytes, false, Prot::READ | Prot::WRITE)
}

#[cfg(windows)]
pub(crate) fn reserve_sparse(bytes: usize) -> OsResult<Reservation> {
    use blaze_sys::windows::memory::{MEM_COMMIT, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc};
    if bytes == 0 || bytes > (usize::MAX >> 1) {
        return Err(OsError::Overflow { bytes });
    }
    // SAFETY: a fresh reservation at an address the kernel picks, committed whole.
    let base =
        unsafe { VirtualAlloc(core::ptr::null(), bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE) };
    NonNull::new(base.cast::<u8>())
        .map(|base| Reservation::exact(base, bytes))
        .ok_or_else(|| last_error("VirtualAlloc"))
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) fn reserve_sparse(bytes: usize) -> OsResult<Reservation> {
    reserve(bytes, false)
}

/// [`reserve`] with the pages' protection `prot`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn reserve_with(bytes: usize, huge: bool, prot: Prot) -> OsResult<Reservation> {
    // Every offset into the raw mapping, including its alignment padding, must fit isize.
    let padded = bytes.checked_add(RESERVE_ALIGN).ok_or(OsError::Overflow { bytes })?;
    if bytes == 0 || padded > (usize::MAX >> 1) {
        return Err(OsError::Overflow { bytes });
    }
    // Own the mapping before the trailing timing hook or subsequent advice can unwind.
    let mut res = timed(Kind::Reserve, || {
        // SAFETY: the kernel picks a fresh range, disjoint from existing mappings.
        unsafe { mmap_anonymous(None, padded, prot, MapFlags::NO_RESERVE) }
            .map(|base| Reservation::exact(base, padded))
    })
    .map_err(|code| refused_reservation(padded, prot, code))?;
    let raw = res.raw_base.as_ptr();
    let padding = crate::align::padding_for(raw.addr(), RESERVE_ALIGN);
    res.base = NonNull::new(raw.wrapping_add(padding)).ok_or(OsError::Overflow { bytes })?;
    #[cfg(target_os = "linux")]
    {
        let base = res.base;
        let promote = huge && bytes > crate::HUGE_PAGE;
        advise_pages(base, bytes, promote);
        if promote && prot != Prot::NONE {
            // A writable reservation advised huge pages whole would make its first touch a
            // 2 MiB page, so a small huge region would cost a huge page: its first huge page's
            // worth stays base pages until it grows past it ([`promote_first`]).
            advise_pages(base, crate::HUGE_PAGE, false);
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = huge;
    Ok(res)
}

/// A refused reservation, named: on Linux a writable one is charged to the commit limit at once
/// when the system ignores `MAP_NORESERVE` (`vm.overcommit_memory = 2`), which a reservation of
/// tens of GiB passes.
// to remove: callers pass HostMemory (bstd move): this reads the overcommit mode here.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[cold]
fn refused_reservation(bytes: usize, prot: Prot, code: SysCode) -> OsError {
    refused_reservation_in(bytes, prot, code, overcommit_here())
}

/// As [`refused_reservation`], worded with the host's `overcommit` mode given (a
/// [`HostMemory`](crate::HostMemory) fact read at boot).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[cold]
fn refused_reservation_in(
    bytes: usize,
    prot: Prot,
    code: SysCode,
    overcommit: crate::host::Overcommit,
) -> OsError {
    if !(cfg!(target_os = "linux") && prot != Prot::NONE && code == blaze_sys::Errno::NoMem) {
        return OsError::Call { call: "mmap", code };
    }
    OsError::Overcommit { bytes, code, mode: overcommit }
}

/// The host's memory facts as read here, with the process's `huge_pages` choice: the overcommit
/// mode, the transparent huge page setting and the 2 MiB pool's size.
// to remove: callers pass HostMemory (bstd move): blaze-core reads these files at boot.
pub(crate) fn host_memory_here(huge_pages: crate::host::HugeChoice) -> crate::HostMemory {
    crate::HostMemory {
        huge_pages,
        overcommit: overcommit_here(),
        thp: thp_here(),
        huge_pool_2m: pool_here(),
    }
}

/// Validate procfs and sysfs path literals in their constant initializers.
#[cfg(target_os = "linux")]
pub(crate) const fn setting_path(bytes: &'static [u8]) -> &'static core::ffi::CStr {
    match core::ffi::CStr::from_bytes_with_nul(bytes) {
        Ok(path) => path,
        Err(_) => panic!("kernel setting path must have one trailing NUL"),
    }
}

/// `vm.overcommit_memory`, read here; [`Overcommit::Unread`](crate::host::Overcommit::Unread)
/// when the file cannot be read or parsed.
// to remove: callers pass HostMemory (bstd move).
#[cfg(target_os = "linux")]
fn overcommit_here() -> crate::host::Overcommit {
    const PATH: &core::ffi::CStr = setting_path(b"/proc/sys/vm/overcommit_memory\0");
    let mut buffer = [0u8; SETTING_BYTES];
    read_setting(PATH, &mut buffer)
        .and_then(crate::host::Overcommit::parse)
        .unwrap_or(crate::host::Overcommit::Unread)
}

/// The most bytes of a kernel setting file [`read_setting`] reads: each is a
/// number or one line of bracketed names (`always [madvise] never`), well under it.
#[cfg(target_os = "linux")]
pub(crate) const SETTING_BYTES: usize = 128;

/// The text of the small kernel file at `path` (procfs, sysfs), read into `buffer` through
/// blaze-sys. Require EOF before the buffer fills so a partial number or mode list
/// cannot be mistaken for the complete setting. Unreadable settings return `None`.
// to remove: callers pass HostMemory (bstd move): blaze-core reads these files through its
// `Dir` at boot.
#[cfg(target_os = "linux")]
pub(crate) fn read_setting<'b>(path: &core::ffi::CStr, buffer: &'b mut [u8; SETTING_BYTES]) -> Option<&'b str> {
    use blaze_sys::posix::io::{OpenFlags, open, read};
    // The descriptor closes when `file` drops.
    let file = open(blaze_sys::Path::new(path), OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0).ok()?;
    let mut len = 0;
    while len < buffer.len() {
        match read(file.fd(), buffer.get_mut(len..)?) {
            Ok(0) => return core::str::from_utf8(buffer.get(..len)?).ok(),
            Ok(n) => len = len.checked_add(n)?,
            Err(blaze_sys::Errno::Intr) => {}
            Err(_) => return None,
        }
    }
    None
}

#[cfg(not(target_os = "linux"))]
fn overcommit_here() -> crate::host::Overcommit {
    crate::host::Overcommit::Unread
}

/// The transparent huge page setting, read here; [`ThpSetting::Missing`](crate::host::ThpSetting::Missing)
/// when the file cannot be read or marks no setting.
// to remove: callers pass HostMemory (bstd move).
#[cfg(target_os = "linux")]
fn thp_here() -> crate::host::ThpSetting {
    const PATH: &core::ffi::CStr = setting_path(b"/sys/kernel/mm/transparent_hugepage/enabled\0");
    let mut buffer = [0u8; SETTING_BYTES];
    read_setting(PATH, &mut buffer)
        .and_then(crate::host::ThpSetting::parse)
        .unwrap_or(crate::host::ThpSetting::Missing)
}

#[cfg(not(target_os = "linux"))]
fn thp_here() -> crate::host::ThpSetting {
    crate::host::ThpSetting::Missing
}

/// The 2 MiB hugetlb pool's size in pages, read here; `None` when unreadable.
// to remove: callers pass HostMemory (bstd move).
#[cfg(target_os = "linux")]
fn pool_here() -> Option<u64> {
    let mut buffer = [0u8; SETTING_BYTES];
    read_setting(POOL, &mut buffer).and_then(crate::host::parse_pool)
}

#[cfg(not(target_os = "linux"))]
fn pool_here() -> Option<u64> {
    None
}

/// Tells Linux which pages `[ptr, ptr + bytes)` is made of: with `huge`, transparent huge
/// pages (`MADV_HUGEPAGE`); without, base pages only (`MADV_NOHUGEPAGE`), whatever the host's
/// `transparent_hugepage/enabled` says. A base-page region is touched sparsely (a table's
/// first entries, a stack's top, a bump arena's head), and under `always` the kernel would
/// back each first touch with 2 MiB, and khugepaged would collapse any 2 MiB with one page in
/// it (`max_ptes_none` is 511 by default): an ix VM's daemon reached 60 GiB that way, against
/// 25 GiB under `madvise`. Advice only: a kernel without transparent huge pages says EINVAL,
/// and has the base pages asked for.
///
/// A fresh mapping over part of a range (a hugetlb range's `MAP_FIXED`) loses the advice, so
/// each such mapping is advised again.
#[cfg(target_os = "linux")]
fn advise_pages(ptr: NonNull<u8>, bytes: usize, huge: bool) {
    let advice = if huge { Advice::HugePage } else { Advice::NoHugePage };
    // SAFETY: both huge-page hints preserve all bytes and permissions, even
    // when the kernel refuses the hint. Neither discards the caller's data.
    if let Err(_errno) = timed(Kind::Advise, || unsafe { madvise(ptr, bytes, advice) }) {
        // The mapping remains usable under the host's default page policy.
    }
}

/// Keeps `[ptr, ptr + bytes)`, a mapping its caller made outside a region (a fiber's stack),
/// on base pages whatever the host's transparent huge page setting: see [`advise_pages`].
/// Nothing elsewhere.
///
/// # Safety
///
/// The range is a live mapping the caller owns.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn keep_base_pages(ptr: NonNull<u8>, bytes: usize) {
    advise_pages(ptr, bytes, false);
}

/// # Safety
///
/// The caller owns the live mapping.
#[cfg(not(target_os = "linux"))]
pub(crate) unsafe fn keep_base_pages(_ptr: NonNull<u8>, _bytes: usize) {}

/// What the process tells Linux about transparent huge pages in memory nothing advised (the
/// global allocator's when it is not on huge pages, thread stacks, libc's own mappings),
/// given the pages its huge regions are made of ([`crate::huge::Thp`]).
///
/// - `Pages::Transparent`: only advised memory gets them, as under the
///   host setting `madvise` (`PR_SET_THP_DISABLE` with `PR_THP_DISABLE_EXCEPT_ADVISED`, Linux
///   6.18). An older kernel refuses the flag; then every region of ours is still advised one
///   by one ([`advise_pages`]) and the rest follows the host, which [`Thp::Unavailable`]
///   says in the memory profile.
/// - `Pages::Base` and `Pages::Reserved` (hugetlb, which this does not touch): none at all
///   (`PR_SET_THP_DISABLE`, Linux 3.15).
///
/// Linux keeps the setting across `fork` and `execve`, so a child process (rustc, the linker)
/// runs under it too.
///
/// [`Thp::Unavailable`]: crate::huge::Thp::Unavailable
#[cfg(target_os = "linux")]
pub(crate) fn opt_out_unadvised(pages: crate::huge::Pages) -> crate::huge::Thp {
    use blaze_sys::linux::{Prctl, prctl};

    use crate::huge::{Pages, Thp};
    let (request, then) = match pages {
        // `PR_THP_DISABLE_EXCEPT_ADVISED` (Linux 6.18).
        Pages::Transparent => (Prctl::ThpDisableExceptAdvised, Thp::AdvisedOnly),
        Pages::Base | Pages::Reserved => (Prctl::ThpDisable(true), Thp::Off),
    };
    match prctl(request) {
        Ok(()) => then,
        Err(_) => Thp::Unavailable,
    }
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn opt_out_unadvised(_pages: crate::huge::Pages) -> crate::huge::Thp {
    crate::huge::Thp::NotLinux
}

#[cfg(windows)]
pub(crate) fn reserve(bytes: usize, _huge: bool) -> OsResult<Reservation> {
    use blaze_sys::windows::memory::{MEM_RESERVE, PAGE_NOACCESS, VirtualAlloc};
    if bytes == 0 || bytes > (usize::MAX >> 1) {
        return Err(OsError::Overflow { bytes });
    }
    // SAFETY: a fresh reservation at an address the kernel picks.
    let base = unsafe { VirtualAlloc(core::ptr::null(), bytes, MEM_RESERVE, PAGE_NOACCESS) };
    NonNull::new(base.cast::<u8>())
        .map(|base| Reservation::exact(base, bytes))
        .ok_or_else(|| last_error("VirtualAlloc"))
}

/// Without virtual memory (wasm32's linear memory only grows at its end) a
/// reservation is the whole range taken at once, zeroed, from the global allocator: it never
/// moves, as on the kernels, but costs its full size from the start.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) fn reserve(bytes: usize, _huge: bool) -> OsResult<Reservation> {
    let layout = whole(bytes)?;
    // SAFETY: `layout` has a nonzero size (`whole` refuses zero).
    let base = unsafe { std::alloc::alloc_zeroed(layout) };
    NonNull::new(base)
        .map(|base| Reservation::exact(base, bytes))
        .ok_or(OsError::WholeRefused { bytes })
}

/// As [`reserve`], with the pages the range is backed by preferred on NUMA node `node`.
///
/// Linux binds the fresh reservation (`mbind`, `MPOL_PREFERRED`) before any page of it exists,
/// so every page is made on `node` while it has room. Windows takes the node when the range is
/// reserved (`VirtualAllocExNuma`) and makes its pages there as they are first touched. macOS
/// has no placement call and one memory node on every Mac blaze runs on (Apple silicon's unified
/// memory, single-socket Intel), so node 0 is a plain reservation and any other is an error;
/// likewise without virtual memory.
#[cfg(target_os = "linux")]
pub(crate) fn reserve_on(bytes: usize, huge: bool, node: u32) -> OsResult<Reservation> {
    let res = reserve(bytes, huge)?;
    // SAFETY: `[res.base, res.base + bytes)` is the reservation just made, which nothing else knows of.
    unsafe { bind(res.base, bytes, node) }?;
    Ok(res)
}

#[cfg(windows)]
pub(crate) fn reserve_on(bytes: usize, _huge: bool, node: u32) -> OsResult<Reservation> {
    use blaze_sys::windows::{
        memory::{MEM_RESERVE, PAGE_NOACCESS, VirtualAllocExNuma},
        threading::GetCurrentProcess,
    };
    if bytes == 0 || bytes > (usize::MAX >> 1) {
        return Err(OsError::Overflow { bytes });
    }
    // SAFETY: a fresh reservation in this process at an address the kernel picks; the node is a
    // number the kernel checks.
    let base = unsafe {
        VirtualAllocExNuma(
            GetCurrentProcess(),
            core::ptr::null(),
            bytes,
            MEM_RESERVE,
            PAGE_NOACCESS,
            node,
        )
    };
    NonNull::new(base.cast::<u8>())
        .map(|base| Reservation::exact(base, bytes))
        .ok_or_else(|| {
            // SAFETY: `GetLastError` reads the calling thread's last error; it takes nothing.
            let code = unsafe { blaze_sys::windows::foundation::GetLastError() };
            OsError::NumaPlace { call: "VirtualAllocExNuma", bytes, node, code }
        })
}

#[cfg(not(any(target_os = "linux", windows)))]
pub(crate) fn reserve_on(bytes: usize, huge: bool, node: u32) -> OsResult<Reservation> {
    one_node(node)?;
    reserve(bytes, huge)
}

/// Prefers NUMA node `node` for the pages of `[ptr, ptr + bytes)` not yet made: Linux's `mbind`
/// with `MPOL_PREFERRED`. A kernel built without NUMA (`ENOSYS`) has node 0 alone, where its
/// memory already is; any other node is an error there.
///
/// # Safety
///
/// The range is inside one live reservation of [`reserve`]; changing its policy touches no data.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn bind(ptr: NonNull<u8>, bytes: usize, node: u32) -> OsResult<()> {
    /// The nodes a mask names: 1024.
    const MASK_WORDS: usize = 16;
    let bits = crate::index(u64::BITS);
    let at = crate::index(node);
    let mut mask = [0u64; MASK_WORDS];
    let Some(word) = mask.get_mut(at / bits) else {
        return Err(OsError::NumaPastMask { node, most: MASK_WORDS * bits });
    };
    *word |= 1 << (at % bits);
    // SAFETY: the caller says the range is a page-aligned reservation of ours; `mbind` reads
    // the mask, a live array, and changes only the range's policy, no byte of it.
    let bound = timed(Kind::Advise, || unsafe {
        blaze_sys::linux::mbind(ptr, bytes, blaze_sys::linux::MemPolicy::Preferred, &mask)
    });
    match bound {
        Ok(()) => Ok(()),
        Err(blaze_sys::Errno::NoSys) if node == 0 => Ok(()),
        Err(code) => Err(OsError::NumaPlace { call: "mbind", bytes, node, code }),
    }
}

/// Windows places a range when it is reserved, never after (`VirtualAllocExNuma`'s preferred
/// node is read only for a new reservation): an existing one is already where it is, which is
/// node `node` only on a machine of that one node.
///
/// # Safety
///
/// As on Linux: `_ptr.._ptr + _bytes` is inside one live reservation of [`reserve`].
#[cfg(windows)]
pub(crate) unsafe fn bind(_ptr: NonNull<u8>, _bytes: usize, node: u32) -> OsResult<()> {
    use blaze_sys::windows::threading::GetNumaHighestNodeNumber;
    let mut highest = 0u32;
    // SAFETY: `highest` is a live `u32` to write.
    let known = unsafe { GetNumaHighestNodeNumber(&mut highest) }.is_true();
    if !known {
        return Err(last_error("GetNumaHighestNodeNumber"));
    }
    if highest == 0 && node == 0 {
        return Ok(());
    }
    Err(OsError::NumaAfterReserve { node })
}

/// # Safety
///
/// As on Linux: `_ptr.._ptr + _bytes` is inside one live reservation of [`reserve`].
#[cfg(not(any(target_os = "linux", windows)))]
pub(crate) unsafe fn bind(_ptr: NonNull<u8>, _bytes: usize, node: u32) -> OsResult<()> {
    one_node(node)
}

/// Node 0, the one memory node there is where there is no placement call.
#[cfg(not(any(target_os = "linux", windows)))]
fn one_node(node: u32) -> OsResult<()> {
    if node == 0 {
        return Ok(());
    }
    Err(OsError::OneNode { node })
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn whole(bytes: usize) -> OsResult<core::alloc::Layout> {
    if bytes == 0 {
        return Err(OsError::Overflow { bytes });
    }
    core::alloc::Layout::from_size_align(bytes, RESERVE_ALIGN)
        .map_err(|_invalid_layout| OsError::Overflow { bytes })
}

/// Makes `[ptr, ptr + bytes)` readable and writable. On Linux and macOS it is already
/// ([`RESERVATION_WRITABLE`]): Linux prefaults large growths (`>= 2 MiB`, `MADV_POPULATE_WRITE`,
/// Linux 5.14) in one call taking `mmap_lock` for reading while smaller growths fault lazily;
/// macOS issues no syscall on fresh growth (`Region` issues `MADV_FREE_REUSE` via [`reuse`] only
/// below `purged_hwm`). Advice: a Linux populate refusal leaves the pages to their first touch,
/// so it is not an error.
///
/// # Safety
///
/// The range is page-aligned and inside one reservation of [`reserve`] that is not released.
/// Committing a range that is already committed is allowed and leaves its contents alone
/// (a populate never replaces a page that is there).
#[cfg(target_os = "linux")]
pub(crate) unsafe fn commit(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    if bytes < crate::HUGE_PAGE {
        return Ok(());
    }
    // SAFETY: the caller says the range is inside a live reservation of ours, readable and
    // writable; populating makes zero pages where there are none and leaves the rest alone.
    // A refusal is advice declined (above): the pages come at their first touch.
    let _declined = timed(Kind::Populate, || unsafe { madvise(ptr, bytes, Advice::PopulateWrite) });
    Ok(())
}

/// On macOS the reservation is already `PROT_READ | PROT_WRITE` (`MAP_NORESERVE`), so fresh
/// growth needs no `mprotect` syscall.
///
/// # Safety
///
/// The range is page-aligned and within one live reservation.
#[cfg(target_os = "macos")]
pub(crate) unsafe fn commit(_ptr: NonNull<u8>, _bytes: usize) -> OsResult<()> {
    Ok(())
}

/// # Safety
///
/// As on Linux: `[ptr, ptr + bytes)` is page-aligned and inside one live reservation of [`reserve`].
#[cfg(windows)]
pub(crate) unsafe fn commit(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    use blaze_sys::windows::memory::{MEM_COMMIT, PAGE_READWRITE, VirtualAlloc};
    if bytes == 0 {
        return Ok(());
    }
    // SAFETY: this nonempty range contains only whole pages of the caller's
    // live reservation. Recommitting a committed page preserves its contents.
    let got = unsafe { VirtualAlloc(ptr.as_ptr().cast(), bytes, MEM_COMMIT, PAGE_READWRITE) };
    if got.is_null() { Err(last_error("VirtualAlloc")) } else { Ok(()) }
}

/// The whole reservation is memory already.
///
/// # Safety
///
/// As on Linux: `[_ptr, _ptr + _bytes)` is page-aligned and inside one live reservation of [`reserve`].
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn commit(_ptr: NonNull<u8>, _bytes: usize) -> OsResult<()> {
    Ok(())
}

/// The sysfs file of the 2 MiB hugetlb pool's size.
#[cfg(target_os = "linux")]
const POOL: &core::ffi::CStr =
    setting_path(b"/sys/kernel/mm/hugepages/hugepages-2048kB/nr_hugepages\0");

/// Whether Linux makes transparent huge pages for a region advised `MADV_HUGEPAGE`: the
/// setting is `always` or `madvise`, not `never`, and the kernel has them at all.
// to remove: callers pass HostMemory (bstd move): `HostMemory::transparent_offered`.
#[cfg(all(test, not(blaze_check)))]
pub(crate) fn transparent_offered() -> bool {
    cfg!(target_os = "linux") && thp_here().offers()
}

/// Checks the 2 MiB hugetlb pool has pages: a commit takes them from it, and a pool of none
/// would fail the first one.
// to remove: callers pass HostMemory (bstd move): `reserved_pool_in(host.huge_pool_2m)`.
pub(crate) fn reserved_pool() -> OsResult<()> {
    reserved_pool_in(pool_here())
}

/// As [`reserved_pool`], for a pool of `pages` 2 MiB pages (`None`: none to read), a
/// [`HostMemory`](crate::HostMemory) fact read at boot.
#[cfg(target_os = "linux")]
pub(crate) fn reserved_pool_in(pages: Option<u64>) -> OsResult<()> {
    if pages.is_some_and(|pages| pages > 0) {
        return Ok(());
    }
    Err(OsError::NoReservedPool)
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn reserved_pool_in(_pages: Option<u64>) -> OsResult<()> {
    Err(OsError::ReservedUnsupported)
}

/// Makes `[ptr, ptr + bytes)` readable and writable on 2 MiB pages of the reserved hugetlb
/// pool, every page made now, preferred on NUMA node `node` when given. Preparation
/// leaves the destination intact on refusal. Populating the temporary mapping is what
/// takes them, so no later touch can fault for want of one (`MADV_POPULATE_WRITE`, Linux 5.14).
///
/// The range is also `MADV_DONTFORK`: a child made by `fork` gets no copy of it, so a write
/// after a fork never needs a page of the pool for copy-on-write. A child reaches none of the
/// region before it `exec`s.
///
/// # Safety
///
/// The range is 2 MiB-aligned at both ends, inside one live reservation of [`reserve`], not
/// committed, and reached by nothing until `publish` runs. The caller serializes commits.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn commit_reserved(
    ptr: NonNull<u8>,
    bytes: usize,
    node: Option<u32>,
    publish: impl FnOnce(),
) -> OsResult<()> {
    if bytes == 0 {
        publish();
        return Ok(());
    }
    debug_assert!(ptr.as_ptr().addr() % crate::HUGE_PAGE == 0 && bytes % crate::HUGE_PAGE == 0);

    // Establish ownership inside the timed call, before its trailing hook.
    let mapping = timed(Kind::Reserve, || {
        // SAFETY: a whole number of huge pages at a kernel-selected address.
        let base = unsafe {
            mmap_anonymous(
                None,
                bytes,
                Prot::READ | Prot::WRITE,
                MapFlags::NO_RESERVE | MapFlags::HUGETLB | MapFlags::HUGE_2MB,
            )
        }
        .map_err(|code| OsError::Hugetlb { step: HugetlbStep::Map, bytes, code })?;
        Ok::<Reservation, OsError>(Reservation::exact(base, bytes))
    })?;
    let base = mapping.base;
    // SAFETY: the fresh mapping is private and unused until installation.
    timed(Kind::Advise, || unsafe { madvise(base, bytes, Advice::DontFork) })
        .map_err(|code| OsError::Hugetlb { step: HugetlbStep::ExcludeFork, bytes, code })?;
    if let Some(node) = node {
        // SAFETY: set the policy before populating the fresh mapping.
        unsafe { bind(base, bytes, node) }?;
    }
    // SAFETY: populate writes only to our unpublished writable pages.
    timed(Kind::Populate, || unsafe { madvise(base, bytes, Advice::PopulateWrite) })
        .map_err(|code| OsError::Hugetlb { step: HugetlbStep::Populate, bytes, code })?;

    timed(Kind::MapFixed, || {
        // SAFETY: the two huge-aligned ranges are disjoint and exclusively
        // owned. Moving preserves the populated pages, fork exclusion and placement policy.
        if unsafe { blaze_sys::linux::mremap_fixed(base, bytes, ptr) }.is_err() {
            // The kernel may already have removed the destination mapping.
            crate::sync::abort();
        }
        // The source address can already belong to someone else.
        core::mem::forget(mapping);
        // Publish before the trailing timing hook can unwind and strand pool pages.
        publish();
    });
    Ok(())
}

/// # Safety
///
/// As on Linux: `[_ptr, _ptr + _bytes)` is 2 MiB-aligned inside one live reservation of [`reserve`].
#[cfg(not(target_os = "linux"))]
pub(crate) unsafe fn commit_reserved(
    _ptr: NonNull<u8>,
    _bytes: usize,
    _node: Option<u32>,
    _publish: impl FnOnce(),
) -> OsResult<()> {
    reserved_pool()
}

/// Asks Linux to make `[ptr, ptr + bytes)`, committed and partly touched while it was made of
/// base pages, one huge page now, its contents kept (`MADV_COLLAPSE`, Linux 6.1). Advice: an
/// older kernel or a refusal leaves base pages, which khugepaged may collapse later.
///
/// # Safety
///
/// The range is 2 MiB-aligned, committed, and inside one live reservation of [`reserve`].
#[cfg(target_os = "linux")]
pub(crate) unsafe fn collapse(ptr: NonNull<u8>, bytes: usize) {
    // SAFETY: the caller says the range is committed memory of ours; collapsing copies its
    // pages into one, keeping every byte, while other threads may read and write it.
    if let Err(_errno) = timed(Kind::Advise, || unsafe { madvise(ptr, bytes, Advice::Collapse) }) {
        // The committed base pages still serve this range. The kernel may coalesce them later.
    }
}

/// # Safety
///
/// The range is huge-page aligned and committed in one live reservation.
#[cfg(not(target_os = "linux"))]
pub(crate) unsafe fn collapse(_ptr: NonNull<u8>, _bytes: usize) {}

/// A writable huge reservation ([`reserve`] on Linux) that grew past its first huge page:
/// its first 2 MiB, kept on base pages while it was all the region used, advised huge pages
/// like the rest and collapsed into one (two calls in a region's life, at that crossing).
///
/// # Safety
///
/// As for [`collapse`]: `ptr` is the reservation's base and `bytes` one huge page, committed.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn promote_first(ptr: NonNull<u8>, bytes: usize) {
    advise_pages(ptr, bytes, true);
    // SAFETY: the first committed huge page starts at the huge-aligned base.
    unsafe { collapse(ptr, bytes) };
}

/// # Safety
///
/// The range is the first whole committed huge page of a live reservation.
#[cfg(not(target_os = "linux"))]
pub(crate) unsafe fn promote_first(_ptr: NonNull<u8>, _bytes: usize) {}

/// Gives `[ptr, ptr + bytes)` back to the kernel, still reserved, reading zeros when it is
/// committed again. On Linux the range stays readable and writable and its pages are dropped
/// (`MADV_DONTNEED`, the `mmap_lock` for reading; its advice and NUMA placement kept), but a
/// range of the reserved pool (`pages` [`Pages::Reserved`](crate::huge::Pages::Reserved)) is
/// mapped afresh over it, as base pages, so its 2 MiB pages go back to the pool and a later
/// commit can map the pool's again; then it says `true`: the new mapping lost the placement.
/// Targets without a mapping backend zero the retired bytes in place.
///
/// # Safety
///
/// As for [`commit`]. Cover whole hugetlb pages where present. No references
/// may remain and nothing may access these pages until recommit.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn decommit(
    ptr: NonNull<u8>,
    bytes: usize,
    pages: crate::huge::Pages,
) -> OsResult<bool> {
    if bytes == 0 {
        return Ok(false);
    }
    if pages != crate::huge::Pages::Reserved {
        // SAFETY: the caller says the range is inside a live reservation of ours that nothing
        // uses; dropping its pages loses only contents nobody reads.
        let rc = timed(Kind::Purge, || unsafe { madvise(ptr, bytes, Advice::DontNeed) });
        return rc.map(|_| false).map_err(|code| OsError::Call { call: "madvise(MADV_DONTNEED)", code });
    }
    // SAFETY: the caller owns every page being replaced, including whole
    // hugetlb pages wherever the range intersects the pool.
    timed(Kind::MapFixed, || unsafe {
        if mmap_anonymous(
            Some(ptr),
            bytes,
            Prot::READ | Prot::WRITE,
            MapFlags::FIXED | MapFlags::NO_RESERVE,
        )
        .is_err()
        {
            // As in commit_reserved, the old range may no longer belong to us.
            crate::sync::abort();
        }
    });
    // The same range, mapped afresh just now: the new mapping lost the advice.
    advise_pages(ptr, bytes, false);
    Ok(true)
}

/// # Safety
///
/// As on Linux: `[ptr, ptr + bytes)` is page-aligned inside one live reservation of [`reserve`]
/// and nothing reads or writes it until committed again.
#[cfg(target_os = "macos")]
pub(crate) unsafe fn decommit(
    ptr: NonNull<u8>,
    bytes: usize,
    _pages: crate::huge::Pages,
) -> OsResult<bool> {
    // SAFETY: the caller says the range is inside a live reservation of ours that nothing uses;
    // a fixed writable mapping over it atomically replaces only those pages with fresh
    // zero-on-demand anonymous pages while keeping `PROT_READ | PROT_WRITE` so regrow never needs
    // `mprotect`.
    let got = timed(Kind::MapFixed, || unsafe {
        mmap_anonymous(Some(ptr), bytes, Prot::READ | Prot::WRITE, MapFlags::FIXED | MapFlags::NO_RESERVE)
    });
    if let Err(code) = got {
        return Err(OsError::Call { call: "mmap(MAP_FIXED)", code });
    }
    Ok(true)
}

/// # Safety
///
/// As on Linux: `[ptr, ptr + bytes)` is page-aligned inside one live reservation of [`reserve`]
/// and nothing reads or writes it until committed again.
#[cfg(windows)]
pub(crate) unsafe fn decommit(
    ptr: NonNull<u8>,
    bytes: usize,
    _pages: crate::huge::Pages,
) -> OsResult<bool> {
    use blaze_sys::windows::memory::{MEM_DECOMMIT, VirtualFree};
    // Zero at the base would decommit the whole reservation.
    if bytes == 0 {
        return Ok(false);
    }
    // SAFETY: only the caller's nonempty, page-aligned, unused range is decommitted.
    let ok = unsafe { VirtualFree(ptr.as_ptr().cast(), bytes, MEM_DECOMMIT) };
    if ok.is_true() { Ok(false) } else { Err(last_error("VirtualFree")) }
}

/// Keeps the memory and zeroes it, so a range committed again reads zeros as on Linux.
///
/// # Safety
///
/// As on Linux: `[ptr, ptr + bytes)` is page-aligned inside one live reservation of [`reserve`]
/// and nothing reads or writes it until committed again.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn decommit(
    ptr: NonNull<u8>,
    bytes: usize,
    _pages: crate::huge::Pages,
) -> OsResult<bool> {
    // SAFETY: the caller says the range is inside a live reservation of ours that nothing
    // uses; the reservation is memory we own, so it is writable.
    unsafe { ptr.as_ptr().write_bytes(0, bytes) };
    Ok(false)
}

/// Discards `[ptr, ptr + bytes)` back to the kernel without promising zero-fill on recommit.
///
/// - macOS: single `madvise(MADV_FREE_REUSABLE)` — drops `phys_footprint` immediately with zero
///   `MAP_FIXED` and zero VMA split; the caller must raise `purged_hwm` so subsequent regrowth
///   calls [`reuse`] (`MADV_FREE_REUSE`).
/// - Linux: `madvise(MADV_DONTNEED)` (read-lock only; never `MAP_FIXED` except hugetlb
///   [`Pages::Reserved`](crate::huge::Pages::Reserved), delegated to [`decommit`]).
/// - Other targets: delegates to [`decommit`] (or no-op on wasm32 where zeroing is unneeded).
///
/// # Safety
///
/// As for [`decommit`]: the range is page-aligned inside a live reservation of ours and nothing
/// reads or writes it until it is committed again.
#[cfg(target_os = "macos")]
pub(crate) unsafe fn discard(
    ptr: NonNull<u8>,
    bytes: usize,
    _pages: crate::huge::Pages,
) -> OsResult<bool> {
    // SAFETY: the caller says the range is inside a live reservation of ours that nothing uses;
    // marking it reusable drops `phys_footprint` without splitting the mapping.
    timed(Kind::Purge, || unsafe { madvise(ptr, bytes, Advice::FreeReusable) })
        .map(|_| false)
        .map_err(|code| OsError::Call { call: "madvise(MADV_FREE_REUSABLE)", code })
}

/// # Safety
///
/// The caller owns whole pages of a live reservation and excludes all access until recommit.
#[cfg(any(target_os = "linux", windows))]
pub(crate) unsafe fn discard(
    ptr: NonNull<u8>,
    bytes: usize,
    pages: crate::huge::Pages,
) -> OsResult<bool> {
    // SAFETY: the caller owns this page-aligned range and leaves it unused until recommit.
    unsafe { decommit(ptr, bytes, pages) }
}

/// # Safety
///
/// As on macOS/Linux: `[_ptr, _ptr + _bytes)` is page-aligned inside one live reservation of
/// [`reserve`] and nothing reads or writes it until committed again.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn discard(
    _ptr: NonNull<u8>,
    _bytes: usize,
    _pages: crate::huge::Pages,
) -> OsResult<bool> {
    Ok(false)
}

/// Zero the slice, discarding whole host pages on Linux.
///
/// # Safety
///
/// On Linux the caller must exclusively own every full page in `slice` in a
/// private, anonymous, writable mapping where MADV_DONTNEED is permitted.
pub(crate) unsafe fn decommit_zeroed(slice: &mut [u8]) -> Result<(), i32> {
    #[cfg(target_os = "linux")]
    {
        if slice.is_empty() {
            return Ok(());
        }
        let page = page_size();
        let head = crate::align::padding_for(slice.as_ptr().addr(), page).min(slice.len());
        let (prefix, rest) = slice.split_at_mut(head);
        let body_len = crate::align::align_down(rest.len(), page);
        let (body, suffix) = rest.split_at_mut(body_len);
        prefix.fill(0);
        suffix.fill(0);
        if body.is_empty() {
            return Ok(());
        }
        let ptr = NonNull::from(body).cast::<u8>();
        // SAFETY: the caller owns these complete private anonymous pages.
        // MADV_DONTNEED keeps the slice mapped and readable, with fresh zeroes.
        timed(Kind::Purge, || unsafe { madvise(ptr, body_len, Advice::DontNeed) })
            .map_err(|error| i32::try_from(error.raw()).unwrap_or(22))
    }
    #[cfg(not(target_os = "linux"))]
    {
        // A fixed remap could invalidate the live slice. Darwin's reusable
        // advice preserves the mapping but does not guarantee zeroes.
        slice.fill(0);
        Ok(())
    }
}

/// Lets the kernel take the pages of `[ptr, ptr + bytes)` back while they stay reserved: the
/// next touch after [`reuse`] finds them zeroed (Linux) or unspecified (macOS, Windows). Linux
/// drops them at once (`MADV_DONTNEED`), so the resident set falls now, not under pressure;
/// macOS marks them reusable (`MADV_FREE_REUSABLE`), which takes them out of the process's
/// footprint; Windows decommits them (`MEM_DECOMMIT`), which also gives back their charge
/// against the commit limit. Says whether the pages went: a refusal leaves them resident,
/// which costs memory and not correctness, and the caller must not count them as given back.
///
/// # Safety
///
/// As for [`commit`], the range is committed, and nothing holds data in it or touches it
/// before [`reuse`] is called over it.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) unsafe fn purge(ptr: NonNull<u8>, bytes: usize) -> bool {
    #[cfg(target_os = "macos")]
    let advice = Advice::FreeReusable;
    #[cfg(not(target_os = "macos"))]
    let advice = Advice::DontNeed;
    // SAFETY: the caller says the committed range holds nothing anyone reads.
    timed(Kind::Purge, || unsafe { madvise(ptr, bytes, advice) }).is_ok()
}

/// # Safety
///
/// The caller owns whole committed pages and excludes all access until reuse.
#[cfg(windows)]
pub(crate) unsafe fn purge(ptr: NonNull<u8>, bytes: usize) -> bool {
    use blaze_sys::windows::memory::{MEM_DECOMMIT, VirtualFree};
    // Zero at the base would decommit the whole reservation.
    if bytes == 0 {
        return false;
    }
    // A refusal leaves the pages committed, which costs memory and not correctness: `reuse`
    // commits them either way.
    // SAFETY: this nonempty, page-aligned range holds no live data and nothing
    // touches it before `reuse` commits it again.
    unsafe { VirtualFree(ptr.as_ptr().cast(), bytes, MEM_DECOMMIT) }.is_true()
}

/// Nothing here gives pages back: the memory stays the process's, so none counts as given.
///
/// # Safety
///
/// As on Unix/Windows: `[_ptr, _ptr + _bytes)` is committed and unused until [`reuse`].
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn purge(_ptr: NonNull<u8>, _bytes: usize) -> bool {
    false
}

/// Makes the pages of `[ptr, ptr + bytes)`, some of which [`purge`] may have given back, the
/// process's again before they are written: macOS counts pages marked reusable back into the
/// footprint (`MADV_FREE_REUSE`, which leaves other pages as they are), Windows commits the
/// decommitted ones (committing a committed page changes nothing). Linux and wasm fault them
/// back in on the first touch, so there it does nothing.
///
/// # Safety
///
/// As for [`commit`]: the range is inside a live, committed reservation of ours.
#[cfg(target_os = "macos")]
pub(crate) unsafe fn reuse(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    // SAFETY: the range is still mapped and writable. Do not authorize
    // access to previously discarded pages until Darwin accepts reuse.
    timed(Kind::Reuse, || unsafe { madvise(ptr, bytes, Advice::FreeReuse) })
        .map_err(|code| OsError::Call { call: "madvise(MADV_FREE_REUSE)", code })
}

/// # Safety
///
/// The range contains only whole pages of a live reservation.
#[cfg(windows)]
pub(crate) unsafe fn reuse(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    // SAFETY: as for `commit`: the range is inside a live reservation of ours.
    unsafe { commit(ptr, bytes) }
}

/// # Safety
///
/// The range contains only whole pages of a live reservation.
#[cfg(not(any(target_os = "macos", windows)))]
pub(crate) unsafe fn reuse(_ptr: NonNull<u8>, _bytes: usize) -> OsResult<()> {
    Ok(())
}

/// The most ranges one [`evict`] call hands the kernel: the pool's evictor gives back a batch
/// of up to 256 pages, merged into ranges, so a batch is one call (one TLB flush on Linux).
/// The `iovec`s live on the caller's stack, 4 KiB of them.
pub(crate) const EVICT_BATCH: usize = 256;

/// Gives the pages of each of `ranges` (byte offsets from `base`) back to the kernel.
/// Advance `given` before each trailing timing hook so unwind retains the completed prefix.
/// The ranges go in order and a
/// refusal stops the call, so the bytes given back are those of a prefix of `ranges`, each range
/// whole. Any partially advised range remains charged until a complete retry.
///
/// - Linux: `MADV_DONTNEED`, so the pages leave the resident set and the cgroup's charge now and
///   read zeros when next touched. Up to [`EVICT_BATCH`] ranges fitting Linux's iovec byte
///   limit are one `process_madvise` of this process (`PIDFD_SELF_THREAD_GROUP`, no
///   descriptor to open or leak into a child), which
///   gathers the TLB once for the whole call (`vector_madvise` in `mm/madvise.c`) rather than
///   flushing every core running the process once per range, and takes the `mmap_lock` for
///   reading. It returns the bytes of the leading ranges it finished, which is this function's
///   prefix rule. [`check_evict`] proves once per process that the kernel takes it.
/// - macOS: `MADV_FREE_REUSABLE` per range, which takes the pages out of `phys_footprint` at
///   once; their contents are unspecified after, and [`reuse`] (`MADV_FREE_REUSE`) counts them
///   back before they are written.
/// - Windows: `MEM_DECOMMIT` per range, which also returns their commit charge. A decommitted
///   page faults when read, unlike the others: see [`crate::Region::evict`].
///
/// Never plain `MADV_FREE`: it is lazy, and the kernel goes on counting the pages (macOS's
/// footprint, Linux's resident set and cgroup charge) until it gets round to them, the "freed but
/// still counted" gap rule `one-memory-measure` forbids.
///
/// # Safety
///
/// Each range is page-aligned at both ends and inside one live writable reservation
/// at `base`, and nothing reads or writes it through a plain reference
/// meanwhile (only [`crate::racy`]'s atomic copies, which may see any bytes).
#[cfg(target_os = "linux")]
pub(crate) unsafe fn evict(base: NonNull<u8>, ranges: &[core::ops::Range<usize>], given: &mut usize) {
    // Linux caps the aggregate iovec length at MAX_RW_COUNT. Crossing that
    // boundary can cut the last range in two, but our caller releases only
    // whole ranges. Use plain madvise for a run too large even on its own.
    let max_bytes = crate::align::align_down(crate::index(0x7fff_ffff), page_size());
    let mut remaining = ranges;
    while let Some((first, tail)) = remaining.split_first() {
        // Empty ranges need no advice, even at the one-past-end address.
        if first.is_empty() {
            remaining = tail;
            continue;
        }
        let mut iov = [[0usize; 2]; EVICT_BATCH];
        let mut count = 0;
        let mut want = 0usize;
        for (slot, range) in iov.iter_mut().zip(remaining) {
            if range.is_empty() || (count != 0 && range.len() > max_bytes - want) {
                break;
            }
            let Some(addr) = base.as_ptr().expose_provenance().checked_add(range.start) else { return };
            *slot = [addr, range.len()];
            count += 1;
            want += range.len();
            if want >= max_bytes {
                break;
            }
        }
        let (batch, rest) = remaining.split_at(count);
        remaining = rest;
        let Some(entries) = iov.get(..count) else { crate::sync::abort() };
        if given.checked_add(want).is_none() {
            break;
        }
        // `PIDFD_SELF_THREAD_GROUP` (Linux 6.14): the calling process, as a pidfd, with none
        // opened. A forked child that called this would name itself, never its parent, which a
        // pidfd opened by the parent and inherited would.
        // SAFETY: each of the `batch.len()` ranges given is one the caller says is page-aligned
        // inside a live reservation of ours that nothing references, so dropping its pages
        // loses only bytes no one reads through a reference.
        let got = timed(Kind::Purge, || unsafe {
            let result = if want > max_bytes {
                let Some(ptr) = NonNull::new(base.as_ptr().wrapping_add(first.start)) else {
                    crate::sync::abort();
                };
                madvise(ptr, want, Advice::DontNeed).map(|()| want)
            } else {
                blaze_sys::linux::process_madvise(
                    blaze_sys::linux::PIDFD_SELF_THREAD_GROUP,
                    entries,
                    Advice::DontNeed,
                )
            };
            if let Ok(bytes) = result {
                // The preflight above covers at most the requested bytes. A
                // larger count cannot identify a released prefix.
                if bytes > want {
                    crate::sync::abort();
                }
                // Keep a partially advised range charged so the caller can
                // retry it in full without losing the suffix from accounting.
                if bytes == want {
                    *given += bytes;
                } else {
                    let mut complete = 0;
                    for range in batch {
                        if range.len() > bytes - complete {
                            break;
                        }
                        complete += range.len();
                    }
                    *given += complete;
                }
            }
            result
        });
        let Ok(got) = got else { break };
        if got != want {
            break;
        }
    }
}

/// # Safety
///
/// Each range is page-aligned inside a live writable reservation. Exclude
/// all access, including atomic copies, until reuse and reinitialization.
#[cfg(target_os = "macos")]
pub(crate) unsafe fn evict(base: NonNull<u8>, ranges: &[core::ops::Range<usize>], given: &mut usize) {
    for range in ranges.iter().filter(|range| !range.is_empty()) {
        let Some(ptr) = NonNull::new(base.as_ptr().wrapping_add(range.start)) else { break };
        let Some(total) = given.checked_add(range.len()) else { break };
        // SAFETY: the caller retires all accesses to these whole pages,
        // including optimistic readers, before marking them reusable.
        let success = timed(Kind::Purge, || {
            if unsafe { madvise(ptr, range.len(), Advice::FreeReusable) }.is_err() {
                return false;
            }
            *given = total;
            true
        });
        if !success {
            break;
        }
    }
}

/// # Safety
///
/// Each range is page-aligned within the live reservation. No access, even
/// an atomic read, may race decommit or follow it until reuse.
#[cfg(windows)]
pub(crate) unsafe fn evict(base: NonNull<u8>, ranges: &[core::ops::Range<usize>], given: &mut usize) {
    use blaze_sys::windows::memory::{MEM_DECOMMIT, VirtualFree};
    // MEM_DECOMMIT with zero bytes at the reservation base decommits the entire
    // reservation, including pages still owned outside this batch.
    for range in ranges.iter().filter(|range| !range.is_empty()) {
        let Some(total) = given.checked_add(range.len()) else { break };
        let at = base.as_ptr().wrapping_add(range.start);
        // SAFETY: the filtered range contains only whole owned pages, is nonempty,
        // and the caller excludes even atomic accesses until recommit.
        if !unsafe { VirtualFree(at.cast(), range.len(), MEM_DECOMMIT) }.is_true() {
            break;
        }
        *given = total;
    }
}

/// Nothing gives pages back here ([`check_evict`] says so).
///
/// # Safety
///
/// As on Linux: each range is page-aligned inside one live writable reservation at `_base`.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn evict(_base: NonNull<u8>, _ranges: &[core::ops::Range<usize>], _given: &mut usize) {}

/// Purges pre-coalesced, non-empty, page-aligned byte `ranges` inside a live reservation at
/// `base`, returning total bytes purged. On Linux a single range uses `madvise(MADV_DONTNEED)`
/// directly and multi-range batches use `process_madvise(PIDFD_SELF_THREAD_GROUP, MADV_DONTNEED)`
/// in chunks of [`EVICT_BATCH`] (256); on macOS each coalesced run issues one
/// `madvise(MADV_FREE_REUSABLE)`.
///
/// # Safety
///
/// Every range is non-empty, page-aligned at both ends, inside one live reservation at `base`,
/// and nothing reads or touches those pages before [`reuse`].
pub(crate) unsafe fn purge_batch(base: NonNull<u8>, ranges: &[core::ops::Range<usize>]) -> usize {
    if ranges.is_empty() {
        return 0;
    }
    #[cfg(target_os = "linux")]
    if let [range] = ranges {
        let Some(ptr) = NonNull::new(base.as_ptr().wrapping_add(range.start)) else { return 0 };
        // SAFETY: caller guarantees `[ptr, ptr + range.len())` is page-aligned inside a live
        // reservation and nothing reads or touches it before reuse.
        return if unsafe { purge(ptr, range.len()) } { range.len() } else { 0 };
    }
    let mut given = 0;
    // SAFETY: these are whole writable pages in the live reservation. The caller
    // excludes all access until reuse, including atomic copies.
    unsafe { evict(base, ranges, &mut given) };
    given
}

/// Whether [`check_evict`] passed in this process.
static EVICT_CHECKED: atomic::AtomicBool = atomic::AtomicBool::new(false);

/// Proves, once per process, that this kernel gives a sparse reservation's pages back through
/// [`evict`]: two pages of a fresh sparse reservation are written, given back in one call, and
/// must come back whole (and, on Linux, read zeros). On Linux that is `process_madvise` of the
/// calling process with `MADV_DONTNEED`, which needs 6.13 (any advice for the caller's own
/// process; before it only `MADV_COLD`, `MADV_PAGEOUT`, `MADV_WILLNEED` and `MADV_COLLAPSE`)
/// and 6.14 (`PIDFD_SELF_THREAD_GROUP`); blaze's floor is 7.2. An error names the call, what
/// the kernel said and its release: the store's pool stops on it, since without it no page it
/// loads would ever leave (rule `no-fallback`).
pub(crate) fn check_evict() -> OsResult<()> {
    if EVICT_CHECKED.load(atomic::Ordering::Acquire) {
        return Ok(());
    }
    probe_evict()?;
    EVICT_CHECKED.store(true, atomic::Ordering::Release);
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn probe_evict() -> OsResult<()> {
    let page = page_size();
    let bytes = 2 * page;
    let res = reserve_sparse(bytes)?;
    let base = res.base;
    for at in [0, page] {
        // SAFETY: `at` is inside the sparse reservation just made, readable and writable.
        unsafe { base.as_ptr().add(at).write_volatile(0xA5) };
    }
    let ranges = [0..page, page..bytes];
    let mut given = 0;
    // SAFETY: two page-aligned ranges of the fresh reservation, which nothing else knows of.
    unsafe { evict(base, &ranges, &mut given) };
    // Only Linux promises what a page given back reads (zeros); a Windows page decommitted
    // faults when read.
    let kept = if cfg!(target_os = "linux") {
        // SAFETY: Linux preserves readability on eviction and both offsets are in bounds.
        [0, page].map(|at| unsafe { base.as_ptr().add(at).read_volatile() })
    } else {
        [0, 0]
    };
    drop(res);
    // The refusal's code is not kept: `evict` reports the bytes it gave, and the text names the
    // call and the kernel's release (`OsError::EvictShort`'s display).
    if given != bytes {
        return Err(OsError::EvictShort { given, bytes });
    }
    if kept != [0, 0] {
        return Err(OsError::EvictKept { bytes, kept });
    }
    Ok(())
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn probe_evict() -> OsResult<()> {
    Err(OsError::EvictUnsupported)
}

#[cfg(target_os = "linux")]
pub(crate) const EVICT_CALL: &str = "process_madvise(PIDFD_SELF_THREAD_GROUP, MADV_DONTNEED)";
#[cfg(target_os = "linux")]
pub(crate) const EVICT_NEEDS: &str = "blaze needs Linux 6.13 for any advice to its own process and 6.14 for \
     PIDFD_SELF_THREAD_GROUP (its floor is 7.2)";
#[cfg(target_os = "macos")]
pub(crate) const EVICT_CALL: &str = "madvise(MADV_FREE_REUSABLE)";
#[cfg(windows)]
pub(crate) const EVICT_CALL: &str = "VirtualFree(MEM_DECOMMIT)";
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) const EVICT_CALL: &str = "giving pages back";
#[cfg(not(target_os = "linux"))]
pub(crate) const EVICT_NEEDS: &str = "the store's pool cannot give its pages back on this system";

/// The kernel's name and release, for an error: `uname`'s `sysname` and `release`, asked when
/// the error's text is written (a cold `uname`, nothing allocated for it).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[cold]
pub(crate) fn system_release() -> SystemRelease {
    SystemRelease(blaze_sys::posix::thread::system_name())
}

/// `uname`'s answer, shown as its `sysname` and `release` ([`system_release`]).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) struct SystemRelease(Result<blaze_sys::posix::thread::utsname, blaze_sys::Errno>);

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl core::fmt::Display for SystemRelease {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let Ok(name) = &self.0 else { return f.write_str("a kernel uname does not name") };
        #[cfg(target_os = "linux")]
        let (sysname, release) = (name.sysname.iter().copied(), name.release.iter().copied());
        // `c_char` is a byte: each is shown as the byte it is.
        #[cfg(target_os = "macos")]
        let (sysname, release) = (
            name.sysname.iter().flat_map(|c| c.to_ne_bytes()),
            name.release.iter().flat_map(|c| c.to_ne_bytes()),
        );
        nul_ended(f, sysname)?;
        f.write_str(" ")?;
        nul_ended(f, release)
    }
}

/// The bytes of a `uname` field before its first NUL (at most 256, the longest field, macOS's),
/// as UTF-8 with each sequence that is not shown as U+FFFD.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn nul_ended(f: &mut core::fmt::Formatter<'_>, field: impl Iterator<Item = u8>) -> core::fmt::Result {
    let mut bytes = [0u8; 256];
    let mut len = 0;
    for (slot, byte) in bytes.iter_mut().zip(field.take_while(|&byte| byte != 0)) {
        *slot = byte;
        len += 1;
    }
    crate::error::write_utf8_chunks(bytes.get(..len).ok_or(core::fmt::Error)?, |text, invalid| {
        f.write_str(text)?;
        if !invalid.is_empty() {
            f.write_str("\u{FFFD}")?;
        }
        Ok(())
    })
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
#[cold]
pub(crate) fn system_release() -> &'static str {
    SYSTEM
}

/// Releases a whole reservation.
///
/// # Safety
///
/// `res` is exactly what [`reserve`], [`reserve_sparse`] or [`reserve_on`] returned, and nothing
/// uses the range again.
#[cfg(any(target_os = "linux", target_os = "macos"))]
unsafe fn release(res: &Reservation) {
    struct Unmap<'a>(&'a Reservation);
    impl Drop for Unmap<'_> {
        fn drop(&mut self) {
            let res = self.0;
            // SAFETY: the only guard owns the release of this retired mapping.
            if let Err(code) = unsafe { munmap(res.raw_base, res.raw_len) } {
                panic!("blaze-mem: munmap of {} reserved bytes failed: {code:?}", res.raw_len);
            }
        }
    }
    // Even if the initial clock read unwinds, dropping the closure releases the
    // mapping. During unwind avoid entering the failing meter a second time.
    let unmap = Unmap(res);
    if std::thread::panicking() {
        drop(unmap);
    } else {
        timed(Kind::Munmap, || drop(unmap));
    }
}

/// Marks `[ptr, ptr + bytes)` inaccessible (`PROT_NONE` on Unix, `PAGE_NOACCESS` on Windows)
/// so any read or write immediately faults as a hardware guard page.
///
/// # Safety
///
/// `[ptr, ptr + bytes)` must be non-empty, page-aligned at both ends, inside a live mapping
/// (committed on Windows) owned by the caller, and no live references may access it once made
/// inaccessible.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) unsafe fn protect_none(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    // SAFETY: caller guarantees `[ptr, ptr + bytes)` is a page-aligned subrange of a live
    // mapping we own and no live references access it once protected `PROT_NONE`.
    timed(Kind::Mprotect, || unsafe { mprotect(ptr, bytes, Prot::NONE) })
        .map_err(|code| OsError::Call { call: "mprotect(PROT_NONE)", code })
}

/// # Safety
///
/// As on Unix: `[ptr, ptr + bytes)` must be non-empty, page-aligned, inside a live committed
/// mapping owned by the caller, and unreferenced while `PAGE_NOACCESS`.
#[cfg(windows)]
pub(crate) unsafe fn protect_none(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    use blaze_sys::windows::memory::{PAGE_NOACCESS, PAGE_PROTECTION_FLAGS, VirtualProtect};
    let mut old: PAGE_PROTECTION_FLAGS = 0;
    // SAFETY: caller guarantees `[ptr, ptr + bytes)` is a page-aligned committed range we own
    // and `old` is a valid writable `PAGE_PROTECTION_FLAGS`.
    let ok = unsafe { VirtualProtect(ptr.as_ptr().cast(), bytes, PAGE_NOACCESS, &mut old) };
    if ok.is_true() { Ok(()) } else { Err(last_error("VirtualProtect(PAGE_NOACCESS)")) }
}

/// # Safety
///
/// As on Unix/Windows.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn protect_none(_ptr: NonNull<u8>, _bytes: usize) -> OsResult<()> {
    Err(OsError::ProtectUnsupported)
}

/// Restores `[ptr, ptr + bytes)` to readable and writable (`PROT_READ | PROT_WRITE` on Unix,
/// `PAGE_READWRITE` on Windows) after [`protect_none`].
///
/// # Safety
///
/// `[ptr, ptr + bytes)` must be non-empty, page-aligned at both ends, and inside a live mapping
/// (committed on Windows) owned by the caller.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) unsafe fn protect_read_write(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    // SAFETY: caller guarantees `[ptr, ptr + bytes)` is a page-aligned subrange of a live
    // mapping we own; restoring read/write touches no other memory.
    timed(Kind::Mprotect, || unsafe { mprotect(ptr, bytes, Prot::READ | Prot::WRITE) })
        .map_err(|code| OsError::Call { call: "mprotect(PROT_READ|PROT_WRITE)", code })
}

/// # Safety
///
/// As on Unix: `[ptr, ptr + bytes)` must be non-empty, page-aligned, and inside a live
/// committed mapping owned by the caller.
#[cfg(windows)]
pub(crate) unsafe fn protect_read_write(ptr: NonNull<u8>, bytes: usize) -> OsResult<()> {
    use blaze_sys::windows::memory::{PAGE_PROTECTION_FLAGS, PAGE_READWRITE, VirtualProtect};
    let mut old: PAGE_PROTECTION_FLAGS = 0;
    // SAFETY: caller guarantees `[ptr, ptr + bytes)` is a page-aligned committed range we own
    // and `old` is a valid writable `PAGE_PROTECTION_FLAGS`.
    let ok = unsafe { VirtualProtect(ptr.as_ptr().cast(), bytes, PAGE_READWRITE, &mut old) };
    if ok.is_true() { Ok(()) } else { Err(last_error("VirtualProtect(PAGE_READWRITE)")) }
}

/// # Safety
///
/// As on Unix/Windows.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(crate) unsafe fn protect_read_write(_ptr: NonNull<u8>, _bytes: usize) -> OsResult<()> {
    Err(OsError::ProtectUnsupported)
}

/// # Safety
///
/// Pass the original reservation exactly once and exclude every subsequent access.
#[cfg(windows)]
unsafe fn release(res: &Reservation) {
    use blaze_sys::windows::memory::{MEM_RELEASE, VirtualFree};
    // SAFETY: MEM_RELEASE takes the original base and zero length. The caller
    // relinquishes the entire reservation and excludes subsequent access.
    if !unsafe { VirtualFree(res.raw_base.as_ptr().cast(), 0, MEM_RELEASE) }.is_true() {
        panic!("blaze-mem: release of {} reserved bytes failed: {}", res.raw_len, last_error("VirtualFree"));
    }
}

/// # Safety
///
/// Pass the original reservation exactly once and exclude every subsequent access.
#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
unsafe fn release(res: &Reservation) {
    // A corrupt reservation cannot be handed to the allocator or safely unwound.
    let Ok(layout) = whole(res.raw_len) else { crate::sync::abort() };
    // SAFETY: the caller hands over exactly what `reserve` returned for `res.raw_len`, which
    // `reserve` took from the global allocator with this same layout.
    unsafe { std::alloc::dealloc(res.raw_base.as_ptr(), layout) };
}
