//! Memory maps: `mmap` and what changes a mapping (`munmap`, `mprotect`, `madvise`, `msync`,
//! `mincore`), with the protection, map and advice sets. On Linux the typed calls are
//! [`crate::linux`]'s own (raw system calls); on macOS they are libSystem's, with macOS's
//! numbers under the same names. `MAP_FAILED` has no item: a failed map is the `Err` of
//! [`mmap`]. Linux's `msync` and `mincore` are `linux::fdctl`'s raw system calls.

#[cfg(target_os = "macos")]
use core::{
    ffi::{c_int, c_void},
    ptr::NonNull,
};

#[cfg(target_os = "macos")]
use crate::Errno;

// ---- Linux: the raw-system-call layer's own items. ----

/// replaces libc::mmap, libc::MAP_FAILED (the `Err`). Linux: [`crate::linux::mmap`].
#[cfg(target_os = "linux")]
pub use crate::linux::{mmap, mmap_anonymous};
/// replaces libc::munmap. Linux: [`crate::linux::munmap`].
#[cfg(target_os = "linux")]
pub use crate::linux::munmap;
/// replaces libc::mprotect. Linux: [`crate::linux::mprotect`].
#[cfg(target_os = "linux")]
pub use crate::linux::mprotect;
/// replaces libc::madvise. Linux: [`crate::linux::madvise`].
#[cfg(target_os = "linux")]
pub use crate::linux::madvise;
/// replaces libc::PROT_NONE (`Prot::NONE`), libc::PROT_READ, libc::PROT_WRITE, libc::PROT_EXEC.
/// Linux: [`crate::linux::Prot`].
#[cfg(target_os = "linux")]
pub use crate::linux::Prot;
/// replaces libc::MAP_SHARED, libc::MAP_PRIVATE, libc::MAP_FIXED, libc::MAP_ANONYMOUS,
/// libc::MAP_ANON (both `MapFlags::ANONYMOUS`), libc::MAP_NORESERVE (`NO_RESERVE`),
/// libc::MAP_POPULATE, libc::MAP_HUGETLB and libc::MAP_HUGE_2MB (`HUGETLB`, `HUGE_2MB`: the
/// two members linux/mem.rs lacks, an edit of this lane's report). Linux:
/// [`crate::linux::MapFlags`].
/// replaces libc::MAP_POPULATE (blaze_sys::posix::io::MapFlags::POPULATE; Linux only)
/// replaces libc::MAP_STACK (blaze_sys::posix::io::MapFlags::STACK; Linux only)
/// replaces libc::MAP_FIXED_NOREPLACE (blaze_sys::posix::io::MapFlags::FIXED_NO_REPLACE; Linux only)
/// replaces libc::MAP_JIT (blaze_sys::posix::io::MapFlags::JIT; macOS only)
#[cfg(target_os = "linux")]
pub use crate::linux::MapFlags;
/// replaces libc::MADV_DONTNEED, libc::MADV_WILLNEED, libc::MADV_SEQUENTIAL,
/// libc::MADV_RANDOM, libc::MADV_HUGEPAGE, libc::MADV_NOHUGEPAGE, libc::MADV_DONTFORK
/// (`Advice::DontFork`: the variant linux/mem.rs lacks, an edit of this lane's report).
/// Linux: [`crate::linux::Advice`].
/// replaces libc::MADV_HUGEPAGE (blaze_sys::posix::io::Advice::HugePage; Linux only)
/// replaces libc::MADV_NOHUGEPAGE (blaze_sys::posix::io::Advice::NoHugePage; Linux only)
/// replaces libc::MADV_DONTFORK (blaze_sys::posix::io::Advice::DontFork; Linux only)
/// replaces libc::MADV_FREE (blaze_sys::posix::io::Advice::Free; both systems, each its own number)
#[cfg(target_os = "linux")]
pub use crate::linux::Advice;

#[cfg(target_os = "macos")]
pub use on_macos::{
    Advice, MapFlags, MapFlagsDomain, MsyncFlags, MsyncFlagsDomain, Prot, ProtDomain, madvise,
    mmap, mmap_anonymous, mprotect, munmap,
};

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl MapFlags {
    /// Keep placement and paging options, but always request private zero pages.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(crate) const fn private_anonymous(self) -> Self {
        Self::from_bits(self.bits() & !Self::SHARED.bits()).with(Self::PRIVATE).with(Self::ANONYMOUS)
    }
}

/// macOS's map calls, over libSystem, with the Linux layer's signatures.
#[cfg(target_os = "macos")]
pub(in crate::posix::io) mod on_macos {
    use core::{
        ffi::{c_int, c_void},
        ptr::NonNull,
    };

    use crate::{Errno, Fd, posix::types::off_t};

    /// libSystem's map calls the cold table does not hold (sys/mman.h).
    pub(in crate::posix::io) mod sys_mem {
        use core::ffi::{c_int, c_void};

        use crate::posix::types::off_t;

        // SAFETY: Darwin sys/mman.h uses pointer-sized size_t and signed 64-bit off_t.
        unsafe extern "C" {
            /// sys/mman.h: `void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t offset)`.
            #[blaze::noalloc(trusted = "POSIX mmap C syscall")]
            #[blaze::nopanic(trusted = "POSIX mmap C syscall")]
            pub(in crate::posix::io) fn mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, offset: off_t) -> *mut c_void;
            /// sys/mman.h: `int munmap(void *addr, size_t len)`.
            #[blaze::noalloc(trusted = "POSIX munmap C syscall")]
            #[blaze::nopanic(trusted = "POSIX munmap C syscall")]
            pub(in crate::posix::io) fn munmap(addr: *mut c_void, len: usize) -> c_int;
            /// sys/mman.h: `int mprotect(void *addr, size_t len, int prot)`.
            #[blaze::noalloc(trusted = "POSIX mprotect C syscall")]
            #[blaze::nopanic(trusted = "POSIX mprotect C syscall")]
            pub(in crate::posix::io) fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
            /// sys/mman.h: `int msync(void *addr, size_t len, int flags)`.
            #[blaze::noalloc(trusted = "POSIX msync C syscall")]
            #[blaze::nopanic(trusted = "POSIX msync C syscall")]
            pub(in crate::posix::io) fn msync(addr: *mut c_void, len: usize, flags: c_int) -> c_int;
        }
    }

    #[doc(hidden)]
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub enum ProtDomain {}

    impl crate::flags::Domain for ProtDomain {
        const NAME: &'static str = "Prot";
    }

    /// What a mapping's pages may be used for (`PROT_*`, sys/mman.h); [`Prot::NONE`]
    /// reserves. replaces libc::PROT_NONE.
    pub type Prot = crate::flags::Flags<u32, ProtDomain>;

    impl Prot {
        /// `PROT_READ`. replaces libc::PROT_READ.
        pub const READ: Self = Self::from_bits(1);
        /// `PROT_WRITE`. replaces libc::PROT_WRITE.
        pub const WRITE: Self = Self::from_bits(2);
        /// `PROT_EXEC`. replaces libc::PROT_EXEC.
        pub const EXEC: Self = Self::from_bits(4);
    }

    #[doc(hidden)]
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub enum MapFlagsDomain {}

    impl crate::flags::Domain for MapFlagsDomain {
        const NAME: &'static str = "MapFlags";
    }

    /// `mmap`'s flags (sys/mman.h, macOS's numbers).
    pub type MapFlags = crate::flags::Flags<u32, MapFlagsDomain>;

    impl MapFlags {
        /// `MAP_SHARED`. replaces libc::MAP_SHARED.
        pub const SHARED: Self = Self::from_bits(0x0001);
        /// `MAP_PRIVATE`. replaces libc::MAP_PRIVATE.
        pub const PRIVATE: Self = Self::from_bits(0x0002);
        /// `MAP_FIXED`: at the address given, replacing what is mapped there. replaces
        /// libc::MAP_FIXED.
        pub const FIXED: Self = Self::from_bits(0x0010);
        /// `MAP_NORESERVE`. replaces libc::MAP_NORESERVE.
        pub const NO_RESERVE: Self = Self::from_bits(0x0040);
        /// `MAP_NOCACHE`: pages of this mapping are not cached once unmapped.
        /// replaces libc::MAP_NOCACHE.
        pub const NO_CACHE: Self = Self::from_bits(0x0400);
        /// `MAP_JIT`: pages that may be made executable under the hardened runtime.
        pub const JIT: Self = Self::from_bits(0x0800);
        /// `MAP_ANON` (`MAP_ANONYMOUS`): zero pages, of no file. replaces libc::MAP_ANON,
        /// libc::MAP_ANONYMOUS.
        pub const ANONYMOUS: Self = Self::from_bits(0x1000);
    }

    /// What `madvise` tells the kernel about a range (sys/mman.h, macOS's numbers).
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Advice {
        /// `MADV_NORMAL`.
        Normal,
        /// `MADV_RANDOM`. replaces libc::MADV_RANDOM.
        Random,
        /// `MADV_SEQUENTIAL`. replaces libc::MADV_SEQUENTIAL.
        Sequential,
        /// `MADV_WILLNEED`. replaces libc::MADV_WILLNEED.
        WillNeed,
        /// `MADV_DONTNEED`: on macOS the pages may be dropped, and keep counting in the
        /// footprint until they are. replaces libc::MADV_DONTNEED.
        DontNeed,
        /// `MADV_FREE`.
        Free,
        /// `MADV_FREE_REUSABLE`: the pages leave the footprint now; their bytes are undefined
        /// until [`Advice::FreeReuse`]. replaces libc::MADV_FREE_REUSABLE.
        FreeReusable,
        /// `MADV_FREE_REUSE`: pages given back by [`Advice::FreeReusable`] are used again and
        /// count in the footprint. replaces libc::MADV_FREE_REUSE.
        FreeReuse,
        /// `MADV_PAGEOUT`: page out the range immediately (macOS).
        PageOut,
    }

    impl Advice {
        /// Its number (sys/mman.h).
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub(in crate::posix::io) const fn raw(self) -> c_int {
            match self {
                Advice::Normal => 0,
                Advice::Random => 1,
                Advice::Sequential => 2,
                Advice::WillNeed => 3,
                Advice::DontNeed => 4,
                Advice::Free => 5,
                Advice::FreeReusable => 7,
                Advice::FreeReuse => 8,
                Advice::PageOut => 10,
            }
        }
    }

    /// `MAP_FAILED` (sys/mman.h): `(void *)-1`.
    const MAP_FAILED: usize = usize::MAX;

    /// Translate libSystem's failure sentinel and reject address zero.
    ///
    /// # Safety
    /// Pass the fresh result of mmap for exactly `len` bytes before exposing it.
    #[blaze::noalloc]
    #[blaze::nopanic]
    unsafe fn mapped(at: *mut c_void, len: usize) -> Result<NonNull<u8>, Errno> {
        if at.addr() == MAP_FAILED {
            return Err(crate::posix::signal::errno());
        }
        if let Some(address) = non_null(at) {
            return Ok(address);
        }
        // SAFETY: zero is a successful mapping distinct from MAP_FAILED. We still
        // own its entire range and cannot transfer it to the caller as NonNull.
        super::super::said(unsafe { sys_mem::munmap(at, len) })?;
        Err(Errno::NoMem)
    }

    #[blaze::noalloc]
    #[blaze::nopanic(trusted = "NonNull::new aborts only in new_unchecked's check that the pointer is not null, which new itself tests before it calls it")]
    fn non_null(at: *mut c_void) -> Option<NonNull<u8>> {
        NonNull::new(at.cast::<u8>())
    }

    /// `mmap`: `len` bytes mapped, near `hint` when given (exactly there with
    /// [`MapFlags::FIXED`]), of `file` from `offset` or of zero pages. The signature of
    /// [`crate::linux::mmap`]. replaces libc::mmap, libc::MAP_FAILED (the `Err`).
    ///
    /// # Safety
    ///
    /// With [`MapFlags::FIXED`] no one uses any page the mapping replaces, including
    /// the last partial page. Prevent file changes or truncation that would invalidate
    /// accesses or violate the aliasing guarantees of references into the mapping.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn mmap(
        hint: Option<NonNull<u8>>,
        len: usize,
        prot: Prot,
        flags: MapFlags,
        file: Option<Fd>,
        offset: u64,
    ) -> Result<NonNull<u8>, Errno> {
        let hint = hint.map_or(core::ptr::null_mut(), |it| it.as_ptr().cast::<c_void>());
        let fd = file.map_or(-1, Fd::raw);
        let Ok(offset) = off_t::try_from(offset) else {
            return Err(Errno::Inval);
        };
        let prot = c_int::from_ne_bytes(prot.bits().to_ne_bytes());
        let flags = c_int::from_ne_bytes(flags.bits().to_ne_bytes());
        // SAFETY: the caller permits replacement of any fixed pages. The hint is
        // an address only and mapped receives the fresh result with its exact length.
        unsafe {
            let at = sys_mem::mmap(hint, len, prot, flags, fd, offset);
            mapped(at, len)
        }
    }

    /// Map private, anonymous zero pages. Keep the descriptor and offset literal
    /// at the libSystem call so a code record can prove it accesses no file.
    ///
    /// # Safety
    ///
    /// With [`MapFlags::FIXED`], nothing still uses any page being replaced.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn mmap_anonymous(
        hint: Option<NonNull<u8>>,
        len: usize,
        prot: Prot,
        flags: MapFlags,
    ) -> Result<NonNull<u8>, Errno> {
        let hint = hint.map_or(core::ptr::null_mut(), |it| it.as_ptr().cast::<c_void>());
        let flags = flags.private_anonymous();
        let prot = c_int::from_ne_bytes(prot.bits().to_ne_bytes());
        let flags = c_int::from_ne_bytes(flags.bits().to_ne_bytes());
        // SAFETY: any fixed pages are unused by contract. Anonymous mappings
        // take fd -1 and offset 0. The result and length go straight to mapped.
        unsafe { mapped(sys_mem::mmap(hint, len, prot, flags, -1, 0), len) }
    }

    /// `munmap`: the pages of `at..at + len` unmapped. replaces libc::munmap.
    ///
    /// # Safety
    ///
    /// No references, stack, code or concurrent accesses depend on any affected
    /// page during or after the call, including pages only partially covered.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn munmap(at: NonNull<u8>, len: usize) -> Result<(), Errno> {
        // SAFETY: the caller has retired all uses of the pages munmap removes.
        super::super::said(unsafe { sys_mem::munmap(at.as_ptr().cast(), len) }).map(|_| ())
    }

    /// `madvise`: `advice` about `at..at + len`, through the cold table. replaces
    /// libc::madvise.
    ///
    /// # Safety
    ///
    /// For [`Advice::DontNeed`], [`Advice::Free`] and [`Advice::FreeReusable`], nothing still
    /// accesses the affected pages until they are reclaimed and reinitialized.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn madvise(at: NonNull<u8>, len: usize, advice: Advice) -> Result<(), Errno> {
        // SAFETY: advice is a Darwin constant and discardable pages are idle by contract.
        super::super::said(unsafe { crate::macos::cold::madvise(at.as_ptr().cast(), len, advice.raw()) }).map(|_| ())
    }

    /// `mprotect`: the pages of `at..at + len` made usable for `prot` only. replaces
    /// libc::mprotect.
    ///
    /// # Safety
    ///
    /// The new protection permits all live references, accesses and execution
    /// on every affected page, including concurrent uses.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn mprotect(at: NonNull<u8>, len: usize, prot: Prot) -> Result<(), Errno> {
        let prot = c_int::from_ne_bytes(prot.bits().to_ne_bytes());
        // SAFETY: the caller guarantees all uses remain valid under the new permissions.
        super::super::said(unsafe { sys_mem::mprotect(at.as_ptr().cast(), len, prot) }).map(|_| ())
    }

    #[doc(hidden)]
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub enum MsyncFlagsDomain {}

    impl crate::flags::Domain for MsyncFlagsDomain {
        const NAME: &'static str = "MsyncFlags";
    }

    /// `msync`'s flags (sys/mman.h, macOS's numbers).
    pub type MsyncFlags = crate::flags::Flags<u32, MsyncFlagsDomain>;

    impl MsyncFlags {
        /// `MS_ASYNC`: the write-back is begun, not waited for. replaces libc::MS_ASYNC.
        pub const ASYNC: Self = Self::from_bits(0x0001);
        /// `MS_INVALIDATE`.
        pub const INVALIDATE: Self = Self::from_bits(0x0002);
        /// `MS_SYNC`: the write-back is waited for.
        pub const SYNC: Self = Self::from_bits(0x0010);
    }
}

/// replaces libc::msync, libc::MS_ASYNC, libc::MS_INVALIDATE, libc::MS_SYNC, libc::mincore.
/// Linux: [`crate::linux::fdctl::msync`], [`crate::linux::fdctl::mincore`], raw system calls.
#[cfg(target_os = "linux")]
pub use crate::linux::fdctl::{MsyncFlags, mincore, msync};

/// `msync`: the dirty pages of the shared file mapping `at..at + len` written back to the
/// file, waited for or begun as `flags` says. replaces libc::msync.
///
/// # Safety
///
/// `at..at + len` is a mapping of this process, `at` page-aligned. Any page
/// invalidation requested by `flags` must preserve all live Rust references.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn msync(at: NonNull<u8>, len: usize, flags: MsyncFlags) -> Result<(), Errno> {
    let flags = c_int::from_ne_bytes(flags.bits().to_ne_bytes());
    // SAFETY: the caller supplies a page-aligned mapping and permits the specified invalidation.
    let result = unsafe { on_macos::sys_mem::msync(at.as_ptr().cast::<c_void>(), len, flags) };
    super::said(result).map(|_| ())
}

/// `mincore`: which pages of `at..at + len` are resident, one byte a page into `held` (bit 0
/// set for a resident page). [`Errno::NoMem`] where part of the range is not mapped. replaces
/// libc::mincore.
///
/// # Safety
///
/// Supply a page-aligned address and one byte of `held` per page, including
/// any partial last page. Invalid alignment or insufficient space returns `Errno::Inval`.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
pub unsafe fn mincore(at: NonNull<u8>, len: usize, held: &mut [u8]) -> Result<(), Errno> {
    use crate::posix::thread::{_SC_PAGESIZE, sysconf};

    // sysconf can return -1 without setting errno for an indeterminate limit.
    crate::posix::signal::set_errno(Errno::from_raw(0));
    let Ok(page) = usize::try_from(sysconf(_SC_PAGESIZE)) else {
        return Err(crate::posix::signal::last_errno_or(Errno::Io));
    };
    if !page.is_power_of_two() {
        return Err(Errno::Io);
    }
    let address = at.as_ptr().addr();
    let mask = page.wrapping_sub(1);
    let rounded = len.checked_add(mask).ok_or(Errno::Inval)? & !mask;
    let pages = rounded.wrapping_shr(page.trailing_zeros());
    if address & mask != 0 || address.checked_add(rounded).is_none() || held.len() < pages {
        return Err(Errno::Inval);
    }
    // SAFETY: the kernel inspects page tables only. Alignment and capacity above
    // ensure its one-byte-per-page output fits the exclusive slice for this call.
    let result = unsafe { crate::macos::cold::mincore(at.as_ptr().cast_const().cast(), len, held.as_mut_ptr().cast()) };
    super::said(result).map(|_| ())
}
