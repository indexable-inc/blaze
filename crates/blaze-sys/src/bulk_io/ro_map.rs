//! A single read-only view over a file with stable backing bytes.

use core::{ops::Deref, ptr::NonNull};

use super::{BulkError, BulkOp, BulkStats};

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use crate::linux::{Advice, CWD, MapFlags, OpenFlags, Prot, madvise, mmap, munmap, openat, task::fstat as stat_fd};
#[cfg(target_os = "macos")]
use crate::posix::{
    io::{Advice, CWD, MapFlags, OpenFlags, Prot, madvise, mmap, munmap, openat},
    proc::stat_fd,
};
#[cfg(unix)]
use crate::{Fd, Path};

/// A read-only mapping whose backing file must remain stable for the mapping's lifetime.
pub struct SealedRoMap {
    base: NonNull<u8>,
    len: usize,
}

// SAFETY: the map owns its address range and construction requires stable mapped bytes.
unsafe impl Send for SealedRoMap {}
// SAFETY: every accessor shares the same read-only, stable bytes.
unsafe impl Sync for SealedRoMap {}

impl SealedRoMap {
    /// Maps the entire sealed/immutable file named by `path` read-only.
    ///
    /// # Safety
    /// The caller must guarantee the backing file is immutable/sealed (for example a finalized
    /// content-addressed CAS segment) and will not be modified or truncated while this mapping
    /// exists. Concurrent mutation or truncation of an `mmap`-backed slice is undefined behavior.
    #[blaze::noalloc]
    pub unsafe fn open_path(path: &[u8], stats: &mut BulkStats) -> Result<Self, BulkError> {
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        {
            let mut buffer = [0; super::UNIX_PATH_BYTES];
            let path = super::unix_path(path, &mut buffer, 0)?;
            // SAFETY: caller upholds the immutable backing-file contract.
            unsafe { Self::open_at(CWD, path, stats) }
        }
        #[cfg(windows)]
        {
            use crate::windows::{
                Handle, OwnedHandle,
                foundation::GENERIC_READ,
                fs::{FILE_ATTRIBUTE_NORMAL, FILE_SHARE_DELETE, FILE_SHARE_READ, OPEN_EXISTING, create_file, get_file_size},
                memory::{PrefetchVirtualMemory, WIN32_MEMORY_RANGE_ENTRY, create_file_mapping_read_only, map_view_read_only},
            };

            let mut buffer = [0; 1024];
            let path = super::windows::wide_path(path, &mut buffer, 0)?;
            // `CreateFileMappingW(PAGE_READONLY)` requires `GENERIC_READ`.
            let raw = create_file(
                path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_DELETE,
                OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL,
            ).map_err(|error| BulkError::Os { op: BulkOp::Open, errno: error.to_errno() })?;
            // SAFETY: create_file returned a new, unowned kernel handle.
            let file = unsafe { OwnedHandle::from_raw(raw) };
            let size = get_file_size(file.handle())
                .map_err(|error| BulkError::Os { op: BulkOp::Stat, errno: error.to_errno() })?;
            let len = checked_len(size)?;
            if len == 0 {
                return Ok(Self::empty());
            }
            let raw = create_file_mapping_read_only(file.handle())
                .map_err(|error| BulkError::Os { op: BulkOp::RoMap, errno: error.to_errno() })?;
            // SAFETY: create_file_mapping_read_only returned a new, unowned section handle.
            let section = unsafe { OwnedHandle::from_raw(raw) };
            let base = map_view_read_only(section.handle(), 0, len)
                .map_err(|error| BulkError::Os { op: BulkOp::RoMap, errno: error.to_errno() })?;
            let range = WIN32_MEMORY_RANGE_ENTRY {
                VirtualAddress: base.as_ptr(),
                NumberOfBytes: len,
            };
            // SAFETY: INVALID is the current-process pseudo-handle and range describes our view.
            if !unsafe { PrefetchVirtualMemory(Handle::INVALID, 1, &range, 0) }.is_true() {
                // Demand paging still supplies the bytes if Windows declines prefetch.
            }
            stats.mmap_ro_maps = stats.mmap_ro_maps.saturating_add(1);
            Ok(Self { base: base.cast(), len })
        }
        #[cfg(not(any(
            target_os = "macos",
            windows,
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        )))]
        {
            let _ = (path, stats);
            Err(BulkError::UnsupportedTarget { op: BulkOp::RoMap })
        }
    }

    /// Opens and maps a sealed/immutable file relative to `dir`.
    ///
    /// # Safety
    /// The caller must guarantee the backing file is immutable/sealed and will not be modified or
    /// truncated while this mapping exists.
    #[cfg(unix)]
    #[blaze::noalloc]
    pub unsafe fn open_at(dir: Fd, path: Path<'_>, stats: &mut BulkStats) -> Result<Self, BulkError> {
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        {
            let file = openat(dir, path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)
                .map_err(|errno| BulkError::Os { op: BulkOp::Open, errno })?;
            let len = checked_len(file_size(file.fd())?)?;
            // SAFETY: caller upholds the immutable backing-file contract.
            unsafe { Self::from_fd(file.fd(), len, stats) }
        }
        #[cfg(not(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        )))]
        {
            let _ = (dir, path, stats);
            Err(BulkError::UnsupportedTarget { op: BulkOp::RoMap })
        }
    }

    /// Maps `len` bytes starting at file offset zero. The descriptor can close after this call.
    ///
    /// # Safety
    /// The caller must guarantee the backing file is immutable/sealed and will not be modified or
    /// truncated below `len` bytes while this mapping exists.
    #[cfg(unix)]
    #[blaze::noalloc]
    pub unsafe fn from_fd(fd: Fd, len: usize, stats: &mut BulkStats) -> Result<Self, BulkError> {
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        {
            if len == 0 {
                return Ok(Self::empty());
            }
            if len > usize::from_ne_bytes(isize::MAX.to_ne_bytes()) {
                return Err(BulkError::InvalidArg { op: BulkOp::RoMap, what: "mapping exceeds isize::MAX" });
            }
            if crate::usize_to_u64(len) > file_size(fd)? {
                return Err(BulkError::InvalidArg {
                    op: BulkOp::RoMap,
                    what: "mapping length exceeds file size",
                });
            }
            // SAFETY: mmap chooses a fresh range and the caller guarantees stable backing bytes.
            let base = unsafe { mmap(None, len, Prot::READ, MapFlags::PRIVATE, Some(fd), 0) }
                .map_err(|errno| BulkError::Os { op: BulkOp::RoMap, errno })?;
            #[cfg(target_os = "linux")]
            // SAFETY: base and len describe the live mapping.
            if let Err(_errno) = unsafe { madvise(base, len, Advice::HugePage) } {
                // The mapping works with ordinary pages when huge pages are unavailable.
            }
            // SAFETY: base and len describe the live mapping.
            if let Err(_errno) = unsafe { madvise(base, len, Advice::WillNeed) } {
                // Demand paging still supplies the bytes if the kernel declines read-ahead.
            }
            stats.mmap_ro_maps = stats.mmap_ro_maps.saturating_add(1);
            Ok(Self { base, len })
        }
        #[cfg(not(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        )))]
        {
            let _ = (fd, len, stats);
            Err(BulkError::UnsupportedTarget { op: BulkOp::RoMap })
        }
    }

    #[cfg(any(
        target_os = "macos",
        windows,
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    const fn empty() -> Self {
        Self { base: NonNull::dangling(), len: 0 }
    }

    #[blaze::noalloc]
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: the view stays live through the borrow, has immutable bytes and fits isize.
        // The empty view uses a non-null aligned dangling pointer.
        unsafe { core::slice::from_raw_parts(self.base.as_ptr(), self.len) }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

#[cfg(any(
    target_os = "macos",
    windows,
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn checked_len(size: u64) -> Result<usize, BulkError> {
    match isize::try_from(size) {
        Ok(len) => Ok(len.unsigned_abs()),
        Err(_overflow) => Err(BulkError::InvalidArg { op: BulkOp::RoMap, what: "mapping exceeds isize::MAX" }),
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[blaze::noalloc]
fn file_size(fd: Fd) -> Result<u64, BulkError> {
    let size = stat_fd(fd).map_err(|errno| BulkError::Os { op: BulkOp::Stat, errno })?.st_size;
    if size < 0 {
        return Err(BulkError::InvalidArg { op: BulkOp::Stat, what: "negative file length" });
    }
    Ok(u64::from_ne_bytes(size.to_ne_bytes()))
}

impl AsRef<[u8]> for SealedRoMap {
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl Deref for SealedRoMap {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl Drop for SealedRoMap {
    fn drop(&mut self) {
        if self.len != 0 {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
            ))]
            // SAFETY: this is our mapping and no borrows survive Drop.
            if let Err(_errno) = unsafe { munmap(self.base, self.len) } {
                // Drop cannot report a leaked mapping. The OS removes it at process exit.
            }
            #[cfg(windows)]
            // SAFETY: this is our view and no borrows survive Drop.
            if let Err(_error) = unsafe { crate::windows::memory::unmap_view(self.base.cast()) } {
                // Drop cannot report a leaked view. Windows removes it at process exit.
            }
        }
    }
}
