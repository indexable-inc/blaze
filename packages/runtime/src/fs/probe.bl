//! Thin OS runtime probe for [`FsCaps`] (`blaze_runtime::fs::probe`).
//!
//! Kept outside `#![blaze::sans_io]` `fs::opts` (Rule 14) because it invokes the kernel via
//! already-existing safe `blaze-sys` calls (Rule 87: zero new raw syscalls in `runtime`, zero
//! `unsafe`, zero heap allocations, zero `core::fmt`, zero `as` casts).
//!
//! Callers probe once per mount root (Rule 74 `verify-once`) and thread the resulting [`FsCaps`]
//! value into pure sans-IO planners in [`crate::fs::opts`].

#![forbid(unsafe_code)]

use super::opts::FsCaps;

/// Maximum path bytes accepted by [`probe_dir_caps`] without heap allocation (POSIX `PATH_MAX`).
#[cfg(any(target_os = "macos", target_os = "linux"))]
const PROBE_PATH_BUF_BYTES: usize = 4096;

/// Typed failure returned by [`probe_dir_caps`] and [`probe_fd_caps`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Debug))]
pub enum FsProbeError {
    /// Path was empty or contained an interior NUL byte.
    InvalidPath,
    /// Path exceeded the fixed stack buffer (`4095` bytes).
    PathTooLong,
    /// Directory path does not exist (`ENOENT`).
    NotFound,
    /// Permission denied opening the directory (`EACCES` / `EPERM`).
    PermissionDenied,
    /// Path did not name a directory (`ENOTDIR`).
    NotADirectory,
    /// Unmapped OS error with its target-native `errno` number.
    Os { errno_raw: u16 },
    /// Runtime probing is not wired on this target OS yet (Rule 3: never guess capabilities).
    UnsupportedTarget,
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[inline]
#[must_use]
const fn map_errno(errno: blaze_sys::Errno) -> FsProbeError {
    match errno {
        blaze_sys::Errno::NoEnt => FsProbeError::NotFound,
        blaze_sys::Errno::Acces | blaze_sys::Errno::Perm => FsProbeError::PermissionDenied,
        blaze_sys::Errno::NotDir => FsProbeError::NotADirectory,
        blaze_sys::Errno::NameTooLong => FsProbeError::PathTooLong,
        blaze_sys::Errno::Inval => FsProbeError::InvalidPath,
        other => FsProbeError::Os { errno_raw: other.raw() },
    }
}

/// Probes [`FsCaps`] for an already-open file or directory descriptor using existing safe
/// `blaze-sys` `fstatfs` bindings (zero `unsafe`, zero heap allocations).
#[cfg(any(target_os = "macos", target_os = "linux"))]
#[inline]
pub fn probe_fd_caps(fd: blaze_sys::Fd) -> Result<FsCaps, FsProbeError> {
    #[cfg(target_os = "macos")]
    {
        let st = blaze_sys::posix::proc::stat_fs_fd(fd).map_err(map_errno)?;
        let mut name = [0u8; 16];
        let mut i = 0usize;
        while i < name.len() {
            name[i] = st.f_fstypename[i].to_ne_bytes()[0];
            i += 1;
        }
        Ok(FsCaps::from_fstype_name(&name, st.f_bsize))
    }
    #[cfg(target_os = "linux")]
    {
        let st = blaze_sys::linux::fstatfs(fd).map_err(map_errno)?;
        let magic = u64::from_ne_bytes(st.kind.to_ne_bytes());
        let block_size = u32::try_from(st.block_size).unwrap_or(0);
        Ok(FsCaps::from_statfs_magic(magic, block_size))
    }
}

/// Probes [`FsCaps`] once for a directory path on the live OS (Rule 74 `verify-once`).
///
/// Opens `dir_path` with `O_DIRECTORY | O_CLOEXEC` and queries `fstatfs` via `blaze-sys` with
/// zero heap allocation and zero `unsafe`.
pub fn probe_dir_caps(dir_path: &str) -> Result<FsCaps, FsProbeError> {
    if dir_path.is_empty() {
        return Err(FsProbeError::InvalidPath);
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        let mut path_buf = [0u8; PROBE_PATH_BUF_BYTES];
        let sys_path =
            blaze_sys::Path::in_buffer(dir_path.as_bytes(), &mut path_buf).map_err(map_errno)?;
        let flags = blaze_sys::posix::io::OpenFlags::DIRECTORY
            | blaze_sys::posix::io::OpenFlags::CLOSE_ON_EXEC;
        let owned = blaze_sys::posix::io::open(sys_path, flags, 0).map_err(map_errno)?;
        probe_fd_caps(owned.fd())
    }

    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let _ = dir_path;
        Err(FsProbeError::UnsupportedTarget)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::opts::{
        CopyPlan, CopyPolicy, DirScanPlan, FileLen, FsKind, SyncPlan,
    };

    #[test]
    fn probe_dir_caps_refuses_invalid_and_missing_paths() {
        assert_eq!(probe_dir_caps(""), Err(FsProbeError::InvalidPath));
        assert_eq!(probe_dir_caps("/tmp\0bad"), Err(FsProbeError::InvalidPath));
        assert_eq!(
            probe_dir_caps("/nonexistent-blaze-fs-opts-probe-dir-99999"),
            Err(FsProbeError::NotFound)
        );
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn probe_dir_caps_detects_macos_apfs_mount() {
        let caps = probe_dir_caps("/tmp").expect("probe /tmp on macOS");
        assert_eq!(caps.kind(), FsKind::Apfs);
        assert!(caps.block_size_bytes().is_power_of_two());
        assert!(caps.supports_reflink_cow());
        assert!(caps.supports_barrier_sync());
        assert!(caps.supports_punch_hole());
        assert!(caps.supports_preallocate());
        assert!(caps.supports_bulk_dir_scan());
        assert!(caps.supports_direct_io());
        assert_eq!(
            caps.plan_copy(FileLen(65536), CopyPolicy::RequireReflinkCow),
            Ok(CopyPlan::ReflinkCow)
        );
        assert_eq!(caps.plan_cow_commit_sync().phase1_data_pages, SyncPlan::BarrierOrdered);
        assert_eq!(caps.plan_cow_commit_sync().phase2_superblock, SyncPlan::FullDurable);
        assert!(matches!(caps.plan_dir_scan(), DirScanPlan::BulkAttr { .. }));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn probe_dir_caps_succeeds_on_linux_root() {
        let caps = probe_dir_caps("/").expect("probe / on Linux");
        assert!(caps.block_size_bytes().is_power_of_two());
        assert!(caps.dio_align_bytes().is_power_of_two());
    }
}
