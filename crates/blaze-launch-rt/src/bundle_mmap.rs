//! Zero-copy read-only `mmap(MAP_PRIVATE)` bundle payload slice and boot-scoped verification
//! proof token for standalone `--bundle` executables (Rules 16, 23, 51, 54, 74).
//!
//! Replaces the old heap buffer + `pread` + per-launch 150 MiB BLAKE3 re-hash in `blaze-launcher`:
//! - [`MmapBundleSlice`] maps `[payload_offset .. payload_offset + payload_len]` directly from the
//!   executable's kernel page cache (zero heap copy, unmapped automatically on `Drop`).
//! - [`VerifiedBundleProof`] is an unforgeable token required by `run_mode::bundle_start` and
//!   `run_mode::run_bundle`: on the first launch of a `(boot_id, dev, ino, size, mtime, offset,
//!   len, digest_prefix)` tuple (or when `force_verify` is set), it runs full `trailer.verify`
//!   once and records an owner-private (`0600`, `O_NOFOLLOW`, `st_uid == geteuid()`) boot-scoped
//!   marker; subsequent invocations within the same boot verify the 96-byte marker + `BZBA01`
//!   header magic in O(1) without re-hashing the 150 MiB binary.

use core::ptr::NonNull;

use blaze_export::bundle::{BundleError, Trailer};
use blaze_sys::posix::io::OwnedFd;
use blaze_sys::posix::{io, proc, thread};
use blaze_sys::{Errno, Fd, Path as SysPath};

const MARKER_MAGIC: [u8; 8] = *b"BZBV01\0\0";
const MARKER_MAC_DOMAIN: &str = "blaze bundle verified marker mac 1";
const MARKER_NAME_DOMAIN: &str = "blaze bundle verified marker name 1";
/// 8 (magic) + 16 (boot_id) + 8*6 (dev, ino, size, mtime_sec, mtime_nsec, payload_offset)
/// + 8 (payload_len) + 8 (digest_prefix) + 16 (MAC) = 104 bytes.
const MARKER_LEN: usize = 8 + 16 + 8 * 7 + 8 + 16;

/// Zero-copy read-only `MAP_PRIVATE` view of a standalone bundle's `BZBA01` payload slice.
pub struct MmapBundleSlice {
    map_ptr: NonNull<u8>,
    map_len: usize,
    slice_off: usize,
    slice_len: usize,
}

impl MmapBundleSlice {
    /// Maps `[payload_offset .. payload_offset + payload_len]` from open regular file `fd`
    /// read-only via `mmap(MAP_PRIVATE)`, aligning down to `page_size` so unaligned Mach-O / ELF
    /// bundle payload offsets require zero heap copy.
    pub fn map_fd(
        fd: Fd,
        payload_offset: u64,
        payload_len: usize,
        page_size: usize,
    ) -> Result<Self, Errno> {
        if payload_len == 0 || page_size == 0 || !page_size.is_power_of_two() {
            return Err(Errno::Inval);
        }
        // mmap can succeed beyond EOF and fault only when a reader touches the mapping.
        let st = proc::stat_fd(fd)?;
        if (st.st_mode & proc::S_IFMT) != proc::S_IFREG {
            return Err(Errno::Inval);
        }
        let file_size = u64::try_from(st.st_size).map_err(|_| Errno::Inval)?;
        let payload_len_u64 = u64::try_from(payload_len).map_err(|_| Errno::Inval)?;
        let payload_end = payload_offset.checked_add(payload_len_u64).ok_or(Errno::Inval)?;
        if payload_end > file_size {
            return Err(Errno::Inval);
        }
        let page_u64 = u64::try_from(page_size).map_err(|_| Errno::Inval)?;
        let aligned_off = payload_offset & !(page_u64 - 1);
        let slice_off = usize::try_from(payload_offset - aligned_off).map_err(|_| Errno::Inval)?;
        let map_len = slice_off.checked_add(payload_len).ok_or(Errno::Inval)?;
        // SAFETY: read-only private mapping of regular executable file `fd` at page-aligned
        // `aligned_off`; `Drop` calls `munmap` once after `load_image_bytes` finishes copying
        // executable/data slabs into `NativeMemory`.
        let map_ptr = unsafe {
            io::mmap(None, map_len, io::Prot::READ, io::MapFlags::PRIVATE, Some(fd), aligned_off)
        }?;
        Ok(Self { map_ptr, map_len, slice_off, slice_len: payload_len })
    }

    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        // SAFETY: `self.map_ptr..self.map_ptr + self.map_len` is a valid read-only private
        // mapping owned exclusively by `self`, and `slice_off + slice_len == map_len`.
        let mapped = unsafe { core::slice::from_raw_parts(self.map_ptr.as_ptr(), self.map_len) };
        &mapped[self.slice_off..self.slice_off + self.slice_len]
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.slice_len
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.slice_len == 0
    }
}

impl Drop for MmapBundleSlice {
    fn drop(&mut self) {
        // SAFETY: `self.map_ptr` and `self.map_len` came directly from `io::mmap` in `map_fd` and
        // are unmapped once here.
        let _ = unsafe { io::munmap(self.map_ptr, self.map_len) };
    }
}

/// Complete boot-scoped file identity of a standalone `--bundle` executable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BundleStamp {
    pub boot_id: [u8; 16],
    pub dev: u64,
    pub ino: u64,
    pub size: u64,
    pub mtime_sec: i64,
    pub mtime_nsec: i64,
    pub payload_offset: u64,
    pub payload_len: u64,
    pub digest_prefix: [u8; 8],
}

impl BundleStamp {
    fn encode_marker(&self) -> [u8; MARKER_LEN] {
        let mut buf = [0u8; MARKER_LEN];
        buf[0..8].copy_from_slice(&MARKER_MAGIC);
        buf[8..24].copy_from_slice(&self.boot_id);
        buf[24..32].copy_from_slice(&self.dev.to_le_bytes());
        buf[32..40].copy_from_slice(&self.ino.to_le_bytes());
        buf[40..48].copy_from_slice(&self.size.to_le_bytes());
        buf[48..56].copy_from_slice(&self.mtime_sec.to_le_bytes());
        buf[56..64].copy_from_slice(&self.mtime_nsec.to_le_bytes());
        buf[64..72].copy_from_slice(&self.payload_offset.to_le_bytes());
        buf[72..80].copy_from_slice(&self.payload_len.to_le_bytes());
        buf[80..88].copy_from_slice(&self.digest_prefix);
        let mac = blaze_blake3::derive_key(MARKER_MAC_DOMAIN, &buf[0..88]);
        buf[88..104].copy_from_slice(&mac[0..16]);
        buf
    }

    fn marker_filename(&self) -> [u8; 36] {
        let body = self.encode_marker();
        let name_hash = blaze_blake3::derive_key(MARKER_NAME_DOMAIN, &body[0..88]);
        let mut out = [0u8; 36];
        out[0..3].copy_from_slice(b"bv-");
        let _ = blaze_hex::encode_into(&name_hash[0..16], &mut out[3..35]);
        out[35] = 0;
        out
    }
}

/// Causal outcome reported by [`VerifiedBundleProof::verify_or_reuse_boot_marker`] (Rule 23).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BundleVerifyOutcome {
    /// Matched a valid owner-private boot-scoped marker + `BZBA01` magic: 0 full-payload hashing.
    ReusedBootMarker,
    /// Ran full BLAKE3 `trailer.verify` and wrote the boot-scoped marker for subsequent runs.
    HashedAndCached,
    /// Ran full BLAKE3 `trailer.verify` without caching (e.g. `force_verify` or no boot/cache dir).
    HashedNoCache,
}

/// Unforgeable proof token certifying that a [`MmapBundleSlice`] has passed `BZBUNDL1` BLAKE3
/// verification at least once during the current OS boot (or unconditionally under `force_verify`).
///
/// Required by `run_mode::bundle_start` and `run_mode::run_bundle` so standalone bundle launch can
/// neither heap-copy nor skip verification by construction (Rule 54, Rule 74).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedBundleProof(());

impl VerifiedBundleProof {
    /// Verifies `slice` unconditionally against `trailer`, ignoring any boot-scoped marker.
    pub fn verify_always(
        slice: &MmapBundleSlice,
        trailer: &Trailer,
    ) -> Result<Self, BundleError> {
        trailer.verify(slice.as_bytes())?;
        Ok(Self(()))
    }

    /// Reuses an existing owner-private boot-scoped marker in `cache_dir` when `stamp` is `Some`
    /// and `!force_verify`; otherwise runs full `trailer.verify(slice.as_bytes())` once and
    /// persists the marker atomically.
    pub fn verify_or_reuse_boot_marker(
        slice: &MmapBundleSlice,
        trailer: &Trailer,
        stamp: Option<BundleStamp>,
        cache_dir: Option<&[u8]>,
        force_verify: bool,
    ) -> Result<(Self, BundleVerifyOutcome), BundleError> {
        let bytes = slice.as_bytes();
        if u64::try_from(bytes.len()).map_err(|_| BundleError::Bounds)? != trailer.payload_len {
            return Err(BundleError::Bounds);
        }
        let Some(stamp) = stamp else {
            trailer.verify(bytes)?;
            return Ok((Self(()), BundleVerifyOutcome::HashedNoCache));
        };
        let Some(dir_bytes) = cache_dir else {
            trailer.verify(bytes)?;
            return Ok((Self(()), BundleVerifyOutcome::HashedNoCache));
        };

        let expected_marker = stamp.encode_marker();
        let filename_z = stamp.marker_filename();
        let filename_slice = &filename_z[..35];

        if !force_verify
            && bytes.starts_with(&blaze_launch::bundle_archive::MAGIC)
            && check_boot_marker(dir_bytes, filename_slice, &expected_marker)
        {
            return Ok((Self(()), BundleVerifyOutcome::ReusedBootMarker));
        }

        // Cache miss, stale/tampered marker, or explicit `--verify-bundle` / `BLAZE_VERIFY_BUNDLE`:
        // run full BLAKE3 verification over the mapped payload once.
        trailer.verify(bytes)?;
        let cached = write_boot_marker(dir_bytes, filename_slice, &expected_marker);
        let outcome = if cached {
            BundleVerifyOutcome::HashedAndCached
        } else {
            BundleVerifyOutcome::HashedNoCache
        };
        Ok((Self(()), outcome))
    }
}

fn open_marker_dir(dir_bytes: &[u8]) -> Option<OwnedFd> {
    let mut buf = [0u8; 4096];
    let path = SysPath::in_buffer(dir_bytes, &mut buf).ok()?;
    let flags = io::OpenFlags::READ
        .with(io::OpenFlags::DIRECTORY)
        .with(io::OpenFlags::CLOSE_ON_EXEC);
    match io::open(path, flags, 0) {
        Ok(fd) => Some(fd),
        Err(Errno::NoEnt) => {
            // Try creating the leaf cache directory `0700` (e.g. `~/.blaze/bundle-verified`).
            let _ = io::mkdirat(io::CWD, path, 0o700);
            io::open(path, flags, 0).ok()
        }
        Err(_) => None,
    }
}

fn check_boot_marker(
    dir_bytes: &[u8],
    filename: &[u8],
    expected: &[u8; MARKER_LEN],
) -> bool {
    let Some(dir_fd) = open_marker_dir(dir_bytes) else {
        return false;
    };
    let mut name_buf = [0u8; 64];
    let Ok(name_path) = SysPath::in_buffer(filename, &mut name_buf) else {
        return false;
    };
    let flags = io::OpenFlags::READ
        .with(io::OpenFlags::NO_FOLLOW)
        .with(io::OpenFlags::CLOSE_ON_EXEC);
    let Ok(file) = io::openat(dir_fd.fd(), name_path, flags, 0) else {
        return false;
    };
    let Ok(st) = proc::stat_fd(file.fd()) else {
        return false;
    };
    // Trust gate: must be an owner-private (`0600`) regular file owned by effective UID with exact size.
    if (st.st_mode & proc::S_IFMT) != proc::S_IFREG
        || st.st_uid != thread::geteuid()
        || (st.st_mode & 0o077) != 0
        || st.st_size != MARKER_LEN as i64
    {
        return false;
    }
    let mut got = [0u8; MARKER_LEN];
    let mut read_total = 0usize;
    while read_total < MARKER_LEN {
        match io::pread(file.fd(), &mut got[read_total..], read_total as u64) {
            Ok(0) => return false,
            Ok(n) => read_total += n,
            Err(Errno::Intr) => continue,
            Err(_) => return false,
        }
    }
    got == *expected
}

fn write_boot_marker(
    dir_bytes: &[u8],
    filename: &[u8],
    marker: &[u8; MARKER_LEN],
) -> bool {
    let Some(dir_fd) = open_marker_dir(dir_bytes) else {
        return false;
    };
    let mut target_buf = [0u8; 64];
    let Ok(target_path) = SysPath::in_buffer(filename, &mut target_buf) else {
        return false;
    };
    let pid = thread::getpid();
    let mut tmp_bytes = [0u8; 64];
    let prefix = b".tmp-";
    if prefix.len() + filename.len() + 12 >= tmp_bytes.len() {
        return false;
    }
    let mut at = 0usize;
    tmp_bytes[at..at + prefix.len()].copy_from_slice(prefix);
    at += prefix.len();
    tmp_bytes[at..at + filename.len()].copy_from_slice(filename);
    at += filename.len();
    tmp_bytes[at] = b'-';
    at += 1;
    let pid_bytes = u32::try_from(pid).unwrap_or(0).to_be_bytes();
    let _ = blaze_hex::encode_into(&pid_bytes, &mut tmp_bytes[at..at + 8]);
    at += 8;
    let mut tmp_buf = [0u8; 80];
    let Ok(tmp_path) = SysPath::in_buffer(&tmp_bytes[..at], &mut tmp_buf) else {
        return false;
    };
    let flags = io::OpenFlags::WRITE
        .with(io::OpenFlags::CREATE)
        .with(io::OpenFlags::EXCLUSIVE)
        .with(io::OpenFlags::NO_FOLLOW)
        .with(io::OpenFlags::CLOSE_ON_EXEC);
    let Ok(tmp_file) = io::openat(dir_fd.fd(), tmp_path, flags, 0o600) else {
        return false;
    };
    let mut written = 0usize;
    while written < marker.len() {
        match io::write(tmp_file.fd(), &marker[written..]) {
            Ok(0) => {
                drop(tmp_file);
                let _ = proc::unlink_at(dir_fd.fd(), tmp_path, proc::Unlink::File);
                return false;
            }
            Ok(n) => written += n,
            Err(Errno::Intr) => continue,
            Err(_) => {
                drop(tmp_file);
                let _ = proc::unlink_at(dir_fd.fd(), tmp_path, proc::Unlink::File);
                return false;
            }
        }
    }
    drop(tmp_file);
    if proc::rename_at(dir_fd.fd(), tmp_path, dir_fd.fd(), target_path).is_err() {
        let _ = proc::unlink_at(dir_fd.fd(), tmp_path, proc::Unlink::File);
        return false;
    }
    true
}

#[cfg(test)]
mod tests {
    use std::os::fd::AsRawFd as _;
    use std::os::unix::ffi::OsStrExt as _;

    use super::*;

    fn make_payload() -> std::vec::Vec<u8> {
        let mut payload = std::vec::Vec::with_capacity(8192);
        payload.extend_from_slice(&blaze_launch::bundle_archive::MAGIC);
        for i in 0..(8192 - blaze_launch::bundle_archive::MAGIC.len()) {
            payload.push((i.wrapping_mul(31) ^ 0x5A) as u8);
        }
        payload
    }

    fn trailer_for(offset: u64, payload: &[u8]) -> Trailer {
        let hash = blaze_blake3::hash(payload);
        let mut prefix = [0u8; 8];
        prefix.copy_from_slice(&hash[0..8]);
        Trailer {
            payload_offset: offset,
            payload_len: payload.len() as u64,
            digest_prefix: prefix,
        }
    }

    #[test]
    fn mmap_bundle_slice_checks_extent_through_exact_eof() {
        let dir = blaze_core::temp::TempDir::new("blaze-bundle-extent").expect("temp dir");
        let path = dir.path().join("bundle");
        std::fs::write(&path, b"abcd").expect("write bundle");
        let file = std::fs::File::open(&path).expect("open bundle");
        let fd = Fd::new(file.as_raw_fd());
        let page = crate::sys::page().expect("page");

        for (offset, len) in [(1, 4), (5, 1), (u64::MAX, 2)] {
            assert!(
                matches!(MmapBundleSlice::map_fd(fd, offset, len, page), Err(Errno::Inval)),
                "offset={offset}, len={len}"
            );
        }
        let slice = MmapBundleSlice::map_fd(fd, 1, 3, page).expect("extent ends at EOF");
        assert_eq!(slice.as_bytes(), b"bcd");
    }

    #[test]
    fn mmap_bundle_slice_rejects_directory() {
        let dir = blaze_core::temp::TempDir::new("blaze-bundle-directory").expect("temp dir");
        let directory = std::fs::File::open(dir.path()).expect("open directory");
        let fd = Fd::new(directory.as_raw_fd());
        let page = crate::sys::page().expect("page");
        assert!(matches!(MmapBundleSlice::map_fd(fd, 0, 1, page), Err(Errno::Inval)));
    }

    #[test]
    fn mmap_bundle_slice_maps_unaligned_offset_and_reuses_boot_marker() {
        let dir = blaze_core::temp::TempDir::new("blaze-bundle-mmap").expect("temp dir");
        let exe_path = dir.path().join("bundle-bin");
        let cache_dir = dir.path().join("cache");
        std::fs::create_dir_all(&cache_dir).expect("cache dir");

        let payload = make_payload();
        let unaligned_offset = 137u64;
        let mut file_bytes = std::vec![0xCCu8; unaligned_offset as usize];
        file_bytes.extend_from_slice(&payload);
        let trailer = trailer_for(unaligned_offset, &payload);
        file_bytes.extend_from_slice(&trailer.encode());
        std::fs::write(&exe_path, &file_bytes).expect("write bundle");

        let mut pbuf = [0u8; 4096];
        let sys_path = SysPath::in_buffer(exe_path.as_os_str().as_bytes(), &mut pbuf).expect("path");
        let fd = io::open(sys_path, io::OpenFlags::READ.with(io::OpenFlags::CLOSE_ON_EXEC), 0)
            .expect("open");
        let st = proc::stat_fd(fd.fd()).expect("stat");
        let page = crate::sys::page().expect("page");

        let slice = MmapBundleSlice::map_fd(fd.fd(), unaligned_offset, payload.len(), page)
            .expect("mmap slice");
        assert_eq!(slice.as_bytes(), payload.as_slice(), "unaligned mmap slice must match payload verbatim");

        let base_stamp = BundleStamp {
            boot_id: [0x11; 16],
            dev: st.st_dev as u64,
            ino: st.st_ino,
            size: st.st_size as u64,
            mtime_sec: st.st_mtime,
            mtime_nsec: st.st_mtime_nsec,
            payload_offset: unaligned_offset,
            payload_len: payload.len() as u64,
            digest_prefix: trailer.digest_prefix,
        };
        let cache_bytes = cache_dir.as_os_str().as_bytes();

        // 1. First launch this boot: runs full BLAKE3 verification and caches marker.
        let (_, first) = VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice,
            &trailer,
            Some(base_stamp),
            Some(cache_bytes),
            false,
        )
        .expect("first verify");
        assert_eq!(first, BundleVerifyOutcome::HashedAndCached);

        // 2. Second launch same boot + same stamp: reuses marker with 0 full-payload hashing!
        let (_, second) = VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice,
            &trailer,
            Some(base_stamp),
            Some(cache_bytes),
            false,
        )
        .expect("second verify");
        assert_eq!(second, BundleVerifyOutcome::ReusedBootMarker);

        // 3. Explicit `force_verify = true` bypasses marker and re-verifies.
        let (_, forced) = VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice,
            &trailer,
            Some(base_stamp),
            Some(cache_bytes),
            true,
        )
        .expect("forced verify");
        assert_eq!(forced, BundleVerifyOutcome::HashedAndCached);

        // 4. Reboot (`boot_id` changes) OR file mtime change invalidates marker and re-verifies.
        let mut reboot_stamp = base_stamp;
        reboot_stamp.boot_id[0] ^= 0xFF;
        let (_, after_reboot) = VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice,
            &trailer,
            Some(reboot_stamp),
            Some(cache_bytes),
            false,
        )
        .expect("reboot verify");
        assert_eq!(after_reboot, BundleVerifyOutcome::HashedAndCached);

        let mut modified_stamp = base_stamp;
        modified_stamp.mtime_nsec = modified_stamp.mtime_nsec.wrapping_add(1);
        let (_, after_edit) = VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice,
            &trailer,
            Some(modified_stamp),
            Some(cache_bytes),
            false,
        )
        .expect("edit verify");
        assert_eq!(after_edit, BundleVerifyOutcome::HashedAndCached);

        // 5. Corrupting the marker file fails marker validation and re-verifies cleanly.
        let fname = base_stamp.marker_filename();
        let marker_path = cache_dir.join(core::str::from_utf8(&fname[..35]).expect("utf8"));
        let mut corrupt = std::fs::read(&marker_path).expect("read marker");
        corrupt[90] ^= 0x01;
        std::fs::write(&marker_path, &corrupt).expect("corrupt marker");
        let (_, after_corrupt) = VerifiedBundleProof::verify_or_reuse_boot_marker(
            &slice,
            &trailer,
            Some(base_stamp),
            Some(cache_bytes),
            false,
        )
        .expect("corrupt marker verify");
        assert_eq!(after_corrupt, BundleVerifyOutcome::HashedAndCached);
    }
}
