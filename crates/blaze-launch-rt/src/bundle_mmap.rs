//! Read-only bundle payload snapshots and boot-scoped verification for standalone executables.
//!
//! - [`MmapBundleSlice`] snapshots ordinary files in anonymous memory. A private file
//!   mapping alone would still permit writes or truncation underneath borrowed slices.
//!   Linux sealed images can be mapped directly.
//! - [`VerifiedBundleProof`] reports boot marker reuse. The run-mode proof separately
//!   owns and authenticates the bytes that will be executed, even on marker hits.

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

/// Owned read-only bundle bytes, unmapped on drop.
pub struct MmapBundleSlice {
    map_ptr: NonNull<u8>,
    map_len: usize,
}

/// Fill the entire extent even across short reads. EOF after stat means the
/// file changed underneath us, so the zero-filled tail must never be exposed.
fn pread_exact(fd: Fd, bytes: &mut [u8], offset: u64) -> Result<(), Errno> {
    let mut done = 0;
    while done < bytes.len() {
        let at = offset.checked_add(crate::wide(done)).ok_or(Errno::Inval)?;
        // Darwin limits a single read to INT_MAX bytes.
        let count = (bytes.len() - done).min(blaze_own::blaze_int::Cast::<u32, usize>::widen(i32::MAX.cast_unsigned()));
        let chunk = bytes.get_mut(done..done + count).ok_or(Errno::Inval)?;
        match io::pread(fd, chunk, at) {
            Ok(0) => return Err(Errno::Io),
            Ok(n) if n <= count => done += n,
            Ok(_) => return Err(Errno::Io),
            Err(Errno::Intr) => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(())
}

impl MmapBundleSlice {
    /// Read the requested extent into private pages before exposing any shared borrow.
    /// The offset need not be aligned. The descriptor may close after this returns.
    /// Concurrent writes may yield a mixture of versions, so verify the resulting bytes.
    pub fn map_fd(
        fd: Fd,
        payload_offset: u64,
        payload_len: usize,
        page_size: usize,
    ) -> Result<Self, Errno> {
        if payload_len == 0 || payload_len > isize::MAX.cast_unsigned() || !page_size.is_power_of_two() {
            return Err(Errno::Inval);
        }
        // Reject out-of-file requests before allocating anonymous pages.
        let st = proc::stat_fd(fd)?;
        if (st.st_mode & proc::S_IFMT) != proc::S_IFREG {
            return Err(Errno::Inval);
        }
        let file_size = u64::try_from(st.st_size).map_err(|_| Errno::Inval)?;
        let payload_len_u64 = crate::wide(payload_len);
        let payload_end = payload_offset.checked_add(payload_len_u64).ok_or(Errno::Inval)?;
        if payload_end > file_size {
            return Err(Errno::Inval);
        }
        // SAFETY: no fixed address or shared backing. The kernel supplies fresh zero pages.
        let map_ptr = unsafe {
            io::mmap_anonymous(None, payload_len, io::Prot::READ | io::Prot::WRITE, io::MapFlags::PRIVATE)
        }?;
        let snapshot = Self { map_ptr, map_len: payload_len };
        // SAFETY: the non-null, initialized mapping is exclusively owned here. The
        // length fits isize and no shared view escapes while pread fills the pages.
        let bytes = unsafe { core::slice::from_raw_parts_mut(map_ptr.as_ptr(), payload_len) };
        pread_exact(fd, bytes, payload_offset)?;
        // SAFETY: the mutable borrow ended above and the entire mapping belongs to snapshot.
        unsafe { io::mprotect(map_ptr, payload_len, io::Prot::READ) }?;
        Ok(snapshot)
    }

    /// Map a complete sealed image without copying.
    ///
    /// # Safety
    /// The descriptor must stay open and refer to the same regular file through mmap.
    /// Its length must be at least `len`, with permanent write and shrink seals in force.
    #[cfg(target_os = "linux")]
    pub(crate) unsafe fn map_sealed(fd: &OwnedFd, len: usize) -> Result<Self, Errno> {
        if len == 0 || len > isize::MAX.cast_unsigned() {
            return Err(Errno::Inval);
        }
        // SAFETY: the caller guarantees immutable backing covering the full range.
        // The kernel chooses a fresh address and pins the file for the mapping lifetime.
        let map_ptr = unsafe {
            io::mmap(None, len, io::Prot::READ, io::MapFlags::PRIVATE, Some(fd.fd()), 0)
        }?;
        Ok(Self { map_ptr, map_len: len })
    }

    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        // SAFETY: a single non-null, initialized mapping of at most isize::MAX bytes
        // lives for this borrow. Anonymous snapshots and sealed files are immutable.
        unsafe { core::slice::from_raw_parts(self.map_ptr.as_ptr(), self.map_len) }
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.map_len
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.map_len == 0
    }
}

impl Drop for MmapBundleSlice {
    fn drop(&mut self) {
        // SAFETY: both constructors store the original base and full mapping length.
        // The last borrow ended before drop, including on initialization failure.
        // Drop cannot return an unmap error, and retrying could unmap a reused address.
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
        let mut prefix = [0u8; 16];
        prefix.copy_from_slice(&name_hash[..16]);
        out[3..35].copy_from_slice(&blaze_hex::encode_array::<16, 32>(&prefix));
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

/// Marker verification result. This token does not identify or own the payload
/// and cannot replace the authenticated snapshot used by the launcher.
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
        if crate::wide(bytes.len()) != trailer.payload_len {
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
            match io::mkdirat(io::CWD, path, 0o700) {
                Ok(()) | Err(Errno::Exist) => io::open(path, flags, 0).ok(),
                Err(_) => None,
            }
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
    // A FIFO at the marker path must not wait for a writer before fstat can reject it.
    let flags = io::OpenFlags::READ
        .with(io::OpenFlags::NONBLOCK)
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
        || usize::try_from(st.st_size) != Ok(MARKER_LEN)
    {
        return false;
    }
    let mut got = [0u8; MARKER_LEN];
    pread_exact(file.fd(), &mut got, 0).is_ok() && got == *expected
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
    use std::io::Write as _;
    let mut dst = tmp_bytes.as_mut_slice();
    let pid_hex = blaze_hex::encode_array::<4, 8>(&pid.to_be_bytes());
    for part in [b".tmp-".as_slice(), filename, b"-", &pid_hex] {
        if dst.write_all(part).is_err() {
            return false;
        }
    }
    let len = 64 - dst.len();
    let Some(tmp_name) = tmp_bytes.get(..len) else {
        return false;
    };
    let mut tmp_buf = [0u8; 80];
    let Ok(tmp_path) = SysPath::in_buffer(tmp_name, &mut tmp_buf) else {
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
    // Write and rename failures both report an uncached result, even if
    // removing the unpublished temporary marker also fails.
    let mut remaining = marker.as_slice();
    while !remaining.is_empty() {
        match io::write(tmp_file.fd(), remaining) {
            Err(Errno::Intr) => continue,
            Ok(n) if n > 0 => {
                if let Some(tail) = remaining.get(n..) {
                    remaining = tail;
                    continue;
                }
            }
            Ok(_) | Err(_) => {}
        }
        drop(tmp_file);
        let _ = proc::unlink_at(dir_fd.fd(), tmp_path, proc::Unlink::File);
        return false;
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

    fn make_payload() -> [u8; 8192] {
        let mut payload = [0; 8192];
        let (prefix, body) = payload.split_at_mut(blaze_launch::bundle_archive::MAGIC.len());
        prefix.copy_from_slice(&blaze_launch::bundle_archive::MAGIC);
        for (i, byte) in body.iter_mut().enumerate() {
            *byte = blaze_own::blaze_int::Cast::<usize, u8>::truncate(i.wrapping_mul(31) ^ 0x5A);
        }
        payload
    }

    fn trailer_for(offset: u64, payload: &[u8]) -> Trailer {
        let hash = blaze_blake3::hash(payload);
        let mut prefix = [0u8; 8];
        prefix.copy_from_slice(&hash[0..8]);
        Trailer {
            payload_offset: offset,
            payload_len: crate::wide(payload.len()),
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
        std::fs::write(&path, b"wxyz").expect("overwrite backing file");
        assert_eq!(slice.as_bytes(), b"bcd");
        std::fs::write(&path, b"").expect("truncate backing file");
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
        let prefix = [0xCCu8; 137];
        let unaligned_offset = crate::wide(prefix.len());
        let trailer = trailer_for(unaligned_offset, &payload);
        use std::io::Write as _;
        let mut file = std::fs::File::create(&exe_path).expect("create bundle");
        file.write_all(&prefix).expect("write prefix");
        file.write_all(&payload).expect("write payload");
        file.write_all(&trailer.encode()).expect("write trailer");
        drop(file);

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
            #[cfg(target_os = "linux")]
            dev: st.st_dev,
            #[cfg(target_os = "macos")]
            dev: i64::from(st.st_dev).cast_unsigned(),
            ino: st.st_ino,
            size: u64::try_from(st.st_size).expect("nonnegative file length"),
            mtime_sec: st.st_mtime,
            mtime_nsec: st.st_mtime_nsec,
            payload_offset: unaligned_offset,
            payload_len: crate::wide(payload.len()),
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
