//! [`crate::Effect::Stamp`] and [`crate::Effect::Entries`] on Windows: what a file is now, as
//! much as a sweep compares.
//!
//! A name is stamped by a handle that asks for its attributes only, with every opener let in
//! and a link or junction opened itself: its file index (the NTFS file reference number), its
//! size, `LastWriteTime` and `ChangeTime`. A directory's entries come from the directory
//! listing itself (`FileIdBothDirectoryInfo`, 64 KiB of entries per call), which has every one
//! of those, so no entry is opened.

use std::{
    io,
    os::windows::io::OwnedHandle,
    path::{Path, PathBuf},
};

use blaze_own::LenIdx as _;
use blaze_sys::windows::{
    foundation::{
        ERROR_BAD_PATHNAME, ERROR_DIRECTORY, ERROR_FILE_NOT_FOUND, ERROR_INVALID_NAME,
        ERROR_NO_MORE_FILES, ERROR_PATH_NOT_FOUND,
    },
    fs::{
        BY_HANDLE_FILE_INFORMATION, FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_READONLY,
        FILE_ATTRIBUTE_REPARSE_POINT, FILE_ATTRIBUTE_TAG_INFO, FILE_BASIC_INFO,
        FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT,
        FILE_LIST_DIRECTORY, FILE_READ_ATTRIBUTES, FileAttributeTagInfo, FileBasicInfo,
        FileIdBothDirectoryInfo, FileIdBothDirectoryRestartInfo, GetFileInformationByHandle,
        GetFileInformationByHandleEx,
    },
};

use super::{sys, word};
use crate::{FileName, Names, S_IFDIR, S_IFLNK, S_IFREG, Stamp};

/// How many names one thread of a sweep stamps.
const CHUNK: usize = 2048;

/// What one call of a listing fills.
const LISTING: usize = 64 << 10;

/// 100-nanosecond ticks from 1601 to 1970.
const EPOCH: u64 = 116_444_736_000_000_000;

/// `IsReparseTagNameSurrogate`: the reparse point names another file (a symbolic link, a
/// junction), as against one a filter keeps data behind (a cloud file, a deduplicated one),
/// which reads as the file it is. `std::fs` draws the same line.
const NAME_SURROGATE: u32 = 0x2000_0000;

// `FILE_ID_BOTH_DIR_INFO` as winioctl.h's `FILE_ID_BOTH_DIR_INFORMATION` lays it out, read
// field by field from the listing's bytes.
#[cfg(test)]
#[test]
fn record_field_offsets() {
    use blaze_sys::windows::fs::FILE_ID_BOTH_DIR_INFO;
    let storage = core::mem::MaybeUninit::<FILE_ID_BOTH_DIR_INFO>::uninit();
    let base = storage.as_ptr();
    // SAFETY: form raw field pointers within the allocation without reading it.
    unsafe {
        assert_eq!(core::ptr::addr_of!((*base).NextEntryOffset) as usize - base as usize, 0);
        assert_eq!(core::ptr::addr_of!((*base).LastWriteTime) as usize - base as usize, 24);
        assert_eq!(core::ptr::addr_of!((*base).ChangeTime) as usize - base as usize, 32);
        assert_eq!(core::ptr::addr_of!((*base).EndOfFile) as usize - base as usize, 40);
        assert_eq!(core::ptr::addr_of!((*base).FileAttributes) as usize - base as usize, 56);
        assert_eq!(core::ptr::addr_of!((*base).FileNameLength) as usize - base as usize, 60);
        assert_eq!(core::ptr::addr_of!((*base).EaSize) as usize - base as usize, 64);
        assert_eq!(core::ptr::addr_of!((*base).FileId) as usize - base as usize, 96);
        assert_eq!(core::ptr::addr_of!((*base).FileName) as usize - base as usize, 104);
    }
}

/// Ticks of a `FILETIME` as nanoseconds since 1970, wrapping for a time before it: distinct
/// times stay distinct, which is all a stamp needs.
fn ns(ticks: i64) -> u64 {
    u64::from_ne_bytes(ticks.to_ne_bytes()).wrapping_sub(EPOCH).wrapping_mul(100)
}

/// `st_mode` as a system with none is made to say it: a name-surrogate reparse point is a link,
/// then a directory, then a file, whose owner may write unless it is read-only.
fn mode(attributes: u32, tag: u32) -> u32 {
    /// `IO_REPARSE_TAG_AF_UNIX`: the file of an `AF_UNIX` socket, which no open reads.
    const AF_UNIX: u32 = 0x8000_0023;
    const S_IFSOCK: u32 = 0o140000;
    if attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 && tag == AF_UNIX {
        S_IFSOCK | 0o600
    } else if attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 && tag & NAME_SURROGATE != 0 {
        S_IFLNK | 0o777
    } else if attributes & FILE_ATTRIBUTE_DIRECTORY != 0 {
        S_IFDIR | 0o755
    } else if attributes & FILE_ATTRIBUTE_READONLY != 0 {
        S_IFREG | 0o444
    } else {
        S_IFREG | 0o644
    }
}

/// A verbatim wide path made the prefix each name is put after: no NUL and no `\` at its end.
fn trim(wide: &mut Vec<u16>) {
    wide.pop();
    if wide.last() == Some(&u16::from(b'\\')) {
        wide.pop();
    }
}

/// Whether a name has a character Windows keeps out of names, so nothing is there by it: a
/// `\` or `:` would name another file or a stream of one.
fn unnameable(name: &str) -> bool {
    name.bytes()
        .any(|it| it < 0x20 || matches!(it, b'\\' | b':' | b'*' | b'?' | b'"' | b'<' | b'>' | b'|'))
}

/// The drive a name starts with, and the rest: Windows has no one root, so a name `S:/wt/x` is on
/// the drive `S:` (and `S:` alone is that drive's root), whatever the driver's root is.
fn drive(name: &str) -> Option<(&str, &str)> {
    // The daemon roots a drive at `/` (`/S:/wt/x`); the name may come with that root or without.
    let name = name.strip_prefix('/').unwrap_or(name);
    let bytes = name.as_bytes();
    let [letter, b':', tail @ ..] = bytes else { return None };
    if !letter.is_ascii_alphabetic() || !(tail.is_empty() || tail.starts_with(b"/")) {
        return None;
    }
    Some((name.get(..2)?, name.get(3..).unwrap_or("")))
}

/// The stamp of what `handle` is open on.
fn stamp_of(handle: &OwnedHandle) -> io::Result<Stamp> {
    let raw = sys::handle_of(handle);
    let mut info = BY_HANDLE_FILE_INFORMATION::default();
    // SAFETY: an open handle and room for one `BY_HANDLE_FILE_INFORMATION`.
    sys::check(unsafe { GetFileInformationByHandle(raw, &mut info) })?;
    let mut basic = FILE_BASIC_INFO::default();
    // SAFETY: an open handle and room for the `FILE_BASIC_INFO` the class asks for, of the size
    // given; plain integers, valid for any bytes written.
    sys::check(unsafe {
        GetFileInformationByHandleEx(
            raw,
            FileBasicInfo,
            (&raw mut basic).cast(),
            u32::try_from(size_of::<FILE_BASIC_INFO>()).map_err(io::Error::other)?,
        )
    })?;
    let mut tag = FILE_ATTRIBUTE_TAG_INFO::default();
    if basic.FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        // SAFETY: as above, for the class's `FILE_ATTRIBUTE_TAG_INFO`.
        sys::check(unsafe {
            GetFileInformationByHandleEx(
                raw,
                FileAttributeTagInfo,
                (&raw mut tag).cast(),
                u32::try_from(size_of::<FILE_ATTRIBUTE_TAG_INFO>()).map_err(io::Error::other)?,
            )
        })?;
    }
    Ok(Stamp {
        ino: u64::from(info.nFileIndexHigh) << 32 | u64::from(info.nFileIndexLow),
        size: u64::from(info.nFileSizeHigh) << 32 | u64::from(info.nFileSizeLow),
        mtime_ns: ns(basic.LastWriteTime),
        ctime_ns: ns(basic.ChangeTime),
        // 0, as this system's `Meta` (fs.rs `meta_of`: std's stable `Metadata` has no volume
        // serial): a stamp proves what a stat does, no more and no less.
        dev: 0,
        mode: mode(basic.FileAttributes, tag.ReparseTag),
    })
}

/// The stamp of `name` under the root whose wide path is `prefix`, with `path` the buffer it is
/// put together in.
fn stamp_name(prefix: &[u16], name: &str, path: &mut Vec<u16>) -> Stamp {
    let (drive, name) = match drive(name) {
        Some((drive, rest)) => (Some(drive), rest),
        None => (None, name),
    };
    if unnameable(name) {
        return Stamp::GONE;
    }
    path.clear();
    match drive {
        Some(drive) => path.extend(r"\\?\".encode_utf16().chain(drive.encode_utf16())),
        None => path.extend_from_slice(prefix),
    }
    path.push(u16::from(b'\\'));
    path.extend(
        name.encode_utf16().map(|it| if it == u16::from(b'/') { u16::from(b'\\') } else { it }),
    );
    path.push(0);
    match sys::open_existing(
        path,
        FILE_READ_ATTRIBUTES,
        FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT,
    ) {
        Ok(handle) => stamp_of(&handle).unwrap_or(Stamp::UNKNOWN),
        Err(error) => match error.raw_os_error().map(|it| u32::from_ne_bytes(it.to_ne_bytes())) {
            Some(
                ERROR_FILE_NOT_FOUND | ERROR_PATH_NOT_FOUND | ERROR_DIRECTORY | ERROR_INVALID_NAME
                | ERROR_BAD_PATHNAME,
            ) => Stamp::GONE,
            Some(_) | None => Stamp::UNKNOWN,
        },
    }
}

/// How many threads stamp `names` names: one per [`CHUNK`] of them, at most one per core. A
/// name costs an open, two queries and a close (some 20 µs, most of it the open), so a thread
/// spawned for 2,048 of them (some 40 ms) costs it under 0.1%.
fn sweepers(names: usize, cores: usize) -> usize {
    crate::chunks_for(names, CHUNK).clamp(1, cores.max(1))
}

/// Every name's stamp, in order, on [`sweepers`] threads at once. Fails only when the root
/// cannot be opened.
pub(crate) fn stamps(root: &Path, names: &Names) -> io::Result<Vec<Stamp>> {
    // alloc: an error path.
    let named =
        |error: io::Error| io::Error::new(error.kind(), format!("{}: {error}", root.display()));
    let mut prefix = sys::path(root).map_err(named)?;
    sys::open_existing(&prefix, 0, FILE_FLAG_BACKUP_SEMANTICS).map_err(named)?;
    trim(&mut prefix);
    // alloc: the stamps the sweep answers with, once per sweep.
    let mut out = vec![Stamp::GONE; names.len()];
    let threads =
        sweepers(names.len(), std::thread::available_parallelism().map_or(1, |it| it.get()));
    if threads == 1 {
        let mut path = Vec::with_capacity(prefix.len().min(4096) + 256);
        for (at, stamp) in out.iter_mut().enumerate() {
            *stamp = stamp_name(&prefix, names.get(at), &mut path);
        }
        return Ok(out);
    }
    let each = crate::chunks_for(names.len(), threads);
    let prefix = &prefix;
    std::thread::scope(|scope| {
        for (n, stamps) in out.chunks_mut(each).enumerate() {
            scope.spawn(move || {
                let mut path = Vec::with_capacity(prefix.len().min(4096) + 256);
                for (at, stamp) in stamps.iter_mut().enumerate() {
                    *stamp = stamp_name(prefix, names.get(n * each + at), &mut path);
                }
            });
        }
    });
    Ok(out)
}

/// One entry of a listing: its name's UTF-16 and its stamp; `None` where the bytes end first.
fn entry(bytes: &[u8]) -> Option<(&[u8], Stamp)> {
    let i64_at = |at| word::<8>(bytes, at).map(i64::from_le_bytes);
    let u32_at = |at| word::<4>(bytes, at).map(u32::from_le_bytes);
    let attributes = u32_at(56)?;
    let name_len = u32_at(60)?.to_usize();
    // A reparse point's tag is where its extended attributes' size would be (MS-FSCC 2.4.17).
    let tag = match attributes & FILE_ATTRIBUTE_REPARSE_POINT {
        0 => 0,
        _ => u32_at(64)?,
    };
    if name_len % 2 != 0 {
        return None;
    }
    let name = bytes.get(104..)?.get(..name_len)?;
    Some((
        name,
        Stamp {
            ino: u64::from_le_bytes(word::<8>(bytes, 96)?),
            size: u64::try_from(i64_at(40)?).ok()?,
            mtime_ns: ns(i64_at(24)?),
            ctime_ns: ns(i64_at(32)?),
            // As `stamp_of`'s.
            dev: 0,
            mode: mode(attributes, tag),
        },
    ))
}

/// What is directly in `dir` (named `name` under the root), each with its stamp, sorted by
/// name; links and junctions are stamped themselves.
pub(crate) fn entries(dir: &Path, name: &crate::DirName) -> io::Result<crate::Listing> {
    thread_local! {
        // alloc: once per thread, the buffer every listing on it fills.
        static BUFFER: core::cell::RefCell<Box<[u64]>> = core::cell::RefCell::new(vec![0u64; LISTING / 8].into_boxed_slice());
    }
    let root;
    let dir = match name.name().and_then(|name| drive(name.as_str())) {
        Some((drive, "")) => {
            root = PathBuf::from(format!("{drive}\\"));
            &root
        }
        Some(_) | None => dir,
    };
    BUFFER.with_borrow_mut(|buffer| list(dir, name, buffer))
}

fn list(dir: &Path, name: &crate::DirName, buffer: &mut [u64]) -> io::Result<crate::Listing> {
    // alloc: an error path.
    let named =
        |error: io::Error| io::Error::new(error.kind(), format!("{}: {error}", dir.display()));
    let wide = sys::path(dir).map_err(named)?;
    let handle = sys::open_existing(&wide, FILE_LIST_DIRECTORY, FILE_FLAG_BACKUP_SEMANTICS)
        .map_err(named)?;
    let buffer = buffer.get_mut(..LISTING / 8).ok_or_else(|| {
        named(io::Error::new(io::ErrorKind::InvalidInput, "short directory buffer"))
    })?;
    let mut class = FileIdBothDirectoryRestartInfo;
    // clone: the listing's directory, a refcount.
    let mut found = crate::ListingBuilder::new(name.clone());
    // alloc: once per listing, the name an entry's UTF-16 is decoded into.
    let mut text = String::with_capacity(256);
    loop {
        // SAFETY: an open directory handle and a buffer of the length given, 8-aligned as the
        // class's entries are.
        let ok = unsafe {
            GetFileInformationByHandleEx(
                sys::handle_of(&handle),
                class,
                buffer.as_mut_ptr().cast(),
                u32::try_from(LISTING).map_err(io::Error::other)?,
            )
        };
        if !ok.is_true() {
            return match sys::last() {
                ERROR_NO_MORE_FILES => Ok(found.finish()?),
                _ => Err(named(io::Error::last_os_error())),
            };
        }
        class = FileIdBothDirectoryInfo;
        let bytes = crate::pod::bytes_of_slice(buffer);
        let mut rest = bytes;
        let malformed = || {
            named(io::Error::new(
                io::ErrorKind::InvalidData,
                "an entry of the listing past its end",
            ))
        };
        loop {
            let next = word::<4>(rest, 0).map(u32::from_le_bytes).ok_or_else(malformed)?.to_usize();
            let record = match next {
                0 => rest,
                n => rest.get(..n).ok_or_else(malformed)?,
            };
            let (leaf, stamp) = entry(record).ok_or_else(malformed)?;
            let units = leaf.chunks_exact(2)
                .filter_map(|pair| word::<2>(pair, 0).map(u16::from_le_bytes));
            text.clear();
            for unit in char::decode_utf16(units) {
                let Ok(unit) = unit else {
                    return Err(named(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "a name that is not UTF-8",
                    )));
                };
                text.push(unit);
            }
            // `.` and `..` are left out by the listing's own rule.
            found.push(text.as_bytes(), stamp)?;
            if next == 0 {
                break;
            }
            rest = rest.get(next..).ok_or_else(malformed)?;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CHUNK, EPOCH, FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_READONLY,
        FILE_ATTRIBUTE_REPARSE_POINT, Stamp, entry, sweepers, unnameable,
    };

    fn listing_entry(next: u32, name: &str, attributes: u32, tag: u32, id: i64) -> Vec<u8> {
        let wide: Vec<u8> = name.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let Ok(epoch) = i64::try_from(EPOCH) else { panic!("epoch outside i64") };
        let Ok(len) = u32::try_from(wide.len()) else { panic!("listing name too long") };
        let mut bytes = vec![0u8; 104];
        bytes[0..4].copy_from_slice(&next.to_le_bytes());
        bytes[24..32].copy_from_slice(&(epoch + 30).to_le_bytes());
        bytes[32..40].copy_from_slice(&(epoch + 40).to_le_bytes());
        bytes[40..48].copy_from_slice(&7i64.to_le_bytes());
        bytes[56..60].copy_from_slice(&attributes.to_le_bytes());
        bytes[60..64].copy_from_slice(&len.to_le_bytes());
        bytes[64..68].copy_from_slice(&tag.to_le_bytes());
        bytes[96..104].copy_from_slice(&id.to_le_bytes());
        bytes.extend(wide);
        bytes
    }

    #[test]
    fn an_entry_is_read_from_its_fields() {
        let bytes = listing_entry(0, "lib.rs", FILE_ATTRIBUTE_READONLY, 0, 42);
        let Some((name, stamp)) = entry(&bytes) else { panic!("invalid listing entry") };
        assert_eq!(name, "lib.rs".encode_utf16().flat_map(u16::to_le_bytes).collect::<Vec<_>>());
        assert_eq!(
            stamp,
            Stamp { ino: 42, size: 7, mtime_ns: 3000, ctime_ns: 4000, dev: 0, mode: 0o100444 }
        );
        assert_eq!(entry(&bytes[..bytes.len() - 1]), None);
    }

    #[test]
    fn a_reparse_point_is_a_link_only_where_it_names_another_file() {
        let symlink = 0xA000_000C;
        let cloud = 0x9000_001A;
        let link = listing_entry(0, "l", FILE_ATTRIBUTE_REPARSE_POINT, symlink, 1);
        assert!(entry(&link).is_some_and(|(_, stamp)| stamp.is_link()));
        let junction = listing_entry(
            0,
            "j",
            FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DIRECTORY,
            0xA000_0003,
            1,
        );
        assert!(entry(&junction).is_some_and(|(_, stamp)| stamp.is_link()));
        let placeholder = listing_entry(0, "c", FILE_ATTRIBUTE_REPARSE_POINT, cloud, 1);
        assert!(entry(&placeholder).is_some_and(|(_, stamp)| stamp.is_file()));
        // The size of extended attributes is not a tag where there is no reparse point.
        let plain = listing_entry(0, "p", 0, symlink, 1);
        assert!(entry(&plain).is_some_and(|(_, stamp)| stamp.is_file()));
    }

    /// A sweep takes a thread per 2,048 names, never more than the cores and never none; the
    /// chunks the threads take cover every name once.
    #[test]
    fn a_sweep_takes_a_thread_per_chunk_up_to_the_cores() {
        assert_eq!(sweepers(0, 16), 1);
        assert_eq!(sweepers(CHUNK, 16), 1);
        assert_eq!(sweepers(CHUNK + 1, 16), 2);
        assert_eq!(sweepers(50_000, 16), 16);
        assert_eq!(sweepers(50_000, 64), crate::chunks_for(50_000usize, CHUNK));
        assert_eq!(sweepers(50_000, 0), 1);
        for names in [1, CHUNK, CHUNK + 1, 50_000, 1 << 20] {
            for cores in [1, 3, 8, 16, 64, 256] {
                let threads = sweepers(names, cores);
                let each = crate::chunks_for(names, threads);
                assert!(threads <= cores.max(1) && (threads - 1) * each < names, "{names} {cores}");
            }
        }
    }

    #[test]
    fn names_windows_keeps_out_of_names_are_gone() {
        assert!(
            unnameable("a\\b") && unnameable("a:b") && unnameable("x?") && unnameable("t\u{1}")
        );
        assert!(!unnameable("src/lib.rs") && !unnameable("ünïcode.rs"));
    }
}
