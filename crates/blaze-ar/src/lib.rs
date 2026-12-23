//! `ar` archives: the static libraries build scripts leave (`libzstd.a`, `librocksdb.a`, ...).
//!
//! The format (FreeBSD ar(5); the GNU binutils `ar` documentation; lld's `Archive` reader in
//! LLVM's `Object/Archive.cpp` as a reference for which forms exist):
//!
//! - the file starts with the global header `!<arch>\n`; `!<thin>\n` is a thin archive whose
//!   members live in other files: refused ([`ArError::Thin`]), since a record must hold its bytes;
//! - each member is a 60-byte header (`ar_name[16]`, `ar_date[12]`, `ar_uid[6]`, `ar_gid[6]`,
//!   `ar_mode[8]`, `ar_size[10]`, `ar_fmag[2]` = "`\n"), all decimal ASCII padded with spaces,
//!   then `ar_size` bytes, then one pad byte when `ar_size` is odd ("Each archive file member
//!   begins on an even byte boundary; a newline is inserted between files if necessary");
//! - BSD names: a name of 16 bytes or less stands in `ar_name` padded with spaces; a longer one
//!   is written `#1/<len>` and its first `<len>` bytes of the member's data are the name (padded
//!   with NULs), counted in `ar_size`;
//! - GNU names: a short name ends with `/`; the member named `//` holds the long names, each
//!   ended by `/\n`, and a member named `/<decimal>` takes its name at that offset of the table;
//! - symbol indexes (`/`, `/SYM64/` in GNU; `__.SYMDEF`, `__.SYMDEF SORTED`, `__.SYMDEF_64`,
//!   `__.SYMDEF_64 SORTED` in BSD) are skipped and never trusted: resolution indexes the members'
//!   own symbol tables (piece W2).
//!
//! Members come out in archive order, which is the order resolution walks them.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};

/// The most members one archive may hold (the largest tempo links, rocksdb's, has a few
/// hundred); more is refused [`ArError::TooMany`], never truncated.
pub const MOST_MEMBERS: u32 = 1 << 16;

/// An archive's object members, in archive order (symbol indexes and the long-name table are
/// not members).
#[blaze::linear]
pub struct Archive<'a> {
    pub members: Vec<Member<'a>>,
}

impl<'a> DropWith<Alloc<'a>> for Archive<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.members.drop_with(alloc);
    }
}

/// One member: its name (BSD's NUL padding and GNU's ending `/` taken off), the offset of its
/// header in the archive (the member's identity within it), and its bytes (a BSD long name
/// taken off the front).
pub struct Member<'a> {
    pub name: &'a [u8],
    pub offset: u32,
    pub bytes: &'a [u8],
}

/// Why an archive was refused. `at` is the offset in the archive of the member header the
/// refusal is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArError {
    /// The bytes do not start with `!<arch>\n`.
    NotAnArchive,
    /// The bytes start with `!<thin>\n`: the members are other files, which a record cannot hold.
    Thin,
    /// A header or a member's data runs past the end of the bytes.
    Truncated { at: u32 },
    /// An archive field or reader limit does not fit its destination integer.
    Integer { what: &'static str, at: usize, cause: core::num::TryFromIntError },
    /// A header breaks the format; `why` names the field.
    Header { at: u32, why: &'static str },
    /// A GNU `/<decimal>` name with no `//` table before it.
    LongName { at: u32 },
    /// More than [`MOST_MEMBERS`] members.
    TooMany { most: u32 },
    /// The caller's allocator refused.
    Alloc(AllocFailure),
}

use blaze_coff::AR_GLOBAL_HEADER as GLOBAL_HEADER;
const THIN_HEADER: &[u8] = b"!<thin>\n";
const HEADER_LEN: usize = 60;
const FMAG: &[u8] = b"`\n";

/// The symbol-index members' names: skipped, never read.
const SYMBOL_INDEXES: [&[u8]; 6] = [b"/", b"/SYM64/", b"__.SYMDEF", b"__.SYMDEF SORTED", b"__.SYMDEF_64", b"__.SYMDEF_64 SORTED"];

/// Reads an archive's members in place: each name and member's bytes borrow `bytes`.
pub fn read<'a>(bytes: &'a [u8]) -> Result<Archive<'a>, ArError> using alloc: Alloc<'a> {
    if bytes.starts_with(THIN_HEADER) {
        return Err(ArError::Thin);
    }
    if !bytes.starts_with(GLOBAL_HEADER) {
        return Err(ArError::NotAnArchive);
    }
    if u32::try_from(bytes.len()).is_err() {
        return Err(ArError::Header { at: 0, why: "an archive of 4 GiB or more (member offsets are 32-bit)" });
    }
    let most = usize::try_from(MOST_MEMBERS)
        .map_err(|cause| ArError::Integer { what: "archive member limit", at: 0, cause })?;
    let mut members = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut long_names = None;
    let mut at = GLOBAL_HEADER.len();
    while at < bytes.len() {
        let header_at = at;
        let at32 = u32::try_from(at)
            .map_err(|cause| ArError::Integer { what: "member header offset", at, cause })?;
        let truncated = ArError::Truncated { at: at32 };
        let data_at = at.checked_add(HEADER_LEN).ok_or(truncated)?;
        let header = bytes.get(at..data_at).ok_or(truncated)?;
        if !header.ends_with(FMAG) {
            return Err(ArError::Header { at: at32, why: "ar_fmag is not \"`\\n\"" });
        }
        let size = decimal(header.get(48..58).ok_or(truncated)?)
            .ok_or(ArError::Header { at: at32, why: "ar_size is not a decimal number" })?;
        let data_end = data_at.checked_add(size).ok_or(truncated)?;
        let data: &'a [u8] = bytes.get(data_at..data_end).ok_or(truncated)?;
        let raw = trim_end(header.get(..16).ok_or(truncated)?, b' ');

        // `at` moves on before the member is looked at, so every branch below may `continue`.
        at = data_end.checked_add(size & 1).filter(|&end| end <= bytes.len()).ok_or(truncated)?;
        if size & 1 != 0 && bytes.get(data_end) != Some(&b'\n') {
            return Err(ArError::Header { at: at32, why: "an odd member needs newline padding" });
        }

        if SYMBOL_INDEXES.contains(&raw) {
            continue;
        }
        if raw == b"//" {
            if long_names.is_some() {
                return Err(ArError::Header { at: at32, why: "a second GNU long-name table (`//`)" });
            }
            // GNU ar can count the final alignment newline in the table's size.
            let table = if size & 1 == 0 && data.ends_with(b"\n\n") {
                data.strip_suffix(b"\n").ok_or(truncated)?
            } else {
                data
            };
            for line in table.split_inclusive(|&byte| byte == b'\n') {
                if line.len() <= 2 || !line.ends_with(b"/\n") || line.contains(&0) {
                    return Err(ArError::Header { at: at32, why: "invalid GNU long-name entry or missing slash-newline" });
                }
            }
            let names = Names::new(table, b'\n').map_err(ArError::Alloc)?;
            long_names = Some(LinearGuard::new(names, |v| v.drop_with(alloc)));
            continue;
        }
        let (name, body) = if let Some(len) = raw.strip_prefix(b"#1/") {
            // BSD long name: the data's first `len` bytes, NUL-padded.
            let len = decimal(len).ok_or(ArError::Header { at: at32, why: "a BSD `#1/` name length is not a decimal number" })?;
            let too_long = ArError::Header { at: at32, why: "a BSD `#1/` name is longer than its member" };
            let name = trim_end(data.get(..len).ok_or(too_long)?, 0);
            if name.contains(&0) {
                return Err(ArError::Header { at: at32, why: "non-padding bytes after a BSD name's NUL" });
            }
            (name, data.get(len..).ok_or(too_long)?)
        } else if let Some(offset) = raw.strip_prefix(b"/") {
            // GNU long name: `/<offset>` into the `//` table, ended by `\n` (after a `/`).
            let offset = decimal(offset).ok_or(ArError::Header { at: at32, why: "a GNU `/<offset>` name is not a decimal number" })?;
            let names = long_names.as_ref().ok_or(ArError::LongName { at: at32 })?;
            if offset != 0 && names.table.get(offset - 1) != Some(&b'\n') {
                return Err(ArError::Header { at: at32, why: "GNU name offset does not point to an entry boundary" });
            }
            let entry = names.at(offset, header_at).map_err(|error| ArError::Header { at: at32, why: error.what })?;
            (strip_slash(entry), data)
        } else {
            // A short name: BSD's as written, GNU's with its ending `/`.
            if raw.contains(&0) {
                return Err(ArError::Header { at: at32, why: "NUL in a short name" });
            }
            (strip_slash(raw), data)
        };
        if name.is_empty() {
            return Err(ArError::Header { at: at32, why: "empty member name" });
        }
        if SYMBOL_INDEXES.contains(&name) {
            continue;
        }
        if members.len() >= most {
            return Err(ArError::TooMany { most: MOST_MEMBERS });
        }
        members.try_push(Member { name, offset: at32, bytes: body }).map_err(|e| ArError::Alloc(e.why))?;
    }
    Ok(Archive { members: LinearGuard::dismiss(members) })
}

/// A decimal ASCII field padded with spaces at its end; `None` when empty, not decimal, or
/// past `usize`.
fn decimal(field: &[u8]) -> Option<usize> {
    let digits = trim_end(field, b' ');
    if digits.is_empty() {
        return None;
    }
    let mut value: usize = 0;
    for &b in digits {
        if !b.is_ascii_digit() {
            return None;
        }
        value = value.checked_mul(10)?.checked_add(usize::from(b.checked_sub(b'0')?))?;
    }
    Some(value)
}

fn trim_end(mut bytes: &[u8], pad: u8) -> &[u8] {
    while let Some(rest) = bytes.strip_suffix(&[pad]) {
        bytes = rest;
    }
    bytes
}

/// GNU's names end with one `/`; BSD's do not, and a name never ends with one otherwise.
fn strip_slash(name: &[u8]) -> &[u8] {
    name.strip_suffix(b"/").unwrap_or(name)
}

/// Shared by GNU archive and object string tables. Each reader supplies its own
/// diagnostic position and translates failures into its format's error type.
#[derive(Debug)]
pub struct NameError {
    pub what: &'static str,
    pub at: usize,
}

/// Index only long entries. Repeated or suffix references scan at most one cache line
/// before looking up the next long entry's terminator.
#[blaze::linear]
pub struct Names<'a> {
    table: &'a [u8],
    terminator: u8,
    ends: Vec<usize>,
}

impl<'a> DropWith<Alloc<'a>> for Names<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.ends.drop_with(alloc);
    }
}

impl<'a> Names<'a> {
    const SHORT: usize = 64;

    pub fn new(table: &'a [u8], terminator: u8) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut ends = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        let mut start = 0;
        for (i, &byte) in table.iter().enumerate() {
            if byte == terminator {
                // start follows a previous terminator or is zero, so start <= i < table.len().
                if i.strict_sub(start) >= Self::SHORT {
                    ends.try_push(i).map_err(|e| e.why)?;
                }
                start = i.strict_add(1);
            }
        }
        Ok(Self { table, terminator, ends: LinearGuard::dismiss(ends) })
    }

    pub fn at(&self, offset: usize, at: usize) -> Result<&'a [u8], NameError> {
        let rest = self.table.get(offset..).ok_or(NameError { what: "a name's offset is outside its string table", at })?;
        if let Some(len) = rest.iter().take(Self::SHORT).position(|&b| b == self.terminator) {
            return rest.get(..len).ok_or(NameError { what: "invalid name range", at });
        }
        let i = self.ends.partition_point(|&end| end < offset);
        let end = *self.ends.get(i).ok_or(NameError { what: "a name runs past the end of its string table", at })?;
        self.table.get(offset..end).ok_or(NameError { what: "invalid name range", at })
    }
}

#[cfg(test)]
#[test]
fn indexed_names_stop_at_the_terminator_and_reject_missing_ends() {
    let mut table = [b'x'; 130];
    table[64] = b'\n';
    let alloc = blaze_own::testing::heap().alloc();
    let names = with alloc = alloc {
        match Names::new(&table, b'\n') {
            Ok(names) => names,
            Err(error) => panic!("name index: {error:?}"),
        }
    };
    let names = LinearGuard::new(names, |v| v.drop_with(alloc));
    for offset in [0, 1] {
        match names.at(offset, 0) {
            Ok(name) => assert_eq!(name, &table[offset..64]),
            Err(error) => panic!("name at offset {offset}: {error:?}"),
        }
    }
    assert!(matches!(names.at(65, 7), Err(NameError { at: 7, .. })));
    assert!(matches!(names.at(usize::MAX, 8), Err(NameError { at: 8, .. })));
}

#[cfg(test)]
mod archive_tests {
    use super::{ArError, DropWith, FMAG, GLOBAL_HEADER, LinearGuard, THIN_HEADER, decimal, read};

    fn member(name: &[u8], size: &[u8], data: &[u8; 4]) -> [u8; 72] {
        let mut bytes = [b' '; 72];
        bytes[..8].copy_from_slice(GLOBAL_HEADER);
        bytes[8..8 + name.len()].copy_from_slice(name);
        bytes[56..56 + size.len()].copy_from_slice(size);
        bytes[66..68].copy_from_slice(FMAG);
        bytes[68..].copy_from_slice(data);
        bytes
    }

    fn parse(bytes: &[u8]) -> Result<(), ArError> {
        let alloc = blaze_own::testing::heap().alloc();
        let archive = with alloc = alloc { read(bytes)? };
        archive.drop_with(alloc);
        Ok(())
    }

    #[test]
    fn magic_header_and_decimal_fields() {
        assert_eq!(parse(b"!<arch>"), Err(ArError::NotAnArchive));
        assert_eq!(parse(b"!<oops>\n"), Err(ArError::NotAnArchive));
        assert_eq!(parse(THIN_HEADER), Err(ArError::Thin));
        assert_eq!(parse(GLOBAL_HEADER), Ok(()));
        let mut bytes = member(b"x/", b"0", b"....");
        assert_eq!(parse(&bytes[..68]), Ok(()));
        assert_eq!(parse(&bytes[..67]), Err(ArError::Truncated { at: 8 }));
        bytes[66] = 0;
        assert!(matches!(parse(&bytes[..68]), Err(ArError::Header { at: 8, .. })));
        for size in ["", " 4", "+4", "-1", "4x", "4 0", "4\0", "4\t"] {
            assert!(matches!(parse(&member(b"x/", size.as_bytes(), b"data")), Err(ArError::Header { at: 8, .. })));
        }
        assert!(parse(&member(b"x/", b"9999999999", b"data")).is_err());
        assert_eq!(decimal(b"18446744073709551616"), None);
    }

    #[test]
    fn odd_member_requires_exact_padding() {
        let mut bytes = member(b"x/", b"3", b"abc\n");
        assert_eq!(parse(&bytes), Ok(()));
        for end in [70, 71] {
            assert_eq!(parse(&bytes[..end]), Err(ArError::Truncated { at: 8 }));
        }
        bytes[71] = 0;
        assert!(matches!(parse(&bytes), Err(ArError::Header { at: 8, .. })));
    }

    #[test]
    fn bsd_names_are_length_delimited_with_optional_nul_padding() {
        for name in ["", "#1/", "#1/0", "#1/+1", "#1/5", "#1/9999999999999"] {
            assert!(matches!(parse(&member(name.as_bytes(), b"4", b"name")), Err(ArError::Header { at: 8, .. })));
        }
        assert!(parse(&member(b"#1/4", b"4", b"a\0b\0")).is_err());
        assert!(parse(&member(b"#1/4", b"4", b"\0\0\0\0")).is_err());
        assert_eq!(parse(&member(b"#1/4", b"4", b"name")), Ok(()));
        assert_eq!(parse(&member(b"#1/3", b"4", b"a\0\0x")), Ok(()));
    }

    #[test]
    fn gnu_references_require_one_well_formed_table_and_entry_starts() {
        assert_eq!(parse(&member(b"/0", b"4", b"data")), Err(ArError::LongName { at: 8 }));
        for data in [b"name", b"abc\n", b"ab/x", b"a\0/\n"] {
            assert!(matches!(parse(&member(b"//", b"4", data)), Err(ArError::Header { at: 8, .. })));
        }
        let mut bytes = [0; 132];
        bytes[..72].copy_from_slice(&member(b"//", b"4", b"x/\n\n"));
        for name in ["//", "/-1", "/1x", "/1", "/2", "/3", "/4", "/999999999999999"] {
            bytes[72..].copy_from_slice(&member(name.as_bytes(), b"0", b"....")[8..68]);
            assert!(matches!(parse(&bytes), Err(ArError::Header { at: 72, .. })));
        }
        bytes[72..].copy_from_slice(&member(b"/0", b"0", b"....")[8..68]);
        let alloc = blaze_own::testing::heap().alloc();
        let archive = with alloc = alloc {
            match read(&bytes) {
                Ok(archive) => archive,
                Err(error) => panic!("GNU archive: {error:?}"),
            }
        };
        let archive = LinearGuard::new(archive, |v| v.drop_with(alloc));
        assert_eq!(archive.members.len(), 1);
        assert_eq!(archive.members[0].name, b"x");
        assert!(archive.members[0].bytes.is_empty());
    }
}
