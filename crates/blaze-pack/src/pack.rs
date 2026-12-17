//! The record of one fetched unit: its files in one byte string, written once and read in
//! place ([`PackView`]). Little-endian:
//!
//! ```text
//! 0..8     b"BLZFPK05"
//! 8        kind: 1 a registry crate, 2 a git commit, 3 a tree of blaze's toolchain
//! 9..12    zero
//! 12..16   files n
//! 16..24   bytes of paths
//! 24..32   bytes of stored data
//! 32..64   the source's digest: the `.crate`'s SHA-256, or the commit id and 12 zeros
//! 64..96   the BLAKE3 of the files' `blaze tree 3` listing (crate::tree): the tree's pin
//! 96..     the stored data, each file's bytes (raw or RFC 8878 Zstandard) in archive order
//! then     the paths (uncompressed UTF-8)
//! then     n rows of 64: path offset u32, path length u16, kind u8, codec u8,
//!          data offset u64, stored length u64, raw length u64, the file's BLAKE3;
//!          sorted by path bytes, each path once
//! last 32  the BLAKE3 of every byte before it
//! ```
//!
//! Header, paths, and the sorted 64-byte row table stay uncompressed so metadata queries
//! are zero-copy. Open checks rows once, lookup is logarithmic, and indexing is constant time.
//! Each file's payload is compressed independently with RFC 8878 Zstandard
//! (`blaze-zstd`) as it closes — using the `BLZFPK04` pinned Rust source dictionary for
//! files up to 32 KiB and plain Zstandard above — or kept raw (`Codec::Raw`) above the
//! decoder's output budget or when compression does not shrink it. Reads decompress only the
//! requested file.
//!
//! A path is relative to the unit's folder (a crate's `name-version/` stripped), and holds to
//! the listing's rules: no empty, `.`, `..` or `.git` part, and no two paths (or the folders
//! they are in) one name on a case- and normalization-insensitive disk. A link's data is its
//! target, which stays inside the folder. Two builders of one key write equal bytes: the rows
//! are sorted, and the data is in the archive's order, which the key's digest fixes.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::ops::Deref;

use blaze_ids::LtHash16;
use blaze_own::{Alloc, AllocFailure, Bump, DropWith, Int as _, Vec, cap, replace_linear};
use blaze_text::{Put, PutDisplay as _, Show, Writes as _};
use blaze_zstd::{
    CompressOpts, Level, ZstdDict, ZstdEncoder, ZstdError, ZstdLimits, decompress_in,
    decompress_with_dict_in, frame_content_size,
};

use crate::{
    Blake3, Cut,
    tree::{self, TreeProblem},
};
pub use crate::tree::Kind as Mode;

pub const MAGIC: &[u8; 8] = b"BLZFPK05";
pub const HEADER: usize = 96;
pub const ROW: usize = 64;
pub const FOOTER: usize = 32;

/// Maximum shipped reservation from a size hint.
const MAX_HINT: usize = 1 << 20;
/// Exceed blaze-fetch's 4 MiB simulation bound without requesting arbitrary wire sizes.
const PLANTED_HINT: usize = 8 << 20;

/// Minimum raw file size considered for Zstandard compression.
const MIN_COMPRESS_LEN: usize = 64;
/// Files up to this size compress with [`RUST_DICT`] (`Codec::ZstdRustDict`); larger files use
/// plain Zstandard (`Codec::Zstd`) so large payloads pay zero dictionary-prepend copy cost.
const MAX_DICT_FILE_LEN: usize = 32 << 10;

/// Pinned raw-content RFC 8878 dictionary for `BLZFPK04` (`Codec::ZstdRustDict`).
///
/// Immutable for `BLZFPK04`: changing these bytes requires bumping `MAGIC`. Holds high-frequency
/// Rust, Cargo.toml, doc-comment, and license boilerplate shared across small crate files.
const RUST_DICT: &[u8] = concat!(
    "// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or\n",
    "// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license\n",
    "// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your\n",
    "// option. This file may not be copied, modified, or distributed\n",
    "// except according to those terms.\n",
    "#![no_std]\n#![cfg_attr(not(feature = \"std\"), no_std)]\n",
    "#![allow(dead_code, unused_imports, missing_docs, clippy::all)]\n",
    "#![deny(unsafe_code, missing_docs)]\n",
    "#![feature(const_trait_impl, core_intrinsics, allocator_api, rustc_attrs)]\n",
    "extern crate alloc;\nextern crate core;\nextern crate std;\n",
    "use core::cell::{Cell, RefCell, UnsafeCell};\n",
    "use core::cmp::{Eq, Ord, Ordering, PartialEq, PartialOrd};\n",
    "use core::convert::{AsMut, AsRef, From, Into, TryFrom, TryInto};\n",
    "use core::default::Default;\n",
    "use core::fmt::{self, Debug, Display, Formatter, Write};\n",
    "use core::hash::{Hash, Hasher};\n",
    "use core::iter::{ExactSizeIterator, FromIterator, IntoIterator, Iterator};\n",
    "use core::marker::{Copy, PhantomData, Send, Sized, Sync, Unpin};\n",
    "use core::mem::{self, MaybeUninit, ManuallyDrop, align_of, size_of};\n",
    "use core::ops::{Add, BitAnd, BitOr, BitXor, Deref, DerefMut, Drop, Fn, FnMut, FnOnce, Index, IndexMut, Mul, Neg, Not, Range, Rem, Shl, Shr, Sub};\n",
    "use core::option::Option::{self, None, Some};\n",
    "use core::ptr::{self, NonNull};\n",
    "use core::result::Result::{self, Err, Ok};\n",
    "use core::slice;\nuse core::str;\n",
    "use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};\n",
    "use std::io::{self, BufRead, BufReader, BufWriter, Read, Seek, Write as IoWrite};\n",
    "use std::path::{Path, PathBuf};\n",
    "use std::string::{String, ToString};\n",
    "use std::sync::{Arc, Mutex, RwLock};\n",
    "use std::vec::Vec;\n",
    "#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]\n",
    "#[cfg(target_arch = \"aarch64\")]\n#[cfg(target_arch = \"x86_64\")]\n",
    "#[cfg(target_os = \"linux\")]\n#[cfg(target_os = \"macos\")]\n#[cfg(target_os = \"windows\")]\n",
    "#[cfg(unix)]\n#[cfg(windows)]\n#[cfg(test)]\n#[cfg(feature = \"std\")]\n#[cfg(feature = \"alloc\")]\n",
    "#[inline]\n#[inline(always)]\n#[must_use]\n#[cold]\n#[track_caller]\n#[repr(C)]\n#[repr(transparent)]\n",
    "#[stable(feature = \"rust1\", since = \"1.0.0\")]\n",
    "#[unstable(feature = \"core_intrinsics\", issue = \"none\")]\n",
    "#[rustc_const_stable(feature = \"const_fn\", since = \"1.32.0\")]\n",
    "pub mod error;\npub mod iter;\npub mod slice;\npub mod str;\npub mod sync;\n",
    "pub struct Error {\n    kind: ErrorKind,\n}\n",
    "impl fmt::Display for Error {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n",
    "        write!(f, \"{}\", self.message())\n    }\n}\n",
    "impl core::error::Error for Error {}\n",
    "pub fn new() -> Self {\n    Self::default()\n}\n",
    "pub const fn len(&self) -> usize { self.len }\n",
    "pub const fn is_empty(&self) -> bool { self.len() == 0 }\n",
    "pub fn as_slice(&self) -> &[u8] { &self.buf }\n",
    "pub fn as_bytes(&self) -> &[u8] { self.as_str().as_bytes() }\n",
    "pub fn get(&self, index: usize) -> Option<&T> { self.slice.get(index) }\n",
    "pub unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T] {\n",
    "    // SAFETY: caller guarantees valid pointer and length.\n",
    "}\n",
    "/// Creates a new instance.\n/// Returns `None` if the index is out of bounds.\n",
    "/// # Errors\n/// # Panics\n/// # Safety\n/// # Examples\n/// ```\n/// assert_eq!(\n/// ```\n",
    "#[cfg(test)]\nmod tests {\n    use super::*;\n    #[test]\n    fn it_works() {\n",
    "        assert_eq!(result, expected);\n    }\n}\n",
    "[package]\nname = \"\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    "authors = []\ndescription = \"\"\nlicense = \"MIT OR Apache-2.0\"\n",
    "repository = \"https://github.com/\"\ndocumentation = \"https://docs.rs/\"\n",
    "keywords = []\ncategories = []\nreadme = \"README.md\"\nrust-version = \"1.70\"\n",
    "[features]\ndefault = [\"std\"]\nstd = [\"alloc\"]\nalloc = []\n",
    "[dependencies]\n[dev-dependencies]\n[build-dependencies]\n[lib]\npath = \"src/lib.rs\"\n",
    "pub trait From<T>: Sized { fn from(value: T) -> Self; }\n",
    "pub trait Into<T>: Sized { fn into(self) -> T; }\n",
    "pub trait TryFrom<T>: Sized { type Error; fn try_from(value: T) -> Result<Self, Self::Error>; }\n",
    "match value {\n    Ok(v) => Ok(v),\n    Err(e) => Err(e),\n}\n",
    "if let Some(value) = option {\n    return Some(value);\n}\n",
    "while let Some(item) = iter.next() {\n}\n",
    "for (index, item) in items.iter().enumerate() {\n}\n",
)
.as_bytes();

/// How one file's payload is stored in a `BLZFPK05` record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Codec {
    /// Stored uncompressed; read zero-copy straight from the mapped record.
    Raw,
    /// Stored as one RFC 8878 Zstandard frame.
    Zstd,
    /// Stored as one RFC 8878 Zstandard frame using the `BLZFPK04` pinned Rust dictionary.
    ZstdRustDict,
}

impl Codec {
    // A row cannot raise the decoder's output budget. Larger files stay zero-copy.
    fn compression_for(len: usize) -> Codec {
        if !(MIN_COMPRESS_LEN..=ZstdLimits::SHIPPED.most_output_bytes).contains(&len) {
            Codec::Raw
        } else if len <= MAX_DICT_FILE_LEN {
            Codec::ZstdRustDict
        } else {
            Codec::Zstd
        }
    }

    fn check_lengths(self, mode: Mode, stored: u64, raw: u64) -> Result<usize, PackRefused> {
        if mode == Mode::Link && raw == 0 {
            return Err(PackRefused::Form { why: "empty link target" });
        }
        if mode == Mode::Link && raw > u64::from(u16::MAX) {
            return Err(PackRefused::PathOver { most: u16::MAX });
        }
        // Enforce the decoder budget independently of the writer's codec selection.
        let most = ZstdLimits::SHIPPED.most_output_bytes.widen_to::<u64>();
        if self != Codec::Raw && raw > most {
            return Err(PackRefused::BytesOver { most });
        }
        let len = usize::try_from(raw).map_err(|cause| PackRefused::Integer { field: "file length", cause })?;
        match self {
            Codec::Raw if raw != stored => Err(PackRefused::Form { why: "raw row stored and raw lengths differ" }),
            Codec::Raw => Ok(len),
            Codec::Zstd | Codec::ZstdRustDict => {
                if stored == 0 || stored >= raw || Self::compression_for(len) != self {
                    return Err(PackRefused::Form { why: "invalid compressed lengths or codec" });
                }
                Ok(len)
            }
        }
    }

    const fn byte(self) -> u8 {
        match self {
            Codec::Raw => 0,
            Codec::Zstd => 1,
            Codec::ZstdRustDict => 2,
        }
    }

    const fn from_byte(b: u8) -> Option<Codec> {
        match b {
            0 => Some(Codec::Raw),
            1 => Some(Codec::Zstd),
            2 => Some(Codec::ZstdRustDict),
            _ => None,
        }
    }
}

/// What kind of unit a record holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Crate,
    Git,
    /// A tree that is no crate and no commit: blaze's toolchain (docs/plan/design/toolchain.md),
        /// whose source digest is its own listing's, or a pinned native input (crate::native,
    /// native-inputs.md), whose source digest is its archive's SHA-256.
    Tree,
}

impl Kind {
    fn byte(self) -> u8 {
        match self {
            Kind::Crate => 1,
            Kind::Git => 2,
            Kind::Tree => 3,
        }
    }
}

/// What a record may hold (rule 18): the caller's choice.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    pub most_files: u32,
    /// Bytes of all files' data.
    pub most_bytes: u64,
    /// Maximum bytes per path, including a link's written target and its
    /// lexical resolved target. Readers and unpackers check symlink chains.
    pub most_path: u16,
}

/// Why a record was not made, or bytes are not a record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PackRefused {
    FilesOver { most: u32 },
    BytesOver { most: u64 },
    PathOver { most: u16 },
    /// The listing's rules ([`crate::tree`]).
    Tree(TreeProblem),
    /// A link whose target leaves the folder.
    LinkOut { path: Cut },
    Alloc(AllocFailure),
    /// Bytes that are not a record: the part that is wrong.
    Form { why: &'static str },
    Integer { field: &'static str, cause: core::num::TryFromIntError },
    PathEncoding(core::str::Utf8Error),
    FileEncoding(core::str::Utf8Error),
    Zstd { operation: &'static str, cause: ZstdError },
    /// The record's BLAKE3 is not its bytes'.
    Digest,
    /// A record of other sources than the ones asked for (its kind, SHA-256 or commit).
    NotTheSource,
    /// A record past the room reserved for it ([`Fixed`]): the bound it was reserved at was
    /// wrong, which is blaze's bug, refused rather than written past.
    RoomOver { room: u64 },
    /// A read targeted a recorded git submodule (`0o160000` gitlink) or a path beneath it.
    /// Submodule trees are not materialized into the parent commit's pack; reads fail closed
    /// naming the submodule path and its pinned commit SHA-1.
    Submodule { path: Cut, submodule: Cut, commit: [u8; 20] },
}

impl PackRefused {
    fn zstd(operation: &'static str, error: ZstdError) -> Self {
        // Keep allocator failures visible to the unpacker's allocation classifier.
        if let ZstdError::Alloc(failure) = error {
            Self::Alloc(failure)
        } else {
            Self::Zstd { operation, cause: error }
        }
    }
}

impl Show for PackRefused {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            PackRefused::FilesOver { most } => out.str("more than ").int(*most).str(" files"),
            PackRefused::BytesOver { most } => out.str("more than ").byte_count(*most).str(" of files"),
            PackRefused::PathOver { most } => out.str("a path longer than ").int(*most).str(" bytes"),
            PackRefused::Tree(why) => out.show(why),
            PackRefused::LinkOut { path } => out.str("the link ").show(path).str(" points outside its folder"),
            PackRefused::Alloc(failure) => out.put_display(failure),
            PackRefused::Form { why } => out.str("not a record: ").str(why),
            PackRefused::Integer { field, cause } => out.str(field).str(" overflow: ").put_display(cause),
            PackRefused::PathEncoding(cause) => out.str("not a record: a path that is not UTF-8: ").put_display(cause),
            PackRefused::FileEncoding(cause) => out.str("file contents are not UTF-8: ").put_display(cause),
            PackRefused::Zstd { operation, cause } => out.str(operation).str(": ").put_display(cause),
            PackRefused::Digest => out.str("a record whose BLAKE3 is not its bytes'"),
            PackRefused::NotTheSource => out.str("a record of other sources than the lock's"),
            PackRefused::RoomOver { room } => {
                out.str("a record past the ").byte_count(*room).str(" reserved for it (blaze's bound is wrong)")
            }
            PackRefused::Submodule { path, submodule, commit } => out
                .str("the path ")
                .show(path)
                .str(" is inside unpopulated git submodule ")
                .show(submodule)
                .str(" (commit ")
                .hex_bytes(commit)
                .str(")"),
        };
    }
}

#[derive(Clone, Copy)]
struct Row {
    data_at: u64,
    /// Bytes appended so far while open, then the final stored size after compression.
    stored_len: u64,
    /// Declared size, checked against the appended bytes before compression.
    raw_len: u64,
    path_at: u32,
    path_len: u16,
    mode: Mode,
    codec: Codec,
    /// The file's BLAKE3 over its uncompressed bytes, written when the file is sealed.
    blake3: [u8; 32],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Row>() == 64);

/// Where a record's bytes go as it is made: the heap (a `Vec`, stored by `Put`) or a file's
/// writable mapping ([`Fixed`], a reservation written in place). The strategy is this type
/// parameter alone: a record's bytes are equal whichever made them (rule 25; the test
/// `a_record_is_the_same_bytes_in_the_heap_or_in_place`).
pub trait Sink {
    fn len(&self) -> usize;
    fn bytes(&self) -> &[u8];
    fn bytes_mut(&mut self) -> &mut [u8];
    /// Room for `more` bytes past the end, the first ask sized exactly: an allocation for the
    /// heap, a check against the reservation in place.
    fn room(&mut self, more: usize, exact: bool) -> Result<(), PackRefused>;
    /// `bytes` past the end, within the room asked.
    fn extend(&mut self, bytes: &[u8]) -> Result<(), PackRefused>;
    /// `n` zero bytes past the end, within the room asked.
    fn zeros(&mut self, n: usize) -> Result<(), PackRefused>;
    /// Shortens the written prefix to `len` (`len <= self.len()`), used after compressing a file
    /// in place into a smaller slice.
    fn truncate(&mut self, len: usize);
}

impl Sink for Vec<u8, Alloc<'_>> {
    fn len(&self) -> usize {
        Vec::len(self)
    }

    fn bytes(&self) -> &[u8] {
        self
    }

    fn bytes_mut(&mut self) -> &mut [u8] {
        self
    }

    fn room(&mut self, more: usize, exact: bool) -> Result<(), PackRefused> {
        match exact {
            true => self.try_reserve_exact(more),
            false => self.try_reserve(more),
        }
        .map_err(PackRefused::Alloc)
    }

    fn extend(&mut self, bytes: &[u8]) -> Result<(), PackRefused> {
        self.try_extend_from_slice(bytes).map_err(PackRefused::Alloc)
    }

    fn zeros(&mut self, n: usize) -> Result<(), PackRefused> {
        let end = Vec::len(self).checked_add(n).ok_or(PackRefused::Form { why: "sink size overflow" })?;
        self.try_reserve(n).map_err(PackRefused::Alloc)?;
        self.resize(end, 0);
        Ok(())
    }

    fn truncate(&mut self, len: usize) {
        Vec::truncate(self, len);
    }
}

/// A record made in place, in the bytes of a reservation (the store's writable mapping of the
/// file that will hold it): never past them, so nothing is allocated for its bytes.
pub struct Fixed<'m> {
    buf: &'m mut [u8],
    len: usize,
}

impl<'m> Fixed<'m> {
    pub fn new(buf: &'m mut [u8]) -> Fixed<'m> {
        Fixed { buf, len: 0 }
    }

    /// The record's length: what the reservation is cut to when it is finished.
    pub fn written(&self) -> u64 {
        self.len.widen_to::<u64>()
    }
}

impl Sink for Fixed<'_> {
    fn len(&self) -> usize {
        self.len
    }

    fn bytes(&self) -> &[u8] {
        self.buf.get(..self.len).unwrap_or_default()
    }

    fn bytes_mut(&mut self) -> &mut [u8] {
        self.buf.get_mut(..self.len).unwrap_or_default()
    }

    fn room(&mut self, more: usize, _exact: bool) -> Result<(), PackRefused> {
        match self.len.checked_add(more) {
            Some(end) if end <= self.buf.len() => Ok(()),
            Some(_) | None => Err(PackRefused::RoomOver { room: self.buf.len().widen_to::<u64>() }),
        }
    }

    fn extend(&mut self, bytes: &[u8]) -> Result<(), PackRefused> {
        let room = self.buf.len().widen_to::<u64>();
        let dst = self.buf.get_mut(self.len..).and_then(|tail| tail.get_mut(..bytes.len()))
            .ok_or(PackRefused::RoomOver { room })?;
        dst.copy_from_slice(bytes);
        self.len += bytes.len();
        Ok(())
    }

    fn zeros(&mut self, n: usize) -> Result<(), PackRefused> {
        // A reservation starts as zeros, but these bytes are written whatever they held.
        let room = self.buf.len().widen_to::<u64>();
        let dst = self.buf.get_mut(self.len..).and_then(|tail| tail.get_mut(..n))
            .ok_or(PackRefused::RoomOver { room })?;
        dst.fill(0);
        self.len += n;
        Ok(())
    }

    fn truncate(&mut self, len: usize) {
        if len < self.len {
            self.len = len;
        }
    }
}

// Keep teardown separate from Builder so finish can move the caller's sink out.
struct IndexBuffers<'a> {
    rows: cap::Vec<Row>,
    paths: cap::Vec<u8>,
    alloc: Alloc<'a>,
}

impl Drop for IndexBuffers<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.paths, cap::Vec::new()).drop_with(self.alloc);
    }
}

// Only the last row can accept bytes. A failed begin can leave every row sealed.
enum Tail {
    Sealed,
    Open,
}

// Initial bytes belong to the same transaction as the path and row.
enum Initial<'b> {
    Stream(u64),
    File(&'b [u8]),
    Slot(usize),
}

/// A record being made: files added in the archive's order, their bytes written straight into
/// the record, compressed in place as each file closes, then [`Builder::finish`].
pub struct Builder<'a, S: Sink = Vec<u8, Alloc<'a>>> {
    limits: Limits,
    index: IndexBuffers<'a>,
    /// Total uncompressed bytes across all files added so far (enforced against `limits.most_bytes`).
    raw_total: u64,
    encoder: Option<ZstdEncoder<Alloc<'a>>>,
    dict: Option<ZstdDict<Alloc<'a>>>,
    comp_buf: Vec<u8, Alloc<'a>>,
    kind: Kind,
    tail: Tail,
    source: [u8; 32],
    /// Control plant: when `true`, trust wire-declared sizes without clamping to `limits.most_bytes`.
    size_from_wire_plant: bool,
    /// The record: its header's room, then the stored data so far.
    out: S,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Builder<'static>>() == 15368);

impl<'a> Builder<'a> {
    /// Reserve up to 1 MiB from the caller's estimate, which may come from a gzip trailer.
    /// Grow the record as bytes arrive. For Git only the first 20 source bytes
    /// identify the commit. The writer supplies the twelve zero padding bytes.
    pub fn new(kind: Kind, source: [u8; 32], limits: Limits, data: u64, alloc: Alloc<'a>) -> Result<Builder<'a>, PackRefused> {
        Builder::with_sink(kind, source, limits, data, Vec::new_in(alloc), alloc)
    }
}

impl<'a, S: Sink> Builder<'a, S> {
    /// A builder writing into `out` (empty), using the capped hint from [`Builder::new`].
    /// The rows and paths are kept in `alloc` until
    /// [`Builder::finish`] writes them after the data.
    pub fn with_sink(kind: Kind, source: [u8; 32], limits: Limits, data: u64, out: S, alloc: Alloc<'a>) -> Result<Builder<'a, S>, PackRefused> {
        Builder::with_sink_planted(kind, source, limits, data, out, alloc, false)
    }

    /// [`Builder::with_sink`] with an explicit control switch for the `SizeFromWire` planted-bug
    /// test (`false` in shipped code).
    pub fn with_sink_planted(
        kind: Kind,
        source: [u8; 32],
        limits: Limits,
        data: u64,
        mut out: S,
        alloc: Alloc<'a>,
        size_from_wire_plant: bool,
    ) -> Result<Builder<'a, S>, PackRefused> {
        if out.len() != 0 {
            return Err(PackRefused::Form { why: "pack sink is not empty" });
        }
        let mut source = source;
        if kind == Kind::Git {
            source.get_mut(20..).ok_or(PackRefused::Form { why: "short git source" })?.fill(0);
        }
        let requested = if size_from_wire_plant { data } else { data.min(limits.most_bytes) };
        let room = usize::try_from(requested).map_err(|cause| PackRefused::Integer { field: "pack reservation", cause })?;
        let reservation = HEADER.checked_add(room).ok_or(PackRefused::Form { why: "pack reservation overflow" })?;
        let hint = if size_from_wire_plant { PLANTED_HINT } else { MAX_HINT };
        out.room(reservation.min(HEADER + hint), true)?;
        out.zeros(HEADER)?;
        Ok(Builder {
            kind,
            source,
            limits,
            index: IndexBuffers { rows: cap::Vec::new(), paths: cap::Vec::new(), alloc },
            raw_total: 0,
            tail: Tail::Sealed,
            encoder: None,
            dict: None,
            comp_buf: Vec::new_in(alloc),
            size_from_wire_plant,
            out,
        })
    }

    fn stored_data_len(&self) -> u64 {
        self.out.len().saturating_sub(HEADER).widen_to::<u64>()
    }

    /// Hashes, validates symlink containment, and compresses the most recently added file in place
    /// if not already sealed. Compressed bytes are only kept when strictly smaller than raw bytes.
    fn seal_last_file(&mut self) -> Result<(), PackRefused> {
        if matches!(self.tail, Tail::Sealed) {
            return Ok(());
        }
        let row = self.index.rows.last_mut().ok_or(PackRefused::Form { why: "missing open row" })?;
        let Row { path_at, path_len, mode, data_at, raw_len, .. } = *row;
        if row.stored_len != raw_len {
            return Err(PackRefused::Form { why: "file shorter than declared" });
        }
        let start = HEADER
            .checked_add(usize::try_from(data_at).map_err(|cause| PackRefused::Integer { field: "data offset", cause })?)
            .ok_or(PackRefused::Form { why: "data offset overflow" })?;
        let raw_usize = usize::try_from(raw_len).map_err(|cause| PackRefused::Integer { field: "file length", cause })?;
        let end = start.checked_add(raw_usize).ok_or(PackRefused::Form { why: "data range overflow" })?;
        let blake3 = {
            let raw = self.out.bytes().get(start..end).ok_or(PackRefused::Form { why: "file range outside buffer" })?;
            if mode == Mode::Link {
                let path = path_at_len(&self.index.paths, path_at, path_len)?;
                check_link(path, raw, self.limits.most_path)?;
            }
            if mode == Mode::Submodule && raw_usize != 20 {
                return Err(PackRefused::Form { why: "a submodule entry must be a 20-byte commit id" });
            }
            Blake3::of(raw).0
        };

        let mut codec = Codec::Raw;
        let mut stored_len = raw_len;
        let candidate = Codec::compression_for(raw_usize);
        if candidate != Codec::Raw {
            let enc = match self.encoder.as_mut() {
                Some(enc) => enc,
                None => {
                    let built = ZstdEncoder::try_new_in(self.index.alloc)
                        .map_err(|cause| PackRefused::zstd("pack encoder init failed", cause))?;
                    self.encoder.insert(built)
                }
            };
            let opts = CompressOpts { level: Level::Default, checksum: false };
            self.comp_buf.clear();
            let raw = self.out.bytes().get(start..end).ok_or(PackRefused::Form { why: "file range outside buffer" })?;
            let compressed = if candidate == Codec::ZstdRustDict {
                let dict = match self.dict.as_ref() {
                    Some(d) => d,
                    None => {
                        let built = ZstdDict::try_new_in(RUST_DICT, self.index.alloc)
                            .map_err(|cause| PackRefused::zstd("pack dictionary init failed", cause))?;
                        self.dict.insert(built)
                    }
                };
                enc.compress_with_dict_into(raw, dict, opts, &mut self.comp_buf)
            } else {
                enc.compress_into(raw, opts, &mut self.comp_buf)
            };
            if let Err(cause) = compressed {
                // Discard the interrupted frame and its encoder. The raw row is still open.
                self.encoder = None;
                self.comp_buf.clear();
                return Err(PackRefused::zstd("compressing file payload", cause));
            }
            if self.comp_buf.len() < raw_usize {
                let comp_len = self.comp_buf.len();
                let dst_end = start.checked_add(comp_len).ok_or(PackRefused::Form { why: "compressed end overflow" })?;
                let dst = self.out.bytes_mut().get_mut(start..dst_end)
                    .ok_or(PackRefused::Form { why: "compressed range outside buffer" })?;
                dst.copy_from_slice(self.comp_buf.as_slice());
                self.out.truncate(dst_end);
                codec = candidate;
                stored_len = comp_len.widen_to::<u64>();
            }
        }

        row.blake3 = blake3;
        row.codec = codec;
        row.stored_len = stored_len;
        self.tail = Tail::Sealed;
        Ok(())
    }

    /// Starts a file at `path` of `size` bytes, as its archive declares it: the size is held to
    /// what is left of the limit before anything is reserved for it.
    pub fn begin(&mut self, path: &str, mode: Mode, size: u64) -> Result<(), PackRefused> {
        self.start(path, mode, Initial::Stream(size)).map(|_| ())
    }

    fn start(&mut self, path: &str, mode: Mode, initial: Initial<'_>) -> Result<usize, PackRefused> {
        self.seal_last_file()?;
        let (size, room) = match &initial {
            Initial::Stream(size) => (*size, 0),
            Initial::File(bytes) => (bytes.len().widen_to::<u64>(), bytes.len()),
            Initial::Slot(len) => ((*len).widen_to::<u64>(), *len),
        };
        if self.index.rows.len().widen_to::<u64>() >= u64::from(self.limits.most_files) {
            return Err(PackRefused::FilesOver { most: self.limits.most_files });
        }
        let Ok(path_len) = u16::try_from(path.len()) else {
            return Err(PackRefused::PathOver { most: self.limits.most_path });
        };
        if path_len > self.limits.most_path || (mode == Mode::Link && size > u64::from(self.limits.most_path)) {
            return Err(PackRefused::PathOver { most: self.limits.most_path });
        }
        let left = self.limits.most_bytes.saturating_sub(self.raw_total);
        let stored_len = room.widen_to::<u64>();
        if stored_len > left || (size > left && !self.size_from_wire_plant) {
            return Err(PackRefused::BytesOver { most: self.limits.most_bytes });
        }
        let verified = tree::VerifiedTreePath::check(path)
            .map_err(|why| PackRefused::Tree(TreeProblem::Path { path: Cut::of(path.as_bytes()), why }))?;
        let path = verified.as_str();
        let paths_before = self.index.paths.len();
        let path_at = u32::try_from(paths_before).map_err(|cause| PackRefused::Integer { field: "path offset", cause })?;
        // Only the start offset is u32 on the wire. The final path can cross that boundary.
        paths_before.checked_add(path.len()).ok_or(PackRefused::Form { why: "path table overflow" })?;
        let at = self.out.len();
        let end = at.checked_add(room).ok_or(PackRefused::Form { why: "payload overflow" })?;
        if self.size_from_wire_plant {
            let file_size = usize::try_from(size).map_err(|cause| PackRefused::Integer { field: "file size", cause })?;
            self.out.room(file_size.min(PLANTED_HINT).max(room), false)?;
        } else if room != 0 {
            self.out.room(room, false)?;
        }
        with alloc = self.index.alloc {
            self.index.paths.try_reserve(path.len()).map_err(PackRefused::Alloc)?;
            self.index.rows.try_reserve(1).map_err(PackRefused::Alloc)?;
        }
        let row = Row {
            path_at,
            path_len,
            mode,
            codec: Codec::Raw,
            data_at: self.stored_data_len(),
            stored_len,
            raw_len: size,
            blake3: [0; 32],
        };
        let written = match initial {
            Initial::Stream(_) => Ok(()),
            Initial::File(bytes) => self.out.extend(bytes),
            Initial::Slot(len) => self.out.zeros(len),
        };
        if let Err(error) = written {
            self.out.truncate(at);
            return Err(error);
        }
        if self.out.len() != end || self.out.bytes().len() != end {
            self.out.truncate(at);
            return Err(PackRefused::Form { why: "inconsistent sink length" });
        }
        with alloc = self.index.alloc {
            if let Err(error) = self.index.paths.try_extend_from_slice(path.as_bytes()) {
                self.index.paths.truncate(paths_before);
                self.out.truncate(at);
                return Err(PackRefused::Alloc(error));
            }
            if let Err(error) = self.index.rows.try_push(row) {
                self.index.paths.truncate(paths_before);
                self.out.truncate(at);
                return Err(PackRefused::Alloc(error.why));
            }
        }
        self.raw_total += stored_len;
        self.tail = Tail::Open;
        Ok(at)
    }

    /// The next bytes of the file begun last.
    pub fn append(&mut self, bytes: &[u8]) -> Result<(), PackRefused> {
        // A failed begin may already have sealed and compressed the preceding row.
        if matches!(self.tail, Tail::Sealed) {
            return Err(PackRefused::Form { why: "file bytes without an open file" });
        }
        let row = self.index.rows.last_mut().ok_or(PackRefused::Form { why: "missing open row" })?;
        let len_u64 = bytes.len().widen_to::<u64>();
        let left = self.limits.most_bytes.saturating_sub(self.raw_total);
        if len_u64 > left {
            return Err(PackRefused::BytesOver { most: self.limits.most_bytes });
        }
        let stored_len = row.stored_len.checked_add(len_u64)
            .filter(|end| *end <= row.raw_len)
            .ok_or(PackRefused::Form { why: "file longer than declared" })?;
        let at = self.out.len();
        let end = at.checked_add(bytes.len()).ok_or(PackRefused::Form { why: "payload overflow" })?;
        self.out.room(bytes.len(), false)?;
        if let Err(error) = self.out.extend(bytes) {
            self.out.truncate(at);
            return Err(error);
        }
        if self.out.len() != end {
            self.out.truncate(at);
            return Err(PackRefused::Form { why: "inconsistent sink length" });
        }
        row.stored_len = stored_len;
        self.raw_total += len_u64;
        Ok(())
    }

    /// A whole file.
    pub fn file(&mut self, path: &str, mode: Mode, bytes: &[u8]) -> Result<(), PackRefused> {
        self.start(path, mode, Initial::File(bytes)).map(|_| ())
    }

    /// A file of `size` bytes, zeroed, for the caller to fill in place: its bytes are written
    /// once, into the record. Use `begin` and `append` for untrusted size hints.
    pub fn slot(&mut self, path: &str, mode: Mode, size: u64) -> Result<&mut [u8], PackRefused> {
        let most = self.limits.most_bytes.min((usize::MAX >> 1).widen_to::<u64>());
        if size > most.saturating_sub(self.raw_total) {
            return Err(PackRefused::BytesOver { most });
        }
        let size_usize = usize::try_from(size).map_err(|cause| PackRefused::Integer { field: "file size", cause })?;
        let at = self.start(path, mode, Initial::Slot(size_usize))?;
        self.out.bytes_mut().get_mut(at..).ok_or(PackRefused::Form { why: "slot outside buffer" })
    }

    /// Files added so far, and their uncompressed bytes.
    pub fn counts(&self) -> (u32, u64) {
        (u32::try_from(self.index.rows.len()).unwrap_or(u32::MAX), self.raw_total)
    }

    /// The record: every path checked by the listing's rules and every link's target held
    /// inside, every file compressed when smaller, the rows sorted, the listing's and the
    /// record's digests written.
    pub fn finish(mut self) -> Result<S, PackRefused> {
        self.seal_last_file()?;
        // The listing's rules and its digest, over the files as the tree module knows them.
        let paths = &self.index.paths;
        self.index.rows.sort_unstable_by_key(|row| path_bytes_at(paths, row.path_at, row.path_len));
        let alloc = self.index.alloc;
        let tree_digest = with alloc = alloc {
            let mut entries = cap::Vec::try_with_capacity(self.index.rows.len())
                .map_err(PackRefused::Alloc)?;
            for row in self.index.rows.iter() {
                let path = path_at_len(&self.index.paths, row.path_at, row.path_len)?;
                entries.try_push(tree::TreeEntry { path, kind: row.mode, blake3: Blake3(row.blake3), len: row.raw_len })
                    .map_err(|e| PackRefused::Alloc(e.why))?;
            }
            tree::verify_in(&entries, alloc).map_err(PackRefused::Tree)?.digest()
        };
        let data_len = self.stored_data_len();
        let tail = self.index
            .paths
            .len()
            .checked_add(self.index.rows.len().checked_mul(ROW).ok_or(PackRefused::Form { why: "rows overflow" })?)
            .and_then(|n| n.checked_add(FOOTER))
            .ok_or(PackRefused::Form { why: "record size overflow" })?;
        let total = self.out.len().checked_add(tail).ok_or(PackRefused::Form { why: "record size overflow" })?;
        self.out.room(tail, true)?;
        self.out.extend(&self.index.paths)?;
        for row in self.index.rows.iter() {
            self.out.extend(&row.path_at.to_le_bytes())?;
            self.out.extend(&row.path_len.to_le_bytes())?;
            self.out.extend(&[mode_byte(row.mode), row.codec.byte()])?;
            self.out.extend(&row.data_at.to_le_bytes())?;
            self.out.extend(&row.stored_len.to_le_bytes())?;
            self.out.extend(&row.raw_len.to_le_bytes())?;
            self.out.extend(&row.blake3)?;
        }
        let n_u32 = u32::try_from(self.index.rows.len()).map_err(|cause| PackRefused::Integer { field: "file count", cause })?;
        let paths_u64 = u64::try_from(self.index.paths.len()).map_err(|cause| PackRefused::Integer { field: "paths length", cause })?;
        // Keep the reservation's header zero through every fallible write, including
        // the footer. The store owns durable publication after this returns.
        let mut header = [0u8; HEADER];
        let mut rest = header.as_mut_slice();
        for field in [
            MAGIC.as_slice(),
            &[self.kind.byte(), 0, 0, 0],
            &n_u32.to_le_bytes(),
            &paths_u64.to_le_bytes(),
            &data_len.to_le_bytes(),
            &self.source,
            &tree_digest,
        ] {
            let dst = rest.get_mut(..field.len()).ok_or(PackRefused::Form { why: "short header" })?;
            dst.copy_from_slice(field);
            rest = rest.get_mut(field.len()..).ok_or(PackRefused::Form { why: "short header" })?;
        }
        let mut digest = blaze_ids::b3::Hasher::new();
        digest.update(&header);
        digest.update(self.out.bytes().get(HEADER..).ok_or(PackRefused::Form { why: "short record" })?);
        self.out.extend(&digest.finalize())?;
        if self.out.len() != total {
            return Err(PackRefused::Form { why: "inconsistent record length" });
        }
        let dst = self.out.bytes_mut().get_mut(..HEADER).ok_or(PackRefused::Form { why: "header outside buffer" })?;
        let (magic, body) = dst.split_at_mut(MAGIC.len());
        body.copy_from_slice(header.get(MAGIC.len()..).ok_or(PackRefused::Form { why: "short header" })?);
        magic.copy_from_slice(MAGIC);
        Ok(self.out)
    }
}

fn path_bytes_at(paths: &[u8], path_at: u32, path_len: u16) -> Option<&[u8]> {
    let at = path_at.widen_to::<usize>();
    paths.get(at..)?.get(..usize::from(path_len))
}

fn path_at_len(paths: &[u8], path_at: u32, path_len: u16) -> Result<&str, PackRefused> {
    let bytes = path_bytes_at(paths, path_at, path_len)
        .ok_or(PackRefused::Form { why: "path outside buffer" })?;
    core::str::from_utf8(bytes).map_err(PackRefused::PathEncoding)
}

fn mode_byte(mode: Mode) -> u8 {
    match mode {
        Mode::File => 0,
        Mode::Exec => 1,
        Mode::Link => 2,
        Mode::Submodule => 3,
    }
}

/// Reject every parent step, including one at the start of a relative target.
fn check_link(path: &str, target: &[u8], most: u16) -> Result<(), PackRefused> {
    let outside = || PackRefused::LinkOut { path: Cut::of(path.as_bytes()) };
    let target = core::str::from_utf8(target).map_err(PackRefused::PathEncoding)?;
    if target.is_empty() || tree::bad_relative_path(target).is_some() {
        return Err(outside());
    }
    let mut resolved = path.rsplit_once('/').map_or(0, |(dir, _)| dir.len());
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => return Err(outside()),
            _ => {
                resolved = resolved.checked_add(usize::from(resolved != 0))
                    .and_then(|len| len.checked_add(part.len()))
                    .ok_or(PackRefused::PathOver { most })?;
                if resolved > usize::from(most) {
                    return Err(PackRefused::PathOver { most });
                }
            }
        }
    }
    Ok(())
}

/// A record read in place, its form and digest checked once ([`PackView::open`]).
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct PackView<'b> {
    table: VerifiedRowTable<'b>,
}

/// Exact section boundaries, canonical source padding and a whole number of rows.
#[derive(Clone, Copy)]
struct VerifiedPackHeader<'b> {
    bytes: &'b [u8],
    source: &'b [u8; 32],
    tree: &'b [u8; 32],
    paths_at: usize,
    rows_at: usize,
    raw_total: u64,
    kind: Kind,
}

#[derive(Clone, Copy)]
#[repr(transparent)]
struct VerifiedRowTable<'b> {
    header: VerifiedPackHeader<'b>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PackView<'static>>() == 64);

/// Zero-copy metadata and stored payload slice for one file of a record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileEntry<'b> {
    pub path: &'b str,
    pub mode: Mode,
    pub codec: Codec,
    pub raw_len: u64,
    pub stored: &'b [u8],
    /// The file's BLAKE3 over its uncompressed bytes (covered by the record's digest).
    pub blake3: Blake3,
}

/// Uncompressed bytes of one file read from a [`PackView`]: borrowed zero-copy when stored raw,
/// or decompressed into the caller's allocator `A`.
pub enum FileBytes<'b, A: Allocator = Alloc<'b>> {
    Borrowed(&'b [u8]),
    Owned(Vec<u8, A>),
}

impl<'b, A: Allocator> FileBytes<'b, A> {
    pub fn as_slice(&self) -> &[u8] {
        match self {
            FileBytes::Borrowed(s) => s,
            FileBytes::Owned(v) => v.as_slice(),
        }
    }
}

impl<A: Allocator> Deref for FileBytes<'_, A> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl<A: Allocator> AsRef<[u8]> for FileBytes<'_, A> {
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl<A: Allocator> PartialEq for FileBytes<'_, A> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<A: Allocator> Eq for FileBytes<'_, A> {}

impl<A: Allocator> PartialEq<[u8]> for FileBytes<'_, A> {
    fn eq(&self, other: &[u8]) -> bool {
        self.as_slice() == other
    }
}

impl<A: Allocator> PartialEq<&[u8]> for FileBytes<'_, A> {
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_slice() == *other
    }
}

impl<A: Allocator> fmt::Debug for FileBytes<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(f)
    }
}

/// One file of a record with its uncompressed bytes materialized.
#[derive(PartialEq, Eq, Debug)]
pub struct File<'b, A: Allocator = Alloc<'b>> {
    pub path: &'b str,
    pub mode: Mode,
    /// Uncompressed file bytes: borrowed zero-copy when stored raw, or decompressed into `A`.
    pub bytes: FileBytes<'b, A>,
    /// The file's BLAKE3, as the record states it (covered by the record's digest).
    pub blake3: Blake3,
}

impl<'b> FileEntry<'b> {
    fn check_frame_size(&self) -> Result<(), PackRefused> {
        let declared = frame_content_size(self.stored)
            .map_err(|cause| PackRefused::zstd("reading file frame size", cause))?;
        if declared != Some(self.raw_len) {
            return Err(PackRefused::Form { why: "frame size does not match row" });
        }
        Ok(())
    }

    /// If this entry is a recorded git submodule (`Mode::Submodule`), returns its 20-byte pinned
    /// commit SHA-1; otherwise `None`.
    pub fn submodule_commit(&self) -> Option<[u8; 20]> {
        if self.mode != Mode::Submodule || self.codec != Codec::Raw || self.raw_len != 20 {
            return None;
        }
        let oid = self.stored.get(..20)?;
        if self.stored.len() != 20 || Blake3::of(oid) != self.blake3 {
            return None;
        }
        let mut out = [0u8; 20];
        out.copy_from_slice(oid);
        Some(out)
    }

    fn submodule_err(&self, path: &str) -> PackRefused {
        let Some(commit) = self.submodule_commit() else {
            return PackRefused::Form { why: "a submodule row must be 20 raw bytes" };
        };
        PackRefused::Submodule {
            path: Cut::of(path.as_bytes()),
            submodule: Cut::of(self.path.as_bytes()),
            commit,
        }
    }

    /// Reads this file's uncompressed bytes into `alloc` (zero-copy when `self.codec == Codec::Raw`).
    /// Fails closed with [`PackRefused::Submodule`] when called on a gitlink submodule entry.
    pub fn read_in<A: Allocator + Copy>(&self, alloc: A) -> Result<FileBytes<'b, A>, PackRefused> {
        // Public fields can be changed after lookup. Re-establish the proof at this boundary.
        VerifiedPayloadSlice::detached(*self)?.read_in(alloc)
    }

    /// Reads this file's uncompressed bytes as a `&'f [u8]` slice: zero-copy `&'b [u8]` when
    /// stored raw, or decompressed directly into the bump allocator `bump` and frozen in place.
    pub fn read_slice<'f, A>(&self, bump: A) -> Result<&'f [u8], PackRefused>
    where
        'b: 'f,
        A: blaze_own::BumpAlloc + Copy + 'f,
    {
        VerifiedPayloadSlice::detached(*self)?.read_slice(bump)
    }
}

/// Bounds and frame size are established before decoding. Only read_in releases
/// the output, after checking its exact size, digest and any link target.
struct VerifiedPayloadSlice<'b> {
    entry: FileEntry<'b>,
    raw: usize,
}

impl<'b> VerifiedPayloadSlice<'b> {
    fn detached(entry: FileEntry<'b>) -> Result<Self, PackRefused> {
        let raw = entry.codec.check_lengths(entry.mode, entry.stored.len().widen_to::<u64>(), entry.raw_len)?;
        if entry.path.len() > usize::from(u16::MAX) {
            return Err(PackRefused::PathOver { most: u16::MAX });
        }
        tree::VerifiedTreePath::check(entry.path)
            .map_err(|why| PackRefused::Tree(TreeProblem::Path { path: Cut::of(entry.path.as_bytes()), why }))?;
        if entry.codec != Codec::Raw {
            entry.check_frame_size()?;
        } else if entry.mode != Mode::Link && Blake3::of(entry.stored) != entry.blake3 {
            return Err(PackRefused::Digest);
        }
        Ok(Self { entry, raw })
    }

    fn read_in<A: Allocator + Copy>(self, alloc: A) -> Result<FileBytes<'b, A>, PackRefused> {
        let entry = self.entry;
        let raw_usize = self.raw;
        if entry.mode == Mode::Submodule {
            return Err(entry.submodule_err(entry.path));
        }
        let bytes = match entry.codec {
            Codec::Raw => FileBytes::Borrowed(entry.stored),
            Codec::Zstd | Codec::ZstdRustDict => {
                let limits = ZstdLimits {
                    most_output_bytes: raw_usize.min(ZstdLimits::SHIPPED.most_output_bytes),
                    most_frames: 1,
                    ..ZstdLimits::SHIPPED
                };
                let out = if entry.codec == Codec::ZstdRustDict {
                    decompress_with_dict_in(entry.stored, RUST_DICT, limits, alloc)
                } else {
                    decompress_in(entry.stored, limits, alloc)
                }
                .map_err(|cause| PackRefused::zstd("decompressing file payload", cause))?;
                if out.len() != raw_usize {
                    return Err(PackRefused::Form { why: "decompressed length does not match row" });
                }
                if Blake3::of(out.as_slice()) != entry.blake3 {
                    return Err(PackRefused::Digest);
                }
                FileBytes::Owned(out)
            }
        };
        if entry.mode == Mode::Link {
            check_link(entry.path, bytes.as_slice(), u16::MAX)?;
            if entry.codec == Codec::Raw && Blake3::of(entry.stored) != entry.blake3 {
                return Err(PackRefused::Digest);
            }
        }
        Ok(bytes)
    }

    fn read_slice<'f, A>(self, bump: A) -> Result<&'f [u8], PackRefused>
    where
        'b: 'f,
        A: blaze_own::BumpAlloc + Copy + 'f,
    {
        match self.read_in(bump)? {
            FileBytes::Borrowed(s) => Ok(s),
            FileBytes::Owned(v) => Ok(v.into_bump_slice()),
        }
    }
}

fn split_field<const N: usize>(bytes: &[u8]) -> Option<(&[u8; N], &[u8])> {
    let Ok(field) = <&[u8; N]>::try_from(bytes.get(..N)?) else { return None };
    Some((field, bytes.get(N..)?))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RecordTrust {
    Untrusted,
    Stored,
}

impl<'b> VerifiedPackHeader<'b> {
    fn form(bytes: &'b [u8]) -> Result<Self, PackRefused> {
        let form = |why| PackRefused::Form { why };
        if bytes.len() < HEADER + FOOTER || bytes.get(..8) != Some(MAGIC.as_slice()) {
            return Err(form("no header"));
        }
        let short = || form("no header");
        let fields = bytes.get(8..HEADER).ok_or_else(short)?;
        let (tag, fields) = split_field::<4>(fields).ok_or_else(short)?;
        let kind = match *tag {
            [1, 0, 0, 0] => Kind::Crate,
            [2, 0, 0, 0] => Kind::Git,
            [3, 0, 0, 0] => Kind::Tree,
            _ => return Err(form("an unknown kind")),
        };
        let (count, fields) = split_field::<4>(fields).ok_or_else(short)?;
        let (paths, fields) = split_field::<8>(fields).ok_or_else(short)?;
        let (data, fields) = split_field::<8>(fields).ok_or_else(short)?;
        let (source, fields) = split_field::<32>(fields).ok_or_else(short)?;
        if kind == Kind::Git && !source.ends_with(&[0; 12]) {
            return Err(form("nonzero git source padding"));
        }
        let (tree, _) = split_field::<32>(fields).ok_or_else(short)?;
        let n = u64::from(u32::from_le_bytes(*count));
        let paths = u64::from_le_bytes(*paths);
        let data = u64::from_le_bytes(*data);
        let row_u64 = ROW.widen_to::<u64>();
        let hdr_ftr = (HEADER + FOOTER).widen_to::<u64>();
        let total = hdr_ftr
            .checked_add(n.checked_mul(row_u64).ok_or(form("lengths overflow"))?)
            .and_then(|it| it.checked_add(paths))
            .and_then(|it| it.checked_add(data))
            .ok_or(form("lengths overflow"))?;
        if total != bytes.len().widen_to::<u64>() {
            return Err(form("lengths that do not add up to its size"));
        }
        let data_usize = usize::try_from(data).map_err(|cause| PackRefused::Integer { field: "data length", cause })?;
        let paths_usize = usize::try_from(paths).map_err(|cause| PackRefused::Integer { field: "paths length", cause })?;
        let paths_at = HEADER.checked_add(data_usize).ok_or(form("lengths overflow"))?;
        let rows_at = paths_at.checked_add(paths_usize).ok_or(form("lengths overflow"))?;
        Ok(Self { bytes, kind, source, tree, paths_at, rows_at, raw_total: 0 })
    }

    fn rows_checked(mut self, trust: RecordTrust) -> Result<VerifiedRowTable<'b>, PackRefused> {
        let form = |why| PackRefused::Form { why };
        let paths = (self.rows_at - self.paths_at).widen_to::<u64>();
        // Bound cumulative work before touching variable-length ranges. Individual
        // in-bounds checks alone allow repeated references to amplify a tiny record.
        let mut paths_left = paths;
        let data_len = self.data_len();
        let mut data_left = data_len;
        let mut last = "";
        // Bit k records whether the first k bytes of the last path are a file.
        // Row path lengths are u16, so all possible prefixes fit in 8 KiB.
        let mut files = [0u8; 8192];
        let mut listing = blaze_ids::b3::Hasher::new();
        listing.update(tree::HEADER.as_bytes());
        // The path and data streams advance together in archive order. Fingerprint
        // their paired starts minus ends, cancelling adjacent boundaries directly.
        // Each path advances, so balanced boundaries imply coverage 1 mod 65536
        // at each cut. Exact byte totals then rule out excess coverage.
        let boundary = |(path, data): (u64, u64)| {
            LtHash16::of_parts("blaze pack boundary 1", &[&path.to_le_bytes(), &data.to_le_bytes()])
        };
        let mut balance = LtHash16::ZERO;
        let mut pending = (0, 0);
        for at in 0..self.len() {
            let row = self.row(at)?;
            let codec = row.codec;
            let path_end = u64::from(row.path_at) + u64::from(row.path_len);
            let data_end = row.data_at.checked_add(row.stored_len).ok_or(form("stored range overflow"))?;
            if path_end > paths || data_end > data_len {
                return Err(form("a row outside its record"));
            }
            paths_left = paths_left.checked_sub(u64::from(row.path_len)).ok_or(form("excess path bytes"))?;
            data_left = data_left.checked_sub(row.stored_len).ok_or(form("excess stored bytes"))?;
            self.raw_total = self.raw_total.checked_add(row.raw_len).ok_or(form("raw lengths overflow"))?;
            codec.check_lengths(row.mode, row.stored_len, row.raw_len)?;
            if row.mode == Mode::Submodule && (codec != Codec::Raw || row.raw_len != 20) {
                return Err(form("a submodule row must be 20 raw bytes"));
            }
            let path = core::str::from_utf8(self.path_bytes(row)?).map_err(PackRefused::PathEncoding)?;
            let verified = tree::VerifiedTreePath::check(path)
                .map_err(|why| PackRefused::Tree(TreeProblem::Path { path: Cut::of(path.as_bytes()), why }))?;
            let path = verified.as_str();
            let shared = last.bytes().zip(path.bytes()).take_while(|(a, b)| a == b).count();
            let next = path.as_bytes().get(shared);
            if last.as_bytes().get(shared) >= next {
                return Err(form("rows out of order or twice"));
            }
            // Earlier slashes were checked on the previous path. A longer file
            // prefix would sort after it. Keep the shared prefix even across
            // punctuation (a, a!, a/b), clearing only newly entered lengths.
            let changed = files.get_mut(shared / 8..=path.len() / 8)
                .ok_or(form("invalid path length"))?;
            let (first, rest) = changed.split_first_mut().ok_or(form("empty prefix range"))?;
            if next == Some(&b'/') && *first & (1 << (shared % 8)) != 0 {
                return Err(PackRefused::Tree(TreeProblem::Under {
                    path: Cut::of(path.as_bytes().get(..shared).ok_or(form("invalid parent path boundary"))?),
                    under: Cut::of(path.as_bytes()),
                }));
            }
            *first &= u8::MAX >> (7 - shared % 8);
            rest.fill(0);
            *changed.last_mut().ok_or(form("empty prefix range"))? |= 1 << (path.len() % 8);
            last = path;
            let start = (u64::from(row.path_at), row.data_at);
            if start != pending {
                balance.replace_item(&boundary(pending), &boundary(start));
            }
            pending = (path_end, data_end);
            let entry = self.row_entry(row, path)?;
            if entry.codec != Codec::Raw {
                entry.check_frame_size()?;
            } else if trust == RecordTrust::Untrusted || entry.mode != Mode::Link {
                if entry.mode == Mode::Link {
                    check_link(entry.path, entry.stored, u16::MAX)?;
                }
                if Blake3::of(entry.stored) != entry.blake3 {
                    return Err(PackRefused::Digest);
                }
            }
            tree::hash_entry(&mut listing, &tree::TreeEntry {
                path: entry.path,
                kind: entry.mode,
                blake3: entry.blake3,
                len: entry.raw_len,
            });
        }
        if paths_left != 0 || data_left != 0 {
            return Err(form("row lengths do not account for all path and stored bytes"));
        }
        let end = ((self.rows_at - self.paths_at).widen_to::<u64>(), self.data_len());
        if end != pending {
            balance.replace_item(&boundary(pending), &boundary(end));
        }
        if !balance.is_zero() {
            return Err(PackRefused::Form { why: "path and data ranges do not form one archive" });
        }
        if Blake3(listing.finalize()) != Blake3(*self.tree) {
            return Err(PackRefused::Digest);
        }
        Ok(VerifiedRowTable { header: self })
    }

    fn row(&self, at: usize) -> Result<Row, PackRefused> {
        if at >= self.len() {
            return Err(PackRefused::Form { why: "file index outside record" });
        }
        let short = || PackRefused::Form { why: "a row outside its record" };
        let offset = at.checked_mul(ROW).and_then(|n| self.rows_at.checked_add(n)).ok_or_else(short)?;
        let r = self.bytes.get(offset..).ok_or_else(short)?;
        let (path_at, r) = split_field::<4>(r).ok_or_else(short)?;
        let (path_len, r) = split_field::<2>(r).ok_or_else(short)?;
        let (&mode, r) = r.split_first().ok_or_else(short)?;
        let (&codec, r) = r.split_first().ok_or_else(short)?;
        let (data_at, r) = split_field::<8>(r).ok_or_else(short)?;
        let (stored_len, r) = split_field::<8>(r).ok_or_else(short)?;
        let (raw_len, r) = split_field::<8>(r).ok_or_else(short)?;
        let (&blake3, _) = split_field::<32>(r).ok_or_else(short)?;
        Ok(Row {
            path_at: u32::from_le_bytes(*path_at),
            path_len: u16::from_le_bytes(*path_len),
            mode: match mode {
                0 => Mode::File,
                1 => Mode::Exec,
                2 => Mode::Link,
                3 => Mode::Submodule,
                _ => return Err(PackRefused::Form { why: "an unknown mode" }),
            },
            codec: Codec::from_byte(codec).ok_or(PackRefused::Form { why: "an unknown codec" })?,
            data_at: u64::from_le_bytes(*data_at),
            stored_len: u64::from_le_bytes(*stored_len),
            raw_len: u64::from_le_bytes(*raw_len),
            blake3,
        })
    }

    // Rows and path byte ranges were checked at open. Binary searches compare bytes
    // directly so a suffix probe does not revalidate its entire UTF-8 prefix.
    fn path_bytes(&self, row: Row) -> Result<&'b [u8], PackRefused> {
        let paths = self.bytes.get(self.paths_at..self.rows_at)
            .ok_or(PackRefused::Form { why: "paths outside record" })?;
        path_bytes_at(paths, row.path_at, row.path_len)
            .ok_or(PackRefused::Form { why: "path outside record" })
    }

    fn row_entry(&self, row: Row, path: &'b str) -> Result<FileEntry<'b>, PackRefused> {
        let data = usize::try_from(row.data_at).map_err(|cause| PackRefused::Integer { field: "data offset", cause })?;
        let len = usize::try_from(row.stored_len).map_err(|cause| PackRefused::Integer { field: "stored length", cause })?;
        let stored = self.bytes.get(HEADER..self.paths_at)
            .and_then(|bytes| bytes.get(data..))
            .and_then(|bytes| bytes.get(..len))
            .ok_or(PackRefused::Form { why: "file outside record" })?;
        Ok(FileEntry {
            path,
            mode: row.mode,
            codec: row.codec,
            raw_len: row.raw_len,
            stored,
            blake3: Blake3(row.blake3),
        })
    }

    fn partition(
        &self,
        mut low: usize,
        mut high: usize,
        start: usize,
        before: impl Fn(&[u8]) -> bool,
    ) -> Result<usize, PackRefused> {
        while low < high {
            let mid = low + (high - low) / 2;
            let name = self.path_bytes(self.row(mid)?)?;
            let suffix = name.get(start..).ok_or(PackRefused::Form { why: "invalid path prefix" })?;
            if before(suffix) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        Ok(low)
    }

    fn len(&self) -> usize {
        // form checked the exact record size, including the footer and all fixed-width rows.
        (self.bytes.len() - FOOTER - self.rows_at) / ROW
    }

    fn data_len(&self) -> u64 {
        (self.paths_at - HEADER).widen_to::<u64>()
    }
}

impl<'b> VerifiedRowTable<'b> {
    fn len(&self) -> usize {
        self.header.len()
    }

    // The immutable row is the same one checked at open. Link contents
    // from stored records still pass through the extraction checks.
    fn payload(&self, at: usize) -> Result<VerifiedPayloadSlice<'b>, PackRefused> {
        let entry = self.try_entry(at)?;
        let raw = usize::try_from(entry.raw_len)
            .map_err(|cause| PackRefused::Integer { field: "file length", cause })?;
        Ok(VerifiedPayloadSlice { entry, raw })
    }

    fn try_entry(&self, at: usize) -> Result<FileEntry<'b>, PackRefused> {
        let row = self.header.row(at)?;
        let path = core::str::from_utf8(self.header.path_bytes(row)?).map_err(PackRefused::PathEncoding)?;
        self.header.row_entry(row, path)
    }
}

impl<'b> PackView<'b> {
    /// `bytes` as a record: its length, its digest, every row's ranges and its order checked.
    /// Check exact path conflicts in byte order without allocating. Unicode case and
    /// normalization collisions are checked by [`Builder`] and [`tree::check_in`].
    /// Verify compressed contents on extraction.
    pub fn open(bytes: &'b [u8]) -> Result<PackView<'b>, PackRefused> {
        let header = VerifiedPackHeader::form(bytes)?;
        let footer_at = bytes.len().checked_sub(FOOTER)
            .ok_or(PackRefused::Form { why: "no footer" })?;
        let (body, footer) = bytes.split_at(footer_at);
        if Blake3::of(body).0.as_slice() != footer {
            return Err(PackRefused::Digest);
        }
        Ok(Self { table: header.rows_checked(RecordTrust::Untrusted)? })
    }

    /// The reader of a stored source record: `bytes` (the mapped record found at `id.key()`)
    /// opened as [`PackView::open`] does, once, and refused unless it holds the sources `id`
    /// names (its kind and the `.crate`'s SHA-256 or the commit id). After it, every
    /// [`PackView::entries`] row (sorted, with its size and BLAKE3) is read in place, borrowed
    /// from `bytes`, with no check again.
    pub fn open_source(id: &crate::SourceId<'_>, bytes: &'b [u8]) -> Result<PackView<'b>, PackRefused> {
        PackView::open(bytes)?.of_source(id)
    }

    /// [`PackView::open_source`] of a record whose digest was checked when this machine
    /// fetched and put it (a record from elsewhere, the shared cache, takes `open_source`):
    /// skips the outer footer hash and checks the source and inner record.
    pub fn open_source_put(id: &crate::SourceId<'_>, bytes: &'b [u8]) -> Result<PackView<'b>, PackRefused> {
        PackView::open_verified(bytes)?.of_source(id)
    }

    fn of_source(self, id: &crate::SourceId<'_>) -> Result<PackView<'b>, PackRefused> {
        let view = self;
        let (kind, source) = match id {
            crate::SourceId::Crate { sha256, .. } => (Kind::Crate, *sha256),
            crate::SourceId::Git { commit } => {
                let mut source = [0; 32];
                source.get_mut(..commit.0.len()).ok_or(PackRefused::NotTheSource)?.copy_from_slice(&commit.0);
                (Kind::Git, source)
            }
        };
        if view.kind() != kind || *view.source() != source {
            return Err(PackRefused::NotTheSource);
        }
        Ok(view)
    }

    /// `bytes` as a record whose digest was checked when it was fetched or put (the store's
    /// key binds it). Check paths as in [`PackView::open`]. Skip the outer digest and
    /// check the listing and raw files in place, deferring link targets and compressed
    /// contents to extraction.
    pub fn open_verified(bytes: &'b [u8]) -> Result<PackView<'b>, PackRefused> {
        let header = VerifiedPackHeader::form(bytes)?;
        Ok(Self { table: header.rows_checked(RecordTrust::Stored)? })
    }

    pub fn kind(&self) -> Kind {
        self.table.header.kind
    }

    /// The `.crate`'s SHA-256, or the commit id followed by 12 zeros.
    pub fn source(&self) -> &'b [u8; 32] {
        self.table.header.source
    }

    /// The BLAKE3 of the files' listing (crate::tree): what a source pin is over.
    pub fn tree(&self) -> Blake3 {
        Blake3(*self.table.header.tree)
    }

    pub fn len(&self) -> usize {
        self.table.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Zero-copy metadata entry for file `at`.
    ///
    /// An invalid index returns an empty path (forbidden in a pack) and a
    /// length mismatch so read_in always refuses it. Use try_entry for the cause.
    pub fn entry(&self, at: usize) -> FileEntry<'b> {
        self.try_entry(at).unwrap_or_else(|_| FileEntry {
            path: "",
            mode: Mode::File,
            codec: Codec::Raw,
            raw_len: 1,
            stored: &[],
            blake3: Blake3([0; 32]),
        })
    }

    /// Read metadata by index, rejecting indices outside this record.
    pub fn try_entry(&self, at: usize) -> Result<FileEntry<'b>, PackRefused> {
        self.table.try_entry(at)
    }

    /// Zero-copy metadata iterator over every file in path order (never decompresses payloads).
    pub fn entries(&self) -> impl Iterator<Item = FileEntry<'b>> + '_ {
        (0..self.len()).map(|at| self.entry(at))
    }

    /// Zero-copy index lookup of `path` by binary search (never decompresses payload).
    pub fn find_index(&self, path: &str) -> Option<usize> {
        let header = &self.table.header;
        let Ok(at) = header.partition(0, self.len(), 0, |name| name < path.as_bytes()) else { return None };
        let Ok(row) = header.row(at) else { return None };
        let Ok(name) = header.path_bytes(row) else { return None };
        (name == path.as_bytes()).then_some(at)
    }

    /// Zero-copy metadata lookup of `path`, by binary search (never decompresses payload).
    pub fn find_entry(&self, path: &str) -> Option<FileEntry<'b>> {
        self.find_index(path).map(|at| self.entry(at))
    }

    /// If `path` is itself a recorded git submodule or lies beneath one (`<subpath>/...`),
    /// returns that submodule's entry.
    pub fn submodule_covering(&self, path: &str) -> Option<FileEntry<'b>> {
        // Only rows sharing path[..start] remain. Comparing suffixes keeps the cost
        // O(path.len() * log n) even for thousands of one-byte components.
        let mut low = 0;
        let mut high = self.len();
        let mut start = 0;
        for end in path.match_indices('/').map(|(i, _)| i).chain(core::iter::once(path.len())) {
            let component = path.as_bytes().get(start..end)?;
            let Ok(first) = self.table.header.partition(low, high, start, |name| name < component) else { return None };
            low = first;
            if low == high {
                return None;
            }
            let Ok(row) = self.table.header.row(low) else { return None };
            let Ok(name) = self.table.header.path_bytes(row) else { return None };
            if name.get(start..)? == component {
                // No other row can be a descendant of this file.
                return (row.mode == Mode::Submodule).then(|| self.entry(low));
            }
            if end == path.len() {
                return None;
            }
            // Punctuation can sort between a file name and its directory prefix.
            let directory = path.as_bytes().get(start..=end)?;
            let Ok(first) = self.table.header.partition(low, high, start, |name| name < directory) else { return None };
            let Ok(after) = self.table.header.partition(first, high, start, |name| name.starts_with(directory)) else { return None };
            low = first;
            high = after;
            if low == high {
                return None;
            }
            start = end + 1;
        }
        None
    }

    /// Reads file `at`, decompressing into `alloc` if compressed (zero-copy if stored raw).
    pub fn read_at<A: Allocator + Copy>(&self, at: usize, alloc: A) -> Result<File<'b, A>, PackRefused> {
        let payload = self.table.payload(at)?;
        let entry = payload.entry;
        let bytes = payload.read_in(alloc)?;
        Ok(File { path: entry.path, mode: entry.mode, bytes, blake3: entry.blake3 })
    }

    /// Finds and reads the file at `path`, decompressing into `alloc` if compressed.
    /// Fails closed with [`PackRefused::Submodule`] if `path` is a recorded submodule or lies
    /// beneath one.
    pub fn read<A: Allocator + Copy>(&self, path: &str, alloc: A) -> Result<Option<File<'b, A>>, PackRefused> {
        let Some(at) = self.find_index(path) else {
            if let Some(sub) = self.submodule_covering(path) {
                return Err(sub.submodule_err(path));
            }
            return Ok(None);
        };
        self.read_at(at, alloc).map(Some)
    }

    /// Finds and reads the file at `path` into a bump slice `&'f [u8]` (zero-copy when raw).
    /// Fails closed with [`PackRefused::Submodule`] if `path` is a recorded submodule or lies
    /// beneath one.
    pub fn read_slice<'f, A>(&self, path: &str, bump: A) -> Result<Option<&'f [u8]>, PackRefused>
    where
        'b: 'f,
        A: blaze_own::BumpAlloc + Copy + 'f,
    {
        let Some(at) = self.find_index(path) else {
            if let Some(sub) = self.submodule_covering(path) {
                return Err(sub.submodule_err(path));
            }
            return Ok(None);
        };
        self.table.payload(at)?.read_slice(bump).map(Some)
    }

    /// Finds and reads the file at `path` into a bump `&'f str` slice (zero-copy when raw).
    pub fn read_str_slice<'f, A>(&self, path: &str, bump: A) -> Result<Option<&'f str>, PackRefused>
    where
        'b: 'f,
        A: blaze_own::BumpAlloc + Copy + 'f,
    {
        let Some(bytes) = self.read_slice(path, bump)? else {
            return Ok(None);
        };
        core::str::from_utf8(bytes).map(Some).map_err(PackRefused::FileEncoding)
    }

    /// Reads the file at `path` into a [`Bump<'f>`] slice (convenience wrapper over [`Self::read_slice`]).
    pub fn read_bump<'f>(&self, path: &str, bump: Bump<'f>) -> Result<Option<&'f [u8]>, PackRefused>
    where
        'b: 'f,
    {
        self.read_slice(path, bump)
    }

    /// Stored payload bytes across all files (compressed + raw).
    pub fn data_len(&self) -> u64 {
        self.table.header.data_len()
    }

    /// Sum of uncompressed lengths across all files.
    pub fn raw_data_len(&self) -> u64 {
        self.table.header.raw_total
    }
}

#[cfg(test)]
mod bl_source_tests {
    use blaze_own::Int as _;

    use super::{Builder, FOOTER, HEADER, Kind, Limits, Mode, PackRefused, PackView};
    use crate::{Blake3, Cut, must_ok, must_some, tree::TreeProblem};

    const SMALL: Limits = Limits { most_files: 8, most_bytes: 256, most_path: 128 };

    #[test]
    fn git_source_padding_is_canonical_even_with_a_valid_footer() {
        let alloc = blaze_own::testing::heap().alloc();
        let builder = must_ok(Builder::new(Kind::Git, [7; 32], SMALL, 0, alloc), "builder");
        let mut record = must_ok(builder.finish(), "record");
        let view = must_ok(PackView::open(&record), "canonical Git header");
        assert!(view.source().starts_with(&[7; 20]));
        assert!(view.source().ends_with(&[0; 12]));
        record[52] = 1;
        let footer_at = record.len() - FOOTER;
        let (body, footer) = record.as_mut_slice().split_at_mut(footer_at);
        footer.copy_from_slice(&Blake3::of(body).0);
        assert!(matches!(PackView::open(&record), Err(PackRefused::Form { .. })));
        assert!(matches!(PackView::open_verified(&record), Err(PackRefused::Form { .. })));
        for kind in [Kind::Crate, Kind::Tree] {
            let builder = must_ok(Builder::new(kind, [7; 32], SMALL, 0, alloc), "builder");
            let record = must_ok(builder.finish(), "record");
            assert_eq!(must_ok(PackView::open(&record), "full digest").source(), &[7; 32]);
        }
    }

    #[test]
    fn verified_rows_refuse_empty_links_before_reading_payloads() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("a", Mode::File, b""), "empty file");
        let mut record = must_ok(builder.finish(), "record");
        let row = must_ok(PackView::open_verified(&record), "valid empty file").table.header.rows_at;
        record[row + 6] = super::mode_byte(Mode::Link);
        assert!(matches!(PackView::open_verified(&record), Err(PackRefused::Form { why: "empty link target" })));
    }

    #[test]
    fn fixed_refuses_overflow_without_changing_the_prefix() {
        use super::{Fixed, Sink};

        let mut bytes = [0; 2];
        let mut sink = Fixed::new(&mut bytes);
        must_ok(sink.extend(b"a"), "one byte fits");
        assert!(matches!(sink.extend(b"bc"), Err(PackRefused::RoomOver { room: 2 })));
        assert!(matches!(sink.zeros(usize::MAX), Err(PackRefused::RoomOver { room: 2 })));
        assert_eq!(sink.bytes(), b"a");
        must_ok(sink.zeros(1), "one byte remains");
        assert_eq!(sink.bytes(), b"a\0");
    }

    #[test]
    fn submodule_search_narrows_at_component_boundaries() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Git, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("a!", Mode::File, b""), "sibling");
        must_ok(builder.file("a/é!", Mode::File, b""), "nested sibling");
        must_ok(builder.file("a/é/v", Mode::Submodule, &[7; 20]), "submodule");
        must_ok(builder.file("aa", Mode::File, b""), "other sibling");
        let record = must_ok(builder.finish(), "complete");
        let view = must_ok(PackView::open(&record), "valid");
        for path in ["a/é/v", "a/é/v/x"] {
            assert_eq!(must_some(view.submodule_covering(path), "covered").path, "a/é/v");
        }
        for path in ["a!/é/v", "a/é!/v", "a/é/v2", "a/é/", "aa/é/v", ""] {
            assert!(view.submodule_covering(path).is_none());
        }
    }

    #[test]
    fn equal_length_payloads_must_not_alias_even_when_their_digests_match() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("z", Mode::File, b"x"), "first");
        must_ok(builder.file("a", Mode::File, b"x"), "second");
        let mut record = must_ok(builder.finish(), "complete");
        let rows = must_ok(PackView::open(&record), "unsorted archive").table.header.rows_at;
        record[rows + 8..rows + 16].fill(0);
        let footer_at = record.len() - FOOTER;
        let (body, footer) = record.as_mut_slice().split_at_mut(footer_at);
        footer.copy_from_slice(&Blake3::of(body).0);
        assert!(matches!(PackView::open(&record), Err(PackRefused::Form { .. })));
    }

    #[test]
    fn incomplete_rows_cannot_be_sealed_or_overwritten() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.begin("a", Mode::File, 2), "begin");
        must_ok(builder.append(b"a"), "first byte");
        assert!(matches!(builder.append(b"bc"), Err(PackRefused::Form { .. })));
        assert!(matches!(builder.begin("b", Mode::File, 1), Err(PackRefused::Form { .. })));
        must_ok(builder.append(b"b"), "last byte");
        let record = must_ok(builder.finish(), "complete");
        let view = must_ok(PackView::open(&record), "valid pack");
        assert_eq!(must_ok(view.read_at(0, alloc), "read").bytes.as_slice(), b"ab");
        assert!(matches!(view.read_at(usize::MAX, alloc), Err(PackRefused::Form { .. })));
    }

    #[test]
    fn detached_raw_entries_cannot_substitute_bytes_or_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("a", Mode::File, b"x"), "file");
        let record = must_ok(builder.finish(), "complete");
        let mut entry = must_ok(PackView::open(&record), "valid pack").entry(0);
        entry.stored = b"y";
        assert!(matches!(entry.read_in(alloc), Err(PackRefused::Digest)));
        entry.stored = b"x";
        entry.path = "../a";
        assert!(matches!(entry.read_in(alloc), Err(PackRefused::Tree(TreeProblem::Path { .. }))));
    }

    #[test]
    fn compressed_size_and_content_must_match_the_entry() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("a", Mode::File, &[b'x'; 256]), "file");
        let record = must_ok(builder.finish(), "complete");
        let view = must_ok(PackView::open(&record), "valid pack");
        let mut entry = view.entry(0);
        assert_eq!(entry.codec, super::Codec::ZstdRustDict);
        entry.raw_len = 255;
        assert!(matches!(entry.read_in(alloc), Err(PackRefused::Form { .. })));
        entry.raw_len = 256;
        entry.blake3.0[0] ^= 1;
        assert!(matches!(entry.read_in(alloc), Err(PackRefused::Digest)));
        let cap = blaze_zstd::ZstdLimits::SHIPPED.most_output_bytes.widen_to::<u64>();
        entry.raw_len = cap + 1;
        for codec in [super::Codec::Zstd, super::Codec::ZstdRustDict] {
            entry.codec = codec;
            assert!(matches!(entry.read_in(alloc), Err(PackRefused::BytesOver { most }) if most == cap));
        }
    }

    #[test]
    fn recomputing_the_footer_does_not_validate_a_forged_tree_or_payload() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("a", Mode::File, b"x"), "file");
        let mut record = must_ok(builder.finish(), "complete");
        for offset in [64, HEADER] {
            record[offset] ^= 1;
            let footer_at = record.len() - FOOTER;
            let (body, footer) = record.as_mut_slice().split_at_mut(footer_at);
            footer.copy_from_slice(&Blake3::of(body).0);
            assert!(matches!(PackView::open(&record), Err(PackRefused::Digest)));
            record[offset] ^= 1;
        }
    }

    #[test]
    fn reader_refuses_descendants_even_with_intervening_siblings() {
        let alloc = blaze_own::testing::heap().alloc();
        for mode in [Mode::File, Mode::Link] {
            let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
            // Exercise both sides of a bitset byte boundary and a longer sibling.
            must_ok(builder.file("parent01", mode, b"x"), "parent");
            must_ok(builder.file("parent01!long-sibling", Mode::File, b""), "sibling");
            must_ok(builder.file("parent02/y", Mode::File, b""), "child");
            let mut packed = must_ok(builder.finish(), "valid tree");
            let paths = must_ok(PackView::open(&packed), "valid pack").table.header.paths_at;
            let digit = paths + "parent01".len() + "parent01!long-sibling".len() + "parent0".len();
            *must_some(packed.get_mut(digit), "child digit") = b'1';
            let footer_at = packed.len() - FOOTER;
            let (body, footer) = packed.as_mut_slice().split_at_mut(footer_at);
            footer.copy_from_slice(&Blake3::of(body).0);
            for result in [PackView::open(&packed), PackView::open_verified(&packed)] {
                assert!(matches!(
                    result,
                    Err(PackRefused::Tree(TreeProblem::Under { path, under }))
                        if path.bytes() == b"parent01" && under.bytes() == b"parent01/y"
                ));
            }
        }
    }

    #[test]
    fn verified_rows_still_require_portable_names_and_link_targets() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("d/l", Mode::Link, b"file"), "relative link");
        let mut packed = must_ok(builder.finish(), "inside tree");
        let paths = must_ok(PackView::open_verified(&packed), "valid pack").table.header.paths_at;
        packed[HEADER..HEADER + 4].copy_from_slice(b"x/..");
        let view = must_ok(PackView::open_verified(&packed), "targets checked on read");
        assert!(matches!(view.read_at(0, alloc), Err(PackRefused::LinkOut { .. })));
        for name in [b"C:x", b"a\\b", b"x\0y"] {
            packed[paths..paths + 3].copy_from_slice(name);
            assert!(matches!(
                PackView::open_verified(&packed),
                Err(PackRefused::Tree(TreeProblem::Path { .. }))
            ));
        }
    }

    #[test]
    fn builder_rejects_parent_steps_after_links_and_drive_targets() {
        let alloc = blaze_own::testing::heap().alloc();
        for target in ["..", "../x", "redirect/../x", "C:x", "../../x", ".Git/config", "x\ny", "/x", "\\x", "x\0", ""] {
            let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
            must_ok(builder.file("d/redirect", Mode::Link, b"."), "directory link");
            must_ok(builder.file("d/l", Mode::Link, target.as_bytes()), "second link");
            assert!(matches!(builder.finish(), Err(PackRefused::LinkOut { .. })));
        }
    }

    #[test]
    fn link_limits_cover_written_and_resolved_targets() {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = Limits { most_path: 5, ..SMALL };
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], limits, 0, alloc), "builder");
        assert!(matches!(builder.begin("l", Mode::Link, 6), Err(PackRefused::PathOver { most: 5 })));
        must_ok(builder.file("pkg/l", Mode::Link, b"xx"), "target fits alone");
        assert!(matches!(builder.finish(), Err(PackRefused::PathOver { most: 5 })));
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], limits, 0, alloc), "builder");
        must_ok(builder.file("pkg/l", Mode::Link, b"./x"), "relative target");
        must_ok(builder.file("pkg/m", Mode::Link, b"x"), "exact limit");
        let bytes = must_ok(builder.finish(), "targets fit");
        let view = must_ok(PackView::open(&bytes), "reader agrees");
        let mut entry = view.entry(0);
        entry.codec = super::Codec::Zstd;
        entry.raw_len = u64::from(u16::MAX) + 1;
        assert!(matches!(entry.read_in(alloc), Err(PackRefused::PathOver { most: u16::MAX })));
    }

    #[test]
    fn short_open_row_can_resume_after_a_refused_begin() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.begin("a", Mode::File, 2), "begin");
        must_ok(builder.append(b"x"), "first byte");
        assert!(matches!(builder.begin("b", Mode::File, 1), Err(PackRefused::Form { .. })));
        assert!(matches!(builder.append(b"yz"), Err(PackRefused::Form { .. })));
        assert_eq!(builder.counts(), (1, 1));
        must_ok(builder.append(b"y"), "last byte");
        must_ok(builder.slot("b", Mode::File, 1), "slot").copy_from_slice(b"z");
        let packed = must_ok(builder.finish(), "finish");
        let view = must_ok(PackView::open(&packed), "valid pack");
        assert_eq!((view.len(), view.data_len(), view.raw_data_len()), (2, 3, 3));
        assert_eq!(view.entry(0).stored, b"xy");
        assert_eq!(view.entry(1).stored, b"z");
    }

    #[test]
    fn failed_begin_leaves_no_writable_row() {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = Limits { most_files: 1, ..SMALL };
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], limits, 0, alloc), "builder");
        must_ok(builder.file("link", Mode::Link, b"x"), "link");
        assert!(matches!(builder.begin("next", Mode::File, 0), Err(PackRefused::FilesOver { .. })));
        assert!(matches!(builder.append(b"/.."), Err(PackRefused::Form { .. })));
        let packed = must_ok(builder.finish(), "sealed link intact");
        let view = must_ok(PackView::open(&packed), "valid pack");
        assert_eq!(view.entry(0).blake3, Blake3::of(b"x"));
        assert_eq!(must_ok(view.read_at(0, alloc), "link").bytes.as_slice(), b"x");
    }

    #[test]
    fn builder_refuses_folded_directory_aliases() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        for path in ["SS/a", "ß/b"] {
            must_ok(builder.file(path, Mode::File, b""), "file");
        }
        assert!(matches!(
            builder.finish(),
            Err(PackRefused::Tree(TreeProblem::Twice { path })) if path.bytes() == "ß".as_bytes()
        ));
    }

    #[test]
    fn folded_conflicts_keep_byte_order_and_original_spelling() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        for path in ["a/ß", "a/ss/x", "a!/É/z", "a!/e\u{301}/y"] {
            must_ok(builder.file(path, Mode::File, b""), "file");
        }
        // Component order visits a before a!, but a! sorts before a/ in the listing.
        assert!(matches!(
            builder.finish(),
            Err(PackRefused::Tree(TreeProblem::Twice { path }))
                if path == Cut::of("a!/É".as_bytes())
        ));
        let mut builder = must_ok(Builder::new(Kind::Tree, [0; 32], SMALL, 0, alloc), "builder");
        must_ok(builder.file("ß", Mode::Link, b"x"), "link");
        must_ok(builder.file("ss/y", Mode::File, b""), "child");
        assert!(matches!(
            builder.finish(),
            Err(PackRefused::Tree(TreeProblem::Under { path, under }))
                if path.bytes() == "ß".as_bytes() && under.bytes() == b"ss/y"
        ));
    }

    #[test]
    fn streamed_sizes_do_not_reserve_the_declared_payload() {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = Limits { most_bytes: u64::MAX, ..SMALL };
        let mut buf = [0u8; HEADER];
        let mut builder = must_ok(
            Builder::with_sink(Kind::Tree, [0; 32], limits, 0, super::Fixed::new(&mut buf), alloc),
            "header fits",
        );
        assert!(matches!(builder.slot("a", Mode::File, u64::MAX), Err(PackRefused::BytesOver { .. })));
        assert!(matches!(builder.slot("a", Mode::File, 65 << 20), Err(PackRefused::RoomOver { .. })));
        must_ok(builder.begin("a", Mode::File, u64::MAX), "no payload yet");
        assert!(matches!(builder.append(b"x"), Err(PackRefused::RoomOver { .. })));
        assert!(matches!(builder.finish(), Err(PackRefused::Form { .. })));
    }

    #[test]
    fn reservation_must_fit_the_header_too() {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = Limits { most_files: 1, most_bytes: u64::MAX, most_path: 1 };
        let data = must_ok(u64::try_from(usize::MAX), "pointer size fits in u64");
        assert!(matches!(
            Builder::new(Kind::Crate, [0; 32], limits, data, alloc),
            Err(PackRefused::Form { why: "pack reservation overflow" })
        ));
    }

    #[test]
    fn packs_lists_and_hashes_bl_sources_identically_to_rs() {
        let alloc = blaze_own::testing::heap().alloc();
        let limits = Limits { most_files: 64, most_bytes: 1 << 20, most_path: 1024 };
        let lib_src = b"mod foo;\npub fn answer() -> u32 { foo::value() }\n";
        let foo_src = b"pub fn value() -> u32 { 42 }\n";
        let mod_src = b"pub const FLAG: bool = true;\n";
        let manifest = b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\n";

        let mut builder = must_ok(Builder::new(Kind::Crate, [7u8; 32], limits, 4096, alloc), "builder");
        must_ok(builder.file("Cargo.toml", Mode::File, manifest), "manifest");
        must_ok(builder.file("src/lib.bl", Mode::File, lib_src), "lib.bl");
        must_ok(builder.file("src/foo.bl", Mode::File, foo_src), "foo.bl");
        must_ok(builder.file("src/sub/mod.bl", Mode::File, mod_src), "sub/mod.bl");
        let packed = must_ok(builder.finish(), "finish");

        let view = must_ok(PackView::open_verified(packed.as_slice()), "open_verified");
        assert_eq!(view.len(), 4);

        let lib = must_some(must_ok(view.read("src/lib.bl", alloc), "read lib.bl"), "lib.bl present");
        assert_eq!(lib.bytes.as_slice(), lib_src);
        assert_eq!(lib.blake3, Blake3::of(lib_src));

        let foo = must_some(must_ok(view.read("src/foo.bl", alloc), "read foo.bl"), "foo.bl present");
        assert_eq!(foo.bytes.as_slice(), foo_src);
        assert_eq!(foo.blake3, Blake3::of(foo_src));

        let sub = must_some(must_ok(view.read("src/sub/mod.bl", alloc), "read sub/mod.bl"), "sub/mod.bl present");
        assert_eq!(sub.bytes.as_slice(), mod_src);
        assert_eq!(sub.blake3, Blake3::of(mod_src));

        // Identical payload bytes in `.bl` and `.rs` yield identical file BLAKE3 hashes.
        let mut rs_builder = must_ok(Builder::new(Kind::Crate, [7u8; 32], limits, 4096, alloc), "rs builder");
        must_ok(rs_builder.file("src/lib.rs", Mode::File, lib_src), "lib.rs");
        let rs_packed = must_ok(rs_builder.finish(), "rs finish");
        let rs_view = must_ok(PackView::open_verified(rs_packed.as_slice()), "rs open_verified");
        let rs_lib = must_some(must_ok(rs_view.read("src/lib.rs", alloc), "read lib.rs"), "lib.rs present");
        assert_eq!(lib.blake3, rs_lib.blake3);
    }
}
