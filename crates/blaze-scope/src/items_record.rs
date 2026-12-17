//! A crate's items as a record of their own (per-crate-entry.md, "Runner twenty-one"): the
//! second half of "a crate's full names as records", beside [`crate::names_record`]. It answers
//! what the type-checking front end asks of a crate's [`CrateNames`] that is about ITEMS, so the
//! front end opens exactly the crates a body touches and never walks every crate: an item by its
//! key (kind, module, name, where its text is), a trait's or an impl's members, the crate's
//! impls with what an impl index files them by, its lang items, its macros' definitions, its
//! modules' paths, its cfg atoms, edition and files. Written when the crate is solved; read back
//! per crate, on demand ([`RecordItems`]).
//!
//! The record holds WHERE a text is, never its bytes: a file by its path with the surface digest
//! the solve saw, an expansion by its call's key with the digest of its text. A reader gets file
//! ranges and body hashes from the current `FileItems` view, while expansion ranges remain in
//! this record. A surface change is [`ItemsRecordError::Stale`].
//!
//! Nothing here is resolved: an impl's trait and self type are kept as written (resolving them
//! at write would ask other crates questions the crate's read list does not hold); the reader
//! resolves each run of equal (trait path, module) once through the names records.
//!
//! The form (integers little-endian, every section 16-aligned, every table sorted, so any worker
//! in any order writes equal bytes): a 256-byte header (`BZIT`, version, then u32 fields: crate
//! flags, edition, the count of each table, the offset of each section, the strings' length, the
//! crate's name; at 160 the crate key, at 192 the root module, at 224 the proc-macro key); then
//! the optional code inventory ([`CodeInventory`]) up to the first file row; then the rows
//! of each table, each laid out at its row type below; then the strings; then the
//! item grain section ([`grain`]: each item row's chain and piece digests, its offset in header
//! field 37), by which an edit voids only the items it touches; then the member owners section
//! ([`owners`]: each named member's key with its owner's row, sorted by member key, its count
//! and offset in header fields 35 and 36), by which "who owns this member" is one search; then
//! the variant table ([`variants`]: each variant's key with its enum and index, header fields
//! 29 and 30), by which "which enum is this variant of" is one search; then the bucket index
//! ([`buckets`]: the impls filed by resolved (trait or inherent, self type's head), header
//! fields 31 and 32, and the impls the writer could not resolve, fields 33 and 34), by which
//! one impl question reads one bucket of the crate and no other impl's row; then, only when the
//! crate writes a `link_name`/`export_name` value as a macro call, the value table ([`values`]:
//! each such value as the solve expanded it at its item, header fields 27 and 28), by which a
//! reader over the record names a foreign fn's symbol without expanding anything again.

pub mod buckets;
mod cols;
pub mod grain;
pub mod owners;
mod sans_io;
pub mod values;
pub mod variants;

pub mod members;

pub use grain::{ItemNow, ItemPieces};
pub use members::Members;

use core::cell::{Cell, OnceCell, Ref, RefCell};

use blaze_hash::HashMap;
use blaze_hash::cap::Map;
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::cap::{Soa, Vec};
use blaze_own::{ABTreeMap, ARc, Alloc, Box, Bump, Rc};
use blaze_surface::{CallShape, Edition, FileItemsView, ImplFlags, ItemDetail, ItemIndex, ItemKind, ProcKind, RecordBytes};

use crate::guarded::{Guarded, GuardedVec, dedup_sorted, guard};
use crate::package_path::{NotPackagePath, PackagePath};
use crate::resolve::{At, CrateNames, SourceFile};
use crate::task::{MacroBody, MacroSrc};

const MAGIC: [u8; 4] = *b"BZIT";
/// 2: the item grain section ([`grain`]); a version-1 record is refused (`NotThisRecord`) and
/// the crate is solved again. 3: the member owners section ([`owners`]), added after it; a
/// version-2 record is refused the same way. 4: the variant table ([`variants`]) and the bucket
/// index ([`buckets`]), added after them; a version-3 record is refused the same way. 5: a file
/// row's path is its [`PackagePath`] (D96), never the caller's `/<tree>/...`; a version-4
/// record is refused the same way. 6: a built-in derive is its own body kind
/// ([`BODY_BUILTIN_DERIVE`], its helpers in the strings: names-attr-4); a version-5 record is
/// refused the same way. 7: the crate's `std` (header field [`F_STD`], [`ItemsRecord::std_is`]);
/// a version-6 record is refused the same way. 8: an impl row keeps the crate each path's root
/// names when an expansion wrote `crate` for another crate's `$crate` (token-mark-2 R2; row 128
/// bytes); a version-7 record is refused the same way. 9: an item row keeps the ABI of the
/// `extern` block that declares it ([`ItemRow::foreign`], flag [`FOREIGN`]; row 80 bytes),
/// whoever wrote the item (a file or a macro call's expansion); a version-8 record is refused
/// the same way. 10: file positions and body hashes come from the current FileItems record.
/// 11: an item row and a member row keep the lifetime parameters the item's own generics
/// declare ([`ItemIdentity::lifetimes`], [`MemberRow::lifetimes`]; D155: the one home of a
/// declared count, stored plus one so 0 is "declares none here"; the rows' layouts are stated
/// at [`ITEM_ROW`] and [`MEMBER_ROW`]); a version-10 record is refused the same way.
/// 12: the attribute value table ([`values`]: each `link_name`/`export_name` written as a macro
/// call, as the solve expanded it; header fields 27 and 28, both 0 for a crate with none); a
/// version-11 record is refused the same way.
/// 13: an impl row per REFUSED derive ([`each_refused_impl_row`], mark [`REFUSED_CALL`]: D193
/// point 5): the gap its impls would have filled is a row a question finds, never an absence;
/// a version-12 record is refused the same way.
/// 14: columnar encoding (`blaze_columns::enc`) for item, member, impl, bucket and variant
/// tables (O(1) in-place reads, zero-byte elision for all-default sparse columns, deduplicated
/// 32-byte ID dictionaries); a version-13 record is refused the same way.
/// 15: 24-byte crate-prefix-stripped keys in `T_ITEMS`/`T_MEMBERS`/`T_IMPLS`, 8-byte `owners`
/// index rows (`(owner_row, member_row)`), and optional `grain` section (`F_GRAIN_AT == 0` when
/// omitted for non-Surface dependency crates); a version-14 record is refused the same way.
/// 16: per-file CSR item index (`by_file`: `(files + 1)` u32 offsets + `u32` item indices) stored
/// as column 12 of `T_ITEMS` for O(items_in_file) per-file item iteration (`file_item_indices`);
/// a version-15 record is refused the same way.
/// 17: item (`SANS_IO`) and module (`MOD_SANS_IO`) scope flags record whether an item or module
/// sits inside a `#![blaze::sans_io]` crate, module file, or inline `mod { #![blaze::sans_io] }`
/// block so ADT head freezing reads only `NameCell::Item` and never `NameCell::Whole(Items)`;
/// a version-16 record is refused the same way.
/// 18: macro rows keep `dollar_crate` (token-mark-3: 32-byte `CrateItemKey` + `HAS_DOLLAR_CRATE`
/// flag; `MACRO_ROW` = 104 bytes) so generated `macro_rules!`/`macro` definitions preserve another
/// crate's `$crate`; a version-17 record is refused the same way.
/// 19: item flags keep `EXPORT_NO_MANGLE` (`1 << 5`) and `EXPORT_NAME` (`1 << 6`) for non-extern
/// function items whose signature head mentions `no_mangle` or `export_name` so `NameCell::Exports`
/// and `export_shim` scan only the in-memory `meta` column without opening unrelated files; a
/// version-18 record is refused the same way.
/// 20: item flag `WASM_IMPORT` (`1 << 7`) marks foreign items declared inside an `extern` block
/// carrying `#[link(wasm_import_module = ...)]` so same-program `export_shim` binding never binds
/// WebAssembly host imports (e.g. `blaze_seed::unlink`) to same-program POSIX `#[no_mangle]`
/// definitions; a version-19 record is refused the same way.
/// 21: D189 persists each macro row's `MacroEffect` (`0..=3`: bit 0 = `emits_surface`, bit 1 =
/// `binds_at_top`) in byte 67 of `MACRO_ROW` (zero row growth); a version-20 record is refused
/// the same way.
/// 22: `#[blaze::drop_with]` traits are indexed in `langs` as `"blaze_drop_with"`.
/// 23: `#[blaze::provide]` traits are indexed in `langs` as `"blaze_provide"`.
/// 24: complete code identity inventory between the header and the files.
/// 25: regenerate v24 records that omitted the inventory for held bodies.
/// 26: module rows carry block origin. WASM_IMPORT and export flags use parsed attributes.
pub const VERSION: u32 = 26;
const KEY_TAIL: usize = 24;
const ALIGN: usize = blaze_format::ALIGN;
const HEADER: usize = 256;
const KEYS_AT: usize = 160;
const NONE: u32 = u32::MAX;
/// In an `at` field: the text is an expansion's, and the low bits are its row.
const EXPANSION: u32 = 1 << 31;

const FILE_ROW: usize = 48;
const EXPANSION_ROW: usize = 72;
const OWNER_ROW: usize = 40;
/// An impl row's roots word: the trait path's root key is held.
const ROOT_TRAIT: u32 = 1;
/// The self path's root key is held.
const ROOT_SELF: u32 = 2;
const LANG_ROW: usize = 40;
const MACRO_ROW: usize = 104;
const MODULE_ROW: usize = 48;
const ATOM_ROW: usize = 16;

// The header's u32 fields, by index (field `i` is at byte `8 + 4 * i`).
const F_FLAGS: usize = 0;
const F_EDITION: usize = 1;
const F_COUNTS: usize = 2; // files, expansions, items, owners, members, impls, langs, macros, modules, atoms
const F_OFFSETS: usize = 12; // the same ten sections, then the strings
const F_STRINGS_LEN: usize = 23;
const F_NAME_AT: usize = 24;
const F_NAME_LEN: usize = 25;
/// Which `std` the crate's code names `std` ([`std_field`]): what an E0425 after a written
/// `std` notes (blaze-ladder front2/std_is_bstd.rs).
const F_STD: usize = 26;
const TABLES: usize = 10;
/// Row width of fixed-width tables; `0` for columnar tables (`T_ITEMS`, `T_MEMBERS`, `T_IMPLS`).
const WIDTHS: [usize; TABLES] = [FILE_ROW, EXPANSION_ROW, 0, OWNER_ROW, 0, 0, LANG_ROW, MACRO_ROW, MODULE_ROW, ATOM_ROW];
const WHAT: [&str; TABLES] = ["file rows", "expansion rows", "item rows", "owner rows", "member rows", "impl rows", "lang rows", "macro rows", "module rows", "cfg atom rows"];
const T_FILES: usize = 0;
const T_EXPANSIONS: usize = 1;
const T_ITEMS: usize = 2;
const T_OWNERS: usize = 3;
const T_MEMBERS: usize = 4;
const T_IMPLS: usize = 5;
const T_LANGS: usize = 6;
const T_MACROS: usize = 7;
const T_MODULES: usize = 8;
const T_ATOMS: usize = 9;

// Crate flags (header field 0).
/// The crate is a proc-macro unit: its items are never linked into a program, so none of its
/// impls answers a program's question (the impl index skips it).
const CRATE_PROC_MACRO: u32 = 1;
/// Its root file names `rustc_attrs` or `rustc_coherence_is_core` (or it has no file): it may
/// write an inherent impl of a type it does not define.
const CRATE_INCOHERENT: u32 = 1 << 1;
/// The proc-macro key at 224 is set.
const CRATE_PROC_KEY: u32 = 1 << 2;

// Item and member flags.
const NAMED: u8 = 1;
const BODY_HOLDS_ITEMS: u8 = 1 << 1;
/// Item: a tuple or unit struct, its own constructor. Member: written by a macro call's
/// expansion (its `at` is that expansion).
const CTOR_OR_WRITTEN_BY: u8 = 1 << 2;
/// Item only: an `extern` block declares it, and the row's ABI string ([`ItemRow::foreign`])
/// is set.
const FOREIGN: u8 = 1 << 3;
/// Item only: defined inside a `#![blaze::sans_io]` crate, module file, or inline `mod` block.
const SANS_IO: u8 = 1 << 4;
/// Item only: function outside an `extern` block with an active `no_mangle` attribute.
const EXPORT_NO_MANGLE: u8 = 1 << 5;
/// Item only: function outside an `extern` block with an active `export_name` attribute.
const EXPORT_NAME: u8 = 1 << 6;
/// Item only: foreign item declared inside an `extern` block with `#[link(wasm_import_module = ...)]`.
const WASM_IMPORT: u8 = 1 << 7;

// Impl marks.
const HAS_TRAIT: u8 = 1;
/// The trait path is written with no generic arguments.
const BARE: u8 = 1 << 1;
/// The header did not read ([`blaze_zir::impl_header`] refused it).
const HEADER_UNREAD: u8 = 1 << 2;
/// The trait is not written as a plain path (`for<'a> Tr<'a>`, a macro call).
const TRAIT_UNREAD: u8 = 1 << 3;
/// The row of a refused derive call, not of an impl item ([`ImplRow::refused_call`]).
const REFUSED_CALL: u8 = 1 << 4;

// Module flags.
const LISTED: u32 = 1;
const MADE: u32 = 1 << 1;
const HAS_PATH: u32 = 1 << 2;
/// Module is inside a `#![blaze::sans_io]` crate, module file, or enclosing inline `mod` block.
const MOD_SANS_IO: u32 = 1 << 3;
const MOD_ANON_BLOCK: u32 = 1 << 4;

// Macro flags and body kinds.
const EXPORT: u8 = 1;
const LOCAL_INNER: u8 = 1 << 1;
const HAS_PARAMS: u8 = 1 << 2;
const HAS_DOLLAR_CRATE: u8 = 1 << 3;
const BODY_RULES: u8 = 0;
const BODY_MACRO2: u8 = 1;
const BODY_BUILTIN_FN: u8 = 2;
const BODY_BUILTIN_OTHER: u8 = 3;
const BODY_PROC: u8 = 4;
const BODY_BUILTIN_DERIVE: u8 = 5;

pub use crate::expansions::expansion_id;

/// Which text of a crate: what a reader's loader is asked for, and what an error names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TextOf<'r> {
    /// The crate's file `index`, at `path` in the crate's package: the reader joins it onto the
    /// directory its world placed that crate's package at.
    File { index: u32, path: PackagePath<'r> },
    /// The expansion of the macro call `call`: its own record's text.
    Expansion { call: ItemKey },
}

/// A single column lookup never needs the loader's stale-file digests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemReadError {
    Short { what: &'static str, at: usize },
    Utf8 { what: &'static str, at: usize },
    Byte { what: &'static str, byte: u8 },
}

const _: () = assert!(core::mem::size_of::<ItemReadError>() <= 32);
const _: () = assert!(core::mem::size_of::<Result<Option<ItemIdentity<'static>>, ItemReadError>>() <= 208);

impl From<ItemReadError> for ItemsRecordError {
    #[cold]
    #[inline(never)]
    fn from(error: ItemReadError) -> Self {
        match error {
            ItemReadError::Short { what, at } => Self::Short { what, at },
            ItemReadError::Utf8 { what, at } => Self::Utf8 { what, at },
            ItemReadError::Byte { what, byte } => Self::Byte { what, byte },
        }
    }
}

/// Why an items record was not written or not read.
#[derive(Clone, Debug)]
pub enum ItemsRecordError {
    /// The column codec refused to write or open this section.
    Column { what: &'static str, at: usize, why: blaze_columns::enc::EncError },
    /// The attribute refusal could not be formatted for this item.
    RefusalFormat { item: ItemKey, why: core::fmt::Error },
    /// A section's size does not fit its u32 field.
    TooBig { what: &'static str },
    /// A module named by a row is not among the module rows (a writer's bug).
    NotListed { module: ItemKey },
    /// An item's entry is not in the outline of the text it is said to be in.
    NoOutline { item: ItemKey },
    /// The bytes do not start on a 16-byte boundary: map or copy them to one.
    Unaligned,
    /// Not `BZIT` and this version.
    NotThisRecord,
    /// The items record belongs to a different crate than requested.
    WrongCrateKey,
    /// Two expansion rows have the same call key or are in descending order.
    ExpansionOrder { row: usize },
    /// A section, a row's string or a row's index runs past its table.
    Short { what: &'static str, at: usize },
    /// A string of the record is not UTF-8.
    Utf8 { what: &'static str, at: usize },
    /// A byte that is no value of its enum (an item kind, an edition, a self type's head).
    Byte { what: &'static str, byte: u8 },
    /// Impl flags with bits no impl row has.
    ImplFlags { key: ItemKey, bits: u32 },
    /// The record holds no place for this item's text (the solve could not place it in a file
    /// or an expansion): it cannot be read through the record.
    NoPlace { key: ItemKey },
    /// The loader has no such text: the file or the expansion's record is gone.
    Gone { krate: CrateItemKey, file: Option<u32>, call: Option<ItemKey> },
    /// The text is not the one the record saw (rule: a range is valid only in the text whose
    /// digest its row holds): the record is stale for it and no range of it is answered.
    Stale { krate: CrateItemKey, file: Option<u32>, call: Option<ItemKey>, saw: ContentId, found: ContentId },
    /// A range of the record lies outside its (verified) text, or cuts a character: a
    /// writer's bug.
    Range { krate: CrateItemKey, start: u32, len: u32 },
    /// File row `at`'s path is not a package-relative path (D96: a record holds no root).
    NotPackagePath { at: usize, why: NotPackagePath },
    /// An impl header's path in an expansion text is no slice of the text its marks are of
    /// (token-mark-2 R2): its root cannot be read, so the record is not written.
    RootMark { impl_: ItemKey, miss: crate::crate_roots::MarkMiss },
    /// An impl row's roots word holds bits no row has.
    Roots { key: ItemKey, bits: u32 },
    /// The `extern` block that declares `item` writes its ABI as no one quoted string
    /// (`extern "abi"`, or a bare `extern`): the row's ABI cannot be written, so the record is
    /// not written.
    ForeignAbi { item: ItemKey },
    /// A linkage attribute depends on an unreadable or ungated cfg predicate.
    LinkageCfg { krate: CrateItemKey, start: u32 },
    /// The text of `item` (a struct, enum, union, trait, alias or associated type) does not
    /// read as one whose generics' lifetimes can be counted (D155): its row's count cannot be
    /// written, so the record is not written.
    Generics { item: ItemKey, why: blaze_zir::GenericsError },
    /// The loader could not serve file `file`'s `FileItems`: `what` says where, `why` what
    /// refused it ([`OpenRefusal`]: the loader's own finding, or its store's read).
    FileItemsUnavailable { file: u32, what: &'static str, why: OpenRefusal },
    /// A cached pack `FileItems` CAS record (or in-memory slot for the same text and edition)
    /// carries a surface digest that disagrees with `ItemsRecord`'s expected surface (rule 3, 21).
    FileItemsSurfaceConflict { file: u32, expected: ContentId, found: ContentId },
    FileItemsBuild { file: u32, why: blaze_surface::BuildError },
    FileItemsRead { file: u32, why: blaze_format::FormatError },
}

impl core::fmt::Display for ItemsRecordError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::WrongCrateKey => f.write_str("items record has the wrong crate key"),
            Self::Column { .. }
            | Self::RefusalFormat { .. }
            | Self::TooBig { .. }
            | Self::NotListed { .. }
            | Self::NoOutline { .. }
            | Self::Unaligned
            | Self::NotThisRecord
            | Self::ExpansionOrder { .. }
            | Self::Short { .. }
            | Self::Utf8 { .. }
            | Self::Byte { .. }
            | Self::ImplFlags { .. }
            | Self::NoPlace { .. }
            | Self::Gone { .. }
            | Self::Stale { .. }
            | Self::Range { .. }
            | Self::NotPackagePath { .. }
            | Self::RootMark { .. }
            | Self::Roots { .. }
            | Self::ForeignAbi { .. }
            | Self::LinkageCfg { .. }
            | Self::Generics { .. }
            | Self::FileItemsUnavailable { .. }
            | Self::FileItemsSurfaceConflict { .. }
            | Self::FileItemsBuild { .. }
            | Self::FileItemsRead { .. } => core::fmt::Debug::fmt(self, f),
        }
    }
}

/// Why a loader ([`LoadItems::file_items`]) could not serve a file's `FileItems`, as plain
/// data: blaze-scope names no store, so the loader converts its store's refusal into
/// [`StoreRefusal`] by naming each of its variants, and the reason reaches the message.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenRefusal {
    /// The loader's own finding, said by the error's `what` (no planned outline, another
    /// edition, a record with no surface, a shape where a record was asked, bounds that do not
    /// hold): nothing more to carry.
    Found,
    /// The record's payload was freed once it was put (`bytes` long): read it from the store.
    Released { bytes: usize },
    /// The store's committed snapshot refused the read at `key`.
    StoreRead { key: ContentId, why: StoreRefusal },
}

/// A store snapshot's refusal of a read, mirrored variant for variant from the store's own
/// error (blaze-cas `SnapshotError`) by the loader.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreRefusal {
    /// The store's owner refused while `doing`; `lent` names its refusal (blaze-cas
    /// `LentError`'s variant).
    Lent { doing: &'static str, lent: &'static str },
    /// The store is not whole (a segment not mapped) at this generation.
    NotWhole { generation: u64 },
    /// The generation names more mapped segments than a snapshot holds.
    TooManySegments { generation: u64, segments: usize, most: usize },
    /// The allocator refused the list of this many segments.
    Alloc { segments: usize },
    /// A pointer met where a record was asked.
    PointerTag,
    /// A record whose index was published before its bytes (never, by construction).
    Unpublished,
    /// On-demand lazy mapping or verification of a segment failed on first Ribbon hit.
    LazyMap { segment: u64, generation: u64 },
}

/// Header field [`F_STD`]: 0 for Rust's `std`, 1 + the edition's discriminant for bstd under a
/// blaze edition.
fn std_field(std: blaze_unit_graph::StdIs) -> u32 {
    match std {
        blaze_unit_graph::StdIs::Rust => 0,
        blaze_unit_graph::StdIs::Bstd(edition::BlazeEdition::Blaze2026_11) => 1,
        blaze_unit_graph::StdIs::Bstd(edition::BlazeEdition::Blaze2027) => 2,
    }
}

/// [`std_field`] read back; `None` for a value no edition of this blaze has.
fn std_of(field: u32) -> Option<blaze_unit_graph::StdIs> {
    match field {
        0 => Some(blaze_unit_graph::StdIs::Rust),
        n => edition::BlazeEdition::ALL.iter().copied().map(blaze_unit_graph::StdIs::Bstd).find(|e| std_field(*e) == n),
    }
}

fn u32_of(n: usize, what: &'static str) -> Result<u32, ItemsRecordError> {
    u32::try_from(n).map_err(|_| ItemsRecordError::TooBig { what })
}

fn aligned_len(len: usize) -> Result<usize, ItemsRecordError> {
    crate::names_record::padded_end(len)
        .filter(|&n| isize::try_from(n).is_ok())
        .ok_or(ItemsRecordError::TooBig { what: "aligned items section" })
}

fn pad(out: &mut RecordBytes<'_>) -> Result<(), ItemsRecordError> {
    out.resize(aligned_len(out.len())?, 0);
    Ok(())
}

fn put32(out: &mut RecordBytes<'_>, n: u32) {
    out.extend_from_slice(&n.to_le_bytes());
}

/// The lifetimes field of the row of `item`, of kind `detail` and whole text `text` (D155):
/// the count its own generics declare ([`blaze_zir::declared_lifetimes`]) PLUS ONE for
/// a struct, enum, union, trait, trait alias or type alias (a trait's or impl's associated type
/// is a `TypeAlias` member); 0 for any other kind (a fn's lifetimes are its head's, an impl's
/// its header's, a module's none). So a zeroed or unwritten field reads as "declares none
/// here", never as "0 lifetimes".
fn lifetimes_field(item: ItemKey, detail: ItemDetail, text: &str, edition: Edition) -> Result<u16, ItemsRecordError> {
    match detail {
        ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union | ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::TypeAlias => {
            let n = blaze_zir::declared_lifetimes(text, edition).map_err(|why| ItemsRecordError::Generics { item, why })?;
            n.checked_add(1).ok_or(ItemsRecordError::Generics { item, why: blaze_zir::GenericsError::TooMany })
        }
        ItemDetail::Fn { .. } | ItemDetail::Impl | ItemDetail::Const { .. } | ItemDetail::Static { .. }
        | ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
        | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
        | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
        | ItemDetail::Error | ItemDetail::Unhandled { .. } => Ok(0),
    }
}

/// [`lifetimes_field`] read back: `None` for 0, the count for any other.
fn lifetimes_of(field: u16) -> Option<u16> {
    field.checked_sub(1)
}

/// [`ItemsRecord::declared_lifetimes`] of a solved crate, before (or without) its record: the
/// same count from the same text by the same function, so a source over the solved names
/// answers as one over records (D155).
pub fn solved_lifetimes(names: &CrateNames<'_>, key: ItemKey) -> Result<Option<u16>, ItemsRecordError> {
    let Some((it, at)) = names.tables.texts.get(&key) else { return Ok(None) };
    let (_, outline) = names.outline_at(*at).ok_or(ItemsRecordError::NoOutline { item: key })?;
    let entry = outline.items().get(it.item.at()).ok_or(ItemsRecordError::NoOutline { item: key })?;
    Ok(lifetimes_of(lifetimes_field(key, entry.detail, it.text, names.edition)?))
}

/// [`ItemsRecord::assoc_lifetimes`] of a solved crate (D155).
pub fn solved_assoc_lifetimes(names: &CrateNames<'_>, owner: ItemKey, named: impl Fn(&str) -> bool) -> Result<Option<u16>, ItemsRecordError> {
    let Some(list) = names.tables.members.get(&owner) else { return Ok(None) };
    match list.iter().find(|m| m.name.map_or(false, &named) && matches!(m.detail, ItemDetail::TypeAlias)) {
        Some(m) => Ok(lifetimes_of(lifetimes_field(m.key, m.detail, m.text, names.edition)?)),
        None => Ok(None),
    }
}

/// The planted bugs of the record's oracle (tests/items_record.rs). Set on the test's thread.
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) enum Plant {
        None,
        /// The encoder leaves out the first impl row.
        DropImpl,
        /// The encoder leaves out the last member of the first owner that has one.
        ShortMembers,
        /// The reader hands out a text without comparing its digest with the row's.
        SkipDigest,
        /// Re-scan each item's source prefix instead of querying the file index.
        RescanSansIo,
    }

    std::thread_local! {
        pub(crate) static PLANT: Cell<Plant> = const { Cell::new(Plant::None) };
    }

    pub(crate) fn is(plant: Plant) -> bool {
        PLANT.with(Cell::get) == plant
    }
}

/// Why the crate cannot certify all inputs to `code_id_of`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IncompleteReason {
    UnsupportedSource,
    MissingExterns,
    IncompleteSolve,
    InvalidAlias,
    RefusedExpansion(ItemKey),
    MissingExpansionIdentity(ItemKey),
    MissingOutline(ItemKey),
    MissingOutlineItem(ItemKey),
    MissingRecord,
    WrongCrateKey,
    UnreadableName,
    MissingInventory,
    InvalidInventory,
    InventoryName(ItemReadError),
    FileIndexOverflow,
    MissingFilePath,
    MissingFileText,
    UnreadableMacro,
    MissingMacroSource(ItemKey),
    UnreadableItem,
    MissingItemSpan(ItemKey),
    MissingItemText(ItemKey),
    UnreadableMemberRange(ItemKey),
    UnreadableMember(ItemKey),
    MissingMemberText(ItemKey),
}

impl IncompleteReason {
    pub const fn message(self) -> &'static str {
        match self {
            Self::UnsupportedSource => "code_id_of unsupported names source",
            Self::MissingExterns => "code_id_of missing extern graph",
            Self::IncompleteSolve => "code_id_of incomplete solved inventory",
            Self::InvalidAlias => "code_id_of invalid macro alias",
            Self::RefusedExpansion(_) => "code_id_of refused expansion",
            Self::MissingExpansionIdentity(_) => "code_id_of missing expansion identity",
            Self::MissingOutline(_) => "code_id_of missing outline",
            Self::MissingOutlineItem(_) => "code_id_of missing outline item",
            Self::MissingRecord => "code_id_of missing items record",
            Self::WrongCrateKey => "code_id_of items record has the wrong crate key",
            Self::UnreadableName => "code_id_of unreadable crate name",
            Self::MissingInventory => "code_id_of missing recorded code inventory",
            Self::InvalidInventory => "code_id_of invalid recorded code inventory",
            Self::InventoryName(_) => "code_id_of unreadable inventory name",
            Self::FileIndexOverflow => "code_id_of file index overflow",
            Self::MissingFilePath => "code_id_of missing file path",
            Self::MissingFileText => "code_id_of missing current file text",
            Self::UnreadableMacro => "code_id_of unreadable macro row",
            Self::MissingMacroSource(_) => "code_id_of missing macro source",
            Self::UnreadableItem => "code_id_of unreadable item row",
            Self::MissingItemSpan(_) => "code_id_of item has no text span",
            Self::MissingItemText(_) => "code_id_of unavailable item text",
            Self::UnreadableMemberRange(_) => "code_id_of unreadable member range",
            Self::UnreadableMember(_) => "code_id_of unreadable member",
            Self::MissingMemberText(_) => "code_id_of unavailable generated member text",
        }
    }

    /// Preserve the failing row even when its source cannot be recovered.
    pub const fn item(self) -> Option<ItemKey> {
        match self {
            Self::RefusedExpansion(key)
            | Self::MissingExpansionIdentity(key)
            | Self::MissingOutline(key)
            | Self::MissingOutlineItem(key)
            | Self::MissingMacroSource(key)
            | Self::MissingItemSpan(key)
            | Self::MissingItemText(key)
            | Self::UnreadableMemberRange(key)
            | Self::UnreadableMember(key)
            | Self::MissingMemberText(key) => Some(key),
            Self::UnsupportedSource
            | Self::MissingExterns
            | Self::IncompleteSolve
            | Self::InvalidAlias
            | Self::MissingRecord
            | Self::WrongCrateKey
            | Self::UnreadableName
            | Self::MissingInventory
            | Self::InvalidInventory
            | Self::InventoryName(_)
            | Self::FileIndexOverflow
            | Self::MissingFilePath
            | Self::MissingFileText
            | Self::UnreadableMacro
            | Self::UnreadableItem => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeFile<'a> {
    pub package: &'a str,
    pub id: ContentId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeBody<'a> {
    pub owner: ItemKey,
    pub module: ItemKey,
    pub key: ItemKey,
    pub text: &'a str,
}

/// Complete current input to one crate's code digest, from a solve or a record.
#[derive(Debug)]
pub struct CodeUnit<'a> {
    pub name: &'a str,
    pub runner: Option<CrateItemKey>,
    pub prelude: &'a str,
    pub injected: GuardedVec<'a, (&'a str, CrateItemKey)>,
    pub deps: GuardedVec<'a, (&'a str, CrateItemKey)>,
    pub aliases: GuardedVec<'a, (&'a str, &'a str)>,
    pub expansions: GuardedVec<'a, (ContentId, ContentId)>,
    pub files: GuardedVec<'a, CodeFile<'a>>,
    pub macros: GuardedVec<'a, (ItemKey, MacroSrc<'a>)>,
    pub bodies: GuardedVec<'a, CodeBody<'a>>,
}

#[derive(Debug)]
pub enum Inventory<'a> {
    Complete(CodeUnit<'a>),
    Unavailable(IncompleteReason),
}

/// Item calls have already expanded. Their outputs have their own rows,
/// and their arguments are not deferred calls in the containing body.
pub fn scans_body(kind: ItemKind) -> bool {
    match kind {
        ItemKind::Module | ItemKind::MacroRules | ItemKind::Macro2 | ItemKind::MacroCall | ItemKind::Use => false,
        ItemKind::Function | ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait
        | ItemKind::Impl | ItemKind::Const | ItemKind::Static | ItemKind::TypeAlias | ItemKind::ExternCrate
        | ItemKind::Variant | ItemKind::Field | ItemKind::TraitAlias | ItemKind::ExternBlock
        | ItemKind::Error | ItemKind::Unhandled => true,
    }
}

/// Facts needed by `code_id_of` that the finished scopes no longer distinguish.
/// Edges are by stable crate key. Expansions are paired with their call key in
/// the same order as the expansion rows. File bytes come from the current FileItems snapshot.
pub struct CodeInventory<'a, 'b> {
    pub prelude: &'a str,
    pub injected: GuardedVec<'b, (&'a str, CrateItemKey)>,
    pub deps: GuardedVec<'b, (&'a str, CrateItemKey)>,
    pub aliases: GuardedVec<'b, (&'a str, &'a str)>,
    pub expansions: GuardedVec<'b, (ContentId, ContentId)>,
}

impl<'n, 'a> CodeInventory<'n, 'a> {
    /// Attach current source data to the reusable part of the inventory.
    /// Canonically orders `macros` and `bodies` by key so solved and persisted
    /// units produce identical traversal order and first-error determinism.
    pub fn into_unit(
        self,
        name: &'n str,
        runner: Option<CrateItemKey>,
        files: GuardedVec<'a, CodeFile<'a>>,
        mut macros: GuardedVec<'a, (ItemKey, MacroSrc<'a>)>,
        mut bodies: GuardedVec<'a, CodeBody<'a>>,
    ) -> CodeUnit<'a>
    where
        'n: 'a,
    {
        macros.sort_unstable_by_key(|&(key, _)| key);
        bodies.sort_unstable_by_key(|body| (body.owner, body.key != body.owner, body.key));
        let Self { prelude, injected, deps, aliases, expansions } = self;
        CodeUnit { name, runner, prelude, injected, deps, aliases, expansions, files, macros, bodies }
    }
}

impl<'a> CrateNames<'a> {
    /// Assemble the same input as a reader of the current item and file records.
    pub fn code_unit<'b>(&'b self, alloc: Alloc<'b>) -> Inventory<'b>
    where
        'a: 'b,
    {
        let inventory = match self.code_inventory(alloc) {
            Ok(inventory) => inventory,
            Err(reason) => return Inventory::Unavailable(reason),
        };
        let mut files = GuardedVec::with_capacity_in(self.files.len(), alloc);
        for file in self.files.iter() {
            files.push(CodeFile { package: file.package.as_str(), id: file.id });
        }
        let mut macros = GuardedVec::with_capacity_in(self.tables.macros.len(), alloc);
        for (&key, &definition) in self.tables.macros.iter() {
            macros.push((key, definition));
        }
        let mut bodies = GuardedVec::with_capacity_in(self.tables.texts.len(), alloc);
        for (_, (item, at)) in crate::resolve::by_item_key(&self.tables.texts, alloc) {
            let Some((_, outline)) = self.outline_at(*at) else {
                return Inventory::Unavailable(IncompleteReason::MissingOutline(item.key));
            };
            let Some(row) = outline.items().get(item.item.at()) else {
                return Inventory::Unavailable(IncompleteReason::MissingOutlineItem(item.key));
            };
            if !scans_body(row.detail.kind()) {
                continue;
            }
            let owner = item.key;
            let module = item.module;
            bodies.push(CodeBody { owner, module, key: owner, text: item.text });
            if let Some(members) = self.tables.members.get(&owner) {
                for member in members.iter().filter(|m| m.written_by.is_some()) {
                    bodies.push(CodeBody { owner, module, key: member.key, text: member.text });
                }
            }
        }
        Inventory::Complete(inventory.into_unit(self.name, self.proc_key, files, macros, bodies))
    }

    /// An incomplete solve still answers ordinary item queries, but cannot
    /// certify a code identity. Apply this check before discarding the evidence.
    fn code_inventory<'b>(&self, alloc: Alloc<'b>) -> Result<CodeInventory<'a, 'b>, IncompleteReason> {
        use IncompleteReason::{IncompleteSolve, MissingExterns};
        use crate::resolve::{ExpandNote, MadeNote, NamesNote};
        use blaze_surface::{ExternTarget, PathKind, Rename, UseForm};

        // Held bodies are slices of the file or expansion already covered here.
        // Their local extern crates can only name self or these same graph edges.
        // Scan local macro aliases in the current body text at digest time, since
        // a body-only edit can reuse this record.
        let edges = self.code_externs.as_ref().ok_or(MissingExterns)?;
        if !self.tree.notes.is_empty() || self.tree.modules.first().map(|m| m.key) != Some(self.root) {
            return Err(IncompleteSolve);
        }
        for module in self.tree.modules.iter() {
            let file = usize::try_from(module.file).map_err(|_| IncompleteSolve)?;
            self.files.get(file).ok_or(IncompleteSolve)?;
            self.decls.get(&module.key).ok_or(IncompleteSolve)?;
            self.done.get(&module.key).ok_or(IncompleteSolve)?;
        }
        for module in self.made.values() {
            self.outline_at(module.at).ok_or(IncompleteSolve)?;
        }
        for note in self.notes.iter() {
            match note {
                // code_externs already rejects a missing implicit extern unless
                // an explicit dependency supplies that same prelude name.
                NamesNote::ExternDropped {
                    why: crate::graph::ExternGone::BuiltInto { .. } | crate::graph::ExternGone::NotInGraph, ..
                }
                | NamesNote::Made { note: MadeNote::CfgOff, .. }
                | NamesNote::Expand { note: ExpandNote::Diagnostic { .. }, .. } => {}
                NamesNote::Made { .. } | NamesNote::Expand { .. }
                | NamesNote::DeclsRecord { .. } | NamesNote::Root(_) | NamesNote::Lower(_)
                | NamesNote::PreludeImportOutsideRoot { .. } => return Err(IncompleteSolve),
            }
        }
        let mut aliases = GuardedVec::new_in(alloc);
        // Invalid aliases take precedence over missing externs in any declaration order.
        let mut missing_extern = false;
        let declared = self.decls.values().map(|(_, decls)| decls.as_ref())
            .chain(self.made.values().map(|module| module.decls.as_ref()))
            .chain(self.expansions.values().filter_map(|expansion| expansion.decls()));
        for decls in declared {
            for import in decls.uses.iter() {
                if let UseForm::Named { rename: Rename::To(alias), types_only: false } = import.leaf {
                    if let Some(&name) = import.path.segments.last() {
                        aliases.push((name, alias));
                    } else {
                        // Bare module roots cannot rename a macro.
                        match import.path.kind {
                            PathKind::Plain | PathKind::Abs | PathKind::Super(0) => return Err(IncompleteReason::InvalidAlias),
                            PathKind::Crate | PathKind::SelfMod | PathKind::Super(_) | PathKind::DollarCrate(_) => {}
                        }
                    }
                }
            }
            for declaration in decls.extern_crates.iter() {
                if let ExternTarget::Dep(name) = &declaration.target {
                    missing_extern |= edges.binary_search_by(|dep| dep.0.cmp(*name)).is_err();
                }
            }
        }
        if missing_extern {
            return Err(MissingExterns);
        }
        aliases.sort_unstable();
        let mut expansions = GuardedVec::new_in(alloc);
        for (call, expansion) in crate::resolve::by_item_key(&self.expansions, alloc) {
            if expansion.refusal.is_some() {
                return Err(IncompleteReason::RefusedExpansion(*call));
            }
            if let Some(made) = expansion.made {
                let digest = crate::expansion_origins::code_identity(made)
                    .ok_or(IncompleteReason::MissingExpansionIdentity(*call))?;
                expansions.push((call.0, digest));
            }
        }
        let mut deps = GuardedVec::with_capacity_in(edges.len(), alloc);
        let mut injected = GuardedVec::new_in(alloc);
        for &(name, key, in_prelude) in edges.iter() {
            deps.push((name, key));
            if in_prelude {
                injected.push((name, key));
            }
        }
        // Keep the same logical edition token as bootstrap's code digest. The
        // resolved module key lives in the crate root and its spelling is
        // tracked by root_plan, including a missing preferred bstd module.
        Ok(CodeInventory { prelude: self.implicit.prelude.module(), injected, deps, aliases, expansions })
    }
}

// 16-byte header (prelude string, dependency and alias counts), one
// 48-byte row per nameable extern, two strings per alias, one digest per
// expansion. Zero bytes means the solve could not prove completeness.
fn inventory_len(deps: usize, aliases: usize, expansions: usize) -> Option<usize> {
    16usize.checked_add(deps.checked_mul(48)?)?
        .checked_add(aliases.checked_mul(16)?)?
        .checked_add(expansions.checked_mul(32)?)
}

impl<'a> CodeInventory<'a, '_> {
    fn encode(&self, out: &mut RecordBytes<'_>, strings: &mut Strings<'_, 'a>) -> Result<(), ItemsRecordError> {
        let (at, len) = strings.put(self.prelude)?;
        put32(out, at);
        put32(out, len);
        put32(out, u32_of(self.deps.len(), "code dependencies")?);
        put32(out, u32_of(self.aliases.len(), "code aliases")?);
        for &(name, key) in self.deps.iter() {
            let (at, len) = strings.put(name)?;
            put32(out, at);
            put32(out, len);
            out.extend_from_slice(&key.0.0);
            put32(out, u32::from(self.injected.binary_search_by(|d| d.0.cmp(name)).is_ok()));
            put32(out, 0);
        }
        for &(name, alias) in self.aliases.iter() {
            for s in [name, alias] {
                let (at, len) = strings.put(s)?;
                put32(out, at);
                put32(out, len);
            }
        }
        for &(_, digest) in self.expansions.iter() {
            out.extend_from_slice(&digest.0);
        }
        Ok(())
    }
}

/// The record's strings while written: each distinct string once, in first-use order (the rows
/// are written in sorted order, so the order is a function of the solve's answers).
struct Strings<'b, 's> {
    bytes: RecordBytes<'b>,
    /// Fixed-node B-tree mapping each unique string to its deterministic first-use `(offset, len)`:
    /// duplicates allocate 0 bytes and growth never reallocates or abandons a backing array on
    /// the bump allocator.
    seen: ABTreeMap<'b, &'s str, (u32, u32)>,
    total_bytes: usize,
}

impl<'b, 's> Strings<'b, 's> {
    fn new(alloc: Alloc<'b>) -> Strings<'b, 's> {
        Strings {
            bytes: RecordBytes::new_in(alloc),
            seen: ABTreeMap::new_in(alloc),
            total_bytes: 0,
        }
    }

    fn plan(&mut self, s: &'s str) -> Result<(), ItemsRecordError> {
        if self.seen.contains_key(s) {
            return Ok(());
        }
        let at = (u32_of(self.total_bytes, "items strings")?, u32_of(s.len(), "a string")?);
        self.total_bytes = self.total_bytes.checked_add(s.len())
            .filter(|&n| isize::try_from(n).is_ok() && u32::try_from(n).is_ok())
            .ok_or(ItemsRecordError::TooBig { what: "items strings" })?;
        self.seen.insert(s, at);
        Ok(())
    }

    fn materialize(&mut self) {
        let alloc = *self.bytes.allocator();
        let mut bytes = RecordBytes::with_capacity_in(self.total_bytes, alloc);
        bytes.resize(self.total_bytes, 0);
        for (&s, &(at, _)) in self.seen.iter() {
            let start = usize::try_from(at).unwrap_or(0);
            if let Some(dst) = bytes.get_mut(start..start.saturating_add(s.len())) {
                dst.copy_from_slice(s.as_bytes());
            }
        }
        self.bytes = bytes;
    }

    fn put(&mut self, s: &'s str) -> Result<(u32, u32), ItemsRecordError> {
        if let Some(at) = self.seen.get(s) {
            return Ok(*at);
        }
        let at = (u32_of(self.bytes.len(), "items strings")?, u32_of(s.len(), "a string")?);
        if at.0.checked_add(at.1).map_or(true, |end| isize::try_from(end).is_err()) {
            return Err(ItemsRecordError::TooBig { what: "items strings" });
        }
        self.bytes.extend_from_slice(s.as_bytes());
        self.total_bytes = self.bytes.len();
        self.seen.insert(s, at);
        Ok(at)
    }
}

/// Where `part` is in `base`, when it is a slice of it.
fn span_in(base: &str, part: &str) -> Option<(u32, u32)> {
    let (b, p) = (base.as_ptr().addr(), part.as_ptr().addr());
    let start = p.checked_sub(b)?;
    if start.checked_add(part.len())? > base.len() {
        return None;
    }
    Some((u32::try_from(start).ok()?, u32::try_from(part.len()).ok()?))
}

/// Classify one active attribute, either written with brackets or emitted by
/// `cfg_attr`. Only direct children of a `link` list can name a Wasm module.
pub fn wasm_import_attr(attr: &str) -> bool {
    use crate::task::{SplitTop, args, head, prelude_attr, skip_attr_trivia, strip_attr, unraw};
    let mut meta = unraw(skip_attr_trivia(strip_attr(attr)));
    if prelude_attr(head(meta)) == "unsafe" {
        meta = unraw(skip_attr_trivia(args(meta)));
    }
    let path = head(meta);
    prelude_attr(path) == "link" && meta.strip_prefix(path).map_or(false, |tail| skip_attr_trivia(tail).starts_with('('))
        && SplitTop::new(args(meta)).any(|entry| {
            unraw(skip_attr_trivia(entry)).strip_prefix("wasm_import_module")
                .map_or(false, |rest| blaze_expand::decode_name_value_str(rest, |_| {}))
        })
}

fn linkage_flags(
    text: &str,
    outline: &blaze_zir::file_items::Outline<'_>,
    item: &blaze_surface::Item,
    krate: CrateItemKey,
    cfg: &crate::task::Cfg<'_, '_>,
) -> Result<u8, ItemsRecordError> {
    use crate::task::{SplitTop, args, head, prelude_attr, skip_attr_trivia, strip_attr, unraw};
    let mut flags = 0;
    // Section and native-link workers borrow names but must never allocate
    // through their source frame. Keep one iterator per nested predicate,
    // independent of the number of siblings in each cfg_attr.
    let mut pending: [Option<SplitTop<'_>>; crate::task::MOST_CFG_DEPTH] = [const { None }; crate::task::MOST_CFG_DEPTH];
    let mut depth = 0;
    let range = || ItemsRecordError::Range { krate, start: item.range.start, len: item.range.end.saturating_sub(item.range.start) };
    let written = item.range.get(text).ok_or_else(range)?;
    for attr in outline.attrs(item) {
        if attr.kind == blaze_surface::AttrKind::Doc {
            continue;
        }
        let mut next = Some(strip_attr(attr.range.get(written).ok_or_else(range)?));
        while let Some(meta) = next {
            let meta = unraw(skip_attr_trivia(meta));
            let path = head(meta);
            let Some(tail) = meta.strip_prefix(path) else { return Err(range()) };
            let tail = skip_attr_trivia(tail);
            match prelude_attr(path) {
                "cfg_attr" => {
                    let mut parts = SplitTop::new(args(meta));
                    let active = parts.next().and_then(|pred| cfg.eval(pred)).ok_or(ItemsRecordError::LinkageCfg {
                        krate, start: item.range.start.saturating_add(attr.range.start),
                    })?;
                    if active {
                        let frame = pending.get_mut(depth).ok_or(ItemsRecordError::LinkageCfg {
                            krate, start: item.range.start.saturating_add(attr.range.start),
                        })?;
                        *frame = Some(parts);
                        depth += 1;
                    }
                }
                "unsafe" if tail.starts_with('(') => {
                    next = Some(args(meta));
                    continue;
                }
                "link" if wasm_import_attr(meta) => flags |= WASM_IMPORT,
                "no_mangle" if tail.is_empty() => flags |= EXPORT_NO_MANGLE,
                "export_name" if tail.starts_with('=') => flags |= EXPORT_NAME,
                _ => {}
            }
            next = None;
            while depth != 0 {
                let frame = pending.get_mut(depth - 1).ok_or(ItemsRecordError::LinkageCfg {
                    krate, start: item.range.start.saturating_add(attr.range.start),
                })?;
                next = frame.as_mut().and_then(Iterator::next);
                if next.is_some() {
                    break;
                }
                *frame = None;
                depth -= 1;
            }
        }
    }
    Ok(flags)
}

type ForeignBlock<'a> = (&'a str, bool);
type ForeignBlocks<'t, 'b> = HashMap<(At, ItemIndex), ForeignBlock<'t>, Alloc<'b>>;

/// The block's ABI node is relative to its start. An omitted ABI defaults to C,
/// while a malformed or unsupported spelling yields a typed error.
fn read_foreign_block<'t>(text: &'t str, outline: &blaze_zir::file_items::Outline<'_>, block: &blaze_surface::Item, abi: Option<blaze_surface::Range>, item: ItemKey, names: &CrateNames<'_>) -> Result<ForeignBlock<'t>, ItemsRecordError> {
    let krate = names.key;
    let flags = linkage_flags(text, outline, block, krate, &names.cfg)?;
    let wasm_import = flags & WASM_IMPORT != 0;
    let Some(r) = abi else { return Ok(("C", wasm_import)) };
    let written = block.range.get(text).and_then(|block| r.get(block)).ok_or(ItemsRecordError::Range {
        krate, start: block.range.start.saturating_add(r.start), len: r.end.saturating_sub(r.start),
    })?;
    let written = crate::task::skip_attr_trivia(written.trim_end());
    let written = written.strip_prefix("extern").map_or(written, crate::task::skip_attr_trivia);
    if written.is_empty() {
        return Ok(("C", wasm_import));
    }
    match written.strip_prefix('"').and_then(|t| t.strip_suffix('"')) {
        Some(abi) if !abi.contains(['"', '\\']) => Ok((abi, wasm_import)),
        Some(_) | None => Err(ItemsRecordError::ForeignAbi { item }),
    }
}

/// The enclosing `extern` block's `(abi, wasm_import)` for `item` (at `at`, outline entry `idx`)
/// in `names`, walking out through enclosing macro calls (`CallSrc::place`).
pub fn foreign_block<'t>(names: &CrateNames<'t>, at: At, idx: ItemIndex, item: ItemKey) -> Result<Option<ForeignBlock<'t>>, ItemsRecordError> {
    foreign_block_with(names, at, idx, item, None)
}

fn foreign_block_with<'t>(
    names: &CrateNames<'t>,
    mut at: At,
    mut idx: ItemIndex,
    item: ItemKey,
    cache: Option<&mut ForeignBlocks<'t, '_>>,
) -> Result<Option<ForeignBlock<'t>>, ItemsRecordError> {
    // Bounded by expansion count + 1 so even a malformed cycle cannot loop forever (rule 18).
    for _ in 0..=names.expansions.len() {
        let (whole, outline) = names.outline_at(at).ok_or(ItemsRecordError::NoOutline { item })?;
        let entry = usize::try_from(idx.0)
            .ok()
            .and_then(|i| outline.items().get(i))
            .ok_or(ItemsRecordError::NoOutline { item })?;
        if let Some(parent) = entry.parent {
            let block = outline.item(parent);
            let ItemDetail::ExternBlock { abi } = block.detail else { return Ok(None) };
            if let Some(&found) = cache.as_ref().and_then(|entries| entries.get(&(at, parent))) {
                return Ok(Some(found));
            }
            let found = read_foreign_block(whole, outline, block, abi, item, names)?;
            if let Some(cache) = cache {
                cache.insert((at, parent), found);
            }
            return Ok(Some(found));
        }
        let At::Expansion(call) = at else {
            return Ok(None);
        };
        let Some(place) = names.tables.calls.get(&call).and_then(|src| src.place) else {
            return Ok(None);
        };
        let Some(parent_at) = place.text else {
            return Ok(None);
        };
        at = parent_at;
        idx = place.item;
    }
    Err(ItemsRecordError::NoOutline { item })
}

/// The ABI of the `extern` block that declares `item` (at `at`, outline entry `idx`) in `names`:
/// the block's string unquoted as written, `"C"` for a bare `extern` (the Reference,
/// [items.extern.abi.default]); `None` when no `extern` block declares it.
pub fn foreign_abi<'t>(names: &CrateNames<'t>, at: At, idx: ItemIndex, item: ItemKey) -> Result<Option<&'t str>, ItemsRecordError> {
    Ok(foreign_block(names, at, idx, item)?.map(|(abi, _)| abi))
}

/// The ABI of the `extern` block enclosing macro call `call` in `names`, if any (walking out
/// through enclosing macro calls via `CallSrc::place`). Used by `blaze-ladder`'s native-link
/// collector (`front2/links.rs`) when walking attribute-macro expansions whose input item was
/// skipped inside an `extern` block (e.g. a `#[versioned_link]` attribute macro).
pub fn call_foreign_abi<'t>(names: &CrateNames<'t>, call: ItemKey) -> Result<Option<&'t str>, ItemsRecordError> {
    let Some(place) = names.tables.calls.get(&call).and_then(|src| src.place) else {
        return Ok(None);
    };
    let Some(parent_at) = place.text else {
        return Ok(None);
    };
    foreign_abi(names, parent_at, place.item, call)
}

fn body_holds_items(detail: ItemDetail) -> bool {
    matches!(
        detail,
        ItemDetail::Fn { body_holds_items: true } | ItemDetail::Const { body_holds_items: true } | ItemDetail::Static { body_holds_items: true }
    )
}

/// Whether an attribute's path, as written, is `blaze::sans_io` (spaces around `::` allowed).
fn is_sans_io_attr(path: &str) -> bool {
    skip_ws_and_comments(path)
        .strip_prefix("blaze")
        .and_then(|rest| skip_ws_and_comments(rest).strip_prefix("::"))
        .and_then(blaze_expand::meta_list_ident) == Some("sans_io")
}

/// Skips leading whitespace, `//` line comments, and nested `/* ... */` block comments.
fn skip_ws_and_comments(s: &str) -> &str {
    let rest = crate::task::skip_attr_trivia(s);
    sans_io::record_scan(s.len() - rest.len());
    rest
}

/// Scans past a balanced `[` ... `]` attribute body (starting just after `[`), returning
/// `(inner_text, rest_after_close_bracket)`.
fn scan_attr_bracket(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut depth = 1usize;
    while i < bytes.len() {
        if let Some(next_i) = crate::task::skip_attr_token_or_comment(bytes, i) {
            i = next_i;
            continue;
        }
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    sans_io::record_scan(i + 1);
                    return Some((&s[..i], &s[i + 1..]));
                }
            }
            _ => {}
        }
        i += 1;
    }
    sans_io::record_scan(bytes.len());
    None
}

/// Returns `true` iff `text`'s leading inner attributes (`#![...]`) include `#![blaze::sans_io]`.
fn has_leading_inner_sans_io<'t>(
    mut text: &'t str,
    mut attr_bracket: impl FnMut(&'t str) -> Option<(&'t str, &'t str)>,
) -> bool {
    loop {
        text = skip_ws_and_comments(text);
        let Some(after_hash) = text.strip_prefix('#') else { return false };
        let after_hash = skip_ws_and_comments(after_hash);
        let Some(after_bang) = after_hash.strip_prefix('!') else { return false };
        let after_bang = skip_ws_and_comments(after_bang);
        let Some(after_open) = after_bang.strip_prefix('[') else { return false };
        let Some((inner, rest)) = attr_bracket(after_open) else { return false };
        if is_sans_io_attr(inner) {
            return true;
        }
        if rest.len() >= text.len() {
            return false;
        }
        text = rest;
    }
}

/// Scans `text[..target_offset]` with a tiny stack of enclosing `{` offsets (skipping comments,
/// strings, raw strings, and char literals) and returns `true` iff any enclosing `{ ... }` block
/// starts with `#![blaze::sans_io]` (e.g. `mod core_mod { #![blaze::sans_io] ... }`).
fn enclosing_block_has_sans_io(text: &str, target_offset: usize) -> bool {
    let limit = target_offset.min(text.len());
    let mut boundary = limit;
    while !text.is_char_boundary(boundary) {
        boundary -= 1;
    }
    if sans_io::first_marker_end(&text[..boundary]).is_none() {
        return false;
    }
    sans_io::record_scan(limit);
    let bytes = &text.as_bytes()[..limit];
    let mut stack = [0usize; sans_io::DEPTH_LIMIT];
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some(next_i) = crate::task::skip_attr_token_or_comment(bytes, i) {
            i = next_i;
            continue;
        }
        if bytes[i] == b'{' {
            if depth < stack.len() {
                stack[depth] = i;
            }
            depth += 1;
        } else if bytes[i] == b'}' && depth > 0 {
            depth -= 1;
        }
        i += 1;
    }
    let kept = depth.min(stack.len());
    for &brace in &stack[..kept] {
        if text.get(brace + 1..).map_or(false, |after| has_leading_inner_sans_io(after, scan_attr_bracket)) {
            return true;
        }
    }
    false
}

/// Returns `true` iff module `module` sits inside a `#![blaze::sans_io]` crate, module file, or
/// inline `mod { #![blaze::sans_io] ... }` block.
///
/// The one home of `#![blaze::sans_io]` scope detection (rule 30): called once per crate when
/// writing [`ItemsRecord`] (stored on [`ItemIdentity::sans_io`] and [`ModuleRow::sans_io`]) and
/// directly by the in-memory `NamesSource` so both sources answer alike without reading
/// `NameCell::Whole { section: Items }`.
pub fn module_in_sans_io_scope(names: &CrateNames<'_>, mut module: ItemKey) -> bool {
    if names.files.first().map_or(false, |file| has_leading_inner_sans_io(file.text, scan_attr_bracket)) {
        return true;
    }
    for _ in 0..sans_io::DEPTH_LIMIT {
        if module_sans_io_here(names, module, |_| true, |_, text| has_leading_inner_sans_io(text, scan_attr_bracket),
            |_, text, start| enclosing_block_has_sans_io(text, start))
        {
            return true;
        }
        let Some(parent) = module_parent(names, module) else { return false };
        module = parent;
    }
    false
}

fn module_parent(names: &CrateNames<'_>, module: ItemKey) -> Option<ItemKey> {
    if let Some(&i) = names.tree.by_key.get(&module) {
        let parent = names.tree.modules.get(i)?.parent?;
        return Some(names.tree.modules.get(parent)?.key);
    }
    names.made.get(&module)?.info.parent
}

fn module_sans_io_here(
    names: &CrateNames<'_>,
    module: ItemKey,
    may_contain: impl FnOnce(usize) -> bool,
    file_leading: impl FnOnce(usize, &str) -> bool,
    enclosing: impl FnOnce(usize, &str, usize) -> bool,
) -> bool {
    let Some(&i) = names.tree.by_key.get(&module) else { return false };
    let Some(w) = names.tree.modules.get(i) else { return false };
    let Ok(file_idx) = usize::try_from(w.file) else { return false };
    let Some(file) = names.files.get(file_idx) else { return false };
    if !may_contain(file_idx) {
        return false;
    }
    if w.file != 0 && file_leading(file_idx, file.text) {
        return true;
    }
    let Some(item) = w.item else { return false };
    let range = file.outline.item(item).range;
    let (Ok(start), Ok(end)) = (usize::try_from(range.start), usize::try_from(range.end)) else { return false };
    if let Some(mod_text) = file.text.get(start..end) {
        let head_len = crate::names_cells::module_head(mod_text).len();
        sans_io::record_scan(head_len);
        if mod_text.get(head_len + 1..).map_or(false, |after| has_leading_inner_sans_io(after, scan_attr_bracket)) {
            return true;
        }
    }
    enclosing(file_idx, file.text, start)
}

/// Returns `true` iff item `key` (in `module`) sits inside a `#![blaze::sans_io]` crate, module
/// file, or enclosing inline `mod { #![blaze::sans_io] ... }` block.
pub fn item_in_sans_io_scope(names: &CrateNames<'_>, key: ItemKey, module: ItemKey) -> bool {
    if module_in_sans_io_scope(names, module) {
        return true;
    }
    if let Some((it, At::File(file))) = names.tables.texts.get(&key) {
        let Ok(file_idx) = usize::try_from(*file) else { return false };
        let Some(f) = names.files.get(file_idx) else { return false };
        if (*file != 0 && has_leading_inner_sans_io(f.text, scan_attr_bracket))
            || span_in(f.text, it.text)
                .and_then(|(start, _)| usize::try_from(start).ok())
                .map_or(false, |start| enclosing_block_has_sans_io(f.text, start))
        {
            return true;
        }
    }
    false
}

/// The head of an impl's self type AS WRITTEN: what an impl index files the impl under without
/// reading more of the type. A path is not resolved here: the reader resolves it in the impl's
/// module ([`ImplRow::self_path`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SelfHead {
    /// A path (`S<T>`, `a::S`, `u32`): [`ImplRow::self_path`] holds it without its arguments.
    Path,
    /// One segment naming a generic parameter of the impl (`impl<T> Tr for T`): a blanket impl.
    Param,
    Ref,
    RefMut,
    PtrConst,
    PtrMut,
    Slice,
    Array,
    Never,
    /// A tuple of this many elements (`()` is 0).
    Tuple(u16),
    /// Any other form (`dyn Tr`, `fn(A) -> B`, `<T as Tr>::Out`, `(T)`, a macro call): the
    /// reader reads the text, or refuses the impl by name.
    Other,
}

impl SelfHead {
    fn byte(self) -> (u8, u16) {
        match self {
            SelfHead::Path => (0, 0),
            SelfHead::Param => (1, 0),
            SelfHead::Ref => (2, 0),
            SelfHead::RefMut => (3, 0),
            SelfHead::PtrConst => (4, 0),
            SelfHead::PtrMut => (5, 0),
            SelfHead::Slice => (6, 0),
            SelfHead::Array => (7, 0),
            SelfHead::Never => (8, 0),
            SelfHead::Tuple(n) => (9, n),
            SelfHead::Other => (10, 0),
        }
    }

    fn from_byte(byte: u8, arity: u16) -> Option<SelfHead> {
        Some(match byte {
            0 => SelfHead::Path,
            1 => SelfHead::Param,
            2 => SelfHead::Ref,
            3 => SelfHead::RefMut,
            4 => SelfHead::PtrConst,
            5 => SelfHead::PtrMut,
            6 => SelfHead::Slice,
            7 => SelfHead::Array,
            8 => SelfHead::Never,
            9 => SelfHead::Tuple(arity),
            10 => SelfHead::Other,
            _ => return None,
        })
    }
}

/// The crate `path`'s first segment names when it is NOT `here` (token-mark-2 R2): a `crate` the
/// renderer wrote for another crate's `$crate` carries that crate's root mark (crate_roots
/// `root_mark`), read by the one resolver, [`crate::crate_roots::root_by_mark`]. `None`: no marks
/// (a file, a kept item, a block text: read as the scope read them), an absolute path, a first
/// segment that is no root, or this crate's root.
fn root_of_path(marks: Option<crate::crate_roots::TextMarks<'_>>, path: &str, here: CrateItemKey, impl_: ItemKey) -> Result<Option<CrateItemKey>, ItemsRecordError> {
    let Some(marks) = marks else { return Ok(None) };
    let t = path.trim_start();
    if t.starts_with("::") {
        return Ok(None);
    }
    let end = t.find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$')).unwrap_or(t.len());
    let first = &t[..end];
    let mark = marks.mark_of(first).map_err(|miss| ItemsRecordError::RootMark { impl_, miss })?;
    Ok(match crate::crate_roots::root_by_mark(first, mark) {
        crate::crate_roots::Root::Crate(k) if k != here => Some(k),
        crate::crate_roots::Root::Crate(_) | crate::crate_roots::Root::Here | crate::crate_roots::Root::NotARoot => None,
    })
}

/// Whether `s` is a path of plain segments: `a`, `a::b`, `::a::b`, `r#a`, a macro's
/// `$crate::a`; no spaces, no arguments, no anchor.
fn plain_path(s: &str) -> bool {
    let rest = s.strip_prefix("::").unwrap_or(s);
    !rest.is_empty()
        && rest.split("::").all(|seg| !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'#' || b == b'$' || b >= 0x80))
}

/// A written path type or trait split at its first `<` or `(`: the path, and whether it is
/// written with no arguments.
fn path_and_bare(s: &str) -> (&str, bool) {
    match s.find(['<', '(']) {
        Some(i) => (s[..i].trim_end(), false),
        None => (s, true),
    }
}

/// How many elements a bracketed list's inside holds at its own depth, and whether a `;` is
/// written at that depth (an array's). Brackets are counted, angle brackets are not (a `>` of
/// `->` is no bracket, and a comma inside `<..>` is still inside a `(`/`[` or at top level of a
/// generic list, which is counted below as its own depth).
fn list_shape(inside: &str) -> (u16, bool, bool) {
    let (mut depth, mut angle) = (0usize, 0usize);
    let (mut commas, mut semi, mut trailing) = (0u16, false, false);
    let mut prev = 0u8;
    for b in inside.bytes() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b'<' => angle += 1,
            b'>' if prev != b'-' => angle = angle.saturating_sub(1),
            b',' if depth == 0 && angle == 0 => {
                commas = commas.saturating_add(1);
                trailing = true;
            }
            b';' if depth == 0 && angle == 0 => semi = true,
            _ => {}
        }
        if !b.is_ascii_whitespace() && b != b',' {
            trailing = false;
        }
        prev = b;
    }
    (commas, semi, trailing)
}

/// The head of the self type `ty` (trimmed, as [`blaze_zir::ImplHeader::self_ty`] gives
/// it) of an impl whose generic parameters are `params`; for a path, the path without its
/// arguments.
fn self_head<'t>(ty: &'t str, params: &[&str]) -> (SelfHead, Option<&'t str>) {
    let b = ty.as_bytes();
    match b.first() {
        Some(b'&') => {
            // `&'a mut T`, `& mut T`, `&&T` (a reference to a reference).
            let mut rest = ty[1..].trim_start();
            if rest.starts_with('\'') {
                let end = rest[1..].find(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(rest.len(), |i| i + 1);
                rest = rest[end..].trim_start();
            }
            let is_mut = rest.strip_prefix("mut").map_or(false, |after| !after.starts_with(|c: char| c.is_alphanumeric() || c == '_'));
            (if is_mut { SelfHead::RefMut } else { SelfHead::Ref }, None)
        }
        Some(b'*') => {
            let rest = ty[1..].trim_start();
            if rest.starts_with("mut") {
                (SelfHead::PtrMut, None)
            } else if rest.starts_with("const") {
                (SelfHead::PtrConst, None)
            } else {
                (SelfHead::Other, None)
            }
        }
        Some(b'!') if ty.len() == 1 => (SelfHead::Never, None),
        Some(b'[') if b.last() == Some(&b']') => {
            let (_, semi, _) = list_shape(&ty[1..ty.len() - 1]);
            (if semi { SelfHead::Array } else { SelfHead::Slice }, None)
        }
        Some(b'(') if b.last() == Some(&b')') => {
            let inside = ty[1..ty.len() - 1].trim();
            let (commas, _, trailing) = list_shape(inside);
            if inside.is_empty() {
                (SelfHead::Tuple(0), None)
            } else if commas == 0 {
                // `(T)`: a parenthesized type, not a tuple.
                (SelfHead::Other, None)
            } else {
                (SelfHead::Tuple(if trailing { commas } else { commas.saturating_add(1) }), None)
            }
        }
        Some(_) | None => {
            let (path, _) = path_and_bare(ty);
            if !plain_path(path) || matches!(path, "dyn" | "impl" | "fn" | "unsafe" | "extern" | "for" | "Self") {
                (SelfHead::Other, None)
            } else if params.iter().any(|p| *p == path) {
                (SelfHead::Param, Some(path))
            } else {
                (SelfHead::Path, Some(path))
            }
        }
    }
}

/// An impl as its row is written.
struct ImplOut<'s> {
    key: ItemKey,
    module: ItemKey,
    trait_path: &'s str,
    self_path: &'s str,
    flags: u32,
    head: SelfHead,
    marks: u8,
    /// Where the bucket index files it ([`buckets::filing`]).
    filing: buckets::Filing,
    /// The crate the trait path's / self path's first segment names, when not this one
    /// ([`root_of_path`]).
    trait_root: Option<CrateItemKey>,
    self_root: Option<CrateItemKey>,
}

/// The items record of a solved crate. Its bytes are a function of the solve's answers: every
/// table is sorted by key (the impls by what they are filed by), so any worker in any order
/// writes the same bytes.
///
/// The bucket index ([`buckets`]) is resolved by the crate's OWN names only
/// ([`buckets::OwnNames`]): an impl whose trait or self type is named through another crate's
/// names is in the unfiled list (`TraitNotRead`, `SelfNotRead`), which a reader files itself.
/// A caller that holds the names of the crate's dependencies calls [`encode_with`].
pub fn encode<'n, 'b>(names: &'n CrateNames<'_>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_with_opts(names, &buckets::OwnNames(names), true, alloc)
}

/// [`encode`], optionally omitting the `grain` section (`include_grain = false` for non-Surface
/// toolchain/registry crates that never have `SignatureFile` subjects, saving ~6 MB and ~130k
/// item-chain BLAKE3 hashes on `core`/`alloc`/`std`).
pub fn encode_for<'n, 'b>(names: &'n CrateNames<'_>, include_grain: bool, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_for_par(names, include_grain, &SerialItemsPar, alloc)
}

/// Runs independent encoder tasks, joining before returning. Each slot must be passed to
/// `run` exactly once. Tasks arrive heaviest first and may complete in any order.
///
/// The names solver's `task::Par::map` also allows thread-local captures at its audited call
/// sites. This seam gives workers only `Send` tasks and `Sync` captures.
pub trait ItemsPar {
    fn for_each<T: Send>(&self, tasks: &mut [T], run: impl Fn(&mut T) + Sync);
}

pub struct SerialItemsPar;

impl ItemsPar for SerialItemsPar {
    fn for_each<T: Send>(&self, tasks: &mut [T], run: impl Fn(&mut T) + Sync) {
        tasks.iter_mut().for_each(run);
    }
}

/// Parallel row preparation with the crate's own names for the bucket index.
pub fn encode_for_par<'b>(
    names: &CrateNames<'_>,
    include_grain: bool,
    par: &impl ItemsPar,
    alloc: Alloc<'b>,
) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_with_par(names, &buckets::OwnNames(names), include_grain, par, alloc)
}

/// Parallel row preparation with caller-supplied names for the bucket index.
pub fn encode_with_par<'b, H: buckets::HeadNames>(
    names: &CrateNames<'_>,
    heads: &H,
    include_grain: bool,
    par: &impl ItemsPar,
    alloc: Alloc<'b>,
) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_with_effects_par(names, heads, include_grain, None, par, alloc)
}

/// [`encode`], its bucket index resolved by `heads`: the names every impl header's trait path
/// and self type are walked through when the record is written (the whole graph's `Names`, or
/// the crate's own with its dependencies' records). The record's bytes are a function of the
/// solve's answers AND of what `heads` answers for the crate's impl headers: a key or read
/// list the record is kept under must cover the names `heads` reads (rule 21).
pub fn encode_with<'n, 'b, H: buckets::HeadNames>(names: &'n CrateNames<'_>, heads: &H, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_with_opts(names, heads, true, alloc)
}

pub fn encode_with_opts<'n, 'b, H: buckets::HeadNames>(names: &'n CrateNames<'_>, heads: &H, include_grain: bool, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_with_effects(names, heads, include_grain, None, alloc)
}

/// [`encode_with_opts`], optionally supplying precomputed sorted `(def, MacroEffect)` pairs (D189,
/// e.g. resolved against dependency `DepRecord`s). When `None`, effects are computed from `names`
/// alone (conservative `ANY` for cross-crate `$crate` calls).
pub fn encode_with_effects<'n, 'b, H: buckets::HeadNames>(
    names: &'n CrateNames<'_>,
    heads: &H,
    include_grain: bool,
    effects: Option<&[(ItemKey, blaze_zir::nested::MacroEffect)]>,
    alloc: Alloc<'b>,
) -> Result<RecordBytes<'b>, ItemsRecordError> {
    encode_with_effects_par(names, heads, include_grain, effects, &SerialItemsPar, alloc)
}

fn encode_with_effects_par<'b, H: buckets::HeadNames>(
    names: &CrateNames<'_>,
    heads: &H,
    include_grain: bool,
    effects: Option<&[(ItemKey, blaze_zir::nested::MacroEffect)]>,
    par: &impl ItemsPar,
    alloc: Alloc<'b>,
) -> Result<RecordBytes<'b>, ItemsRecordError> {
    with alloc = alloc {
        encode_in(names, heads, include_grain, effects, par)
    }
}

struct ItemWork<'n> {
    it: &'n crate::task::ItemText<'n>,
    at: At,
    whole: &'n str,
    detail: ItemDetail,
    module: u32,
    foreign: Option<ForeignBlock<'n>>,
    flags: u8,
    lifetimes: Option<Result<u16, ItemsRecordError>>,
}

impl ItemWork<'_> {
    fn prepare(
        &mut self,
        files: &[sans_io::SansIoFileIndex],
        intervals: &[(usize, usize)],
        edition: Edition,
        _rescan: bool,
    ) {
        if self.flags & SANS_IO == 0 {
            if let At::File(file) = self.at {
                if let Some(index) = files.get(idx(file)).filter(|index| index.mentions_sans_io()) {
                    let text = self.whole;
                    let enclosing = || {
                        let Some((offset, _)) = span_in(text, self.it.text) else { return false };
                        #[cfg(test)]
                        if _rescan {
                            return enclosing_block_has_sans_io(text, idx(offset));
                        }
                        index.contains(intervals, idx(offset))
                    };
                    if (file != 0 && index.leading) || enclosing() {
                        self.flags |= SANS_IO;
                    }
                }
            }
        }
        self.lifetimes = Some(lifetimes_field(self.it.key, self.detail, self.it.text, edition));
    }
}

fn sorted_keys<'b>(keys: impl ExactSizeIterator<Item = ItemKey>) -> Guarded<'b, Vec<ItemKey>> using alloc: Alloc<'b> {
    let mut sorted = guard(Vec::with_capacity(keys.len()), alloc);
    sorted.0.extend_from_iter(keys);
    sorted.0.sort_unstable();
    sorted
}

fn encode_in<'n, 'b, H: buckets::HeadNames>(
    names: &'n CrateNames<'_>,
    heads: &H,
    include_grain: bool,
    effects: Option<&[(ItemKey, blaze_zir::nested::MacroEffect)]>,
    par: &impl ItemsPar,
) -> Result<RecordBytes<'b>, ItemsRecordError> using alloc: Alloc<'b> {
    let tables = &names.tables;
    let put_key_tail = |out: &mut RecordBytes<'_>, key: ItemKey| -> Result<(), ItemsRecordError> {
        if key.crate_prefix() != names.key.prefix() {
            return Err(ItemsRecordError::NoOutline { item: key });
        }
        out.extend_from_slice(&key.0.0[8..]);
        Ok(())
    };
    if names.files.len() >= idx(EXPANSION) {
        return Err(ItemsRecordError::TooBig { what: "a crate's files" });
    }
    let made_calls = names.expansions.values().filter(|e| e.made.is_some()).count();
    let mut calls = guard(Vec::with_capacity(made_calls), alloc);
    calls.0.extend_from_iter(names.expansions.iter().filter_map(|(k, e)| e.made.map(|m| (*k, m))));
    calls.0.sort_unstable_by_key(|c| c.0);
    let calls = calls.0.as_slice();
    if calls.len() >= idx(EXPANSION) {
        return Err(ItemsRecordError::TooBig { what: "a crate's expansions" });
    }

    // The impls, read from their headers and sorted by what the index files them by.
    let mut impls = guard(Vec::<ImplOut<'n>>::with_capacity(tables.impls.len()), alloc);
    for i in tables.impls.iter() {
        impls.0.push(impl_out(heads, names.key, names.edition, i, alloc)?);
    }
    // Each refused derive's gap (D193 point 5): a row, so the questions it would have answered
    // find it and answer "unknown", never "no impl".
    each_refused_impl_row(names, &mut |row| impls.0.push(refused_impl_out(row)));
    // The impl or refused call key breaks ties, so sorting needs no heap scratch.
    impls.0.sort_unstable_by(|a, b| (a.trait_path.as_bytes(), a.module, a.key).cmp(&(b.trait_path.as_bytes(), b.module, b.key)));
    #[cfg(test)]
    if plant::is(plant::Plant::DropImpl) && !impls.0.is_empty() {
        impls.0.remove_shift(0);
    }
    let impls = impls.0.as_slice();

    // The modules: those `Names::modules` lists (walked, then made), and any other key a row
    // names as a module (a parent, an item's home), unlisted.
    let modules_cap = names
        .tree
        .modules
        .len()
        .saturating_mul(2)
        .saturating_add(names.made.len().saturating_mul(2))
        .saturating_add(tables.texts.len())
        .saturating_add(tables.macros.len())
        .saturating_add(impls.len());
    let mut modules = guard(Vec::with_capacity(modules_cap), alloc);
    for m in names.tree.modules.iter() {
        modules.0.push(m.key);
        if let Some(p) = m.parent {
            let parent = names.tree.modules.get(p).ok_or(ItemsRecordError::NotListed { module: m.key })?;
            modules.0.push(parent.key);
        }
    }
    for (k, m) in names.made.iter() {
        modules.0.push(*k);
        modules.0.extend_from_iter(m.info.parent);
    }
    modules.0.extend_from_iter(tables.texts.values().map(|t| t.0.module));
    modules.0.extend_from_iter(tables.macros.values().map(|m| m.module));
    modules.0.extend_from_iter(impls.iter().map(|i| i.module));
    modules.0.sort_unstable();
    dedup_sorted(&mut modules.0);
    let modules = modules.0.as_slice();
    let module_at = |m: ItemKey| -> Result<u32, ItemsRecordError> {
        let i = modules.binary_search(&m).map_err(|_| ItemsRecordError::NotListed { module: m })?;
        u32_of(i, "module index")
    };
    u32_of(modules.len(), "a crate's modules")?;

    // Collect and sort all remaining table keys up front so `Strings` can pre-intern every string
    // in exact deterministic first-use order and materialize `strings.bytes` once at its exact
    // deduplicated byte length before any row buffer sits above it on the bump allocator.
    let items = sorted_keys(tables.texts.keys().copied());
    let items = items.0.as_slice();
    let owners = sorted_keys(tables.members.keys().copied());
    let owners = owners.0.as_slice();
    let total_members = tables.members.values().try_fold(0usize, |n, list| n.checked_add(list.len()))
        .ok_or(ItemsRecordError::TooBig { what: "members" })?;
    u32_of(total_members, "members")?;
    let mut langs = guard(Vec::with_capacity(tables.langs.len()), alloc);
    langs.0.extend_from_iter(tables.langs.iter().map(|l| (l.name, l.key)));
    langs.0.sort_unstable_by(|a, b| (a.0.as_bytes(), a.1).cmp(&(b.0.as_bytes(), b.1)));
    dedup_sorted(&mut langs.0);
    let langs = langs.0.as_slice();
    let macros = sorted_keys(tables.macros.keys().copied());
    let macros = macros.0.as_slice();
    let atoms = names.cfg.atoms();

    let mut strings: Strings<'b, 'n> = Strings::new(alloc);
    for f in names.files.iter() {
        strings.plan(f.package.as_str())?;
        strings.plan(f.shown)?;
    }
    for m in modules.iter() {
        if let Some(p) = names.path_of(*m) {
            strings.plan(p)?;
        }
    }
    for i in impls.iter() {
        strings.plan(i.trait_path)?;
        strings.plan(i.self_path)?;
    }
    let mut foreign_items = guard(Vec::new(), alloc);
    {
        let mut foreign_blocks = HashMap::new_in(alloc);
        for (row, key) in items.iter().enumerate() {
            let (it, at) = tables.texts.get(key).ok_or(ItemsRecordError::NoOutline { item: *key })?;
            let foreign = foreign_block_with(names, *at, it.item, *key, Some(&mut foreign_blocks))?;
            if let Some(n) = it.name {
                strings.plan(n)?;
            }
            if let Some(fact) = foreign {
                strings.plan(fact.0)?;
                foreign_items.0.push((row, fact));
            }
        }
    }
    #[cfg(test)]
    let mut plan_cut = plant::is(plant::Plant::ShortMembers);
    for owner in owners.iter() {
        let Some(list) = tables.members.get(owner) else { continue };
        let list = list.as_slice();
        #[cfg(test)]
        let list = if plan_cut && !list.is_empty() {
            plan_cut = false;
            &list[..list.len() - 1]
        } else {
            list
        };
        for m in list.iter() {
            if let Some(n) = m.name {
                strings.plan(n)?;
            }
        }
    }
    for (name, _) in langs.iter() {
        strings.plan(*name)?;
    }
    for key in macros.iter() {
        if let Some(m) = tables.macros.get(key) {
            strings.plan(m.name)?;
            match m.body {
                MacroBody::BuiltinFn(name) => strings.plan(name)?,
                MacroBody::Proc { helpers, .. } | MacroBody::BuiltinDerive { helpers } => strings.plan(helpers)?,
                MacroBody::Rules(_) | MacroBody::Macro2 { .. } | MacroBody::BuiltinOther(_) => {}
            }
        }
    }
    for (name, value) in atoms.iter() {
        strings.plan(*name)?;
        if let Some(v) = value {
            strings.plan(*v)?;
        }
    }
    strings.plan(names.name)?;
    let inventory = names.code_inventory(alloc);
    let code_len = if let Ok(code) = &inventory {
        strings.plan(code.prelude)?;
        for &(name, _) in code.deps.iter() {
            strings.plan(name)?;
        }
        for &(name, alias) in code.aliases.iter() {
            strings.plan(name)?;
            strings.plan(alias)?;
        }
        inventory_len(code.deps.len(), code.aliases.len(), code.expansions.len())
            .ok_or(ItemsRecordError::TooBig { what: "code inventory" })?
    } else {
        0
    };
    strings.materialize();

    // Files, by index; expansions that made a text, by call key. A file row keeps its
    // surface digest and paths. Its whole digest and length are supplied by FileItems when
    // a reader asks for the file.
    let mut file_rows = RecordBytes::with_capacity_in(aligned_len(names.files.len().saturating_mul(FILE_ROW))?, alloc);
    for f in names.files.iter() {
        let (path, shown) = (strings.put(f.package.as_str())?, strings.put(f.shown)?);
        file_rows.extend_from_slice(&f.outline.surface().0);
        for n in [path.0, path.1, shown.0, shown.1] {
            put32(&mut file_rows, n);
        }
    }
    let mut expansion_rows = RecordBytes::with_capacity_in(aligned_len(calls.len().saturating_mul(EXPANSION_ROW))?, alloc);
    for (call, made) in calls.iter() {
        expansion_rows.extend_from_slice(&call.0.0);
        expansion_rows.extend_from_slice(&made.id.0);
        put32(&mut expansion_rows, u32_of(made.text.len(), "an expansion's text")?);
        put32(&mut expansion_rows, 0);
    }
    // A text's code in a row and its bytes, when the record has a row for it.
    let text_of = |at: At| -> Option<(u32, &'n str)> {
        match at {
            At::File(i) => usize::try_from(i).ok().and_then(|idx| names.files.get(idx)).map(|f| (i, f.text)),
            At::Expansion(call) => calls
                .binary_search_by_key(&call, |c| c.0)
                .ok()
                .and_then(|i| Some((EXPANSION | u32::try_from(i).ok()?, calls.get(i)?.1.text))),
        }
    };
    // Where `part` is: its text's code, start and length; all `NONE`/0 when it is in no text
    // the record has a row for (a reader is refused by name: `NoPlace`).
    let place = |at: Option<At>, part: &str| -> (u32, u32, u32) {
        match at {
            Some(At::File(file)) => (file, 0, 0),
            Some(At::Expansion(_)) | None => at.and_then(text_of).and_then(|(code, base)| span_in(base, part).map(|(start, len)| (code, start, len))).unwrap_or((NONE, 0, 0)),
        }
    };

    let mut intervals = guard(Vec::new(), alloc);
    let sans_io_files = sans_io::file_indexes(names, &mut intervals.0);
    let sans_io_files = sans_io_files.0.as_slice();
    let intervals = intervals.0.as_slice();
    let module_sans_io = sans_io::ModuleSansIoCache::new(names, modules, sans_io_files, intervals);

    let mut module_rows = RecordBytes::with_capacity_in(aligned_len(modules.len().saturating_mul(MODULE_ROW))?, alloc);
    for (ordinal, m) in modules.iter().enumerate() {
        let walked = names.tree.by_key.get(m)
            .map(|i| names.tree.modules.get(*i).ok_or(ItemsRecordError::NotListed { module: *m }))
            .transpose()?;
        let made = names.made.get(m);
        let parent = match (walked, made) {
            (Some(w), _) => w.parent
                .map(|p| names.tree.modules.get(p).map(|parent| parent.key).ok_or(ItemsRecordError::NotListed { module: *m }))
                .transpose()?,
            (None, Some(made)) => made.info.parent,
            (None, None) => None,
        };
        let parent = match parent {
            Some(p) => module_at(p)?,
            None => NONE,
        };
        let mut flags = 0;
        if walked.is_some() || made.is_some() {
            flags |= LISTED;
        }
        if let (None, Some(module)) = (walked, made) {
            flags |= MADE;
            if module.origin.is_block() {
                flags |= MOD_ANON_BLOCK;
            }
        }
        if module_sans_io.contains(ordinal) {
            flags |= MOD_SANS_IO;
        }
        let path = match names.path_of(*m) {
            Some(p) => {
                flags |= HAS_PATH;
                strings.put(p)?
            }
            None => (0, 0),
        };
        module_rows.extend_from_slice(&m.0.0);
        for n in [parent, path.0, path.1, flags] {
            put32(&mut module_rows, n);
        }
    }

    // The impl rows (columnar, single-allocation SoA buffer), and each impl's row by its key.
    let has_trait_roots = impls.iter().any(|i| i.trait_root.is_some());
    let has_self_roots = impls.iter().any(|i| i.self_root.is_some());
    let col_scratch_cap = if has_trait_roots || has_self_roots {
        cols::id_col_bound(impls.len())
    } else {
        cols::int_col_bound(impls.len())
    }
    .max(cols::int_col_bound(tables.texts.len()))
    .max(cols::int_col_bound(total_members));
    let mut col_scratch = guard(Vec::with_capacity(col_scratch_cap), alloc);
    let impl_rows_cap = if impls.is_empty() {
        0
    } else {
        let id_cols = usize::from(has_trait_roots).saturating_add(usize::from(has_self_roots));
        aligned_len((9 * 4usize)
            .saturating_add(impls.len().saturating_mul(KEY_TAIL))
            .saturating_add(cols::int_col_bound(impls.len()).saturating_mul(7))
            .saturating_add(cols::id_col_bound(impls.len()).saturating_mul(id_cols))
        )?
    };
    let mut impl_rows = RecordBytes::with_capacity_in(impl_rows_cap, alloc);
    let mut impl_row_of = guard(Map::with_capacity(impls.len()), alloc);
    if !impls.is_empty() {
        let dir_at = impl_rows.len();
        for _ in 0..9 {
            put32(&mut impl_rows, 0);
        }
        let mut buf = guard(Soa::<cols::ImplCol>::with_capacity(impls.len()), alloc);
        for (at, i) in impls.iter().enumerate() {
            impl_row_of.0.insert(i.key, u32_of(at, "a crate's impls")?);
            let (trait_path, self_path) = (strings.put(i.trait_path)?, strings.put(i.self_path)?);
            let (head, arity) = i.head.byte();
            let roots = (if i.trait_root.is_some() { ROOT_TRAIT } else { 0 }) | (if i.self_root.is_some() { ROOT_SELF } else { 0 });
            put_key_tail(&mut impl_rows, i.key)?;
            buf.0.push((
                u64::from(module_at(i.module)?),
                u64::from(trait_path.0),
                u64::from(trait_path.1),
                u64::from(self_path.0),
                u64::from(self_path.1),
                u64::from(i.flags) | (u64::from(head) << 32) | (u64::from(i.marks) << 40) | (u64::from(arity) << 48),
                u64::from(roots),
                i.trait_root.map_or([0; 32], |k| k.0.0),
                i.self_root.map_or([0; 32], |k| k.0.0),
            ));
        }
        let (modules, trait_ats, trait_lens, self_ats, self_lens, metas, roots, trait_roots, self_roots) = buf.0.columns();
        let l0 = cols::encode_opt_u64(modules, 0, "impl modules", &mut col_scratch.0, &mut impl_rows)?;
        let l1 = cols::encode_opt_u64(trait_ats, 0, "impl trait paths", &mut col_scratch.0, &mut impl_rows)?;
        let l2 = cols::encode_opt_u64(trait_lens, 0, "impl trait lengths", &mut col_scratch.0, &mut impl_rows)?;
        let l3 = cols::encode_opt_u64(self_ats, 0, "impl self paths", &mut col_scratch.0, &mut impl_rows)?;
        let l4 = cols::encode_opt_u64(self_lens, 0, "impl self lengths", &mut col_scratch.0, &mut impl_rows)?;
        let l5 = cols::encode_opt_u64(metas, 0, "impl meta", &mut col_scratch.0, &mut impl_rows)?;
        let l6 = cols::encode_opt_u64(roots, 0, "impl roots", &mut col_scratch.0, &mut impl_rows)?;
        let l7 = cols::encode_opt_id(trait_roots, "impl trait roots", &mut col_scratch.0, &mut impl_rows)?;
        let l8 = cols::encode_opt_id(self_roots, "impl self roots", &mut col_scratch.0, &mut impl_rows)?;
        cols::patch_dir(&mut impl_rows, dir_at, [l0, l1, l2, l3, l4, l5, l6, l7, l8])?;
    }

    // The items, by key (columnar, single-allocation SoA buffer).
    let item_rows_cap = if items.is_empty() {
        0
    } else {
        let csr_bytes = if names.files.is_empty() {
            0
        } else {
            names.files.len().saturating_add(1).saturating_add(items.len()).saturating_mul(4)
        };
        aligned_len((13 * 4usize)
            .saturating_add(items.len().saturating_mul(KEY_TAIL))
            .saturating_add(cols::int_col_bound(items.len()).saturating_mul(12))
            .saturating_add(csr_bytes)
        )?
    };
    let mut item_rows = RecordBytes::with_capacity_in(item_rows_cap, alloc);
    let mut expansion_items = 0usize;
    if !items.is_empty() {
        let dir_at = item_rows.len();
        for _ in 0..13 {
            put32(&mut item_rows, 0);
        }
        let mut buf = guard(Soa::<cols::ItemCol>::with_capacity(items.len()), alloc);
        let mut file_counts = guard(Vec::from_elem(0u32, names.files.len()), alloc);
        const CHUNK: usize = 64;
        const WAVE: usize = CHUNK * 64;
        let mut work = guard(Vec::with_capacity(WAVE.min(items.len())), alloc);
        let mut foreign_items = foreign_items.0.as_slice().iter().peekable();
        let edition = names.edition;
        #[cfg(test)]
        let rescan = plant::is(plant::Plant::RescanSansIo);
        #[cfg(not(test))]
        let rescan = false;
        for (wave, keys) in items.chunks(WAVE).enumerate() {
            work.0.clear();
            for (within_wave, key) in keys.iter().enumerate() {
                let ordinal = wave * WAVE + within_wave;
                let (it, at) = tables.texts.get(key).ok_or(ItemsRecordError::NoOutline { item: *key })?;
                let (whole, outline) = names.outline_at(*at).ok_or(ItemsRecordError::NoOutline { item: *key })?;
                let entry = outline.items().get(it.item.at()).ok_or(ItemsRecordError::NoOutline { item: *key })?;
                let module = module_at(it.module)?;
                let mut flags = 0;
                if body_holds_items(entry.detail) {
                    flags |= BODY_HOLDS_ITEMS;
                }
                if tables.ctors.contains_key(key) {
                    flags |= CTOR_OR_WRITTEN_BY;
                }
                if module_sans_io.contains(idx(module)) {
                    flags |= SANS_IO;
                }
                let foreign = if foreign_items.peek().map_or(false, |&&(row, _)| row == ordinal) {
                    foreign_items.next().map(|&(_, fact)| fact)
                } else {
                    None
                };
                if entry.detail.kind() == ItemKind::Function && foreign.is_none() {
                    let linkage = linkage_flags(whole, outline, entry, names.key, &names.cfg)?;
                    flags |= linkage & (EXPORT_NO_MANGLE | EXPORT_NAME);
                }
                work.0.push(ItemWork {
                    it,
                    at: *at,
                    whole,
                    detail: entry.detail,
                    module,
                    foreign,
                    flags,
                    lifetimes: None,
                });
            }
            {
                let rows = work.0.as_mut_slice();
                let mut chunks = guard(Vec::with_capacity(rows.chunks(CHUNK).len()), alloc);
                for rows in rows.chunks_mut(CHUNK) {
                    let weight = rows.iter().map(|row| row.it.text.len()).fold(0usize, usize::saturating_add);
                    chunks.0.push((core::cmp::Reverse(weight), rows));
                }
                chunks.0.sort_unstable_by_key(|(weight, _)| *weight);
                par.for_each(chunks.0.as_mut_slice(), |(_, rows)| {
                    for row in rows.iter_mut() {
                        row.prepare(sans_io_files, intervals, edition, rescan);
                    }
                });
            }
            // Task order never changes row ordinals or string first-use order.
            for (key, row) in keys.iter().zip(work.0.as_mut_slice()) {
            let it = row.it;
            let at = row.at;
            let detail = row.detail;
            if matches!(at, At::Expansion(_)) {
                expansion_items = expansion_items.saturating_add(1);
            }
            let (code, start, len) = place(Some(at), it.text);
            if code < EXPANSION {
                if let Some(slot) = usize::try_from(code).ok().and_then(|i| file_counts.0.get_mut(i)) {
                    *slot = slot.checked_add(1).ok_or(ItemsRecordError::TooBig { what: "a file's items" })?;
                }
            }
            let mut flags = row.flags;
            let name = match it.name {
                Some(n) => {
                    flags |= NAMED;
                    strings.put(n)?
                }
                None => (0, 0),
            };
            let abi = match row.foreign {
                Some((abi, wasm_import)) => {
                    flags |= FOREIGN;
                    if wasm_import {
                        flags |= WASM_IMPORT;
                    }
                    strings.put(abi)?
                }
                None => (0, 0),
            };
            // The header's place in the same text; `NONE` for no impl (or a header out of it).
            let header = match (it.impl_header, at) {
                (Some(_), At::File(_)) => (0, 0),
                (Some(h), At::Expansion(_)) if code != NONE => span_in(row.whole, h).unwrap_or((NONE, 0)),
                (Some(_), At::Expansion(_)) | (None, _) => (NONE, 0),
            };
            let name_len = u16::try_from(name.1).map_err(|_| ItemsRecordError::TooBig { what: "an item's name" })?;
            let Some(lifetimes) = row.lifetimes.take() else {
                return Err(ItemsRecordError::NoOutline { item: *key });
            };
            let lifetimes = lifetimes?;
            put_key_tail(&mut item_rows, *key)?;
            buf.0.push((
                u64::from(row.module),
                u64::from(code),
                u64::from(it.item.0),
                u64::from(name.0),
                u64::from(name_len)
                    | (u64::from(detail.kind().byte()) << 16)
                    | (u64::from(flags) << 24)
                    | (u64::from(lifetimes) << 32),
                u64::from(start),
                u64::from(len),
                u64::from(header.0),
                u64::from(header.1),
                u64::from(impl_row_of.0.get(key).copied().unwrap_or(NONE)),
                u64::from(abi.0),
                u64::from(abi.1),
            ));
            }
        }
        let (modules, codes, outlines, name_ats, metas, starts, lens, header_starts, header_lens, impl_rows, abi_ats, abi_lens) = buf.0.columns();
        let l0 = cols::encode_opt_u64(modules, 0, "item modules", &mut col_scratch.0, &mut item_rows)?;
        let l1 = cols::encode_opt_u64(codes, 0, "item text codes", &mut col_scratch.0, &mut item_rows)?;
        let l2 = cols::encode_opt_u64(outlines, 0, "item outlines", &mut col_scratch.0, &mut item_rows)?;
        let l3 = cols::encode_opt_u64(name_ats, 0, "item name offsets", &mut col_scratch.0, &mut item_rows)?;
        let l4 = cols::encode_opt_u64(metas, 0, "item meta", &mut col_scratch.0, &mut item_rows)?;
        let l5 = cols::encode_opt_u64(starts, 0, "item text starts", &mut col_scratch.0, &mut item_rows)?;
        let l6 = cols::encode_opt_u64(lens, 0, "item text lengths", &mut col_scratch.0, &mut item_rows)?;
        let l7 = cols::encode_opt_u64(header_starts, u64::from(NONE), "item header starts", &mut col_scratch.0, &mut item_rows)?;
        let l8 = cols::encode_opt_u64(header_lens, 0, "item header lengths", &mut col_scratch.0, &mut item_rows)?;
        let l9 = cols::encode_opt_u64(impl_rows, u64::from(NONE), "item impl rows", &mut col_scratch.0, &mut item_rows)?;
        let l10 = cols::encode_opt_u64(abi_ats, 0, "item ABI offsets", &mut col_scratch.0, &mut item_rows)?;
        let l11 = cols::encode_opt_u64(abi_lens, 0, "item ABI lengths", &mut col_scratch.0, &mut item_rows)?;
        let l12 = if !names.files.is_empty() {
            let mut offsets = guard(Vec::with_capacity(names.files.len().saturating_add(1)), alloc);
            let mut total = 0u32;
            offsets.0.push(0);
            for &count in file_counts.0.iter() {
                total = total.checked_add(count).ok_or(ItemsRecordError::TooBig { what: "item file index" })?;
                offsets.0.push(total);
            }
            let total_usize = usize::try_from(total).map_err(|_| ItemsRecordError::TooBig { what: "item file index" })?;
            let mut cursors = guard(Vec::with_capacity(names.files.len()), alloc);
            if let Some(prefix) = offsets.0.get(..names.files.len()) {
                cursors.0.extend_from_slice(prefix);
            }
            let mut indices = guard(Vec::from_elem(0u32, total_usize), alloc);
            for (idx, &code_u64) in codes.iter().enumerate() {
                let Ok(code) = u32::try_from(code_u64) else { continue };
                if code >= EXPANSION {
                    continue;
                }
                let Ok(file_idx) = usize::try_from(code) else { continue };
                let Some(cursor) = cursors.0.get_mut(file_idx) else { continue };
                let Ok(pos) = usize::try_from(*cursor) else { continue };
                let Some(dst) = indices.0.get_mut(pos) else { continue };
                *dst = u32_of(idx, "item file index row")?;
                *cursor = cursor.saturating_add(1);
            }
            let start_len = item_rows.len();
            for &off in offsets.0.iter() {
                put32(&mut item_rows, off);
            }
            for &row_idx in indices.0.iter() {
                put32(&mut item_rows, row_idx);
            }
            u32_of(item_rows.len().saturating_sub(start_len), "item file index")?
        } else {
            0
        };
        cols::patch_dir(&mut item_rows, dir_at, [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12])?;
    }

    // Each trait's and impl's members, in declaration order (columnar, single-allocation SoA buffer).
    let mut owner_rows = RecordBytes::with_capacity_in(aligned_len(owners.len().saturating_mul(OWNER_ROW))?, alloc);
    let member_rows_cap = if total_members == 0 {
        0
    } else {
        aligned_len((6 * 4usize)
            .saturating_add(total_members.saturating_mul(KEY_TAIL))
            .saturating_add(cols::int_col_bound(total_members).saturating_mul(6))
        )?
    };
    let mut member_rows = RecordBytes::with_capacity_in(member_rows_cap, alloc);
    let member_dir_at = member_rows.len();
    if total_members > 0 {
        for _ in 0..6 {
            put32(&mut member_rows, 0);
        }
    }
    let mut members = 0usize;
    // Each named member's key, its owner's row and its own row: the member owners section
    // ([`owners`]), written after everything else.
    let mut owned = guard(Vec::with_capacity(total_members), alloc);
    let mut member_buf = guard(Soa::<cols::MemberCol>::with_capacity(total_members), alloc);
    #[cfg(test)]
    let mut cut = plant::is(plant::Plant::ShortMembers);
    for (owner_idx, owner) in owners.iter().enumerate() {
        let list = tables.members.get(owner).ok_or(ItemsRecordError::NoOutline { item: *owner })?.as_slice();
        #[cfg(test)]
        let list = if cut && !list.is_empty() {
            cut = false;
            &list[..list.len() - 1]
        } else {
            list
        };
        let owner_at = tables.texts.get(owner).map(|t| t.1);
        owner_rows.extend_from_slice(&owner.0.0);
        put32(&mut owner_rows, u32_of(members, "a crate's members")?);
        put32(&mut owner_rows, u32_of(list.len(), "an owner's members")?);
        let owner_row = u32_of(owner_idx, "a crate's owners")?;
        for m in list.iter() {
            let at = match m.written_by {
                Some(call) => Some(At::Expansion(call)),
                None => owner_at,
            };
            let (code, start, len) = place(at, m.text);
            let (name, mut flags) = match m.name {
                Some(n) => (strings.put(n)?, NAMED),
                None => ((0, 0), 0),
            };
            if body_holds_items(m.detail) {
                flags |= BODY_HOLDS_ITEMS;
            }
            if m.written_by.is_some() {
                flags |= CTOR_OR_WRITTEN_BY;
            }
            let name_len = u16::try_from(name.1).map_err(|_| ItemsRecordError::TooBig { what: "a member's name" })?;
            let lifetimes = lifetimes_field(m.key, m.detail, m.text, names.edition)?;
            put_key_tail(&mut member_rows, m.key)?;
            member_buf.0.push((
                u64::from(code),
                u64::from(m.item.0),
                u64::from(name.0),
                u64::from(name_len)
                    | (u64::from(m.detail.kind().byte()) << 16)
                    | (u64::from(flags) << 24)
                    | (u64::from(lifetimes) << 32),
                u64::from(start),
                u64::from(len),
            ));
            if m.name.is_some() {
                owned.0.push((m.key, owner_row, u32_of(members, "a crate's members")?));
            }
            members += 1;
        }
    }
    if members > 0 {
        let (codes, outlines, name_ats, metas, starts, lens) = member_buf.0.columns();
        let l0 = cols::encode_opt_u64(codes, 0, "member text codes", &mut col_scratch.0, &mut member_rows)?;
        let l1 = cols::encode_opt_u64(outlines, 0, "member outlines", &mut col_scratch.0, &mut member_rows)?;
        let l2 = cols::encode_opt_u64(name_ats, 0, "member name offsets", &mut col_scratch.0, &mut member_rows)?;
        let l3 = cols::encode_opt_u64(metas, 0, "member meta", &mut col_scratch.0, &mut member_rows)?;
        let l4 = cols::encode_opt_u64(starts, 0, "member text starts", &mut col_scratch.0, &mut member_rows)?;
        let l5 = cols::encode_opt_u64(lens, 0, "member text lengths", &mut col_scratch.0, &mut member_rows)?;
        cols::patch_dir(&mut member_rows, member_dir_at, [l0, l1, l2, l3, l4, l5])?;
    } else {
        member_rows.clear();
    }
    drop(member_buf);

    // Lang items by (name, key).
    let mut lang_rows = RecordBytes::with_capacity_in(aligned_len(langs.len().saturating_mul(LANG_ROW))?, alloc);
    for (name, key) in langs.iter() {
        let name = strings.put(*name)?;
        lang_rows.extend_from_slice(&key.0.0);
        put32(&mut lang_rows, name.0);
        put32(&mut lang_rows, name.1);
    }

    // Macro definitions by key: where the body is, never its bytes, plus persisted `MacroEffect`.
    let computed_effects = if effects.is_none() && !macros.is_empty() {
        Some(crate::macro_effect::compute_crate_effects(names, None, alloc))
    } else {
        None
    };
    let effects_slice: &[(ItemKey, blaze_zir::nested::MacroEffect)] = match (effects, computed_effects.as_ref()) {
        (Some(e), _) => e,
        (None, Some(c)) => c.as_slice(),
        (None, None) => &[],
    };
    let mut macro_rows = RecordBytes::with_capacity_in(aligned_len(macros.len().saturating_mul(MACRO_ROW))?, alloc);
    for key in macros.iter() {
        let m = tables.macros.get(key).ok_or(ItemsRecordError::NoOutline { item: *key })?;
        let text = tables.texts.get(key);
        let at = text.map(|t| t.1);
        let name = strings.put(m.name)?;
        let mut flags = 0u8;
        if m.export {
            flags |= EXPORT;
        }
        if m.local_inner {
            flags |= LOCAL_INNER;
        }
        if m.dollar_crate.is_some() {
            flags |= HAS_DOLLAR_CRATE;
        }
        // (text code, body start, body length), (second start or string, its length), kind, sub.
        let (body, second, kind, sub) = match m.body {
            MacroBody::Rules(body) => (place(at, body), (0, 0), BODY_RULES, 0),
            MacroBody::Macro2 { params: None, body } => (place(at, body), (0, 0), BODY_MACRO2, 0),
            MacroBody::Macro2 { params: Some(p), body } => {
                flags |= HAS_PARAMS;
                let (body_at, params_at) = (place(at, body), place(at, p));
                // Both parts are in the item's one text, or the row has no place at all.
                if body_at.0 != NONE && params_at.0 == body_at.0 {
                    (body_at, (params_at.1, params_at.2), BODY_MACRO2, 0)
                } else {
                    ((NONE, 0, 0), (0, 0), BODY_MACRO2, 0)
                }
            }
            MacroBody::BuiltinFn(name) => ((NONE, 0, 0), strings.put(name)?, BODY_BUILTIN_FN, 0),
            MacroBody::BuiltinOther(shape) => ((NONE, 0, 0), (0, 0), BODY_BUILTIN_OTHER, shape.byte()),
            MacroBody::Proc { kind, helpers } => ((NONE, 0, 0), strings.put(helpers)?, BODY_PROC, kind.byte()),
            MacroBody::BuiltinDerive { helpers } => ((NONE, 0, 0), strings.put(helpers)?, BODY_BUILTIN_DERIVE, 0),
        };
        let effect = effects_slice
            .binary_search_by_key(key, |e| e.0)
            .ok()
            .and_then(|ix| effects_slice.get(ix))
            .map_or(blaze_zir::nested::MacroEffect::ANY, |e| e.1);
        let effect_byte = crate::macro_effect::encode_effect(effect);
        macro_rows.extend_from_slice(&key.0.0);
        for n in [module_at(m.module)?, name.0, name.1, body.0, body.1, body.2, second.0, second.1] {
            put32(&mut macro_rows, n);
        }
        macro_rows.extend_from_slice(&[kind, flags, sub, effect_byte]);
        let outline = match text {
            Some((it, At::File(_))) => it.item.0,
            Some((_, At::Expansion(_))) | None => 0,
        };
        put32(&mut macro_rows, outline);
        macro_rows.extend_from_slice(&m.dollar_crate.map_or([0u8; 32], |k| k.0.0));
    }

    // The cfg atoms, in `Cfg::atoms`' own (sorted) order.
    let mut atom_rows = RecordBytes::with_capacity_in(aligned_len(atoms.len().saturating_mul(ATOM_ROW))?, alloc);
    for (name, value) in atoms.iter() {
        let name = strings.put(*name)?;
        let value = match value {
            Some(v) => strings.put(*v)?,
            None => (NONE, 0),
        };
        for n in [name.0, name.1, value.0, value.1] {
            put32(&mut atom_rows, n);
        }
    }
    let crate_name = strings.put(names.name)?;

    let counts = [names.files.len(), calls.len(), items.len(), owners.len(), members, impls.len(), langs.len(), macros.len(), modules.len(), atoms.len()];
    let mut sections = [file_rows, expansion_rows, item_rows, owner_rows, member_rows, impl_rows, lang_rows, macro_rows, module_rows, atom_rows];
    let mut offsets = [0usize; TABLES + 1];
    let mut at = HEADER.checked_add(code_len).ok_or(ItemsRecordError::TooBig { what: "code inventory" })?;
    for (i, s) in sections.iter_mut().enumerate() {
        pad(s)?;
        offsets[i] = at;
        at = at.checked_add(s.len()).ok_or(ItemsRecordError::TooBig { what: "items offsets" })?;
    }
    offsets[TABLES] = at;
    let root_is_marked = root_may_write_incoherent(names);
    let mut flags = 0;
    if names.implicit.proc_macro {
        flags |= CRATE_PROC_MACRO;
    }
    if root_is_marked {
        flags |= CRATE_INCOHERENT;
    }
    if names.proc_key.is_some() {
        flags |= CRATE_PROC_KEY;
    }
    // Pre-size `out` to cover the fixed sections, strings, AND all five appended tail sections
    // (`grain`, `owners`, `variants`, `buckets`, `values`) so `out` never reallocates on a bump
    // allocator while tail-section helpers hold temporary scratch allocations above it.
    let grain_cap = if include_grain {
        ALIGN
            .saturating_add(items.len().saturating_mul(36))
            .saturating_add(expansion_items.saturating_mul(32))
    } else {
        0
    };
    let owners_cap = ALIGN.saturating_add(owned.0.len().saturating_mul(owners::OWNED_ROW));
    let total_variants = tables.enums.values().try_fold(0usize, |n, v| n.checked_add(v.len()))
        .ok_or(ItemsRecordError::TooBig { what: "variants" })?;
    u32_of(total_variants, "variants")?;
    let variants_cap = variants::encoded_len_bound(total_variants);
    let filed_impls = impls.iter().filter(|i| matches!(i.filing, buckets::Filing::At(_))).count();
    let unfiled_impls = impls.len().saturating_sub(filed_impls);
    let buckets_cap = buckets::encoded_len_bound(filed_impls, unfiled_impls);
    let value_bytes = values::text_len(&names.values)?;
    let values_cap = values::encoded_len_bound(names.values.len(), value_bytes);
    let out_cap = at
        .saturating_add(strings.bytes.len())
        .saturating_add(grain_cap)
        .saturating_add(owners_cap)
        .saturating_add(variants_cap)
        .saturating_add(buckets_cap)
        .saturating_add(values_cap);
    if isize::try_from(out_cap).is_err() {
        return Err(ItemsRecordError::TooBig { what: "items record" });
    }
    let mut out = RecordBytes::with_capacity_in(out_cap, alloc);
    out.extend_from_slice(&MAGIC);
    put32(&mut out, VERSION);
    put32(&mut out, flags);
    put32(&mut out, u32::from(names.edition.byte()));
    for (i, n) in counts.iter().enumerate() {
        put32(&mut out, u32_of(*n, WHAT[i])?);
    }
    for n in offsets.iter() {
        put32(&mut out, u32_of(*n, "items offsets")?);
    }
    put32(&mut out, u32_of(strings.bytes.len(), "items strings")?);
    put32(&mut out, crate_name.0);
    put32(&mut out, crate_name.1);
    put32(&mut out, std_field(names.implicit.std));
    out.resize(KEYS_AT, 0);
    out.extend_from_slice(&names.key.0.0);
    out.extend_from_slice(&names.root.0.0);
    out.extend_from_slice(&names.proc_key.map_or([0u8; 32], |k| k.0.0));
    if let Ok(code) = &inventory {
        code.encode(&mut out, &mut strings)?;
    }
    for s in sections.iter() {
        out.extend_from_slice(s);
    }
    out.extend_from_slice(&strings.bytes);
    if include_grain {
        grain::append(&mut out, names, items)?;
    }
    owners::append(&mut out, owned.0.as_mut_slice())?;
    variants::append(&mut out, &tables.enums, total_variants)?;
    // In the impl table's order: row `i`'s filing at index `i`.
    let mut filings = guard(Vec::with_capacity(impls.len()), alloc);
    filings.0.extend_from_iter(impls.iter().map(|i| i.filing));
    buckets::append(&mut out, filings.0.as_slice())?;
    // The value table last: a crate with no value written as a call writes nothing here.
    values::append(&mut out, &names.values, value_bytes)?;
    Ok(out)
}

/// The impl `i` of the crate `krate` (edition `edition`) as its row is written: its header
/// read, and where the bucket index files it, resolved by `heads` ([`buckets::filing`]).
fn impl_out<'n, 'x: 'n, H: buckets::HeadNames>(heads: &H, krate: CrateItemKey, edition: Edition, i: &crate::task::ImplSrc<'x>, alloc: Alloc<'_>) -> Result<ImplOut<'n>, ItemsRecordError> {
    let header = with alloc = alloc { blaze_zir::impl_header(i.header, edition) };
    let h = match header {
        Ok(h) => h,
        // Not a quiet default: the row is marked unread (`HEADER_UNREAD`, unfiled as
        // `NotFiled::HeaderUnread`), and every reader refuses to file it from the row by that
        // mark (blaze-ladder front2/buckets.rs `file_row`: `RowMiss::HeaderUnread`; borrow lowering
        // `ProjectionUnbound::ImplHeaderUnread`), reading the header text again where the parse
        // error is named. The record keeps no error text: the header's text is its input.
        Err(_) => {
            return Ok(ImplOut {
                key: i.key,
                module: i.module,
                trait_path: "",
                self_path: "",
                flags: 0,
                head: SelfHead::Other,
                marks: HEADER_UNREAD,
                filing: buckets::Filing::Not(buckets::NotFiled::HeaderUnread),
                trait_root: None,
                self_root: None,
            });
        }
    };
    let (head, self_path) = self_head(h.self_ty, h.params.as_slice());
    let split = h.trait_.map(path_and_bare);
    let (trait_path, marks) = match split {
        None => ("", 0),
        Some((path, bare)) => {
            // A plain path, or one that reads as a simple path by its tokens: an expansion's
            // text writes `:: core :: clone :: Clone` (a derive's impl), which is kept as written
            // (a reader trims each segment). Measured 2026-11-16 (front2_records, 70 crates):
            // 8,774 of 28,719 impls had their trait unread here and were filed from their
            // header's text.
            if plain_path(path) || crate::task::parse_path(path, krate, alloc).is_some() {
                (path, HAS_TRAIT | if bare { BARE } else { 0 })
            } else {
                ("", HAS_TRAIT | TRAIT_UNREAD)
            }
        }
    };
    let negative = h.flags.bits() & ImplFlags::NEGATIVE.bits() != 0;
    // token-mark-2 R2: a path an expansion wrote with another crate's root keeps it; the row's
    // text alone would read `crate` as this crate.
    let trait_root = match split {
        Some((path, _)) => root_of_path(i.marks, path, krate, i.key)?,
        None => None,
    };
    let self_root = match self_path {
        Some(p) => root_of_path(i.marks, p, krate, i.key)?,
        None => None,
    };
    let filing = buckets::filing(heads, krate, i.module, h.trait_, negative, head, self_path, trait_root, self_root, alloc)?;
    Ok(ImplOut { key: i.key, module: i.module, trait_path, self_path: self_path.unwrap_or(""), flags: h.flags.bits(), head, marks, filing, trait_root, self_root })
}

/// D193 point 5, the one home of a refused call's impl gap: each derive call of `names` that
/// the solve stored REFUSED, as the impl row of what it would have written
/// ([`ImplRow::refused_call`]: keyed by the call, its trait unread, its self type the item the
/// derive is on, read in the call's module), given to `each` in no order (a caller sorts). What
/// the items record writes ([`encode_with`]) and what a reader of the solve's values files
/// (blaze-ladder front2 `Buckets::new`), so the two file one gap (rule 30).
///
/// Only a derive: its self type is the item it is on. An attribute or function-like call
/// refused in item position may have written impls too, of no self type its call names; that
/// is a stated limit (such a call's items are already unknown to a path looked up behind it:
/// [`crate::resolve::Expansion::refused`]).
pub fn each_refused_impl_row<'n, 'x: 'n>(names: &'n CrateNames<'x>, each: &mut dyn FnMut(ImplRow<'n>)) {
    for (call, expansion) in names.expansions.iter() {
        if expansion.refused().is_none() {
            continue;
        }
        // A refused call the lowering does not know has no shape to read: not a derive.
        let Some(src) = names.tables.calls.get(call) else { continue };
        if src.kind != CallShape::Derive || src.owner.is_some() {
            continue;
        }
        let head = if src.on.is_some() { SelfHead::Path } else { SelfHead::Other };
        each(ImplRow {
            key: *call,
            module: src.module,
            trait_path: None,
            has_trait: true,
            bare: false,
            flags: ImplFlags::NONE,
            head,
            self_path: src.on,
            header_unread: false,
            trait_unread: true,
            refused_call: true,
            trait_root: None,
            self_root: None,
        });
    }
}

/// The items record's row of a refused derive's gap ([`each_refused_impl_row`]): unfiled by
/// the bucket index ([`buckets::NotFiled::RefusedCall`]), so a reader files it by its row.
fn refused_impl_out<'n>(row: ImplRow<'n>) -> ImplOut<'n> {
    ImplOut {
        key: row.key,
        module: row.module,
        trait_path: "",
        self_path: row.self_path.unwrap_or(""),
        flags: row.flags.bits(),
        head: row.head,
        marks: HAS_TRAIT | TRAIT_UNREAD | REFUSED_CALL,
        filing: buckets::Filing::Not(buckets::NotFiled::RefusedCall),
        trait_root: None,
        self_root: None,
    }
}

/// Where the bucket index files the impl `i` of crate `krate`, its header's paths resolved by
/// `heads`: the one filing [`encode_with`] writes (D189 step 4's impl-table differential reads
/// it for a body's impls, `crate::body_scope::impl_table`).
pub fn impl_filing<H: buckets::HeadNames>(heads: &H, krate: CrateItemKey, edition: Edition, i: &crate::task::ImplSrc<'_>, alloc: Alloc<'_>) -> Result<buckets::Filing, ItemsRecordError> {
    Ok(impl_out(heads, krate, edition, i, alloc)?.filing)
}

fn le32(bytes: &[u8], at: usize) -> u32 {
    let mut b = [0u8; 4];
    b.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(b)
}

fn id_at(bytes: &[u8], at: usize) -> ContentId {
    let mut k = [0u8; 32];
    k.copy_from_slice(&bytes[at..at + 32]);
    ContentId(k)
}

fn key_at(bytes: &[u8], at: usize) -> ItemKey {
    ItemKey(id_at(bytes, at))
}

/// The standard-library coherence opt-in is a property of the crate root's attributes.
pub fn root_may_write_incoherent(names: &CrateNames<'_>) -> bool {
    names.crate_root.0.features.contains(&"rustc_attrs") || names.files.first().map_or(true, |file| {
        file.outline.file_attrs().iter().any(|attr| {
            attr.range.get(file.text).map_or(false, |text| crate::task::strip_attr(text) == "rustc_coherence_is_core")
        })
    })
}

/// An absolute byte range in the current file or in the expansion's own text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TextSpan {
    pub at: At,
    pub start: u32,
    pub len: u32,
}

/// The columns that can be read without opening the file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileSurface<'a> {
    pub path: PackagePath<'a>,
    pub shown: &'a str,
    pub surface: ContentId,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileRow<'a> {
    pub path: PackagePath<'a>,
    pub shown: &'a str,
    pub id: ContentId,
    pub len: u32,
}

/// A FileItems view and the matching file text and surface from the same snapshot.
#[derive(Clone, Copy)]
pub struct CurrentFile<'a> {
    pub view: FileItemsView<'a>,
    pub text: &'a str,
    pub surface: ContentId,
}

/// The row of `rows` (`width` bytes each, sorted by the 32-byte key each begins with, one row a
/// key) whose key is `key`, by the tree's one search of rows sorted by a digest, blaze-format's
/// `rows::find_row`, which interpolates on the first eight bytes of what it compares.
///
/// An item key's first eight bytes are its crate's (blaze-id's `ItemKey`), so a crate's tables
/// share them, and interpolating on them guesses nothing: the binary search this replaced, word
/// first, tied on that word at every probe and compared the other 24 bytes each time (sixteen
/// probes among 50,000 rows, most on pages of their own; it held 285 self samples in the
/// 2026-11-18 `engine-check` stack sample). So where the first row and the last both begin
/// with `key`'s eight bytes, every row between does too (the rows are sorted), the order of the
/// rows is the order of bytes 8..32, and the search runs on those: the hash bits after the
/// crate's (byte 8's top bit, `ItemKey::INNER`, splits them in two runs, each even), a few
/// probes on about two pages. Otherwise (a key of another crate, a table of mixed prefixes) it
/// runs on all 32 bytes. Either way the row found is the row of the key, as the binary
/// search's was: the same answers (`twins::find_answers_what_the_halving_did`).
fn find_keyed(rows: &[u8], width: usize, key: &[u8; 32]) -> Option<usize> {
    let count = rows.len() / width;
    let head = &key[..8];
    let shared = count > 0 && rows[..8] == *head && rows[(count - 1) * width..(count - 1) * width + 8] == *head;
    let (key_at, sought) = if shared { (8, &key[8..]) } else { (0, &key[..]) };
    blaze_format::rows::find_row(rows, width, key_at, sought).ok()
}

/// The content domain of the FileItems producer (blaze-vfs FILE_DOMAIN). The solve's
/// `DigestedText::id` is another domain's (`resolve::file_id`), so it is not this digest.
const FILE_ITEMS_DOMAIN: &str = blaze_zir::FILE_ITEMS_DOMAIN;

/// A file text's digest in [`FILE_ITEMS_DOMAIN`], the `file` a FileItems record names. Made
/// only here, from the text it is paired with, so a digest of another domain or text cannot
/// reach `CurrentFile::from_digested`.
#[derive(Clone, Copy)]
struct FileItemsId(ContentId);

/// The solve already owns the decoded columns. Only an explicit request for the
/// public CurrentFile view needs wire bytes for such a snapshot.
#[derive(Clone, Copy)]
enum Snapshot<'a> {
    Record(CurrentFile<'a>),
    Solved { source: &'a SourceFile<'a>, digest: FileItemsId, surface: ContentId, bump: Bump<'a> },
}

type FileMemo<'a> = HashMap<u32, Result<Snapshot<'a>, ItemsRecordError>, Alloc<'a>>;

/// Borrow cached failures and box only transient refusals to keep the hot result small.
enum SnapshotError<'r, 'a> {
    MissingFile(u32),
    MissingEntry(ItemIndex),
    Cached(Ref<'r, FileMemo<'a>>, u32),
    Unavailable(Box<ItemsRecordError, Alloc<'a>>),
}

const _: () = assert!(core::mem::size_of::<SnapshotError<'static, 'static>>() <= 32);
const _: () = assert!(core::mem::size_of::<Result<ContentId, SnapshotError<'static, 'static>>>() <= 48);

impl From<SnapshotError<'_, '_>> for ItemsRecordError {
    #[cold]
    #[inline(never)]
    fn from(error: SnapshotError<'_, '_>) -> Self {
        match error {
            SnapshotError::MissingFile(index) => Self::Short { what: "a file row", at: idx(index) },
            SnapshotError::MissingEntry(index) => Self::Short { what: "an entry of the current FileItems record", at: index.at() },
            SnapshotError::Cached(files, index) => files.get(&index).and_then(|answer| answer.as_ref().err())
                .cloned().unwrap_or(Self::Short { what: "a cached file error", at: idx(index) }),
            SnapshotError::Unavailable(error) => Box::into_inner(error),
        }
    }
}

impl<'a> Snapshot<'a> {
    fn id(&self) -> ContentId {
        match self {
            Self::Record(file) => file.view.file(),
            Self::Solved { digest, .. } => digest.0,
        }
    }

    fn surface(&self) -> ContentId {
        match self {
            Self::Record(file) => file.surface,
            Self::Solved { surface, .. } => *surface,
        }
    }

    fn text(&self) -> &'a str {
        match self {
            Self::Record(file) => file.text,
            Self::Solved { source, .. } => source.text,
        }
    }

    fn outer_end(&self, item: &blaze_surface::Item) -> u32 {
        match self {
            Self::Record(file) => file.view.outer_attrs(item).end,
            Self::Solved { source, .. } => source.outline.attrs(item).iter()
                .take_while(|attr| !attr.inner).last().map_or(0, |attr| attr.range.end),
        }
    }
}

/// Outline owns its topology, spans and messages privately. Check the cuts into
/// the paired text that FileItems::write would make, in names-then-cfg order.
fn check_solved_text(source: &SourceFile<'_>) -> Result<(), blaze_surface::BuildError> {
    use blaze_surface::{AttrKind, BuildError};

    let outline = &source.outline;
    let mut bytes = 0u32;
    let mut count = |len: u32| {
        bytes = bytes.checked_add(len).ok_or(BuildError::TooLarge { table: "FileItems names" })?;
        Ok::<(), BuildError>(())
    };
    let mut item_attrs = false;
    for (at, item) in outline.items().iter().enumerate() {
        item_attrs |= item.attrs.start != item.attrs.end;
        if let Some(name) = item.name {
            if item.checked_in_file(name).and_then(|range| range.get(source.text)).is_none() {
                let index = u32::try_from(at).map_err(|_| BuildError::TooLarge { table: "FileItems items" })?;
                return Err(BuildError::PastItem { index });
            }
            count(name.len())?;
        }
    }
    let mut check_attrs = |attrs: &[blaze_surface::Attr], start: u32, base: u32| {
        for (at, attr) in attrs.iter().enumerate() {
            if matches!(attr.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
                if attr.range.checked_shifted(base).and_then(|range| range.get(source.text)).is_none() {
                    let too_large = || BuildError::TooLarge { table: "FileItems attrs" };
                    let offset = u32::try_from(at).map_err(|_| too_large())?;
                    let index = start.checked_add(offset).ok_or_else(too_large)?;
                    return Err(BuildError::BadIndex { table: "FileItems attrs", index });
                }
                count(attr.range.len())?;
            }
        }
        Ok(())
    };
    check_attrs(outline.file_attrs(), 0, 0)?;
    if !item_attrs {
        return Ok(());
    }
    for item in outline.items() {
        if item.attrs.start != item.attrs.end {
            check_attrs(outline.attrs(item), item.attrs.start, item.range.start)?;
        }
    }
    Ok(())
}

impl FileItemsId {
    fn of(text: &str) -> FileItemsId {
        FileItemsId(ContentId::of(FILE_ITEMS_DOMAIN, text.as_bytes()))
    }

    /// The digests of `texts`, in order, by blake3's many-message path: one batch for a crate's
    /// files where the loop hashed them one by one. Equal to [`FileItemsId::of`] of each.
    fn of_each<'b>(texts: &[&[u8]]) -> impl ExactSizeIterator<Item = Result<FileItemsId, ItemsRecordError>> + 'b using alloc: Alloc<'b> {
        let mut ids = GuardedVec::with_capacity_in(texts.len(), alloc);
        ids.resize(texts.len(), ContentId([0; 32]));
        let batch = ContentId::of_each(FILE_ITEMS_DOMAIN, texts, ids.as_mut_slice());
        ids.into_iter().map(move |id| batch.map(|()| FileItemsId(id))
            .map_err(|why| ItemsRecordError::Short { what: "FileItems digest slots", at: why.digests }))
    }
}

impl<'a> CurrentFile<'a> {
    pub fn from_outline(file: u32, text: &'a str, outline: &blaze_zir::file_items::Outline<'_>, alloc: Bump<'a>) -> Result<Self, ItemsRecordError> {
        Self::from_digested(file, text, FileItemsId::of(text), outline, alloc)
    }

    /// [`CurrentFile::from_outline`] with the text's digest made already (in a batch).
    fn from_digested(file: u32, text: &'a str, digest: FileItemsId, outline: &blaze_zir::file_items::Outline<'_>, alloc: Bump<'a>) -> Result<Self, ItemsRecordError> {
        let bytes = outline.to_file_items(text, digest.0, alloc.alloc()).map_err(|why| ItemsRecordError::FileItemsBuild { file, why })?;
        let view = FileItemsView::read(crate::resolve::aligned(&bytes, alloc)).map_err(|why| ItemsRecordError::FileItemsRead { file, why })?;
        Ok(Self { view, text, surface: outline.surface() })
    }

    pub fn from_text(file: u32, text: &'a str, edition: Edition, alloc: Bump<'a>) -> Result<Self, ItemsRecordError> {
        Self::from_text_with_edition(file, text, edition, None, alloc)
    }

    pub fn from_text_with_edition(file: u32, text: &'a str, edition: Edition, blaze: Option<edition::BlazeEdition>, alloc: Bump<'a>) -> Result<Self, ItemsRecordError> {
        let extensions = blaze.map_or(blaze_zir::Extensions::NONE, |blaze| {
            blaze.default_extensions().with(blaze_zir::detect_blaze_extensions(text))
        });
        let outline = blaze_zir::file_items::outline_with_extensions(text, edition, blaze_zir::Bodies::Skipped, extensions, alloc.alloc());
        Self::from_outline(file, text, &outline, alloc)
    }
}

/// An expansion that made a text: the record that holds the text of the items a macro call
/// wrote is the expansion's own, found by this call key.
///
/// Row, 72 bytes, sorted by call key: call key 32 (an [`At::Expansion`]'s: 7, 19), digest of
/// the text 32 ([`expansion_id`]: the same proof as a file's), text length u32, pad.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ExpansionRow {
    pub call: ItemKey,
    pub id: ContentId,
    pub len: u32,
}

/// An item with text: of a file or of an expansion.
///
/// Row, 80 bytes, sorted by key (found by binary search in place): key 32; module u32, a module
/// row (question 8: the module its names are read in); at u32 (a file index, or bit 31 and an
/// expansion row; `u32::MAX`: no place), start u32, length u32 (7: where its whole text is,
/// attributes included; the attributes the front end reads, `repr`, `lang`, `rustc_*`,
/// `fundamental`, are read from that text by its lowering: question 23); outline entry u32
/// (10: its `Place`); name at u32, name length u16 (9: asked without the text); kind u8 (11:
/// `ItemKind`'s byte); flags u8 (named; body holds items: 11; a tuple or unit struct, its own
/// constructor: 12); impl header start u32 and length u32 in the same text (14: an impl's
/// header for a message; `u32::MAX`: none); impl row u32 (14: its row among the impls); the
/// ABI of the `extern` block that declares it at u32, length u32 (10c: set when flag
/// [`FOREIGN`] is, else zero).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemRow<'a> {
    pub identity: ItemIdentity<'a>,
    pub text: Option<TextSpan>,
    pub impl_header: Option<TextSpan>,
}

impl<'a> core::ops::Deref for ItemRow<'a> {
    type Target = ItemIdentity<'a>;

    fn deref(&self) -> &Self::Target { &self.identity }
}

/// Surface facts available without reading a file's current outline.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemIdentity<'a> {
    pub key: ItemKey,
    pub kind: ItemKind,
    pub module: ItemKey,
    pub at: Option<At>,
    pub outline: ItemIndex,
    pub name: Option<&'a str>,
    pub body_holds_items: bool,
    pub ctor: bool,
    pub impl_row: Option<u32>,
    /// `Some(abi)`: an `extern` block declares it (a foreign fn or static), and `abi` is the
    /// block's string unquoted as written, `"C"` for a bare `extern`; `None`: no block does.
    /// Written by the names task from the outline of the text the item is in, a file's or an
    /// expansion's alike, so a reader never outlines a text again to ask it.
    pub foreign: Option<&'a str>,
    /// The lifetime parameters its own generics declare (D155: the one home of the count the
    /// region walk reads, in any store): `Some` for a struct, enum, union, trait, trait alias
    /// and type alias, `None` for a kind that declares none here.
    pub lifetimes: Option<u16>,
    /// Whether this item sits inside a `#![blaze::sans_io]` crate, module file, or inline `mod`
    /// block (computed once during solve, covered by `NameCell::Item`, zero whole-crate reads).
    pub sans_io: bool,
    /// Whether this item is a non-extern function with an active `no_mangle` attribute.
    pub export_no_mangle: bool,
    /// Whether this item is a non-extern function with an active `export_name` attribute.
    pub export_name: bool,
    /// Whether this item is declared inside an `extern` block carrying `#[link(wasm_import_module = ...)]`.
    pub wasm_import: bool,
}

/// A member of a trait or an impl.
///
/// Owner row, 40 bytes, sorted by owner key: owner 32, first member u32, count u32. Member row,
/// 56 bytes, in the owner's declaration order (question 13: `Names::members`' order): key 32;
/// at, start, length u32 (its whole text: the owner's text, or the expansion that wrote it);
/// outline entry u32; name at u32, length u16; kind u8; flags u8 (named; body holds items;
/// written by a call's expansion, which `at` then names).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemberRow<'a> {
    pub key: ItemKey,
    pub name: Option<&'a str>,
    pub outline: ItemIndex,
    pub kind: ItemKind,
    pub body_holds_items: bool,
    pub text: Option<TextSpan>,
    /// The call whose expansion it is in; `None` when written in its owner's body.
    pub written_by: Option<ItemKey>,
    /// An associated type's own (GAT) lifetime parameters (D155); `None` for a fn, a const or
    /// a macro call.
    pub lifetimes: Option<u16>,
}

/// An impl of the crate, with what an impl index files it by, read from its header when the
/// crate was solved: no text is read to file it (question 14, `Buckets::file`'s facts).
///
/// Row, 128 bytes, sorted by (trait path as written, module, key), so the inherent impls come
/// first and each run of equal (trait path, module) is resolved once: key 32; module u32 (the
/// module the two paths are resolved in); trait path at/len u32 (without its arguments and
/// without a negative impl's `!`; empty: an inherent impl or an unread trait); self path at/len
/// u32 (the self type's head path without arguments, for `Path` and `Param`); impl flags u32
/// (`ImplFlags`: negative, unsafe, default, const); head u8 and arity u16 ([`SelfHead`]); marks
/// u8 (has a trait; bare: the trait has no arguments, `Homes::bare`; header unread; trait not a
/// plain path; a refused derive's row, [`ImplRow::refused_call`]); roots u32 ([`ROOT_TRAIT`], [`ROOT_SELF`]); trait root key 32 and self root key 32
/// (zero unless its bit is set: token-mark-2 R2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImplRow<'a> {
    pub key: ItemKey,
    pub module: ItemKey,
    /// The trait's path as written, without arguments; `None` for an inherent impl, and for a
    /// trait impl whose trait did not read as a plain path (`trait_unread`).
    pub trait_path: Option<&'a str>,
    /// A trait impl (even when `trait_path` is `None` because it did not read).
    pub has_trait: bool,
    /// The trait is written with no generic arguments.
    pub bare: bool,
    pub flags: ImplFlags,
    pub head: SelfHead,
    /// The self type's head path as written, for [`SelfHead::Path`] and [`SelfHead::Param`].
    pub self_path: Option<&'a str>,
    /// The header did not read at all: nothing else of the row is known.
    pub header_unread: bool,
    /// A trait impl whose trait is not a plain path.
    pub trait_unread: bool,
    /// THE NAMED GAP OF A REFUSED DERIVE (D193 point 5: no answer is `None` across a crate
    /// boundary): `key` is the derive call's, which no item has, and the row stands for every
    /// impl the derive would have written, so a trait question at its self type (`self_path`,
    /// the item the derive is on; [`SelfHead::Other`] when that item has no name) finds it,
    /// and its header, which cannot be made, is the question's gap that names the refusal
    /// (blaze-scope's names record `FailedRow`), never "no impl". Its trait is unread
    /// (`trait_unread`): a derive's path names a macro, and a derive may write impls of any
    /// trait (`derive(clap::Parser)` writes `Parser`, `CommandFactory`, `FromArgMatches` and
    /// `Args`; `derive(PartialEq)` writes `StructuralPartialEq` too).
    pub refused_call: bool,
    /// The crate `trait_path`'s first segment `crate` names when an expansion wrote it for
    /// another crate's `$crate` (token-mark-2 R2); `None`: as the text reads in this crate.
    pub trait_root: Option<CrateItemKey>,
    /// The same for `self_path`.
    pub self_root: Option<CrateItemKey>,
}

/// A module of the crate.
///
/// Row, 48 bytes, sorted by key: key 32; parent u32 (a module row; `u32::MAX`: none); path
/// at/len u32 (`krate::a::b`: question 20); flags u32 (listed: one `Names::modules` gives, the
/// rest being keys other rows name as a home; made; has a path; sans-IO; anonymous block).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ModuleRow<'a> {
    pub origin: crate::blocks::ModuleOrigin,
    pub key: ItemKey,
    pub parent: Option<ItemKey>,
    pub path: Option<&'a str>,
    pub listed: bool,
    pub made: bool,
    /// Whether this module sits inside a `#![blaze::sans_io]` crate, module file, or enclosing
    /// inline `mod` block.
    pub sans_io: bool,
}

/// A macro definition's body as its row holds it (question 21).
///
/// Row, 104 bytes, sorted by the definition's key: key 32; module u32; name at/len u32; body at,
/// start, length u32 (a `macro_rules!`' or `macro`'s body in its item's text); a second pair
/// u32 (a `macro`'s parameters' start and length in the same text; a builtin's name or a proc
/// macro's helpers in the strings); body kind u8; flags u8 (exported, `local_inner_macros`, has
/// parameters, has `dollar_crate`); sub u8 (a builtin's call shape, a proc macro's kind); pad;
/// outline item index u32; `dollar_crate` 32 (zeros when flag clear).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MacroBodyAt<'a> {
    Rules(Option<TextSpan>),
    Macro2 { params: Option<TextSpan>, body: Option<TextSpan> },
    BuiltinFn(&'a str),
    BuiltinOther(CallShape),
    Proc { kind: ProcKind, helpers: &'a str },
    BuiltinDerive { helpers: &'a str },
}

/// A macro definition: [`MacroSrc`] with its body's place for its text and persisted [`MacroEffect`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MacroRow<'a> {
    pub key: ItemKey,
    pub name: &'a str,
    pub module: ItemKey,
    pub export: bool,
    pub local_inner: bool,
    pub dollar_crate: Option<CrateItemKey>,
    pub effect: blaze_zir::nested::MacroEffect,
    pub body: MacroBodyAt<'a>,
}

/// What a reader decoded so far: the measure of "decoded on demand".
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ItemsDecoded {
    /// Records opened (crates asked about).
    pub crates: usize,
    /// Records' bytes, opened.
    pub bytes: usize,
    /// File checks and expansion hashes performed by this reader, excluding proof hits.
    pub texts: usize,
    /// Their bytes (hashed once each).
    pub text_bytes: usize,
    /// UTF-8 checks of the records' strings: one per record opened (its whole strings section,
    /// [`ItemsRecord::open`]), none per row read (rule 74).
    pub string_checks: usize,
}

/// The digest check for an expansion whose text was available.
#[derive(Clone, Copy)]
enum Seen<'a> {
    Fresh(&'a str),
    Stale { saw: ContentId, found: ContentId },
}

type FileSource<'a> = dyn Fn(u32, PackagePath<'a>, ContentId, Edition, Option<edition::BlazeEdition>) -> Result<Option<CurrentFile<'a>>, ItemsRecordError> + 'a;

/// Result of looking up item rows by their 16-byte checker prefix (`key.0.0[..16]`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemPrefix {
    /// No item row begins with these 16 bytes.
    Absent,
    /// Exactly one item row begins with these 16 bytes, at row index `usize`.
    One(usize),
    /// Two or more item rows share these 16 bytes.
    Multiple,
}

/// Zero-copy iterator over the sorted `T_ITEMS` row indices belonging to one file
/// (`ItemsRecord::file_item_indices`).
#[derive(Clone, Copy, Debug)]
pub struct FileItemIndices<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Iterator for FileItemIndices<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        let index = le32_checked(self.bytes, self.at)?;
        self.at += 4;
        usize::try_from(index).ok()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.bytes.len().saturating_sub(self.at) / 4;
        (left, Some(left))
    }
}

impl ExactSizeIterator for FileItemIndices<'_> {}

#[inline]
fn le32_checked(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    let chunk = bytes.get(at..end)?;
    Some(le32(chunk, 0))
}

#[derive(Clone, Copy, Debug)]
struct ItemsCols<'a> {
    keys: &'a [u8],
    module: cols::OptInt<'a>,
    code: cols::OptInt<'a>,
    outline: cols::OptInt<'a>,
    name_at: cols::OptInt<'a>,
    meta: cols::OptInt<'a>,
    start: cols::OptInt<'a>,
    len: cols::OptInt<'a>,
    header_start: cols::OptInt<'a>,
    header_len: cols::OptInt<'a>,
    impl_row: cols::OptInt<'a>,
    abi_at: cols::OptInt<'a>,
    abi_len: cols::OptInt<'a>,
    by_file: &'a [u8],
}

impl<'a> ItemsCols<'a> {
    const fn empty() -> Self {
        ItemsCols {
            keys: &[],
            module: cols::OptInt::empty(0),
            code: cols::OptInt::empty(0),
            outline: cols::OptInt::empty(0),
            name_at: cols::OptInt::empty(0),
            meta: cols::OptInt::empty(0),
            start: cols::OptInt::empty(0),
            len: cols::OptInt::empty(0),
            header_start: cols::OptInt::empty(0xffff_ffff),
            header_len: cols::OptInt::empty(0),
            impl_row: cols::OptInt::empty(0xffff_ffff),
            abi_at: cols::OptInt::empty(0),
            abi_len: cols::OptInt::empty(0),
            by_file: &[],
        }
    }

    fn open(bytes: &'a [u8], base: usize, count: usize, n_files: usize) -> Result<Self, ItemsRecordError> {
        if count == 0 {
            return Ok(Self::empty());
        }
        let Some(keys_bytes) = count.checked_mul(KEY_TAIL) else {
            return Err(ItemsRecordError::Short { what: "item rows", at: base });
        };
        let (keys, [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]) = cols::read_dir::<13>(bytes, base, keys_bytes, "item rows")?;
        if !c12.is_empty() {
            let Some(head_bytes) = n_files.checked_add(1).and_then(|n| n.checked_mul(4)) else {
                return Err(ItemsRecordError::Short { what: "item file index", at: base });
            };
            if n_files == 0 || c12.len() < head_bytes || (c12.len() - head_bytes) % 4 != 0 {
                return Err(ItemsRecordError::Short { what: "item file index", at: base });
            }
        }
        Ok(ItemsCols {
            keys,
            module: cols::OptInt::open(c0, count, 0, "item modules", base)?,
            code: cols::OptInt::open(c1, count, 0, "item text codes", base)?,
            outline: cols::OptInt::open(c2, count, 0, "item outlines", base)?,
            name_at: cols::OptInt::open(c3, count, 0, "item name offsets", base)?,
            meta: cols::OptInt::open(c4, count, 0, "item meta", base)?,
            start: cols::OptInt::open(c5, count, 0, "item text starts", base)?,
            len: cols::OptInt::open(c6, count, 0, "item text lengths", base)?,
            header_start: cols::OptInt::open(c7, count, u64::from(NONE), "item header starts", base)?,
            header_len: cols::OptInt::open(c8, count, 0, "item header lengths", base)?,
            impl_row: cols::OptInt::open(c9, count, u64::from(NONE), "item impl rows", base)?,
            abi_at: cols::OptInt::open(c10, count, 0, "item ABI offsets", base)?,
            abi_len: cols::OptInt::open(c11, count, 0, "item ABI lengths", base)?,
            by_file: c12,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct MembersCols<'a> {
    keys: &'a [u8],
    pub(super) code: cols::OptInt<'a>,
    pub(super) outline: cols::OptInt<'a>,
    pub(super) name_at: cols::OptInt<'a>,
    pub(super) meta: cols::OptInt<'a>,
    pub(super) start: cols::OptInt<'a>,
    pub(super) len: cols::OptInt<'a>,
}

impl<'a> MembersCols<'a> {
    const fn empty() -> Self {
        MembersCols {
            keys: &[],
            code: cols::OptInt::empty(0),
            outline: cols::OptInt::empty(0),
            name_at: cols::OptInt::empty(0),
            meta: cols::OptInt::empty(0),
            start: cols::OptInt::empty(0),
            len: cols::OptInt::empty(0),
        }
    }

    fn open(bytes: &'a [u8], base: usize, count: usize) -> Result<Self, ItemsRecordError> {
        if count == 0 {
            return Ok(Self::empty());
        }
        let Some(keys_bytes) = count.checked_mul(KEY_TAIL) else {
            return Err(ItemsRecordError::Short { what: "member rows", at: base });
        };
        let (keys, [c0, c1, c2, c3, c4, c5]) = cols::read_dir::<6>(bytes, base, keys_bytes, "member rows")?;
        Ok(MembersCols {
            keys,
            code: cols::OptInt::open(c0, count, 0, "member text codes", base)?,
            outline: cols::OptInt::open(c1, count, 0, "member outlines", base)?,
            name_at: cols::OptInt::open(c2, count, 0, "member name offsets", base)?,
            meta: cols::OptInt::open(c3, count, 0, "member meta", base)?,
            start: cols::OptInt::open(c4, count, 0, "member text starts", base)?,
            len: cols::OptInt::open(c5, count, 0, "member text lengths", base)?,
        })
    }
}

#[derive(Clone, Copy, Debug)]
struct ImplsCols<'a> {
    keys: &'a [u8],
    module: cols::OptInt<'a>,
    trait_at: cols::OptInt<'a>,
    trait_len: cols::OptInt<'a>,
    self_at: cols::OptInt<'a>,
    self_len: cols::OptInt<'a>,
    meta: cols::OptInt<'a>,
    roots: cols::OptInt<'a>,
    trait_root: cols::OptId<'a>,
    self_root: cols::OptId<'a>,
}

impl<'a> ImplsCols<'a> {
    const fn empty() -> Self {
        ImplsCols {
            keys: &[],
            module: cols::OptInt::empty(0),
            trait_at: cols::OptInt::empty(0),
            trait_len: cols::OptInt::empty(0),
            self_at: cols::OptInt::empty(0),
            self_len: cols::OptInt::empty(0),
            meta: cols::OptInt::empty(0),
            roots: cols::OptInt::empty(0),
            trait_root: cols::OptId::empty(),
            self_root: cols::OptId::empty(),
        }
    }

    fn open(bytes: &'a [u8], base: usize, count: usize) -> Result<Self, ItemsRecordError> {
        if count == 0 {
            return Ok(Self::empty());
        }
        let Some(keys_bytes) = count.checked_mul(KEY_TAIL) else {
            return Err(ItemsRecordError::Short { what: "impl rows", at: base });
        };
        let (keys, [c0, c1, c2, c3, c4, c5, c6, c7, c8]) = cols::read_dir::<9>(bytes, base, keys_bytes, "impl rows")?;
        Ok(ImplsCols {
            keys,
            module: cols::OptInt::open(c0, count, 0, "impl modules", base)?,
            trait_at: cols::OptInt::open(c1, count, 0, "impl trait paths", base)?,
            trait_len: cols::OptInt::open(c2, count, 0, "impl trait lengths", base)?,
            self_at: cols::OptInt::open(c3, count, 0, "impl self paths", base)?,
            self_len: cols::OptInt::open(c4, count, 0, "impl self lengths", base)?,
            meta: cols::OptInt::open(c5, count, 0, "impl meta", base)?,
            roots: cols::OptInt::open(c6, count, 0, "impl roots", base)?,
            trait_root: cols::OptId::open(c7, count, "impl trait roots", base)?,
            self_root: cols::OptId::open(c8, count, "impl self roots", base)?,
        })
    }
}

/// How an items record's strings section is verified (rule 74).
///
/// - [`StringsMode::Verified`]: the entire strings section passed `core::str::from_utf8` once at
///   [`VerifiedItems::check`]; individual reads only check range bounds and UTF-8 char boundaries.
/// - [`StringsMode::Lazy`]: [`VerifiedItems::check_header`] checked section bounds and expansion keys
///   without touching the strings pages; each accessed slice is validated via `core::str::from_utf8`
///   at [`ItemsRecord::str_at`]. Zero unverified bytes are ever returned as `&str`.
#[derive(Clone, Copy, Debug)]
enum StringsMode<'a> {
    Verified(&'a str),
    Lazy(&'a [u8]),
}

/// An items record whose header and column tables (and optionally its full strings section) have
/// been verified ONCE (rule 74: verify once). Constructing [`ItemsRecord`] from a [`VerifiedItems`]
/// proof is O(1) and performs zero re-validation across stretches and jobs.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedItems<'a> {
    std: blaze_unit_graph::StdIs,
    values: Option<values::ValueTable>,
    bytes: &'a [u8],
    key: CrateItemKey,
    root_module: ItemKey,
    edition: Edition,
    counts: [usize; TABLES],
    offsets: [usize; TABLES + 1],
    item_cols: ItemsCols<'a>,
    member_cols: MembersCols<'a>,
    impl_cols: ImplsCols<'a>,
    buckets: buckets::BucketsCols<'a>,
    variants: variants::VariantsCols<'a>,
    strings: StringsMode<'a>,
}

impl<'a> VerifiedItems<'a> {
    /// Checks the header, every column table, edition/std bytes, and UTF-8 of the entire strings
    /// section once, returning a `Copy` proof reusable across jobs and stretches.
    pub fn check(bytes: &'a [u8]) -> Result<VerifiedItems<'a>, ItemsRecordError> {
        Self::check_inner(bytes, true)
    }

    /// Checks the header, alignment, every column table header, section bounds, and edition/std
    /// bytes, plus one pass over the expansion keys, deferring UTF-8 validation of strings to
    /// [`ItemsRecord::str_at`]. Zero unverified bytes are ever returned as `&str`.
    pub fn check_header(bytes: &'a [u8]) -> Result<VerifiedItems<'a>, ItemsRecordError> {
        Self::check_inner(bytes, false)
    }

    fn check_inner(bytes: &'a [u8], eager_utf8: bool) -> Result<VerifiedItems<'a>, ItemsRecordError> {
        if bytes.as_ptr().align_offset(ALIGN) != 0 {
            return Err(ItemsRecordError::Unaligned);
        }
        if bytes.len() < HEADER || bytes.get(..4) != Some(MAGIC.as_slice()) || le32(bytes, 4) != VERSION {
            return Err(ItemsRecordError::NotThisRecord);
        }
        let f = |i: usize| usize::try_from(le32(bytes, 8 + 4 * i)).unwrap_or(usize::MAX);
        let mut counts = [0usize; TABLES];
        let mut offsets = [0usize; TABLES + 1];
        for (i, slot) in counts.iter_mut().enumerate() {
            *slot = f(F_COUNTS + i);
        }
        for (i, slot) in offsets.iter_mut().enumerate() {
            *slot = f(F_OFFSETS + i);
        }
        let strings_len = f(F_STRINGS_LEN);
        let within = |what: &'static str, at: usize, len: Option<usize>| match len.and_then(|len| at.checked_add(len)) {
            Some(end) if end <= bytes.len() => Ok(()),
            Some(_) | None => Err(ItemsRecordError::Short { what, at }),
        };
        for i in 0..TABLES {
            if offsets[i] < HEADER || offsets[i] % ALIGN != 0 || offsets[i] > offsets[i + 1] {
                return Err(ItemsRecordError::Short { what: WHAT[i], at: offsets[i] });
            }
            if WIDTHS[i] > 0 {
                let size = counts[i].checked_mul(WIDTHS[i]).and_then(crate::names_record::padded_end);
                if size != Some(offsets[i + 1] - offsets[i]) {
                    return Err(ItemsRecordError::Short { what: WHAT[i], at: offsets[i] });
                }
            }
        }
        let strings_at = offsets[TABLES];
        within("strings", strings_at, Some(strings_len))?;
        // Section bounds and count × width were checked above. The lazy reader
        // also searches by call before it ever requests the code inventory.
        let start = offsets[T_EXPANSIONS];
        let calls = &bytes[start..start + counts[T_EXPANSIONS] * EXPANSION_ROW];
        if let Some(row) = crate::names_record::unordered_key(calls, EXPANSION_ROW) {
            return Err(ItemsRecordError::ExpansionOrder { row });
        }
        let item_cols = ItemsCols::open(&bytes[..offsets[T_ITEMS + 1]], offsets[T_ITEMS], counts[T_ITEMS], counts[T_FILES])?;
        let member_cols = MembersCols::open(&bytes[..offsets[T_MEMBERS + 1]], offsets[T_MEMBERS], counts[T_MEMBERS])?;
        let impl_cols = ImplsCols::open(&bytes[..offsets[T_IMPLS + 1]], offsets[T_IMPLS], counts[T_IMPLS])?;
        let owners_at = f(owners::F_OWNED_AT);
        let grain_at = f(grain::F_GRAIN_AT);
        let strings_end = strings_at.checked_add(strings_len).and_then(crate::names_record::padded_end)
            .ok_or(ItemsRecordError::TooBig { what: "items strings" })?;
        if grain_at == 0 {
            if owners_at != strings_end {
                return Err(ItemsRecordError::Short { what: "items strings", at: strings_at });
            }
        } else {
            let rows_end = counts[T_ITEMS].checked_mul(grain::GRAIN_ROW)
                .and_then(|len| grain_at.checked_add(len)).and_then(crate::names_record::padded_end);
            if grain_at != strings_end || rows_end.and_then(|end| owners_at.checked_sub(end))
                .map_or(true, |len| len % 32 != 0 || len / 32 > counts[T_ITEMS])
            {
                return Err(ItemsRecordError::Short { what: "item grain section", at: grain_at });
            }
        }
        let variants_at = f(variants::F_VARIANTS_AT);
        let buckets_at = f(buckets::F_BUCKETS_AT);
        let unfiled_at = f(buckets::F_UNFILED_AT);
        let owned_len = f(owners::F_OWNED_COUNT).checked_mul(owners::OWNED_ROW);
        if owned_len.and_then(|len| owners_at.checked_add(len)).and_then(crate::names_record::padded_end) != Some(variants_at)
            || variants_at > buckets_at || buckets_at > unfiled_at
            || buckets_at % ALIGN != 0 || unfiled_at % ALIGN != 0
        {
            return Err(ItemsRecordError::Short { what: "items tail offsets", at: owners_at });
        }
        // Every impl contributes one filing. All-default bucket columns take
        // zero bytes, so their directory alone cannot bound a digest walk.
        let filed = f(buckets::F_BUCKETS_COUNT);
        let unfiled = f(buckets::F_UNFILED_COUNT);
        if filed.checked_add(unfiled) != Some(counts[T_IMPLS]) {
            return Err(ItemsRecordError::Short { what: "impl filings", at: buckets_at });
        }
        let unfiled_end = unfiled.checked_mul(buckets::UNFILED_ROW)
            .and_then(|len| unfiled_at.checked_add(len)).filter(|&end| end <= bytes.len())
            .ok_or(ItemsRecordError::Short { what: "the unfiled list", at: unfiled_at })?;
        let values = values::ValueTable::open(bytes, unfiled_end)?;
        let buckets = buckets::BucketsCols::open(&bytes[..unfiled_at], buckets_at, filed)?;
        let variants = variants::VariantsCols::open(&bytes[..buckets_at], variants_at, f(variants::F_VARIANTS_COUNT))?;
        let raw_strings = strings_at
            .checked_add(strings_len)
            .and_then(|end| bytes.get(strings_at..end))
            .ok_or(ItemsRecordError::Short { what: "strings", at: strings_at })?;
        let strings = if eager_utf8 {
            // The one UTF-8 check of the record's strings (rule 74): every string a row names is a
            // slice of this section, which the writer made of `&str`s alone ([`Strings::put`]), so
            // a bad byte anywhere in it is refused here, at check, whichever row's string it is in.
            StringsMode::Verified(
                core::str::from_utf8(raw_strings)
                    .map_err(|e| ItemsRecordError::Utf8 { what: "the record's strings", at: e.valid_up_to() })?,
            )
        } else {
            StringsMode::Lazy(raw_strings)
        };
        let edition_byte = bytes.get(8 + 4 * F_EDITION).copied().unwrap_or(u8::MAX);
        let edition = Edition::from_byte(u8::try_from(f(F_EDITION)).unwrap_or(u8::MAX))
            .ok_or(ItemsRecordError::Byte { what: "an edition", byte: edition_byte })?;
        let std_byte = bytes.get(8 + 4 * F_STD).copied().unwrap_or(u8::MAX);
        let std = std_of(le32(bytes, 8 + 4 * F_STD)).ok_or(ItemsRecordError::Byte { what: "the crate's std", byte: std_byte })?;
        Ok(VerifiedItems {
            std,
            values,
            bytes,
            key: CrateItemKey(id_at(bytes, KEYS_AT)),
            root_module: key_at(bytes, KEYS_AT + 32),
            edition,
            counts,
            offsets,
            item_cols,
            member_cols,
            impl_cols,
            buckets,
            variants,
            strings,
        })
    }

    pub fn key(&self) -> CrateItemKey {
        self.key
    }

    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Number of file rows in this items record, read in O(1) without constructing `ItemsRecord`.
    pub fn files(&self) -> usize {
        self.counts.get(T_FILES).copied().unwrap_or(0)
    }
}

/// One crate's items record, read in place (D114 rule 1, a record is its own index): a row, a
/// file's rows, an owner's members ([`Members`]) and an expansion are each found by binary search
/// and read from the bytes each time asked. Opening allocates nothing. The reader retains cfg
/// atoms from the first request and digest checks from the first load of each text.
pub struct ItemsRecord<'a> {
    edition: Edition,
    std: blaze_unit_graph::StdIs,
    values: Option<values::ValueTable>,
    bytes: &'a [u8],
    key: CrateItemKey,
    root_module: ItemKey,
    counts: [usize; TABLES],
    offsets: [usize; TABLES + 1],
    item_cols: ItemsCols<'a>,
    member_cols: MembersCols<'a>,
    impl_cols: ImplsCols<'a>,
    buckets: buckets::BucketsCols<'a>,
    variants: variants::VariantsCols<'a>,
    /// The strings section: either checked UTF-8 whole by [`VerifiedItems::check`] or validated
    /// per accessed slice in [`ItemsRecord::str_at`] when opened via [`VerifiedItems::check_header`].
    strings: StringsMode<'a>,
    atoms: OnceCell<GuardedVec<'a, (&'a str, Option<&'a str>)>>,
    /// Checked expansion texts by call. Loader misses leave the entry vacant.
    seen: RefCell<HashMap<ItemKey, Seen<'a>, Alloc<'a>>>,
    // Different calls can share one expansion record. Retain the verified bytes
    // so a loader serving different text for the same expected id is still checked.
    verified_expansions: RefCell<Guarded<'a, Map<ContentId, &'a str>>>,
    source: Option<Box<FileSource<'a>, Alloc<'a>>>,
    current: RefCell<FileMemo<'a>>,
    decoded: Cell<ItemsDecoded>,
    alloc: Alloc<'a>,
}

impl<'a> ItemsRecord<'a> {
    /// Open a reader over an already-verified proof in O(1) without re-checking columns or UTF-8.
    pub fn from_verified(proof: VerifiedItems<'a>, alloc: Alloc<'a>) -> ItemsRecord<'a> {
        Self::from_parts(proof, 0, alloc)
    }

    /// Open a reader with a file snapshot callback over an already-verified proof in O(1).
    pub fn from_verified_with_files(
        proof: VerifiedItems<'a>,
        alloc: Alloc<'a>,
        source: impl Fn(u32, PackagePath<'a>, ContentId, Edition, Option<edition::BlazeEdition>) -> Result<Option<CurrentFile<'a>>, ItemsRecordError> + 'a,
    ) -> ItemsRecord<'a> {
        let mut record = Self::from_parts(proof, 0, alloc);
        record.source = Some(Box::new_in(source, alloc));
        record
    }

    fn from_parts(proof: VerifiedItems<'a>, string_checks: usize, alloc: Alloc<'a>) -> ItemsRecord<'a> {
        ItemsRecord {
            edition: proof.edition,
            std: proof.std,
            values: proof.values,
            bytes: proof.bytes,
            key: proof.key,
            root_module: proof.root_module,
            counts: proof.counts,
            offsets: proof.offsets,
            item_cols: proof.item_cols,
            member_cols: proof.member_cols,
            impl_cols: proof.impl_cols,
            buckets: proof.buckets,
            variants: proof.variants,
            strings: proof.strings,
            atoms: OnceCell::new(),
            seen: RefCell::new(HashMap::new_in(alloc)),
            verified_expansions: RefCell::new(guard(Map::new(), alloc)),
            source: None,
            current: RefCell::new(HashMap::new_in(alloc)),
            decoded: Cell::new(ItemsDecoded { crates: 1, bytes: proof.bytes.len(), string_checks, ..ItemsDecoded::default() }),
            alloc,
        }
    }

    /// Open a reader that can answer file positions and text from the caller's snapshot.
    pub fn open_with_files(bytes: &'a [u8], alloc: Alloc<'a>, source: impl Fn(u32, PackagePath<'a>, ContentId, Edition, Option<edition::BlazeEdition>) -> Result<Option<CurrentFile<'a>>, ItemsRecordError> + 'a) -> Result<Self, ItemsRecordError> {
        let mut record = Self::open(bytes, alloc)?;
        record.source = Some(Box::new_in(source, alloc));
        Ok(record)
    }

    /// Checks the header and that every section lies inside `bytes`; parses nothing else.
    pub fn open(bytes: &'a [u8], alloc: Alloc<'a>) -> Result<ItemsRecord<'a>, ItemsRecordError> {
        let proof = VerifiedItems::check(bytes)?;
        Ok(Self::from_parts(proof, 1, alloc))
    }

    pub fn key(&self) -> CrateItemKey {
        self.key
    }

    pub fn root_module(&self) -> ItemKey {
        self.root_module
    }

    fn field(&self, i: usize) -> u32 {
        le32(self.bytes, 8 + 4 * i)
    }

    /// The crate's edition (question 5).
    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Whether the crate is a proc-macro unit (question 17).
    pub fn proc_macro(&self) -> bool {
        self.field(F_FLAGS) & CRATE_PROC_MACRO != 0
    }

    /// Whether the crate may write an inherent impl of a type it does not define (question 16).
    pub fn may_write_incoherent(&self) -> bool {
        self.field(F_FLAGS) & CRATE_INCOHERENT != 0
    }

    /// The key its proc-macro runner knows it by, for a proc-macro crate that has one.
    pub fn proc_key(&self) -> Option<CrateItemKey> {
        (self.field(F_FLAGS) & CRATE_PROC_KEY != 0).then(|| CrateItemKey(id_at(self.bytes, KEYS_AT + 64)))
    }

    /// Which `std` the crate's code names `std`: Rust's, or bstd under a blaze edition
    /// (blaze-unit-graph's `implicit`, as the crate was solved with it).
    pub fn std_is(&self) -> blaze_unit_graph::StdIs {
        self.std
    }

    /// The crate's library name.
    pub fn name(&self) -> Result<&'a str, ItemsRecordError> {
        self.str_at("the crate's name", self.field(F_NAME_AT), self.field(F_NAME_LEN)).map_err(ItemsRecordError::from)
    }

    pub fn decoded(&self) -> ItemsDecoded {
        self.decoded.get()
    }

    fn str_at(&self, what: &'static str, at: u32, len: u32) -> Result<&'a str, ItemReadError> {
        let (at, len) = (usize::try_from(at).unwrap_or(usize::MAX), usize::try_from(len).unwrap_or(usize::MAX));
        match self.strings {
            StringsMode::Verified(strings) => {
                let Some(end) = at.checked_add(len).filter(|end| *end <= strings.len()) else {
                    return Err(ItemReadError::Short { what, at });
                };
                // No UTF-8 check here: `check` checked the whole section. A range that cuts a
                // character (a writer's bug: the writer stores whole strings) is refused by name.
                strings.get(at..end).ok_or(ItemReadError::Utf8 { what, at })
            }
            StringsMode::Lazy(bytes) => {
                let Some(slice) = at.checked_add(len).and_then(|end| bytes.get(at..end)) else {
                    return Err(ItemReadError::Short { what, at });
                };
                core::str::from_utf8(slice).map_err(|e| ItemReadError::Utf8 { what, at: at.saturating_add(e.valid_up_to()) })
            }
        }
    }

    /// Row `i` of table `t`: its offset in the bytes. `i` is below the table's count.
    fn row(&self, t: usize, i: usize) -> usize {
        self.offsets[t] + i * WIDTHS[t]
    }

    /// The row of table `t` keyed `key`: [`find_keyed`] over the table's rows, which `open`
    /// checked lie inside the bytes. `T_ITEMS` stores 24-byte suffixes under `self.key.prefix()`.
    fn find(&self, t: usize, key: ItemKey) -> Option<usize> {
        if t == T_ITEMS {
            if key.0.0[..8] != self.key.prefix() {
                return None;
            }
            return blaze_format::rows::find_row(self.item_cols.keys, KEY_TAIL, 0, &key.0.0[8..]).ok();
        }
        let start = self.offsets[t];
        find_keyed(&self.bytes[start..start + self.counts[t] * WIDTHS[t]], WIDTHS[t], &key.0.0)
    }

    #[inline]
    fn tail_at<'b>(keys: &'b [u8], i: usize) -> &'b [u8] {
        keys.get(i * KEY_TAIL..i * KEY_TAIL + KEY_TAIL).unwrap_or(&[0u8; KEY_TAIL])
    }

    #[inline]
    fn key_from_tail(&self, tail: &[u8]) -> ItemKey {
        let mut out = [0u8; 32];
        out[..8].copy_from_slice(&self.key.prefix());
        out[8..].copy_from_slice(tail);
        ItemKey(ContentId(out))
    }

    #[inline]
    pub(super) fn item_key(&self, i: usize) -> ItemKey {
        self.key_from_tail(Self::tail_at(self.item_cols.keys, i))
    }

    #[inline]
    pub(super) fn item_code(&self, i: usize) -> u32 {
        self.item_cols.code.get_u32(i)
    }

    #[inline]
    pub(super) fn item_outline(&self, i: usize) -> ItemIndex {
        ItemIndex(self.item_cols.outline.get_u32(i))
    }

    /// Binary-searches `T_ITEMS`'s sorted 24-byte key tails for rows whose 16-byte checker prefix
    /// (`key.0.0[..16]`) equals `first`, without decoding any item columns or strings.
    pub fn find_item_prefix(&self, first: &[u8; 16]) -> ItemPrefix {
        if first.get(..8) != Some(self.key.prefix().as_slice()) {
            return ItemPrefix::Absent;
        }
        let Some(sought) = first.get(8..16) else {
            return ItemPrefix::Absent;
        };
        let count = self.counts.get(T_ITEMS).copied().unwrap_or(0);
        let (mut lo, mut hi) = (0usize, count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let head = Self::tail_at(self.item_cols.keys, mid).get(..8);
            if head < Some(sought) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo >= count || Self::tail_at(self.item_cols.keys, lo).get(..8) != Some(sought) {
            return ItemPrefix::Absent;
        }
        let next = lo.saturating_add(1);
        if next < count && Self::tail_at(self.item_cols.keys, next).get(..8) == Some(sought) {
            return ItemPrefix::Multiple;
        }
        ItemPrefix::One(lo)
    }

    /// Zero-copy O(items_in_file) iterator over `T_ITEMS` row indices whose text is
    /// `At::File(file)` (version 16 CSR index in `T_ITEMS`).
    pub fn file_item_indices(&self, file: u32) -> Result<FileItemIndices<'a>, ItemsRecordError> {
        let count = self.counts.get(T_ITEMS).copied().unwrap_or(0);
        let n_files = self.counts.get(T_FILES).copied().unwrap_or(0);
        let Ok(file_idx) = usize::try_from(file) else {
            return Ok(FileItemIndices { bytes: &[], at: 0 });
        };
        if count == 0 || file_idx >= n_files || self.item_cols.by_file.is_empty() {
            return Ok(FileItemIndices { bytes: &[], at: 0 });
        }
        let by_file = self.item_cols.by_file;
        let Some(head_bytes) = n_files.checked_add(1).and_then(|n| n.checked_mul(4)) else {
            return Err(ItemsRecordError::Short { what: "item file index", at: file_idx });
        };
        let Some(start) = file_idx.checked_mul(4).and_then(|at| le32_checked(by_file, at)).and_then(|v| usize::try_from(v).ok()) else {
            return Err(ItemsRecordError::Short { what: "item file index start", at: file_idx });
        };
        let Some(end) = file_idx.checked_add(1).and_then(|i| i.checked_mul(4)).and_then(|at| le32_checked(by_file, at)).and_then(|v| usize::try_from(v).ok()) else {
            return Err(ItemsRecordError::Short { what: "item file index end", at: file_idx });
        };
        let Some(indices) = by_file.get(head_bytes..) else {
            return Err(ItemsRecordError::Short { what: "item file index body", at: file_idx });
        };
        let total = indices.len() / 4;
        if start > end || end > total {
            return Err(ItemsRecordError::Short { what: "item file index range", at: file_idx });
        }
        let Some(byte_start) = start.checked_mul(4) else {
            return Err(ItemsRecordError::Short { what: "item file index range", at: file_idx });
        };
        let Some(byte_end) = end.checked_mul(4) else {
            return Err(ItemsRecordError::Short { what: "item file index range", at: file_idx });
        };
        let Some(slice) = indices.get(byte_start..byte_end) else {
            return Err(ItemsRecordError::Short { what: "item file index range", at: file_idx });
        };
        Ok(FileItemIndices { bytes: slice, at: 0 })
    }

    /// Returns the verified current file snapshot (`FileItemsView` + text + surface) for `index`,
    /// opening and checking it against the recorded surface at most once per `ItemsRecord`.
    pub fn file_current(&self, index: u32) -> Result<CurrentFile<'a>, ItemsRecordError> {
        self.current_file(index)
    }

    /// The current FileItems body hash of `outline` in `file` without touching the `grain` section.
    pub fn file_body_hash(&self, file: u32, outline: ItemIndex) -> Result<ContentId, ItemsRecordError> {
        Ok(self.file_entry(file, outline, |_, entry| entry.hash)?)
    }

    #[inline]
    pub(super) fn member_key_tail(&self, k: usize) -> &'a [u8] {
        Self::tail_at(self.member_cols.keys, k)
    }

    #[inline]
    pub(super) fn member_key(&self, k: usize) -> ItemKey {
        self.key_from_tail(self.member_key_tail(k))
    }

    #[inline]
    pub(super) fn member_name(&self, k: usize) -> Result<&'a str, ItemsRecordError> {
        let len = u32::try_from(self.member_cols.meta.get(k) & 0xffff).unwrap_or(0);
        self.str_at("a member's name", self.member_cols.name_at.get_u32(k), len).map_err(ItemsRecordError::from)
    }

    #[inline]
    pub(super) fn impl_bucket_fields(&self, row: usize) -> (ItemKey, u8, u8) {
        let key = self.key_from_tail(Self::tail_at(self.impl_cols.keys, row));
        let meta = self.impl_cols.meta.get(row);
        let head = u8::try_from((meta >> 32) & 0xff).unwrap_or(0);
        let marks = u8::try_from((meta >> 40) & 0xff).unwrap_or(0);
        (key, head, marks)
    }

    fn module_key(&self, index: u32) -> Result<ItemKey, ItemReadError> {
        let index = idx(index);
        if index < self.counts[T_MODULES] {
            Ok(key_at(self.bytes, self.row(T_MODULES, index)))
        } else {
            Err(ItemReadError::Short { what: "a module row", at: index })
        }
    }

    /// The text a row's `at` code names; `None` for no place.
    fn at_of(&self, code: u32) -> Result<Option<At>, ItemReadError> {
        if code == NONE {
            return Ok(None);
        }
        if code & EXPANSION != 0 {
            let i = idx(code & !EXPANSION);
            if i >= self.counts[T_EXPANSIONS] {
                return Err(ItemReadError::Short { what: "an expansion row", at: i });
            }
            return Ok(Some(At::Expansion(key_at(self.bytes, self.row(T_EXPANSIONS, i)))));
        }
        if idx(code) >= self.counts[T_FILES] {
            return Err(ItemReadError::Short { what: "a file row", at: idx(code) });
        }
        Ok(Some(At::File(code)))
    }

    fn span(&self, code: u32, start: u32, len: u32) -> Result<Option<TextSpan>, ItemsRecordError> {
        Ok(self.at_of(code)?.map(|at| TextSpan { at, start, len }))
    }

    /// How many files the crate has (question 19).
    pub fn files(&self) -> usize {
        self.counts[T_FILES]
    }

    /// Read the reusable portion of [`CrateNames::code_unit`].
    /// Check all counts before allocating, even on the header-only open path.
    pub fn code_inventory_checked<'b>(&self, alloc: Alloc<'b>) -> Result<CodeInventory<'a, 'b>, IncompleteReason> {
        use IncompleteReason::InvalidInventory;
        let bytes = self.bytes.get(HEADER..self.offsets[T_FILES]).ok_or(InvalidInventory)?;
        if bytes.is_empty() {
            return Err(IncompleteReason::MissingInventory);
        }
        let edges = usize::try_from(le32_checked(bytes, 8).ok_or(InvalidInventory)?).map_err(|_| InvalidInventory)?;
        let renames = usize::try_from(le32_checked(bytes, 12).ok_or(InvalidInventory)?).map_err(|_| InvalidInventory)?;
        if bytes.len() != inventory_len(edges, renames, self.expansions()).ok_or(InvalidInventory)? {
            return Err(InvalidInventory);
        }
        let name_at = |at| self.str_at("code inventory", le32(bytes, at), le32(bytes, at + 4))
            .map_err(IncompleteReason::InventoryName);
        let prelude = name_at(0)?;
        let mut deps = GuardedVec::with_capacity_in(edges, alloc);
        let mut injected = GuardedVec::new_in(alloc);
        let mut at = 16;
        for _ in 0..edges {
            let name = name_at(at)?;
            let key = CrateItemKey(id_at(bytes, at + 8));
            let flag = le32(bytes, at + 40);
            if flag > 1 || le32(bytes, at + 44) != 0 {
                return Err(InvalidInventory);
            }
            deps.push((name, key));
            if flag == 1 {
                injected.push((name, key));
            }
            at += 48;
        }
        if prelude.is_empty() || deps.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
            return Err(InvalidInventory);
        }
        let mut aliases = GuardedVec::with_capacity_in(renames, alloc);
        for _ in 0..renames {
            aliases.push((name_at(at)?, name_at(at + 8)?));
            at += 16;
        }
        if aliases.windows(2).any(|pair| pair[0] > pair[1]) {
            return Err(InvalidInventory);
        }
        let mut expansions = GuardedVec::with_capacity_in(self.expansions(), alloc);
        for i in 0..self.expansions() {
            let row = self.expansion_at(i).ok_or(InvalidInventory)?;
            if row.id.0 == [0; 32] {
                return Err(InvalidInventory);
            }
            expansions.push((row.call.0, id_at(bytes, at)));
            at += 32;
        }
        Ok(CodeInventory { prelude, injected, deps, aliases, expansions })
    }

    /// File `index` of the crate.
    pub fn file_surface(&self, index: u32) -> Result<Option<FileSurface<'a>>, ItemsRecordError> {
        let index = idx(index);
        if index >= self.counts[T_FILES] {
            return Ok(None);
        }
        let r = self.row(T_FILES, index);
        let b = self.bytes;
        Ok(Some(FileSurface {
            surface: id_at(b, r),
            path: PackagePath::new(self.str_at("a file's path", le32(b, r + 32), le32(b, r + 36))?)
                .map_err(|why| ItemsRecordError::NotPackagePath { at: index, why })?,
            shown: self.str_at("a file's shown path", le32(b, r + 40), le32(b, r + 44))?,
        }))
    }

    pub fn file(&self, index: u32) -> Result<Option<FileRow<'a>>, ItemsRecordError> {
        let Some(row) = self.file_surface(index)? else { return Ok(None) };
        let (id, len) = self.snapshot(index, |file| (file.id(), file.text().len()))?;
        Ok(Some(FileRow { path: row.path, shown: row.shown, id, len: u32_of(len, "a file's length")? }))
    }

    /// Returns the checked file snapshot without consulting the expansion memo.
    pub fn current_file(&self, index: u32) -> Result<CurrentFile<'a>, ItemsRecordError> {
        // Release the cache borrow before replacing a solved snapshot.
        let snapshot = self.snapshot(index, |file| *file)?;
        match snapshot {
            Snapshot::Record(file) => Ok(file),
            Snapshot::Solved { source, digest, bump, .. } => {
                let file = CurrentFile::from_digested(index, source.text, digest, &source.outline, bump)?;
                self.current.borrow_mut().insert(index, Ok(Snapshot::Record(file)));
                Ok(file)
            }
        }
    }

    #[inline(always)]
    fn snapshot<T>(&self, index: u32, read: impl FnOnce(&Snapshot<'a>) -> T) -> Result<T, SnapshotError<'_, 'a>> {
        let files = self.current.borrow();
        match files.get(&index) {
            Some(Ok(file)) => return Ok(read(file)),
            Some(Err(_)) => return Err(SnapshotError::Cached(files, index)),
            None => {}
        }
        drop(files);
        if idx(index) >= self.files() {
            return Err(SnapshotError::MissingFile(index));
        }
        let answer = self.load_snapshot(index);
        // A loader refusal says nothing about the next read of this file.
        if let Err(error @ ItemsRecordError::FileItemsUnavailable { .. }) = answer {
            return Err(SnapshotError::Unavailable(Box::new_in(error, self.alloc)));
        }
        self.current.borrow_mut().insert(index, answer);
        let files = self.current.borrow();
        match files.get(&index) {
            Some(Ok(file)) => Ok(read(file)),
            Some(Err(_)) => Err(SnapshotError::Cached(files, index)),
            None => Err(SnapshotError::MissingFile(index)),
        }
    }

    #[inline(always)]
    fn file_entry<T>(
        &self, file: u32, index: ItemIndex, read: impl FnOnce(&Snapshot<'a>, &blaze_surface::Item) -> T,
    ) -> Result<T, SnapshotError<'_, 'a>> {
        self.snapshot(file, |current| match current {
            Snapshot::Record(file) => file.view.item(index).map(|entry| read(current, &entry.item)),
            Snapshot::Solved { source, .. } => source.outline.items().get(index.at()).map(|entry| read(current, entry)),
        })?.ok_or(SnapshotError::MissingEntry(index))
    }

    #[inline(never)]
    fn load_snapshot(&self, index: u32) -> Result<Snapshot<'a>, ItemsRecordError> {
        let row = self.file_surface(index)?.ok_or(ItemsRecordError::Short { what: "a file row", at: idx(index) })?;
        let gone = || ItemsRecordError::Gone { krate: self.key, file: Some(index), call: None };
        let source = self.source.as_ref().ok_or_else(gone)?;
        let current = source(index, row.path, row.surface, self.edition(), self.std_is().blaze_edition())?.ok_or_else(gone)?;
        let mut decoded = self.decoded.get();
        decoded.texts = decoded.texts.saturating_add(1);
        decoded.text_bytes = decoded.text_bytes.saturating_add(current.text.len());
        self.decoded.set(decoded);
        self.check_file(index, row.surface, current.surface)?;
        Ok(Snapshot::Record(current))
    }

    fn check_file(&self, index: u32, saw: ContentId, found: ContentId) -> Result<(), ItemsRecordError> {
        #[cfg(test)]
        if plant::is(plant::Plant::SkipDigest) { return Ok(()); }
        if saw != found {
            return Err(ItemsRecordError::Stale { krate: self.key, file: Some(index), call: None, saw, found });
        }
        Ok(())
    }

    fn item_span(&self, at: Option<At>, index: ItemIndex, start: u32, len: u32) -> Result<Option<TextSpan>, ItemsRecordError> {
        Ok(match at {
            Some(at @ At::File(file)) => {
                let range = self.file_entry(file, index, |_, entry| entry.range)?;
                Some(TextSpan { at, start: range.start, len: range.len() })
            }
            Some(at) => Some(TextSpan { at, start, len }),
            None => None,
        })
    }

    /// How many expansions made a text.
    pub fn expansions(&self) -> usize {
        self.counts[T_EXPANSIONS]
    }

    /// Expansion row `i`, in call-key order.
    pub fn expansion_at(&self, i: usize) -> Option<ExpansionRow> {
        (i < self.counts[T_EXPANSIONS]).then(|| {
            let r = self.row(T_EXPANSIONS, i);
            ExpansionRow { call: key_at(self.bytes, r), id: id_at(self.bytes, r + 32), len: le32(self.bytes, r + 64) }
        })
    }

    /// The expansion of `call`, when it made a text.
    pub fn expansion(&self, call: ItemKey) -> Option<ExpansionRow> {
        self.expansion_at(self.find(T_EXPANSIONS, call)?)
    }

    /// Reuse the solve's surface and file ranges when building cells from its records.
    pub(super) fn use_solved_texts<'n>(&mut self, names: &CrateNames<'n>, bump: Bump<'a>)
    where
        'n: 'a,
    {
        let checked = |saw, found, text| if saw == found { Seen::Fresh(text) } else { Seen::Stale { saw, found } };
        let files = &names.files[..names.files.len().min(self.files())];
        let mut texts = GuardedVec::with_capacity_in(files.len(), self.alloc);
        texts.extend(files.iter().map(|file| file.text.as_bytes()));
        let digests = with alloc = self.alloc { FileItemsId::of_each(&texts) };
        // The zipped prefix is bounded by the record's u32 file count.
        for ((&source, digest), index) in files.iter().zip(digests).zip(0u32..) {
            let saw = id_at(self.bytes, self.row(T_FILES, idx(index)));
            let result = check_solved_text(source)
                .map_err(|why| ItemsRecordError::FileItemsBuild { file: index, why })
                .and_then(|()| {
                    let surface = source.outline.surface();
                    self.check_file(index, saw, surface)?;
                    Ok(Snapshot::Solved { source, digest: digest?, surface, bump })
                });
            self.current.get_mut().insert(index, result);
        }
        for index in 0..self.expansions() {
            let row = self.row(T_EXPANSIONS, index);
            let call = key_at(self.bytes, row);
            if let Some(made) = names.expansions.get(&call).and_then(|expansion| expansion.made) {
                let saw = id_at(self.bytes, row + 32);
                self.seen.get_mut().insert(call, checked(saw, made.id, made.text));
            }
        }
    }

    /// Return the whole text at `at`. Cache the first expansion digest check, including
    /// [`ItemsRecordError::Stale`]. A loader can report a read error through `None`,
    /// so return [`ItemsRecordError::Gone`] for that request and retry on the next.
    pub fn whole(&self, at: At, read: &dyn Fn(TextOf<'_>) -> Option<&'a str>) -> Result<&'a str, ItemsRecordError> {
        let call_key = match at {
            At::File(file) => return Ok(self.snapshot(file, Snapshot::text)?),
            At::Expansion(call) => call,
        };
        let call = Some(call_key);
        let file = None;
        // Hit before the expansion table's binary search. Release the borrow before read.
        let known = self.seen.borrow().get(&call_key).copied();
        let seen = match known {
            Some(seen) => seen,
            None => {
                let gone = || ItemsRecordError::Gone { krate: self.key, file, call };
                let row = self.expansion(call_key).ok_or_else(gone)?;
                let text = read(TextOf::Expansion { call: call_key }).ok_or_else(gone)?;
                let seen = self.check_expansion(text, row.id);
                self.seen.borrow_mut().insert(call_key, seen);
                seen
            }
        };
        match seen {
            Seen::Fresh(text) => Ok(text),
            Seen::Stale { saw, found } => Err(ItemsRecordError::Stale { krate: self.key, file, call, saw, found }),
        }
    }

    fn check_expansion(&self, text: &'a str, saw: ContentId) -> Seen<'a> {
        if self.verified_expansions.borrow().0.get(&saw).map_or(false, |&held| held == text) {
            return Seen::Fresh(text);
        }
        #[cfg(test)]
        if plant::is(plant::Plant::SkipDigest) {
            return Seen::Fresh(text);
        }
        let on_hash = || {
            let mut d = self.decoded.get();
            d.texts = d.texts.saturating_add(1);
            d.text_bytes = d.text_bytes.saturating_add(text.len());
            self.decoded.set(d);
        };
        #[cfg(feature = "parallel")]
        let found = crate::expansions::verification::check(saw, text, on_hash);
        #[cfg(not(feature = "parallel"))]
        let found = {
            on_hash();
            expansion_id(text)
        };
        if found != saw {
            return Seen::Stale { saw, found };
        }
        with alloc = self.alloc { self.verified_expansions.borrow_mut().0.insert(found, text); }
        Seen::Fresh(text)
    }

    /// The stretch `span` of its text, the text checked as [`ItemsRecord::whole`] checks it.
    pub fn slice(&self, span: TextSpan, read: &dyn Fn(TextOf<'_>) -> Option<&'a str>) -> Result<&'a str, ItemsRecordError> {
        let text = self.whole(span.at, read)?;
        let (start, len) = (idx(span.start), idx(span.len));
        start
            .checked_add(len)
            .and_then(|end| text.get(start..end))
            .ok_or(ItemsRecordError::Range { krate: self.key, start: span.start, len: span.len })
    }

    /// How many items with text the crate has (question 24: the rows are a slice, by key).
    pub fn items(&self) -> usize {
        self.counts[T_ITEMS]
    }

    /// Surface facts of item row `i`, in key order.
    pub fn identity_at(&self, i: usize) -> Result<Option<ItemIdentity<'a>>, ItemReadError> {
        if i >= self.counts[T_ITEMS] {
            return Ok(None);
        }
        let c = &self.item_cols;
        let meta = c.meta.get(i);
        let name_len = u32::try_from(meta & 0xffff).unwrap_or(0);
        let kind_byte = u8::try_from((meta >> 16) & 0xff).unwrap_or(0);
        let flags = u8::try_from((meta >> 24) & 0xff).unwrap_or(0);
        let lifetimes = u16::try_from((meta >> 32) & 0xffff).unwrap_or(0);
        let impl_row = c.impl_row.get_u32(i);
        Ok(Some(ItemIdentity {
            key: self.item_key(i),
            kind: ItemKind::from_byte(kind_byte).ok_or_else(|| ItemReadError::Byte { what: "an item kind", byte: kind_byte })?,
            module: self.module_key(c.module.get_u32(i))?,
            at: self.at_of(c.code.get_u32(i))?,
            outline: ItemIndex(c.outline.get_u32(i)),
            name: if flags & NAMED != 0 { Some(self.str_at("an item's name", c.name_at.get_u32(i), name_len)?) } else { None },
            body_holds_items: flags & BODY_HOLDS_ITEMS != 0,
            ctor: flags & CTOR_OR_WRITTEN_BY != 0,
            impl_row: (impl_row != NONE).then_some(impl_row),
            foreign: if flags & FOREIGN != 0 { Some(self.str_at("an item's block ABI", c.abi_at.get_u32(i), c.abi_len.get_u32(i))?) } else { None },
            lifetimes: lifetimes_of(lifetimes),
            sans_io: flags & SANS_IO != 0,
            export_no_mangle: flags & EXPORT_NO_MANGLE != 0,
            export_name: flags & EXPORT_NAME != 0,
            wasm_import: flags & WASM_IMPORT != 0,
        }))
    }

    /// Visits every function item outside an `extern` block with an active attribute
    /// `no_mangle` or `export_name`, scanning only the in-memory `meta` column (zero file reads).
    pub fn each_export_candidate(&self, each: &mut dyn FnMut(ItemKey, Option<&'a str>, bool, bool)) -> Result<(), ItemsRecordError> {
        let c = &self.item_cols;
        let mask = u64::from(EXPORT_NO_MANGLE | EXPORT_NAME) << 24;
        for i in 0..self.items() {
            let meta = c.meta.get(i);
            if meta & mask == 0 {
                continue;
            }
            let flags = u8::try_from((meta >> 24) & 0xff).unwrap_or(0);
            let name_len = u32::try_from(meta & 0xffff).unwrap_or(0);
            let name = if flags & NAMED != 0 {
                Some(self.str_at("an item's name", c.name_at.get_u32(i), name_len)?)
            } else {
                None
            };
            each(self.item_key(i), name, flags & EXPORT_NO_MANGLE != 0, flags & EXPORT_NAME != 0);
        }
        Ok(())
    }

    pub fn identity(&self, key: ItemKey) -> Result<Option<ItemIdentity<'a>>, ItemsRecordError> {
        match self.find(T_ITEMS, key) {
            Some(i) => self.identity_at(i).map_err(ItemsRecordError::from),
            None => Ok(None),
        }
    }

    /// The lifetime parameters item `key`'s own generics declare (D155), read in place from
    /// its row; `None` for a key the record does not hold or a kind that declares none.
    pub fn declared_lifetimes(&self, key: ItemKey) -> Result<Option<u16>, ItemsRecordError> {
        Ok(self.identity(key)?.and_then(|i| i.lifetimes))
    }

    /// The own (GAT) lifetime parameters of the associated type of the trait `owner` whose
    /// name `named` accepts (D155: the front end asks by its name's hash, so the name is a
    /// test, not a string); `None` when the record holds no such member, or it is no
    /// associated type.
    pub fn assoc_lifetimes(&self, owner: ItemKey, named: impl Fn(&str) -> bool) -> Result<Option<u16>, ItemsRecordError> {
        let Some(members) = self.members(owner)? else { return Ok(None) };
        for m in members.iter() {
            let m = m?;
            if m.kind == ItemKind::TypeAlias && m.name.map_or(false, &named) {
                return Ok(m.lifetimes);
            }
        }
        Ok(None)
    }

    /// Merge owners with items in key order, visiting members in declaration order.
    /// Read even unflagged rows through the checked accessors. A stale file or
    /// invalid outline must fail the walk before a partial index can be published.
    pub fn enclosing_keys(&self) -> impl Iterator<Item = Result<ItemKey, ItemsRecordError>> + '_ {
        let mut items = 0..self.items();
        let mut owner = 0;
        let mut members: Option<Members<'_, 'a>> = None;
        let mut member = 0;
        let mut next = move || -> Result<Option<ItemKey>, ItemsRecordError> {
            loop {
                if let Some(rows) = members {
                    if member < rows.len() {
                        let i = member;
                        member += 1;
                        let row = rows.get(i)?.ok_or(ItemsRecordError::Short { what: "a member row", at: i })?;
                        if row.body_holds_items && matches!(row.kind, ItemKind::Function | ItemKind::Const) {
                            return Ok(Some(row.key));
                        }
                        continue;
                    }
                    members = None;
                }
                let Some(i) = items.next() else { return Ok(None) };
                let row = self.item_at(i)?.ok_or(ItemsRecordError::Short { what: "an item row", at: i })?;
                if row.body_holds_items && matches!(row.kind, ItemKind::Function | ItemKind::Const | ItemKind::Static) {
                    return Ok(Some(row.key));
                }
                if matches!(row.kind, ItemKind::Impl | ItemKind::Trait) {
                    members = self.members_for_item(&mut owner, row.key)?;
                    member = 0;
                }
            }
        };
        core::iter::from_fn(move || next().transpose())
    }

    pub fn item_at(&self, i: usize) -> Result<Option<ItemRow<'a>>, ItemsRecordError> {
        let Some(identity) = self.identity_at(i)? else { return Ok(None) };
        let c = &self.item_cols;
        let header_start = c.header_start.get_u32(i);
        let (text, impl_header) = match identity.at {
            Some(at @ At::File(file)) => {
                self.file_entry(file, identity.outline, |current, entry| {
                    let header = if header_start == NONE { None } else {
                        let start = current.outer_end(entry).min(entry.signature.end);
                        let header = entry.checked_in_file(blaze_surface::Range::new(start, entry.signature.end))?
                            .get(current.text())?.trim();
                        let (start, len) = span_in(current.text(), header)?;
                        Some(TextSpan { at, start, len })
                    };
                    Some((Some(TextSpan { at, start: entry.range.start, len: entry.range.len() }), header))
                })?.ok_or_else(|| ItemsRecordError::NoPlace { key: identity.key })?
            }
            Some(at) => (
                Some(TextSpan { at, start: c.start.get_u32(i), len: c.len.get_u32(i) }),
                (header_start != NONE).then(|| TextSpan { at, start: header_start, len: c.header_len.get_u32(i) }),
            ),
            None => (None, None),
        };
        Ok(Some(ItemRow { identity, text, impl_header }))
    }

    /// The item `key`: its kind, module, name and where its text is (questions 7 to 12);
    /// `Ok(None)` when the crate has no item with text under that key.
    pub fn item(&self, key: ItemKey) -> Result<Option<ItemRow<'a>>, ItemsRecordError> {
        match self.find(T_ITEMS, key) {
            Some(i) => self.item_at(i),
            None => Ok(None),
        }
    }

    /// How many impls the crate writes (question 14): the impl index of the crate is rows
    /// `0..impls()`, in (trait path, module, key) order, read in place.
    pub fn impls(&self) -> usize {
        self.counts[T_IMPLS]
    }

    /// Impl row `i`.
    pub fn impl_at(&self, i: usize) -> Result<Option<ImplRow<'a>>, ItemsRecordError> {
        if i >= self.counts[T_IMPLS] {
            return Ok(None);
        }
        let c = &self.impl_cols;
        let key = self.key_from_tail(Self::tail_at(c.keys, i));
        let meta = c.meta.get(i);
        let bits = u32::try_from(meta & 0xffff_ffff).unwrap_or(0);
        let head_byte = u8::try_from((meta >> 32) & 0xff).unwrap_or(0);
        let marks = u8::try_from((meta >> 40) & 0xff).unwrap_or(0);
        let arity = u16::try_from((meta >> 48) & 0xffff).unwrap_or(0);
        let trait_path = self.str_at("an impl's trait path", c.trait_at.get_u32(i), c.trait_len.get_u32(i))?;
        let self_path = self.str_at("an impl's self path", c.self_at.get_u32(i), c.self_len.get_u32(i))?;
        let roots = c.roots.get_u32(i);
        if roots & !(ROOT_TRAIT | ROOT_SELF) != 0 {
            return Err(ItemsRecordError::Roots { key, bits: roots });
        }
        Ok(Some(ImplRow {
            key,
            module: self.module_key(c.module.get_u32(i))?,
            trait_path: (!trait_path.is_empty()).then_some(trait_path),
            has_trait: marks & HAS_TRAIT != 0,
            bare: marks & BARE != 0,
            flags: ImplFlags::from_bits(bits).map_err(|_| ItemsRecordError::ImplFlags { key, bits })?,
            head: SelfHead::from_byte(head_byte, arity).ok_or(ItemsRecordError::Byte { what: "a self type's head", byte: head_byte })?,
            self_path: (!self_path.is_empty()).then_some(self_path),
            header_unread: marks & HEADER_UNREAD != 0,
            trait_unread: marks & TRAIT_UNREAD != 0,
            refused_call: marks & REFUSED_CALL != 0,
            trait_root: (roots & ROOT_TRAIT != 0).then(|| CrateItemKey(ContentId(*c.trait_root.get(i)))),
            self_root: (roots & ROOT_SELF != 0).then(|| CrateItemKey(ContentId(*c.self_root.get(i)))),
        }))
    }

    /// How many lang items the crate declares (question 15).
    pub fn langs(&self) -> usize {
        self.counts[T_LANGS]
    }

    /// Lang row `i`, in (name, key) order: a name twice in a row is the lang item declared twice.
    pub fn lang_at(&self, i: usize) -> Result<Option<(&'a str, ItemKey)>, ItemsRecordError> {
        if i >= self.counts[T_LANGS] {
            return Ok(None);
        }
        let (b, r) = (self.bytes, self.row(T_LANGS, i));
        Ok(Some((self.str_at("a lang item's name", le32(b, r + 32), le32(b, r + 36))?, key_at(b, r))))
    }

    /// The item `#[lang = "name"]` declares in this crate: the first by key when the crate
    /// declares it twice ([`ItemsRecord::lang_at`] shows both).
    pub fn lang(&self, name: &str) -> Result<Option<ItemKey>, ItemsRecordError> {
        let (mut lo, mut hi) = (0usize, self.counts[T_LANGS]);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.lang_at(mid)? {
                Some((n, _)) if n.as_bytes() < name.as_bytes() => lo = mid + 1,
                Some(_) | None => hi = mid,
            }
        }
        Ok(self.lang_at(lo)?.filter(|(n, _)| *n == name).map(|(_, k)| k))
    }

    /// How many macro definitions the crate has (question 21).
    pub fn macros(&self) -> usize {
        self.counts[T_MACROS]
    }

    /// Macro row `i`, in key order: [`ItemsRecord::macro_row`] of its key.
    pub fn macro_at(&self, i: usize) -> Result<Option<MacroRow<'a>>, ItemsRecordError> {
        if i >= self.counts[T_MACROS] {
            return Ok(None);
        }
        self.macro_row(key_at(self.bytes, self.row(T_MACROS, i)))
    }

    /// The persisted [`blaze_zir::nested::MacroEffect`] of macro `def` (D189, `ItemsRecord`
    /// v21), read in O(log M) without opening any source file or re-lexing macro text.
    pub fn macro_effect(&self, def: ItemKey) -> Result<Option<blaze_zir::nested::MacroEffect>, ItemsRecordError> {
        let Some(i) = self.find(T_MACROS, def) else { return Ok(None) };
        let (b, r) = (self.bytes, self.row(T_MACROS, i));
        let byte = b[r + 67];
        let effect = crate::macro_effect::decode_effect(byte).ok_or(ItemsRecordError::Byte { what: "a macro effect", byte })?;
        Ok(Some(effect))
    }

    /// The macro definition `def` (question 21): its name, module, export marks and where its
    /// body is.
    pub fn macro_row(&self, def: ItemKey) -> Result<Option<MacroRow<'a>>, ItemsRecordError> {
        let Some(i) = self.find(T_MACROS, def) else { return Ok(None) };
        let (b, r) = (self.bytes, self.row(T_MACROS, i));
        let (kind, flags, sub, effect_byte) = (b[r + 64], b[r + 65], b[r + 66], b[r + 67]);
        let effect = crate::macro_effect::decode_effect(effect_byte).ok_or(ItemsRecordError::Byte { what: "a macro effect", byte: effect_byte })?;
        let code = le32(b, r + 44);
        let (second_at, second_len) = (le32(b, r + 56), le32(b, r + 60));
        let (first, params) = match self.at_of(code)? {
            Some(at @ At::File(file)) => {
                self.file_entry(file, ItemIndex(le32(b, r + 68)), |current, item| {
                    let range = item.body?;
                    let span = |part: &str| {
                        let (start, len) = span_in(current.text(), part)?;
                        Some(TextSpan { at, start, len })
                    };
                    let body = span(crate::task::inside(item.checked_in_file(range)?.get(current.text())?))?;
                    let params = if flags & HAS_PARAMS != 0 {
                        let start = item.name?.end;
                        let between = item.checked_in_file(blaze_surface::Range::new(start, range.start))?
                            .get(current.text())?.trim();
                        Some(span(crate::task::inside(between))?)
                    } else { None };
                    Some((Some(body), params))
                })?.ok_or_else(|| ItemsRecordError::NoPlace { key: def })?
            }
            Some(At::Expansion(_)) | None => (
                self.span(code, le32(b, r + 48), le32(b, r + 52))?,
                if flags & HAS_PARAMS != 0 { self.span(code, second_at, second_len)? } else { None },
            ),
        };
        let body = match kind {
            BODY_RULES => MacroBodyAt::Rules(first),
            BODY_MACRO2 => MacroBodyAt::Macro2 { params, body: first },
            BODY_BUILTIN_FN => MacroBodyAt::BuiltinFn(self.str_at("a builtin macro's name", second_at, second_len)?),
            BODY_BUILTIN_OTHER => MacroBodyAt::BuiltinOther(CallShape::from_byte(sub).ok_or(ItemsRecordError::Byte { what: "a macro call shape", byte: sub })?),
            BODY_PROC => MacroBodyAt::Proc {
                kind: ProcKind::from_byte(sub).ok_or(ItemsRecordError::Byte { what: "a proc macro kind", byte: sub })?,
                helpers: self.str_at("a proc macro's helpers", second_at, second_len)?,
            },
            BODY_BUILTIN_DERIVE => MacroBodyAt::BuiltinDerive { helpers: self.str_at("a builtin derive's helpers", second_at, second_len)? },
            other => return Err(ItemsRecordError::Byte { what: "a macro body kind", byte: other }),
        };
        Ok(Some(MacroRow {
            key: def,
            name: self.str_at("a macro's name", le32(b, r + 36), le32(b, r + 40))?,
            module: self.module_key(le32(b, r + 32))?,
            export: flags & EXPORT != 0,
            local_inner: flags & LOCAL_INNER != 0,
            dollar_crate: if flags & HAS_DOLLAR_CRATE != 0 { Some(CrateItemKey(id_at(b, r + 72))) } else { None },
            effect,
            body,
        }))
    }

    /// The macro definition `def` as the solve's own [`MacroSrc`], its body's text read (and
    /// checked) through `read`: what [`crate::resolve::definition_of`] takes.
    pub fn macro_src(&self, def: ItemKey, read: &dyn Fn(TextOf<'_>) -> Option<&'a str>) -> Result<Option<MacroSrc<'a>>, ItemsRecordError> {
        let Some(row) = self.macro_row(def)? else { return Ok(None) };
        let text = |span: Option<TextSpan>| self.slice(span.ok_or(ItemsRecordError::NoPlace { key: def })?, read);
        let body = match row.body {
            MacroBodyAt::Rules(body) => MacroBody::Rules(text(body)?),
            MacroBodyAt::Macro2 { params, body } => MacroBody::Macro2 {
                params: match params {
                    Some(p) => Some(text(Some(p))?),
                    None => None,
                },
                body: text(body)?,
            },
            MacroBodyAt::BuiltinFn(name) => MacroBody::BuiltinFn(name),
            MacroBodyAt::BuiltinOther(shape) => MacroBody::BuiltinOther(shape),
            MacroBodyAt::Proc { kind, helpers } => MacroBody::Proc { kind, helpers },
            MacroBodyAt::BuiltinDerive { helpers } => MacroBody::BuiltinDerive { helpers },
        };
        Ok(Some(MacroSrc { name: row.name, body, module: row.module, export: row.export, local_inner: row.local_inner, dollar_crate: row.dollar_crate }))
    }

    /// Whether a definition can shadow this builtin name, without opening any macro bodies.
    pub(crate) fn has_shadowing_macro(&self, name: &str) -> Result<bool, ItemsRecordError> {
        let b = self.bytes;
        for i in 0..self.counts[T_MACROS] {
            let r = self.row(T_MACROS, i);
            if self.str_at("a macro's name", le32(b, r + 36), le32(b, r + 40))? == name
                && (b[r + 64] != BODY_BUILTIN_FN
                    || self.str_at("a builtin macro's name", le32(b, r + 56), le32(b, r + 60))? != name)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// How many module rows the record has (listed or not).
    pub fn modules(&self) -> usize {
        self.counts[T_MODULES]
    }

    /// Module row `i`, in key order.
    pub fn module_at(&self, i: usize) -> Result<Option<ModuleRow<'a>>, ItemsRecordError> {
        if i >= self.counts[T_MODULES] {
            return Ok(None);
        }
        let (b, r) = (self.bytes, self.row(T_MODULES, i));
        let (parent, flags) = (le32(b, r + 32), le32(b, r + 44));
        if flags & !(LISTED | MADE | HAS_PATH | MOD_SANS_IO | MOD_ANON_BLOCK) != 0
            || (flags & MADE != 0 && flags & LISTED == 0)
            || (flags & MOD_ANON_BLOCK != 0 && (flags & MADE == 0 || parent == NONE || idx(parent) == i))
        {
            return Err(ItemsRecordError::Byte { what: "anonymous module flags", byte: u8::try_from(flags).unwrap_or(u8::MAX) });
        }
        Ok(Some(ModuleRow {
            key: key_at(b, r),
            parent: if parent == NONE { None } else { Some(self.module_key(parent)?) },
            path: if flags & HAS_PATH != 0 { Some(self.str_at("a module's path", le32(b, r + 36), le32(b, r + 40))?) } else { None },
            listed: flags & LISTED != 0,
            made: flags & MADE != 0,
            origin: if flags & MOD_ANON_BLOCK != 0 {
                crate::blocks::ModuleOrigin::AnonBlock
            } else {
                crate::blocks::ModuleOrigin::Named
            },
            sans_io: flags & MOD_SANS_IO != 0,
        }))
    }

    /// The module `key`: its parent and its path `krate::a::b` (question 20).
    pub fn module(&self, key: ItemKey) -> Result<Option<ModuleRow<'a>>, ItemsRecordError> {
        match self.find(T_MODULES, key) {
            Some(i) => self.module_at(i),
            None => Ok(None),
        }
    }

    /// The cfg atoms the crate's text was lowered under, sorted as `Cfg::atoms` gives them
    /// (question 6), decoded on first ask.
    pub fn cfg_atoms(&self) -> Result<&[(&'a str, Option<&'a str>)], ItemsRecordError> {
        if let Some(atoms) = self.atoms.get() {
            return Ok(atoms.as_slice());
        }
        let b = self.bytes;
        let mut atoms = GuardedVec::with_capacity_in(self.counts[T_ATOMS], self.alloc);
        for i in 0..self.counts[T_ATOMS] {
            let r = self.row(T_ATOMS, i);
            let name = self.str_at("a cfg atom's name", le32(b, r), le32(b, r + 4))?;
            let value_at = le32(b, r + 8);
            let value = if value_at == NONE { None } else { Some(self.str_at("a cfg atom's value", value_at, le32(b, r + 12))?) };
            atoms.push((name, value));
        }
        Ok(self.atoms.get_or_init(|| atoms).as_slice())
    }
}

/// Load a crate's items record and the texts its rows point into on demand through the
/// caller's effect layer (a kept file, the store).
pub trait LoadItems<'a>: 'a {
    /// The items record of the crate at `krate` (an index of the keys the reader was given),
    /// 16-aligned, or `None` when none is kept.
    fn load(&self, krate: usize) -> Option<&'a [u8]>;

    /// An already-verified [`VerifiedItems`] proof for `krate` (rule 74), avoiding redundant
    /// column validation and UTF-8 checks on every job and stretch.
    fn load_verified(&self, _krate: usize) -> Option<VerifiedItems<'a>> {
        None
    }

    /// The text of the crate's file at `path` in its package, as it is now: the loader joins
    /// `path` onto the directory its world placed the crate's package at
    /// ([`PackagePath::in_package`]). The record checks the text against the digest it holds,
    /// so a loader need not.
    fn file(&self, krate: usize, path: PackagePath<'_>) -> Option<&'a str>;

    /// The text the macro call `call` of the crate expanded to, from the expansion's own
    /// record. The reader may retry after `None`.
    fn expansion(&self, krate: usize, call: ItemKey) -> Option<&'a str>;

    /// Return the FileItems and surface for this file of the snapshot. A text-backed loader
    /// produces the view once per file. A record-backed loader lends its already opened view.
    #[expect(clippy::too_many_arguments, reason = "a file snapshot's identity, syntax and allocator")]
    fn file_items(&self, krate: usize, index: u32, path: PackagePath<'_>, _surface: ContentId, edition: Edition, blaze: Option<edition::BlazeEdition>, alloc: Bump<'a>) -> Result<Option<CurrentFile<'a>>, ItemsRecordError> {
        let effective_blaze = blaze.or_else(|| edition::is_bl_file(path.as_str()).then_some(edition::BlazeEdition::LATEST));
        self.file(krate, path).map(|text| CurrentFile::from_text_with_edition(index, text, edition, effective_blaze, alloc)).transpose()
    }
}

/// The items of a set of crates, through their items records, each crate opened the first time
/// something asks about it: what the front end asks in place of each crate's [`CrateNames`]
/// tables. A question about a key of no crate given, or of a crate with no record kept, is
/// answered `Ok(None)`; a record that does not read, a text that is gone and a text that
/// changed are typed errors.
pub struct RecordItems<'a, L> {
    crates: crate::names_record::RecordCrates<'a>,
    open: GuardedVec<'a, OnceCell<Option<Result<ItemsRecord<'a>, ItemsRecordError>>>>,
    load: ARc<'a, L>,
    alloc: Alloc<'a>,
    bump: Bump<'a>,
}

impl<'a, L: LoadItems<'a>> RecordItems<'a, L> {
    /// `keys`: each crate by index, as `load` knows them. Nothing is read here.
    pub fn new(keys: &[CrateItemKey], load: L, bump: Bump<'a>) -> RecordItems<'a, L> {
        let alloc = bump.alloc();
        let crates = with alloc = alloc { crate::names_record::RecordCrates::new(keys) };
        let mut open = GuardedVec::with_capacity_in(keys.len(), alloc);
        open.extend((0..keys.len()).map(|_| OnceCell::new()));
        RecordItems { crates, open, load: Rc::new_in(load, alloc), alloc, bump }
    }

    /// The unique crate whose key `key` begins with (question 4). No record is opened.
    pub fn crate_of(&self, key: ItemKey) -> Option<usize> {
        self.crates.crate_of(key)
    }

    /// Open once and retain validation errors. Missing records return `Ok(None)`.
    /// A record for another crate returns [`ItemsRecordError::WrongCrateKey`].
    pub fn checked_record(&self, krate: usize) -> Result<Option<&ItemsRecord<'a>>, ItemsRecordError> {
        let Some(slot) = self.open.get(krate) else { return Ok(None) };
        slot
            .get_or_init(|| {
                let verified = self.load.load_verified(krate);
                let bytes = if verified.is_some() { None } else { Some(self.load.load(krate)?) };
                let load = self.load.clone();
                let alloc = self.alloc;
                let bump = self.bump;
                let source = move |index, path, surface, edition, blaze| load.file_items(krate, index, path, surface, edition, blaze, bump);
                let expected = self.crates.key(krate);
                let record = if let Some(proof) = verified {
                    ItemsRecord::from_verified_with_files(proof, alloc, source)
                } else {
                    match ItemsRecord::open_with_files(bytes?, alloc, source) {
                        Ok(record) => record,
                        Err(error) => return Some(Err(error)),
                    }
                };
                if record.key() == expected {
                    Some(Ok(record))
                } else {
                    Some(Err(ItemsRecordError::WrongCrateKey))
                }
            })
            .as_ref()
            .map(|answer| answer.as_ref().map_err(Clone::clone))
            .transpose()
    }

    /// What was decoded so far, summed over the crates opened.
    pub fn decoded(&self) -> ItemsDecoded {
        let mut sum = ItemsDecoded::default();
        for answer in self.open.iter().filter_map(|c| c.get()).flatten() {
            let Ok(r) = answer else { continue };
            let d = r.decoded();
            sum.crates = sum.crates.saturating_add(d.crates);
            sum.bytes = sum.bytes.saturating_add(d.bytes);
            sum.texts = sum.texts.saturating_add(d.texts);
            sum.text_bytes = sum.text_bytes.saturating_add(d.text_bytes);
            sum.string_checks = sum.string_checks.saturating_add(d.string_checks);
        }
        sum
    }

    fn of(&self, key: ItemKey) -> Result<Option<(usize, &ItemsRecord<'a>)>, ItemsRecordError> {
        let Some(krate) = self.crate_of(key) else { return Ok(None) };
        Ok(self.checked_record(krate)?.map(|record| (krate, record)))
    }

    /// The item `key` (questions 7 to 12): [`ItemsRecord::item`] of its crate.
    pub fn item(&self, key: ItemKey) -> Result<Option<ItemRow<'a>>, ItemsRecordError> {
        match self.of(key)? {
            Some((_, r)) => r.item(key),
            None => Ok(None),
        }
    }

    pub fn identity(&self, key: ItemKey) -> Result<Option<ItemIdentity<'a>>, ItemsRecordError> {
        match self.of(key)? {
            Some((_, record)) => record.identity(key),
            None => Ok(None),
        }
    }

    /// [`ItemsRecord::declared_lifetimes`] in the crate that holds `key` (D155).
    pub fn declared_lifetimes(&self, key: ItemKey) -> Result<Option<u16>, ItemsRecordError> {
        match self.of(key)? {
            Some((_, record)) => record.declared_lifetimes(key),
            None => Ok(None),
        }
    }

    /// [`ItemsRecord::assoc_lifetimes`] in the crate that holds the trait `owner` (D155).
    pub fn assoc_lifetimes(&self, owner: ItemKey, named: impl Fn(&str) -> bool) -> Result<Option<u16>, ItemsRecordError> {
        match self.of(owner)? {
            Some((_, record)) => record.assoc_lifetimes(owner, named),
            None => Ok(None),
        }
    }

    pub fn file_now(&self, krate: usize, file: u32) -> Result<&'a str, ItemsRecordError> {
        self.whole(krate, At::File(file))
    }

    /// The module an item is declared in (question 8): `Names::module_of`.
    pub fn module_of(&self, item: ItemKey) -> Result<Option<ItemKey>, ItemsRecordError> {
        Ok(self.identity(item)?.map(|row| row.module))
    }

    /// The stretch `span` of a text of crate `krate`, the text asked of the loader and checked
    /// against the record's digest once.
    pub fn text(&self, krate: usize, span: TextSpan) -> Result<&'a str, ItemsRecordError> {
        let record = self.checked_record(krate)?.ok_or(ItemsRecordError::Short { what: "a crate with an items record", at: krate })?;
        record.slice(span, &|which| self.read(krate, which))
    }

    /// The whole text `at` of crate `krate` (question 19: a row of the front end's text table).
    pub fn whole(&self, krate: usize, at: At) -> Result<&'a str, ItemsRecordError> {
        let record = self.checked_record(krate)?.ok_or(ItemsRecordError::Short { what: "a crate with an items record", at: krate })?;
        record.whole(at, &|which| self.read(krate, which))
    }

    fn read(&self, krate: usize, which: TextOf<'_>) -> Option<&'a str> {
        match which {
            TextOf::File { path, .. } => self.load.file(krate, path),
            TextOf::Expansion { call } => self.load.expansion(krate, call),
        }
    }

    /// An item's whole text (question 7): `Names::item_text(key).text`. `Ok(None)` for no such
    /// item; an item the record has no place for is [`ItemsRecordError::NoPlace`].
    pub fn item_text(&self, key: ItemKey) -> Result<Option<&'a str>, ItemsRecordError> {
        let Some((krate, record)) = self.of(key)? else { return Ok(None) };
        let Some(row) = record.item(key)? else { return Ok(None) };
        self.text(krate, row.text.ok_or(ItemsRecordError::NoPlace { key })?).map(Some)
    }

    /// A trait's or an impl's members (question 13): `Names::members`, read in place.
    pub fn members(&self, owner: ItemKey) -> Result<Option<Members<'_, 'a>>, ItemsRecordError> {
        match self.of(owner)? {
            Some((_, r)) => r.members(owner),
            None => Ok(None),
        }
    }

    /// A member's whole text; `owner` says which crate.
    pub fn member_text(&self, owner: ItemKey, member: &MemberRow<'a>) -> Result<&'a str, ItemsRecordError> {
        let krate = self.crate_of(owner).ok_or(ItemsRecordError::NoPlace { key: member.key })?;
        self.text(krate, member.text.ok_or(ItemsRecordError::NoPlace { key: member.key })?)
    }

    /// The macro definition `def` (question 21): `Names::macro_src`.
    pub fn macro_src(&self, def: ItemKey) -> Result<Option<MacroSrc<'a>>, ItemsRecordError> {
        match self.of(def)? {
            Some((krate, r)) => r.macro_src(def, &|which| self.read(krate, which)),
            None => Ok(None),
        }
    }

    /// The module `key` (question 20).
    pub fn module(&self, key: ItemKey) -> Result<Option<ModuleRow<'a>>, ItemsRecordError> {
        match self.of(key)? {
            Some((_, r)) => r.module(key),
            None => Ok(None),
        }
    }
}

/// `find` and the file digests against their scalar twins, the code they replaced.
#[cfg(test)]
mod twins {
    use std::vec::Vec as StdVec;

    use blaze_id::{ContentId, ItemKey};
    use blaze_sim::{Broke, Config};

    use super::FileItemsId;

    #[test]
    fn rejects_unrepresentable_section_padding() {
        assert_eq!(super::aligned_len(super::ALIGN - 1).expect("fits"), super::ALIGN);
        assert!(matches!(super::aligned_len(usize::MAX), Err(super::ItemsRecordError::TooBig { .. })));
        assert!(matches!(super::aligned_len(usize::MAX >> 1), Err(super::ItemsRecordError::TooBig { .. })));
    }

    #[test]
    fn malformed_record_preserves_the_open_error() {
        struct Truncated;
        impl<'a> super::LoadItems<'a> for Truncated {
            fn load(&self, _: usize) -> Option<&'a [u8]> { Some(&[]) }
            fn file(&self, _: usize, _: super::PackagePath<'_>) -> Option<&'a str> { None }
            fn expansion(&self, _: usize, _: ItemKey) -> Option<&'a str> { None }
        }
        let id = ContentId::of("blaze-scope malformed items test", b"crate");
        let items = super::RecordItems::new(&[blaze_id::CrateItemKey(id)], Truncated, crate::tests::SyncFrame::leaked());
        assert!(matches!(items.checked_record(1), Ok(None)));
        assert!(matches!(items.checked_record(0), Err(super::ItemsRecordError::Unaligned | super::ItemsRecordError::NotThisRecord)));
        assert!(matches!(items.item(ItemKey(id)), Err(super::ItemsRecordError::Unaligned | super::ItemsRecordError::NotThisRecord)));
        assert!(items.file_now(0, 0).is_err());
        assert_eq!(items.decoded().crates, 0);
    }

    #[test]
    fn linkage_uses_active_meta_items() {
        use super::{EXPORT_NAME, EXPORT_NO_MANGLE, ItemsRecordError, WASM_IMPORT, linkage_flags};
        let alloc = crate::tests::SyncFrame::leaked().alloc();
        let cfg = crate::task::Cfg::from_atoms(&[("on", None)], alloc);
        let krate = blaze_id::CrateItemKey(ContentId::of("blaze-scope linkage test", b"items"));
        for (source, flags) in [
            (r#"#[link(name = "wasm_import_module")] extern "C" {}"#, 0),
            (r##"#[link(name = r#", wasm_import_module = "x""#, /* wasm_import_module = "y" */ kind = "static")] extern {}"##, 0),
            (r#"#[link(cfg(wasm_import_module = "x"), wasm_import_module_extra = "y")] extern {}"#, 0),
            (r#"#[other(wasm_import_module = "x")] extern {}"#, 0),
            (r#"#[link(wasm_import_module = b"bytes")] extern {}"#, 0),
            (r##"#[link /* ( */ ( /* a */ wasm_import_module /* , */ = r#"env"#, )] extern {}"##, WASM_IMPORT),
            (r#"#[cfg_attr(off, link(wasm_import_module = "x"))] extern {}"#, 0),
            (r#"#[cfg_attr(on, link(wasm_import_module = "x"))] extern {}"#, WASM_IMPORT),
            (r#"#[cfg_attr(on, cfg_attr(off, link(wasm_import_module = "x")))] extern {}"#, 0),
            (r#"#[cfg_attr(on, cfg_attr(on, link(wasm_import_module = "x")))] extern {}"#, WASM_IMPORT),
            (r#"#[doc = "export_name"] fn no_mangle() {}"#, 0),
            ("#[cfg_attr(on, unsafe(no_mangle))] fn f() {}", EXPORT_NO_MANGLE),
            (r#"#[cfg_attr(on, cfg_attr(on, no_mangle), export_name = "x")] fn f() {}"#, EXPORT_NO_MANGLE | EXPORT_NAME),
            (r#"#[unsafe(export_name = concat!("x"))] fn f() {}"#, EXPORT_NAME),
        ] {
            let outline = blaze_zir::file_items::outline(source, blaze_surface::Edition::E2021, alloc);
            let (_, item) = outline.children(None).next().expect("an item");
            assert_eq!(linkage_flags(source, &outline, item, krate, &cfg).expect("read linkage"), flags, "{source}");
        }
        assert!(!super::wasm_import_attr("r#\u{200e}\u{200e}link(wasm_import_module = \"x\")"));
        let source = r#"#[cfg_attr(not(on, off), link(wasm_import_module = "x"))] extern {}"#;
        let outline = blaze_zir::file_items::outline(source, blaze_surface::Edition::E2021, alloc);
        let (_, item) = outline.children(None).next().expect("an item");
        assert!(matches!(linkage_flags(source, &outline, item, krate, &cfg), Err(ItemsRecordError::LinkageCfg { .. })));
    }

    #[test]
    fn sans_io_after_many_inner_attributes() {
        let mut source = "#![doc = \"a\"]\n".repeat(257);
        source.push_str("#![blaze /* lead */ :: /* marker */ sans_io]\n");
        assert!(super::has_leading_inner_sans_io(&source, super::scan_attr_bracket));
    }

    #[test]
    fn prepared_item_rows_are_canonical_and_scan_source_linearly() {
        use core::cell::Cell;
        use core::fmt::Write as _;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::crate_scope::{Ready, resolve_by_records};
        use crate::graph::Sysroot;
        use crate::resolve::{CrateInput, SourceTexts, aligned};
        use crate::task::Serial;
        use super::{ItemsPar, ItemsRecord, encode_for, encode_for_par, plant, sans_io};

        struct Shuffled(Cell<bool>);
        impl ItemsPar for Shuffled {
            fn for_each<T: Send>(&self, tasks: &mut [T], run: impl Fn(&mut T) + Sync) {
                if tasks.len() > 1 {
                    self.0.set(true);
                }
                for task in tasks.iter_mut().skip(1).step_by(2).rev() {
                    run(task);
                }
                for task in tasks.iter_mut().step_by(2).rev() {
                    run(task);
                }
            }
        }

        struct Files<'a>(&'a str);
        impl<'a> SourceTexts<'a> for Files<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                if krate != 0 {
                    return None;
                }
                match path {
                    "/items/lib.rs" => Some(self.0),
                    "/items/pure.rs" => Some("#![blaze::sans_io]\npub struct FilePure<'a>(&'a u8);"),
                    "/items/ffi.rs" => Some(r#"
#[link(wasm_import_module = "env")]
extern "C" { pub fn import_one(); pub fn import_two(); }
extern "system" { pub fn host_call(); }
"#),
                    _ => None,
                }
            }
        }

        let mut source = std::string::String::from(
            "#![no_core]\n// sans_io scan fixture\npub mod pure;\npub mod ffi;\n\
             pub mod inline { #![blaze :: sans_io] pub fn inline_pure() {} }\n\
             pub struct Owner; impl Owner { pub fn member(&self) {} }\n",
        );
        for i in 0..256 {
            writeln!(source, "// sans_io mention {i}\npub fn ordinary_{i}() {{}}").expect("write fixture");
        }
        let texts = Files(&source);
        let input = CrateInput {
            name: "items",
            key: blaze_id::CrateItemKey(ContentId::of("blaze-scope item row preparation", b"items")),
            edition: Edition::E2021,
            implicit: Implicit {
                std: StdIs::Rust,
                prelude: Prelude::Rust(edition::Edition::Edition2021),
                proc_macro: false,
                entry: false,
            },
            root: "/items/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let (solved, _) = resolve_by_records(
            &[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), bump,
        ).expect("solve multi-file crate");
        let names = solved[0].names;
        let linear = |scanned| scanned <= 2 * source.len();
        for grain in [false, true] {
            sans_io::SCAN_BYTES.with(|n| n.set(0));
            let serial = encode_for(names, grain, alloc).expect("serial encoding");
            let scanned = sans_io::SCAN_BYTES.with(Cell::get);
            assert!(scanned >= source.len() && linear(scanned), "source scan counted {scanned} bytes for a {}-byte file", source.len());

            let schedule = Shuffled(Cell::new(false));
            let shuffled = encode_for_par(names, grain, &schedule, alloc).expect("shuffled encoding");
            assert!(schedule.0.get(), "the fixture must run more than one task");
            assert_eq!(serial.as_slice(), shuffled.as_slice(), "grain={grain}");

            let mut record = ItemsRecord::open(aligned(&serial, bump), alloc).expect("read items");
            assert_eq!(record.files(), 3);
            assert_eq!(record.impls(), 1);
            assert_eq!(record.owned_members(), 1);
            record.use_solved_texts(names, bump);
            for file in 0..u32::try_from(record.files()).expect("file count fits the wire field") {
                let direct = record.snapshot(file, |s| *s).map_err(super::ItemsRecordError::from).expect("solved file");
                let wire = record.current_file(file).expect("materialized FileItems");
                assert_eq!(direct.id(), FileItemsId::of(direct.text()).0);
                assert_eq!(direct.id(), wire.view.file());
                assert_eq!(direct.surface(), wire.surface);
                assert_eq!(direct.text(), wire.text);
                let super::Snapshot::Solved { source, .. } = direct else { panic!("expected a solved outline") };
                assert_eq!(source.outline.items().len(), wire.view.len());
                for (item, entry) in source.outline.items().iter().zip(wire.view.items()) {
                    assert_eq!(*item, entry.item);
                    assert_eq!(direct.outer_end(item), wire.view.outer_attrs(&entry.item).end);
                }
            }
            let mut pure = 0;
            let mut foreign = 0;
            let mut ordinary = 0;
            for i in 0..record.items() {
                let id = record.identity_at(i).expect("decode identity").expect("item");
                match id.name {
                    Some("FilePure" | "inline_pure") if !id.ctor => {
                        assert!(id.sans_io);
                        pure += 1;
                    }
                    Some("import_one" | "import_two") => {
                        assert_eq!(id.foreign, Some("C"));
                        assert!(id.wasm_import);
                        foreign += 1;
                    }
                    Some("host_call") => {
                        assert_eq!(id.foreign, Some("system"));
                        assert!(!id.wasm_import);
                        foreign += 1;
                    }
                    Some(name) if name.starts_with("ordinary_") => {
                        assert!(!id.sans_io);
                        ordinary += 1;
                    }
                    Some(_) | None => {}
                }
                assert_eq!(id.sans_io, super::item_in_sans_io_scope(names, id.key, id.module));
            }
            assert_eq!((pure, foreign, ordinary), (2, 3, 256));
        }

        sans_io::SCAN_BYTES.with(|n| n.set(0));
        let planted = plant::PLANT.with(|p| {
            let previous = p.replace(plant::Plant::RescanSansIo);
            let result = encode_for(names, false, alloc);
            p.set(previous);
            result
        });
        planted.expect("the plant changes work, not the answers");
        let scanned = sans_io::SCAN_BYTES.with(Cell::get);
        assert!(!linear(scanned), "the linear scan oracle accepted planted prefix rescans ({scanned} bytes)");
    }

    #[test]
    fn sans_io_intervals_match_prefix_lexing_at_every_boundary() {
        use super::{enclosing_block_has_sans_io, guard, sans_io::{DEPTH_LIMIT, SansIoFileIndex}};
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.bump().alloc();
        let chars = r###"
        // sans_io
        /* { /* nested } */ } */
        { #![doc = r##"]" }}"##] #![blaze :: sans_io]
          { #![blaze::sans_io] nested }
          '{' '}' b'}' '\u{7d}' '🦀' 'lifetime "}" // }
        } outside { #![blaze::sans_io] open
        "###;
        let deep = std::format!(
            "{}{{ #![blaze::sans_io] at_limit }}{{ {{ #![blaze::sans_io] past_limit }} {}",
            "{".repeat(DEPTH_LIMIT - 1),
            "}".repeat(DEPTH_LIMIT),
        );
        for text in [chars, deep.as_str(), "{ #![blaze::sans_io] }", "{ #![bad[ } { #![blaze::sans_io] }"] {
            with alloc = alloc {
                let mut intervals = guard(blaze_own::cap::Vec::new(), alloc);
                let index = SansIoFileIndex::new(text, &mut intervals.0);
                for offset in 0..=text.len() + 1 {
                    assert_eq!(
                        index.contains(intervals.0.as_slice(), offset),
                        enclosing_block_has_sans_io(text, offset),
                        "scope at byte {offset} of {text:?}",
                    );
                }
            }
        }
    }

    /// The width of an item row (`T_ITEMS`'s), with its 32-byte key first.
    const WIDTH: usize = 80;

    /// The twin of `find`: the binary search it was, word first, over `count` rows of `WIDTH`.
    fn find_by_halving(bytes: &[u8], count: usize, key: &[u8; 32]) -> Option<usize> {
        let (mut lo, mut hi) = (0usize, count);
        let want = u64::from_be_bytes(key[..8].try_into().expect("32 bytes"));
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let row = mid * WIDTH;
            let word = u64::from_be_bytes(bytes[row..row + 8].try_into().expect("a row is 80 bytes"));
            match word.cmp(&want).then_with(|| bytes[row + 8..row + 32].cmp(&key[8..])) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// Over drawn tables of distinct keys, `find_keyed`, which `find` calls, finds each held key
    /// where the halving does and refuses each absent one as it does: tables of one crate's
    /// keys (one head, as a record's are, byte 8's `INNER` bit drawn), of two heads, of spread
    /// keys, and keys sought of the table's crate and of others (one ending a few rows in).
    /// Prints nothing.
    #[test]
    fn find_answers_what_the_halving_did() {
        blaze_sim::check(Config::cases(400), |tape| {
            let heads: [[u8; 8]; 3] = [*b"cratehd1", *b"cratehd2", *b"cratehd0"];
            let shape = tape.index(3, "shape");
            let draw = |tape: &blaze_sim::Tape| {
                let mut key = [0u8; 32];
                tape.fill(&mut key, "key");
                match shape {
                    0 => key[..8].copy_from_slice(&heads[0]),
                    1 => key[..8].copy_from_slice(&heads[tape.index(2, "head")]),
                    _ => {}
                }
                if tape.coin("inner") {
                    key[8] |= ItemKey::INNER;
                }
                key
            };
            let foreign = |tape: &blaze_sim::Tape| {
                let mut key = draw(tape);
                key[..8].copy_from_slice(&heads[tape.index(3, "foreign head")]);
                key
            };
            let mut keys: StdVec<[u8; 32]> = tape.vec(0..=300, "keys", draw);
            keys.sort_unstable();
            keys.dedup();
            let mut bytes = StdVec::with_capacity(keys.len() * WIDTH);
            for key in &keys {
                bytes.extend_from_slice(key);
                bytes.extend_from_slice(&[0x5a; WIDTH - 32]);
            }
            let mut sought = keys.clone();
            sought.extend(tape.vec(0..=30, "absent", draw));
            sought.extend(tape.vec(0..=10, "of other crates", foreign));
            for key in &sought {
                let (new, old) = (super::find_keyed(&bytes, WIDTH, key), find_by_halving(&bytes, keys.len(), key));
                if new != old {
                    return Err(Broke::Oracle(std::format!("{key:x?}: find_keyed {new:?}, halving {old:?}")));
                }
                if new.is_some() != keys.contains(key) {
                    return Err(Broke::Oracle(std::format!("{key:x?}: held is not found, or absent is")));
                }
            }
            Ok(())
        });
    }

    /// The batch of file digests is the digest of each file alone, for drawn crates of files of
    /// every size class blake3 treats apart (empty, under a block, a chunk, many chunks).
    /// Prints nothing.
    #[test]
    fn file_digests_in_a_batch_are_each_files() {
        let heap = blaze_own::testing::heap().alloc();
        blaze_sim::check(Config::cases(200), |tape| {
            // Every size class blake3 treats apart, and a byte either side of 1, 2, 4, 8 and 16
            // chunks (and on them), where the tree changes shape.
            const SIZES: [usize; 25] = [
                0, 1, 63, 64, 65, 1023, 1024, 1025, 2047, 2048, 2049, 3072, 4095, 4096, 4097, 5121, 8191,
                8192, 8193, 9000, 16383, 16384, 16385, 17 * 1024 + 3, 33 * 1024 + 1,
            ];
            let files: StdVec<StdVec<u8>> = tape.vec(0..=20, "files", |tape| {
                let len = SIZES[tape.index(SIZES.len(), "size")];
                let mut text = std::vec![0u8; len];
                tape.fill(&mut text, "text");
                text
            });
            let texts: StdVec<&[u8]> = files.iter().map(|file| file.as_slice()).collect();
            let batch = with alloc = heap { FileItemsId::of_each(&texts) };
            if batch.len() != texts.len() {
                return Err(Broke::Oracle("the batch gave another count of digests".into()));
            }
            for (text, got) in texts.iter().zip(batch) {
                let got = got.map_err(|why| Broke::Oracle(std::format!("the batch rejected its digest slots: {why:?}")))?;
                if got.0 != ContentId::of(super::FILE_ITEMS_DOMAIN, text) {
                    return Err(Broke::Oracle(std::format!("the batch digest of a {}-byte file differs", text.len())));
                }
                // And the same bytes streamed in drawn pieces (the hasher's lazily merged
                // stack, another path of blaze-blake3 than the batch's one-shot tree).
                let mut streamed = blaze_ids::Hasher::new(super::FILE_ITEMS_DOMAIN);
                let mut at = 0;
                while at < text.len() {
                    let take = match tape.below(3, "piece kind") {
                        0 => tape.index(70, "a block or so"),
                        1 => (1usize << tape.below(5, "chunks")) * 1024,
                        _ => text.len() - at,
                    }
                    .min(text.len() - at);
                    streamed.update(&text[at..at + take]);
                    at += take;
                }
                if got.0 != streamed.finish() {
                    return Err(Broke::Oracle(std::format!("the batch digest of a {}-byte file differs from it streamed", text.len())));
                }
            }
            Ok(())
        });
    }

    /// Per-file CSR index (`file_item_indices`) matches a full `0..items()` scan for every file
    /// (including an empty file, multi-item files, macro-expanded items excluded from file lists,
    /// and out-of-range file indices); `find_item_prefix` matches every item key and rejects
    /// absent/foreign prefixes. Corrupt or pre-inventory bytes cannot certify code.
    #[test]
    fn file_item_indices_and_prefix_lookup_match_full_scan() -> Result<(), super::ItemsRecordError> {
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::crate_scope::{Ready, resolve_by_records};
        use crate::graph::Sysroot;
        use crate::resolve::{At, CrateInput, SourceTexts, aligned};
        use crate::task::Serial;

        struct MapTexts(&'static [(&'static str, &'static str)]);
        impl<'a> SourceTexts<'a> for MapTexts {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0).then(|| self.0.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)).flatten()
            }
        }

        const LIB: &str = "#![no_core]\npub mod a;\npub mod b;\npub mod empty;\nmacro_rules! mk { () => { pub fn expanded() {} } }\nmk!();\npub struct Root;\npub fn root_fn() {}\n";
        const A: &str = "pub struct A1;\npub fn a_fn() -> u8 { fn local() {} 1 }\nimpl A1 { pub fn m(&self) { fn local() {} } }\n";
        const B: &str = "pub const B_CONST: u8 = { fn local() {} 2 };\npub static B_STAT: u8 = { fn local() {} 3 };\npub fn b_fn() {}\n";
        const EMPTY: &str = "// no items here\n";
        const FILES: &[(&str, &str)] = &[
            ("/k0/lib.rs", LIB),
            ("/k0/a.rs", A),
            ("/k0/b.rs", B),
            ("/k0/empty.rs", EMPTY),
        ];
        let texts: &'static MapTexts = std::boxed::Box::leak(std::boxed::Box::new(MapTexts(FILES)));
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "k0",
            key: blaze_id::CrateItemKey(ContentId::of("blaze-scope file_index test", b"k0")),
            edition: Edition::E2021,
            implicit,
            root: "/k0/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let g = bump.alloc();
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), bump)
            .expect("solve multi-file crate");
        let bytes = super::encode(solved[0].names, g).expect("encode items record");
        let aligned_bytes = aligned(&bytes, bump);
        let mut record = super::ItemsRecord::open(aligned_bytes, g).expect("open items record");
        let mut extended = bytes.to_vec();
        extended.push(0);
        assert!(super::VerifiedItems::check_header(aligned(&extended, bump)).is_err());
        let mut oversized = bytes.to_vec();
        let field = 8 + 4 * super::buckets::F_BUCKETS_COUNT;
        oversized[field..field + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(super::VerifiedItems::check_header(aligned(&oversized, bump)),
            Err(super::ItemsRecordError::Short { what: "impl filings", .. })));
        let expected = solved[0].names.code_inventory(g).expect("complete solve");
        let inventory = record.code_inventory_checked(g).expect("complete record");
        assert!(!expected.expansions.is_empty());
        assert_eq!(inventory.expansions, expected.expansions);
        let mut corrupt = bytes.to_vec();
        corrupt[super::HEADER + 8..super::HEADER + 12].copy_from_slice(&u32::MAX.to_le_bytes());
        let bad = super::ItemsRecord::open(aligned(&corrupt, bump), g).expect("ordinary tables intact");
        assert!(matches!(bad.code_inventory_checked(g), Err(super::IncompleteReason::InvalidInventory)),
            "invalid edge count must fail before allocation");
        assert_eq!(record.files(), 4, "4 files recorded");
        assert!(record.items() >= 8, "items recorded across files and expansion");
        assert!(matches!(record.enclosing_keys().next(), Some(Err(super::ItemsRecordError::Gone { file: Some(_), .. }))));
        record.use_solved_texts(solved[0].names, bump);
        let enclosing = record.enclosing_keys().collect::<Result<StdVec<_>, _>>().expect("checked keys");
        assert_eq!(enclosing.len(), 4, "function, method, const and static contain locals");
        for file in 0..4 {
            record.current_file(file).expect("materialize FileItems");
        }
        // A refused read can recover. A proven absence stays memoized.
        let ready = record.current_file(0)?;
        let first = core::cell::Cell::new(true);
        let missing = core::cell::Cell::new(false);
        let reader = super::ItemsRecord::open_with_files(aligned_bytes, g, move |file, _, _, _, _| {
            if first.replace(false) {
                return Err(super::ItemsRecordError::FileItemsUnavailable {
                    file, what: "payload released", why: super::OpenRefusal::Released { bytes: 1 },
                });
            }
            if file == 1 {
                assert!(!missing.replace(true), "proven absence queried twice");
                return Ok(None);
            }
            Ok(Some(ready))
        })?;
        assert!(matches!(reader.current_file(0), Err(super::ItemsRecordError::FileItemsUnavailable { .. })));
        reader.current_file(0)?;
        for _ in 0..2 {
            assert!(matches!(reader.current_file(1), Err(super::ItemsRecordError::Gone { file: Some(1), .. })));
        }
        assert_eq!(record.enclosing_keys().collect::<Result<StdVec<_>, _>>().expect("wire keys"), enclosing);

        // Compare `file_item_indices(file)` against a full scan for every file + OOB file.
        for file in 0..=u32::try_from(record.files()).expect("fits") {
            let expected: StdVec<usize> = (0..record.items())
                .filter(|&idx| matches!(record.identity_at(idx).expect("id"), Some(id) if id.at == Some(At::File(file))))
                .collect();
            let got: StdVec<usize> = record.file_item_indices(file).expect("file_item_indices").collect();
            assert_eq!(got, expected, "file_item_indices({file}) must match full scan");
        }
        // Verify `find_item_prefix` finds every item row and rejects absent/foreign prefixes.
        for idx in 0..record.items() {
            let id = record.identity_at(idx).expect("id").expect("present");
            let mut first = [0u8; 16];
            first.copy_from_slice(&id.key.0.0[..16]);
            assert_eq!(record.find_item_prefix(&first), super::ItemPrefix::One(idx), "item {idx} found by prefix");
        }
        let mut absent = [0xffu8; 16];
        absent[..8].copy_from_slice(&record.key().prefix());
        assert_eq!(record.find_item_prefix(&absent), super::ItemPrefix::Absent);
        let foreign = [0x00u8; 16];
        assert_eq!(record.find_item_prefix(&foreign), super::ItemPrefix::Absent);

        // v24 can have a zero-byte inventory despite a complete solve.
        let mut old = bytes.to_vec();
        old[4..8].copy_from_slice(&24u32.to_le_bytes());
        assert!(matches!(super::ItemsRecord::open(aligned(&old, bump), g), Err(super::ItemsRecordError::NotThisRecord)));
        Ok(())
    }

    /// Regression test for massive crates (e.g. `aws_sdk_ec2`) whose Section 3 (`items`) record
    /// panicked a worker `Frame` when `out` doubled past its initial `at + strings` capacity
    /// while intermediate section buffers (`member_buf`, `owned`, `item_rows`, `strings`) had
    /// already abandoned 2x-3x bump bytes. Pre-sizing every table buffer and covering all tail
    /// sections (`grain`, `owners`, `variants`, `buckets`, `values`) in `out`'s initial capacity
    /// keeps abandoned bump bytes well below the encoded record length and succeeds inside a
    /// tight frame.
    #[test]
    fn large_items_record_presizes_output_and_avoids_bump_doubling() {
        use core::fmt::Write as _;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::crate_scope::{Ready, resolve_by_records};
        use crate::graph::Sysroot;
        use crate::resolve::{CrateInput, SourceTexts, aligned};
        use crate::task::Serial;

        struct OneFile<'a>(&'a str, &'a str);
        impl<'a> SourceTexts<'a> for OneFile<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == self.0).then_some(self.1)
            }
        }

        let mut src = std::string::String::with_capacity(256 << 10);
        src.push_str("#![no_core]\nmacro_rules! sym_name { ($s:literal) => { $s }; }\npub trait Op { fn name(&self) -> u32; }\n");
        const STRUCTS: usize = 300;
        const METHODS: usize = 10;
        const ENUMS: usize = 120;
        const VARIANTS: usize = 6;
        const LONG_ATTRS: usize = 16;
        let long_prefix = "very_long_generated_abi_symbol_prefix_".repeat(7);
        assert!(long_prefix.len() > 240);
        for i in 0..LONG_ATTRS {
            let _ = writeln!(src, "#[export_name = sym_name!(\"{long_prefix}exp_{i}\")]\npub extern \"C\" fn exported_{i}() {{}}");
        }
        // Also exercise a long (>240-byte) refused attr value so `ByteCounter` in `values::text_len` is covered.
        let _ = writeln!(src, "#[export_name = missing_macro!(\"{long_prefix}refused\")]\npub extern \"C\" fn exported_refused() {{}}");
        src.push_str("extern \"C\" {\n");
        for i in 0..LONG_ATTRS {
            let _ = writeln!(src, "    #[link_name = sym_name!(\"{long_prefix}lnk_{i}\")]\n    fn linked_{i}();");
        }
        src.push_str("}\n");
        for i in 0..STRUCTS {
            let _ = writeln!(src, "pub struct S{i}(pub u32);");
            let _ = writeln!(src, "impl S{i} {{");
            for m in 0..METHODS {
                let _ = writeln!(src, "    pub fn m{m}(&self) -> u32 {{ self.0 }}");
            }
            src.push_str("}\n");
            let _ = writeln!(src, "impl Op for S{i} {{ fn name(&self) -> u32 {{ {i} }} }}");
        }
        for e in 0..ENUMS {
            let _ = write!(src, "pub enum E{e} {{");
            for v in 0..VARIANTS {
                let _ = write!(src, " V{v},");
            }
            src.push_str(" }\n");
        }
        let texts = OneFile("/big/lib.rs", src.as_str());
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "big_items_crate",
            key: blaze_id::CrateItemKey(ContentId::of("blaze-scope large items test", b"big_items_crate")),
            edition: Edition::E2021,
            implicit,
            root: "/big/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let solve_frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("solve frame");
        let solve_erased = blaze_own::Erased::new(&solve_frame);
        let solve_bump = solve_erased.bump();
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), solve_bump)
            .expect("solve large crate");
        let krate = solved.first().expect("one solved crate").names;
        assert_eq!(krate.values.len(), LONG_ATTRS * 2 + 1, "all long macro-expanded export_name/link_name attrs recorded");

        for include_grain in [false, true] {
            let enc_frame = blaze_mem::Frame::with_reserve(16 << 20, blaze_mem::Tag::Nameres).expect("encode frame");
            let enc_erased = blaze_own::Erased::new(&enc_frame);
            let enc_bump = enc_erased.bump();
            let enc_alloc = enc_bump.alloc();
            let bytes = super::encode_for(krate, include_grain, enc_alloc).expect("encode large items record");
            let abandoned = enc_frame.abandoned().bytes;
            let len = bytes.len();
            assert!(len > 100_000, "synthetic crate should produce a substantial items record (got {len} bytes)");
            assert!(
                abandoned < u64::try_from(len).unwrap_or(u64::MAX),
                "pre-sized encode_for(include_grain={include_grain}) abandoned {abandoned} bytes for a {len}-byte record (peak {})",
                enc_frame.peak()
            );
            let record = super::ItemsRecord::open(aligned(&bytes, enc_bump), enc_alloc).expect("open large items record");
            assert!(record.items() >= STRUCTS * 3 + ENUMS, "items count");
            assert_eq!(record.impls(), STRUCTS * 2, "impls count");
            assert_eq!(record.owned_members(), STRUCTS * (METHODS + 1) + 1, "owned members count");
            assert_eq!(record.variant_rows(), ENUMS * VARIANTS, "variants count");
            let mut ok_long = 0usize;
            let mut err_long = 0usize;
            for row in krate.values.iter() {
                match record.attr_value(row.item, row.attr).expect("read attr value").expect("present") {
                    Ok(s) if s.len() > 240 => ok_long += 1,
                    Err(crate::attr_values::RowRefusal::Recorded(w)) if w.len() > 240 => err_long += 1,
                    other => panic!("unexpected attr value round-trip: {other:?}"),
                }
            }
            assert_eq!(ok_long, LONG_ATTRS * 2, "all resolved >240-byte export_name/link_name values must round-trip");
            assert_eq!(err_long, 1, "refused >240-byte attr value must round-trip");
        }

        // Also verify `names_record::encode` keeps bump abandonment low on the same large crate.
        let names_frame = blaze_mem::Frame::with_reserve(16 << 20, blaze_mem::Tag::Nameres).expect("names encode frame");
        let names_erased = blaze_own::Erased::new(&names_frame);
        let names_bump = names_erased.bump();
        let names_bytes = crate::names_record::encode(blaze_own::Arena::of(names_bump), krate).expect("encode large names record");
        let names_abandoned = names_frame.abandoned().bytes;
        assert!(
            names_abandoned < u64::try_from(names_bytes.len()).unwrap_or(u64::MAX).saturating_mul(2),
            "names_record::encode abandoned {names_abandoned} bytes for a {}-byte record",
            names_bytes.len()
        );
        let proof = crate::names_record::Verified::check(aligned(&names_bytes, names_bump)).expect("verify large names record");
        assert_eq!(proof.key(), input.key);
    }

    /// Crates with many distinct long (>160-byte) item, member, macro, and cfg-atom strings must
    /// neither rehash `Strings::seen` nor reallocate `Strings::bytes` after row buffers are placed
    /// above them on the bump allocator.
    #[test]
    fn many_distinct_long_strings_do_not_reallocate_string_table() {
        use core::fmt::Write as _;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::crate_scope::{Ready, resolve_by_records};
        use crate::graph::Sysroot;
        use crate::resolve::{CrateInput, SourceTexts, aligned};
        use crate::task::Serial;

        // Direct test of `Strings` pre-intern + materialize: 1,000 distinct 256-byte strings
        // produce zero abandoned bump bytes and zero reallocation on subsequent `put` lookups.
        {
            const N: usize = 1_000;
            let frame = blaze_mem::Frame::with_reserve(4 << 20, blaze_mem::Tag::Nameres).expect("strings frame");
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.bump().alloc();
            let prefix = "long_distinct_string_".repeat(12);
            assert!(prefix.len() > 240);
            let owned_strs: StdVec<std::string::String> = (0..N).map(|i| std::format!("{prefix}{i}")).collect();
            let mut strings = super::Strings::new(alloc);
            for s in owned_strs.iter() {
                strings.plan(s.as_str()).expect("plan");
            }
            strings.materialize();
            let bytes_ptr = strings.bytes.as_ptr();
            let bytes_cap = strings.bytes.capacity();
            let abandoned_after_mat = frame.abandoned().bytes;
            // Allocate something above `strings` (just as row buffers sit above `strings`).
            let _above = crate::guarded::GuardedVec::<u8>::with_capacity_in(4096, alloc);
            for s in owned_strs.iter() {
                let (at, len) = strings.put(s.as_str()).expect("put");
                let start = usize::try_from(at).expect("fits");
                let end = start + usize::try_from(len).expect("fits");
                assert_eq!(&strings.bytes[start..end], s.as_bytes());
            }
            assert_eq!(strings.bytes.as_ptr(), bytes_ptr, "strings.bytes must not reallocate");
            assert_eq!(strings.bytes.capacity(), bytes_cap, "strings.bytes capacity must stay exact");
            assert_eq!(abandoned_after_mat, 0, "pre-interning + materialize must abandon 0 bump bytes");
            assert_eq!(frame.abandoned().bytes, 0, "subsequent puts must abandon 0 bump bytes");
        }

        // End-to-end crate with many distinct long item, member, macro, and cfg-atom strings.
        struct OneFile<'a>(&'a str, &'a str);
        impl<'a> SourceTexts<'a> for OneFile<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == self.0).then_some(self.1)
            }
        }
        let long_prefix = "very_long_distinct_identifier_".repeat(6);
        assert!(long_prefix.len() > 160);
        let mut src = std::string::String::with_capacity(256 << 10);
        src.push_str("#![no_core]\n");
        const COUNT: usize = 80;
        for i in 0..COUNT {
            let _ = writeln!(src, "pub struct {long_prefix}Struct_{i};");
            let _ = writeln!(src, "impl {long_prefix}Struct_{i} {{");
            let _ = writeln!(src, "    pub fn {long_prefix}method_{i}(&self) {{}}");
            src.push_str("}\n");
        }
        for m in 0..20usize {
            let _ = writeln!(src, "macro_rules! {long_prefix}macro_{m} {{ () => {{}} }}");
        }
        let cfg_keys: StdVec<std::string::String> = (0..30usize).map(|i| std::format!("{long_prefix}cfg_k_{i}")).collect();
        let cfg_vals: StdVec<std::string::String> = (0..30usize).map(|i| std::format!("{long_prefix}cfg_v_{i}")).collect();
        let cfg_pairs: StdVec<(&str, Option<&str>)> = cfg_keys
            .iter()
            .zip(cfg_vals.iter())
            .map(|(k, v)| (k.as_str(), Some(v.as_str())))
            .collect();
        let texts = OneFile("/long_strings/lib.rs", src.as_str());
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "long_strings_crate",
            key: blaze_id::CrateItemKey(ContentId::of("blaze-scope long strings test", b"long_strings_crate")),
            edition: Edition::E2021,
            implicit,
            root: "/long_strings/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &cfg_pairs,
            #[cfg(feature = "build-script")]
            script: None,
        };
        let solve_frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("solve frame");
        let solve_erased = blaze_own::Erased::new(&solve_frame);
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), solve_erased.bump())
            .expect("solve long strings crate");
        let krate = solved.first().expect("solved crate").names;

        let enc_frame = blaze_mem::Frame::with_reserve(16 << 20, blaze_mem::Tag::Nameres).expect("encode frame");
        let enc_erased = blaze_own::Erased::new(&enc_frame);
        let enc_bump = enc_erased.bump();
        let bytes = super::encode_for(krate, false, enc_bump.alloc()).expect("encode long strings items record");
        assert!(
            enc_frame.abandoned().bytes < u64::try_from(bytes.len()).unwrap_or(u64::MAX),
            "long-strings items encode abandoned {} bytes for a {}-byte record",
            enc_frame.abandoned().bytes,
            bytes.len()
        );
        let record = super::ItemsRecord::open(aligned(&bytes, enc_bump), enc_bump.alloc()).expect("open long strings items record");
        assert_eq!(record.impls(), COUNT);
        assert_eq!(record.owned_members(), COUNT);
        assert_eq!(record.macros(), 20);
        assert!(record.cfg_atoms().expect("cfg atoms").len() >= 30);
    }

    /// Heavily repeated names and unnamed members must reserve `Strings::seen` for the exact
    /// unique string count (not total row count), preserve exact first-use byte order, and
    /// never reallocate `Strings::bytes` or `Strings::seen` during subsequent `put` lookups.
    #[test]
    fn repeated_and_unnamed_strings_reserve_only_unique_entries() {
        use core::fmt::Write as _;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::crate_scope::{Ready, resolve_by_records};
        use crate::graph::Sysroot;
        use crate::resolve::{CrateInput, SourceTexts, aligned};
        use crate::task::Serial;

        // Direct test: 50,000 occurrences across only 6 unique strings must use strictly
        // O(unique) bump bytes (never proportional to 50,000 occurrences) and abandon 0 bytes.
        {
            const UNIQUE: [&str; 6] = ["zeta", "alpha", "build", "set_id", "clone", "default"];
            let frame = blaze_mem::Frame::with_reserve(2 << 20, blaze_mem::Tag::Nameres).expect("frame");
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.bump().alloc();
            let mut strings = super::Strings::new(alloc);
            for i in 0..50_000usize {
                strings.plan(UNIQUE[i % UNIQUE.len()]).expect("plan");
            }
            strings.materialize();
            assert_eq!(strings.seen.len(), UNIQUE.len());
            assert!(
                frame.used() < 4096,
                "50,000 duplicate occurrences of 6 unique strings must use O(unique) frame bytes (<4 KiB), used {}",
                frame.used()
            );
            let expected_bytes: std::string::String = UNIQUE.iter().copied().collect();
            assert_eq!(strings.bytes.as_slice(), expected_bytes.as_bytes(), "first-use order must be preserved");
            assert_eq!(strings.bytes.capacity(), expected_bytes.len(), "bytes capacity must be exact");
            let bytes_ptr = strings.bytes.as_ptr();
            let _above = crate::guarded::GuardedVec::<u8>::with_capacity_in(4096, alloc);
            for s in UNIQUE {
                let (at, len) = strings.put(s).expect("put");
                let start = usize::try_from(at).expect("fits");
                let end = start + usize::try_from(len).expect("fits");
                assert_eq!(&strings.bytes[start..end], s.as_bytes());
            }
            assert_eq!(strings.bytes.as_ptr(), bytes_ptr, "bytes must not reallocate");
            assert_eq!(frame.abandoned().bytes, 0, "zero bump bytes abandoned");
        }

        // End-to-end crate: many impls with unnamed macro-call members + heavily repeated method names.
        struct OneFile<'a>(&'a str, &'a str);
        impl<'a> SourceTexts<'a> for OneFile<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == self.0).then_some(self.1)
            }
        }
        let mut src = std::string::String::with_capacity(64 << 10);
        src.push_str("#![no_core]\nmacro_rules! noop_member { () => {}; }\n");
        const OWNERS: usize = 120;
        for i in 0..OWNERS {
            let _ = writeln!(src, "pub struct R{i};");
            let _ = writeln!(src, "impl R{i} {{");
            src.push_str("    noop_member!();\n");
            src.push_str("    noop_member!();\n");
            src.push_str("    pub fn build(&self) {}\n");
            src.push_str("    pub fn clone_it(&self) {}\n");
            src.push_str("    pub fn get(&self) {}\n");
            src.push_str("}\n");
        }
        let texts = OneFile("/rep/lib.rs", src.as_str());
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "repeated_strings_crate",
            key: blaze_id::CrateItemKey(ContentId::of("blaze-scope repeated strings test", b"repeated_strings_crate")),
            edition: Edition::E2021,
            implicit,
            root: "/rep/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let solve_frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("solve frame");
        let solve_erased = blaze_own::Erased::new(&solve_frame);
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), solve_erased.bump())
            .expect("solve repeated strings crate");
        let krate = solved.first().expect("solved crate").names;
        let enc_frame = blaze_mem::Frame::with_reserve(8 << 20, blaze_mem::Tag::Nameres).expect("encode frame");
        let enc_erased = blaze_own::Erased::new(&enc_frame);
        let enc_bump = enc_erased.bump();
        let bytes = super::encode_for(krate, false, enc_bump.alloc()).expect("encode repeated strings items record");
        assert!(
            enc_frame.abandoned().bytes < u64::try_from(bytes.len()).unwrap_or(u64::MAX),
            "repeated-strings encode abandoned {} bytes for a {}-byte record",
            enc_frame.abandoned().bytes,
            bytes.len()
        );
        let record = super::ItemsRecord::open(aligned(&bytes, enc_bump), enc_bump.alloc()).expect("open repeated strings items record");
        assert_eq!(record.impls(), OWNERS);
        assert_eq!(record.owned_members(), OWNERS * 3);
    }
}
