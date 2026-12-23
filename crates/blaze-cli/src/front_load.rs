//! The front end's [`Load`] over the store (end-state.md D157, STORE LOAD).
//!
//! front2 checks a body over `Records` (front2 source.rs), which asks a [`Load`] for a crate's
//! names section, its items section and the texts their rows point into, each the first time
//! a question reaches it. Live request sections take precedence. Unchanged sections are
//! read from its `CrateScope` record ([`crate::names::sections`]: the record names.rs `run`
//! files), found by the record's key as the request machine gave it (an [`Input`]); the texts
//! come from the world's trees (`/<tree>/<path>`: the checkout, the toolchain's packs, the
//! fetched packages' packs) through blaze-scope's [`SourceTexts`].
//!
//! - A record the store does not hold is [`LoadError::NotInStore`], naming its key: the caller
//!   asks the machine to make it (the pull). Nothing here makes, guesses or retries.
//! - A record read under one crate's name must be that crate's: both sections carry their
//!   crate's key, checked once at the read ([`crate_records`]); a mismatch is
//!   [`LoadError::OtherCrate`].
//! - Each section is copied once, 16-aligned, into the caller's allocator (the store's
//!   `get_into` reads a record into a frame; the records' readers need 16-aligned bytes). It is
//!   then read in place for the command: nothing decodes it whole and no second cache holds it.
//! - A macro call's expansion text (piece 16; runtime.md plan row B3) is read from the committed
//!   store snapshot only when `Load::expansion` asks for its directory key. A call the directory
//!   names no text for, a record the store lacks (`ExpansionRecordsError::Missing`, naming the
//!   call and key) or a damaged row is answered none and filed in [`StoreLoad::unserved`].

use core::cell::RefCell;

use blaze_drive::{Input, Key, Name};
use blaze_core::SharedSet;
use blaze_core::wait::{Deadline, Monotonic, WaitError, Waited, wait_shared};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ladder::front2::source::{Load, LoadedExpansion};
use blaze_own::{Alloc, Bump, SharedAlloc};
use blaze_scope::items_record::{CurrentFile, ItemsRecordError, OpenRefusal, StoreRefusal, VerifiedItems};
use blaze_scope::names_record::{NamesRecordError, Verified, VerifiedModules};
use blaze_scope::package_path::PackagePath;
use blaze_scope::resolve::SourceTexts;
use bstd::cx::Cx;
use bstd::mem::Frame;
use bstd::sync::CachePadded;

use blaze_scope::expansion_records::{
    Entry as ExpansionEntry, ExpansionRecord, ExpansionRecordsError, OpenedExpansion, ScratchBump, StretchBump,
};

use crate::CliError;
use crate::names::expansion_texts::ExpansionTexts;
use crate::names::sections::{self, SectionsError};
use crate::store::{Store, StoreSnapshot};
use crate::work::FileEdition;

/// Why front_load.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A crate's by-need open failed: its slot keeps the failure's words, one `&'static str`
    /// handed to every asker of that crate (a `OnceLock` shared by the workers, so each later
    /// ask gets the same refusal); the error is formatted into them and ended.
    SaidInSlot,
    /// The callback inspected a copy so it could reenter the loader.
    UnservedErrorCopy,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SaidInSlot => "said-in-slot: a crate's by-need open failed; its shared slot keeps the failure's words, returned to every asker of the crate, so nothing reads it as opened",
            Ignore::UnservedErrorCopy => "unserved-error-copy: the callback saw the copy and the log retains the original error",
        }
    }
}

/// One crate's names and items sections, read from its `CrateScope` record, each 16-aligned.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CrateRecords<'n> {
    pub key: CrateItemKey,
    /// Present checkout surfaces in the drive record's read list, sorted by
    /// subject. A directory module's surface identifies the slot that owns its bodies.
    pub file_slots: &'n [blaze_ids::ContentId],
    pub names: &'n [u8],
    /// The names section's one form check this process (rule 74): every later read of `names`
    /// opens it from here, in O(1), with no check again.
    pub names_proof: Verified<'n>,
    /// The exports (`BZCS`) section's verification proof (rule 74), enabling zero-copy
    /// `DepRecord::open` for record-backed D189 `BodyDeps` without re-verifying bytes.
    pub exports_proof: blaze_scope::scope_record::Verified<'n>,
    pub items: &'n [u8],
    /// The items section's one form and UTF-8 check this process (rule 74): every later job or
    /// stretch opens `ItemsRecord` from here in O(1), with no re-check of columns or strings.
    pub items_proof: VerifiedItems<'n>,
    /// The items section's edition, read by its one check at the load ([`checked_records`]):
    /// what a reader that needs only the edition takes, never opening the section again (a
    /// proc-macro caller's edition, run_names.rs; before 2026-11-18 every names-records build
    /// opened every crate's items section for it, re-checking its strings).
    pub edition: blaze_surface::Edition,
    /// The call directory. Text and origin columns stay in their own store records.
    pub expansions: ExpansionTexts<'n>,
}

/// Why a crate's sections could not be served (rule: blaze-cli front_load.rs).
#[derive(Debug)]
pub(crate) enum LoadError {
    /// The store holds no record at the key the machine gave for `name`: the caller has it made.
    NotInStore { name: Name, at: Key },
    /// The bytes at the key are not a whole record of this tool's form.
    NotWhole { name: Name, why: &'static str },
    /// The record's payload is not a `CrateScope` payload of this form.
    Sections { name: Name, error: SectionsError },
    /// The exports section does not open as this build's `scope_record::VERSION` (catches stale
    /// `CrateScope` records whose expansion directory points to an older `RECORD_FORM`).
    Exports { name: Name, error: blaze_scope::crate_scope::RecordRead },
    /// A section does not open as its record.
    Names { name: Name, error: NamesRecordError },
    Items { name: Name, error: ItemsRecordError },
    /// The expansion texts section does not open.
    Expansions { name: Name, error: ExpansionRecordsError },
    /// The record read under crate `asked`'s name holds crate `found`'s section `which`.
    OtherCrate { name: Name, asked: CrateItemKey, found: CrateItemKey, which: &'static str },
    /// The store could not be read.
    Store(CliError),
}

impl core::fmt::Display for LoadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            LoadError::NotInStore { name, at } => write!(f, "not in the store: {name:?} at key {at:?} (rule: front_load.rs)"),
            LoadError::NotWhole { name, why } => write!(f, "the record of {name:?} is not a whole record: {why} (rule: front_load.rs)"),
            LoadError::Sections { name, error } => write!(f, "the record of {name:?}: {error}"),
            LoadError::Exports { name, error } => write!(f, "the exports section of {name:?} does not open: {error:?} (rule: front_load.rs)"),
            LoadError::Names { name, error } => write!(f, "the names section of {name:?} does not open: {error:?} (rule: front_load.rs)"),
            LoadError::Items { name, error } => write!(f, "the items section of {name:?} does not open: {error:?} (rule: front_load.rs)"),
            LoadError::Expansions { name, error } => write!(f, "the expansion texts of {name:?}: {error}"),
            LoadError::OtherCrate { name, asked, found, which } => {
                write!(f, "the record of {name:?} holds the {which} section of crate {found:?}, not of {asked:?} (rule: front_load.rs)")
            }
            LoadError::Store(error) => write!(f, "the store: {error}"),
        }
    }
}

/// The sections of a `CrateScope` record's `payload` copied 16-aligned into `bump` when the
/// caller's `payload` does not live for `'n`.
pub(crate) fn crate_records<'n>(name: Name, payload: &[u8], key: CrateItemKey, bump: Bump<'n>) -> Result<CrateRecords<'n>, LoadError> {
    let parts = sections::sections(payload).map_err(|error| LoadError::Sections { name, error })?;
    let exports = blaze_scope::resolve::aligned(parts.exports, bump);
    let names = blaze_scope::resolve::aligned(parts.names, bump);
    let items = blaze_scope::resolve::aligned(parts.items, bump);
    let expansions = blaze_scope::resolve::aligned(parts.expansions, bump);
    checked_records(name, key, exports, names, items, expansions, bump.alloc())
}

/// Zero-copy twin of [`crate_records`] when `payload` lives for `'n` (e.g. store `mmap`):
/// borrows each 16-byte-aligned section directly in place with zero copy.
pub(crate) fn crate_records_in_place<'n>(name: Name, payload: &'n [u8], key: CrateItemKey, bump: Bump<'n>) -> Result<CrateRecords<'n>, LoadError> {
    let parts = sections::sections(payload).map_err(|error| LoadError::Sections { name, error })?;
    let exports = blaze_scope::resolve::aligned_ref(parts.exports, bump);
    let names = blaze_scope::resolve::aligned_ref(parts.names, bump);
    let items = blaze_scope::resolve::aligned_ref(parts.items, bump);
    let expansions = blaze_scope::resolve::aligned_ref(parts.expansions, bump);
    checked_records(name, key, exports, names, items, expansions, bump.alloc())
}

/// A crate's sections, each 16-aligned where it lies (copied by [`crate_records`], or in
/// a segment's mapping, engine_records.rs), checked once as `key`'s (rule 74).
pub(crate) fn checked_records<'n>(
    name: Name,
    key: CrateItemKey,
    exports: &'n [u8],
    names: &'n [u8],
    items: &'n [u8],
    expansions: &'n [u8],
    _alloc: Alloc<'n>,
) -> Result<CrateRecords<'n>, LoadError> {
    let exports_proof = blaze_scope::scope_record::Verified::check(exports).map_err(|error| LoadError::Exports { name, error })?;
    let expansions = ExpansionTexts::open(expansions).map_err(|error| LoadError::Expansions { name, error })?;
    let names_proof = Verified::check(names).map_err(|error| LoadError::Names { name, error })?;
    let found = names_proof.key();
    if found != key {
        return Err(LoadError::OtherCrate { name, asked: key, found, which: "names" });
    }
    // The section's one form + UTF-8 check this command (rule 74): its key checked, its proof
    // and edition kept beside it so every job and stretch opens `ItemsRecord` in O(1).
    let items_proof = VerifiedItems::check(items).map_err(|error| LoadError::Items { name, error })?;
    let (found, edition) = (items_proof.key(), items_proof.edition());
    if found != key {
        return Err(LoadError::OtherCrate { name, asked: key, found, which: "items" });
    }
    let exports_found = exports_proof.key();
    if exports_found != key {
        return Err(LoadError::OtherCrate { name, asked: key, found: exports_found, which: "exports" });
    }
    Ok(CrateRecords { key, file_slots: &[], names, names_proof, exports_proof, items, items_proof, edition, expansions })
}

/// O(1) lazy-validated variant of [`checked_records`] for in-place local CAS records
/// (`engine_records::InPlace`): verifies headers, alignment, all section bounds, column headers,
/// crate keys, edition, `CrateRoot`, `scope_record::VERSION` on `exports`, and expansion
/// directory upfront, deferring module scope `ScopeView::read`, variant UTF-8, and `ItemsRecord`
/// string UTF-8 checks until accessed.
pub(crate) fn checked_records_lazy<'n>(
    name: Name,
    key: CrateItemKey,
    exports: &'n [u8],
    names: &'n [u8],
    items: &'n [u8],
    expansions: &'n [u8],
) -> Result<CrateRecords<'n>, LoadError> {
    let exports_proof = blaze_scope::scope_record::Verified::check_header(exports).map_err(|error| LoadError::Exports { name, error })?;
    let expansions = ExpansionTexts::open(expansions).map_err(|error| LoadError::Expansions { name, error })?;
    let names_proof = Verified::check_header(names).map_err(|error| LoadError::Names { name, error })?;
    let found = names_proof.key();
    if found != key {
        return Err(LoadError::OtherCrate { name, asked: key, found, which: "names" });
    }
    let items_proof = VerifiedItems::check_header(items).map_err(|error| LoadError::Items { name, error })?;
    let (found, edition) = (items_proof.key(), items_proof.edition());
    if found != key {
        return Err(LoadError::OtherCrate { name, asked: key, found, which: "items" });
    }
    let exports_found = exports_proof.key();
    if exports_found != key {
        return Err(LoadError::OtherCrate { name, asked: key, found: exports_found, which: "exports" });
    }
    Ok(CrateRecords { key, file_slots: &[], names, names_proof, exports_proof, items, items_proof, edition, expansions })
}

/// The crate `key`'s sections from the record `input` names, read from `store` by its key
/// (`input.at`) in place and copied into `alloc` ([`crate_records`]). Expansion text records are
/// opened later by `StoreLoad::expansion`.
pub(crate) fn read_crate<'n>(cx: &Cx, store: &mut dyn Store<'n>, input: &Input, key: CrateItemKey, bump: Bump<'n>) -> Result<CrateRecords<'n>, LoadError> {
    let cx = cx.span("front load: read a crate's records");
    let Some(held) = store.get(&cx, input.at).map_err(LoadError::Store)? else {
        return Err(LoadError::NotInStore { name: input.name, at: input.at });
    };
    match blaze_drive::record::open(held.bytes) {
        Ok(blaze_drive::record::Stored::Whole(view)) => {
            let mut slots = blaze_own::Vec::from_iter_in(view.reads().filter_map(|(name, out)| {
                (name.kind == blaze_drive::Kind::Surface && out != blaze_drive::key::ABSENT).then_some(name.subject)
            }), bump);
            slots.sort_unstable();
            let mut records = crate_records_in_place(input.name, view.payload, key, bump)?;
            records.file_slots = slots.into_bump_slice();
            Ok(records)
        }
        Ok(blaze_drive::record::Stored::Shape(_)) => Err(LoadError::NotWhole { name: input.name, why: "a shape record, which holds no payload" }),
        Err(_) => Err(LoadError::NotWhole { name: input.name, why: "its bytes are not a record of this tool's form" }),
    }
}

/// One crate of a check scope whose `CrateScope` record is not opened when its scope is made: it
/// is opened at the first question about it ([`ScopeRecords`], piece C (a)). What its readers
/// need without its record is here: its names input (the record's key), its crate key, its place
/// in the crate list, its name and its package's directory.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Unopened {
    pub(crate) input: Input,
    pub(crate) key: CrateItemKey,
    pub(crate) world_at: usize,
    pub(crate) name: &'static str,
    pub(crate) package: &'static str,
}

/// Pure support crates in the pinned toolchain. Avoid eagerly opening their
/// CrateScope records (~29 MB). Unknown providers must remain visible, and
/// an ordinary library with one of these names is never a toolchain row.
fn is_lang_crate_name(name: &str) -> bool {
    !matches!(name,
        "libc" | "gimli" | "object" | "addr2line" | "hashbrown" | "miniz_oxide"
        | "adler2" | "memchr" | "rustc_demangle" | "cfg_if" | "unwind" | "std_detect"
        | "rustc_std_workspace_core" | "rustc_std_workspace_alloc" | "rustc_std_workspace_std"
        | "compiler_builtins" | "test" | "proc_macro"
    )
}

/// Select the checkout's copy of a Blaze library for all its lang items.
/// Keep reader positions unchanged for ordinary lookups and diagnostics.
pub(crate) fn lang_places_of(
    checked: &blaze_world::check_scope::CheckScope<'_>,
    list: &impl blaze_world::crate_list::CrateGraph<'static>,
    mut emit: impl FnMut(usize),
) {
    use blaze_world::check_scope::Seen;
    let sysroot = list.sysroot();
    let readers = checked.readers();
    // The shelf stores library names in the graph. Require the exact workspace
    // package too, since unrelated packages can export the same library name.
    // Count before emitting: the shelf can precede the member, and two pinned
    // providers must both reach the index for LangTwice.
    let mut providers = [
        ("blaze-own", "blaze_own", false, 0usize),
        ("blaze-machine", "blaze_machine", false, 0),
        ("blaze-std", "bstd", false, 0),
    ];
    for place in checked.lang_places() {
        let (at, seen) = readers[place];
        let name = list.name(at);
        for (package, lib, member, pinned) in &mut providers {
            if name == *lib {
                if matches!(seen, Seen::Linked { toolchain: true }) {
                    *pinned += 1;
                } else if list.member_package(at) == Some(*package) {
                    *member = true;
                }
            }
        }
    }
    for place in checked.lang_places() {
        let (at, seen) = readers[place];
        if matches!(seen, Seen::Linked { toolchain: true }) {
            let name = list.name(at);
            let shadowed = providers.iter().any(|&(_, lib, member, pinned)| member && pinned == 1 && name == lib);
            if shadowed || (!sysroot.contains(&Some(at)) && !is_lang_crate_name(name)) {
                continue;
            }
        }
        emit(place);
    }
}

/// THE REQUEST'S SCOPE RECORDS OPENED BY NEED (piece C (a)): each crate's `CrateScope` record
/// read in place from the committed snapshot and its sections checked once a request
/// (front_load.rs `checked_records` through engine_records.rs `open_record`, rule 74), at the
/// first question of any body job about it, and the same borrow for every later one, on any
/// worker: one slot a crate of the list, by its place. A crate no question reaches is never
/// opened. A record that does not open is kept as the words of why, so every job that asks it
/// refuses its bodies by those words ([`StoreLoad::refused`]), never answers without it (rule 3).
///
/// FLOOR: the crates the request's body checks ask a question of, each opened once; the ratio is
/// [`ByNeedCounts::opened`] over that, 1.0 by construction (a slot opens once). Before, every
/// crate of every opened scope was opened at the setup (tempo, one edited body: 773 records,
/// 823 MB checked).
/// Content-addressed CAS key for a pack/dependency file's encoded `(surface, FileItems)` record.
/// Built purely from registered `blaze_drive::key` primitives (`FILE_SOURCE_DOMAIN`,
/// `CONTENT_DOMAIN`, `VALUE_DOMAIN`, `TASK_DOMAIN`) and covering all four ZIR
/// outliner domains, the pack-`FileItems` producer digest derived from the running
/// binary's build ID and build configuration, the file edition, and the file text's
/// `FILE_DOMAIN` digest (rules 21, 52 and 54).
pub(crate) fn pack_file_items_key(file: u32, edition: impl Into<FileEdition>, text_digest: ContentId) -> Result<Key, ItemsRecordError> {
    Ok(pack_file_items_key_with_producer_and_version(
        edition,
        text_digest,
        crate::producers::pack_file_items_source().map_err(|what| ItemsRecordError::FileItemsUnavailable {
            file, what, why: OpenRefusal::Found,
        })?,
        blaze_scope::items_record::VERSION,
    ))
}

#[cfg(test)]
fn pack_file_items_key_with_producer(
    edition: blaze_surface::Edition,
    text_digest: ContentId,
    producer_digest: [u8; 32],
) -> Key {
    pack_file_items_key_with_producer_and_version(
        edition,
        text_digest,
        producer_digest,
        blaze_scope::items_record::VERSION,
    )
}

pub(crate) fn pack_file_items_key_with_producer_and_version(
    edition: impl Into<FileEdition>,
    text_digest: ContentId,
    producer_digest: [u8; 32],
    items_record_version: u32,
) -> Key {
    let edition = edition.into();
    let source = blaze_drive::key::file_source(text_digest, edition.byte());
    let name = Name::new(blaze_drive::Kind::FileItems, text_digest);
    let base = blaze_drive::key::content_key(b"pack-file-items-v4");
    let reads = [
        (Name::new(blaze_drive::Kind::FileItems, blaze_drive::key::content_key(&[edition.syntax.byte()]).0), blaze_drive::key::ABSENT),
        (Name::new(blaze_drive::Kind::FileItems, blaze_drive::key::content_key(blaze_zir::SURFACE_DOMAIN.as_bytes()).0), blaze_drive::key::ABSENT),
        (Name::new(blaze_drive::Kind::FileItems, blaze_drive::key::content_key(blaze_zir::ITEM_DOMAIN.as_bytes()).0), blaze_drive::key::ABSENT),
        (Name::new(blaze_drive::Kind::FileItems, blaze_drive::key::content_key(blaze_zir::SIGNATURE_DOMAIN.as_bytes()).0), blaze_drive::key::ABSENT),
        (Name::new(blaze_drive::Kind::FileItems, blaze_drive::key::content_key(blaze_zir::NAMES_DOMAIN.as_bytes()).0), blaze_drive::key::ABSENT),
        (Name::new(blaze_drive::Kind::FileItems, ContentId(producer_digest)), blaze_drive::key::ABSENT),
        (Name::new(blaze_drive::Kind::FileItems, blaze_drive::key::content_key(&items_record_version.to_le_bytes()).0), blaze_drive::key::ABSENT),
    ];
    let tool = blaze_drive::Tool(blaze_drive::key::value_key(base, &reads).0);
    blaze_drive::key::task_key(tool, name, &source)
}

/// Encodes the 16-aligned `blaze_drive::record` header (`PAYLOAD_ALIGN = 16`) for a cached
/// pack/dependency `FileItems` CAS record, so callers can place `[head | file_items]` into one
/// 16-aligned buffer and committed CAS reads open `FileItemsView` zero-copy.
pub(crate) fn pack_file_items_head<'a>(
    key: Key,
    text_digest: ContentId,
    surface: ContentId,
    file_items_len: usize,
    head_alloc: Alloc<'a>,
) -> blaze_drive::record::Encoded<'a> {
    let name = Name::new(blaze_drive::Kind::FileItems, key.0);
    blaze_drive::record::write_plain_head(name, text_digest, surface, &[], file_items_len, head_alloc)
}

/// The scope loader accepts a file number and a static finding for local failures.
pub(crate) fn pack_head_refusal(file: u32, error: blaze_drive::record::EncodeError) -> ItemsRecordError {
    use blaze_drive::record::EncodeError;
    let what = match error {
        EncodeError::Count(_) => "pack FileItems record length exceeds u32",
        EncodeError::Size => "pack FileItems record size overflow",
        EncodeError::Alignment => "pack FileItems record alignment cannot be zero",
        EncodeError::Alloc(blaze_own::AllocFailure::CapacityOverflow { .. }) => "pack FileItems header exceeds allocation capacity",
        EncodeError::Alloc(blaze_own::AllocFailure::Refused { .. }) => "could not allocate pack FileItems header",
    };
    ItemsRecordError::FileItemsUnavailable { file, what, why: OpenRefusal::Found }
}

/// One FileItemsRoot schema and one immutable slice for this cell's entire life.
#[derive(Default)]
pub(crate) struct FileItemsCheck {
    checked: std::sync::OnceLock<Result<(), blaze_own::Box<blaze_format::FormatError, blaze_mem::Kept>>>,
    #[cfg(test)]
    validations: core::sync::atomic::AtomicUsize,
}

impl FileItemsCheck {
    /// # Safety
    /// Every call on this cell must supply the same immutable allocation, offset and
    /// length. Discard the cell before mutation, deallocation or remapping.
    #[expect(unsafe_code, reason = "the owning allocation pins the checked FileItems range")]
    pub(crate) unsafe fn read<'a>(&self, bytes: &'a [u8]) -> Result<blaze_surface::FileItemsView<'a>, blaze_format::FormatError> {
        let mut initial = None;
        self.checked.get_or_init(|| {
            #[cfg(test)]
            self.validations.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            blaze_surface::FileItemsView::read(bytes)
                .map(|view| initial = Some(view))
                .map_err(|error| blaze_own::Box::new_in(error, blaze_mem::Kept(blaze_mem::Tag::Parse)))
        }).as_ref().map_err(|error| (**error).clone())?;
        if let Some(view) = initial {
            return Ok(view);
        }
        // SAFETY: successful publication means read ran open_as for FileItemsRoot
        // and its schema, plus all semantic checks, on this exact immutable range
        // at this address. The caller pins the allocation for the life of this cell.
        Ok(unsafe { blaze_surface::FileItemsView::reopen(bytes) })
    }

    #[cfg(test)]
    pub(crate) fn validations(&self) -> usize {
        self.validations.load(core::sync::atomic::Ordering::Relaxed)
    }
}

/// Check the drive envelope and source before consulting the snapshot's typed proof.
pub(crate) fn pack_payload(bytes: &[u8], key: Key, file: u32, text_digest: ContentId) -> Result<(ContentId, &[u8]), ItemsRecordError> {
    let view = match blaze_drive::record::open(bytes) {
        Ok(blaze_drive::record::Stored::Whole(view)) => view,
        Ok(blaze_drive::record::Stored::Shape(_)) => {
            return Err(ItemsRecordError::FileItemsUnavailable {
                file,
                what: "cached pack FileItems record is a shape record without payload (front_load.rs)",
                why: OpenRefusal::Found,
            });
        }
        Err(_) => {
            return Err(ItemsRecordError::FileItemsUnavailable {
                file,
                what: "cached pack FileItems record bytes are malformed (front_load.rs)",
                why: OpenRefusal::Found,
            });
        }
    };
    if view.name != Name::new(blaze_drive::Kind::FileItems, key.0) {
        return Err(ItemsRecordError::FileItemsUnavailable {
            file,
            what: "cached pack FileItems record does not name its lookup key (front_load.rs)",
            why: OpenRefusal::Found,
        });
    }
    if view.source != text_digest {
        return Err(ItemsRecordError::FileItemsUnavailable {
            file,
            what: "cached pack FileItems record source digest disagrees with file text (front_load.rs)",
            why: OpenRefusal::Found,
        });
    }
    Ok((view.out, view.payload))
}

const SLOT_EMPTY: u64 = 0;
const SLOT_IN_FLIGHT: u64 = 1;
const SLOT_READY: u64 = 2;
// wait_shared compares the low 32 bits of the aligned AtomicU64.
const CONTENDED_WORD: u32 = 3;
const SLOT_CONTENDED: u64 = bstd::int::Cast::<u32, u64>::widen(CONTENDED_WORD);

const PACK_OUTLINE_WAIT_LIMIT: core::time::Duration = core::time::Duration::from_secs(60);
const CANCEL_INTERVAL: core::time::Duration = core::time::Duration::from_millis(1);

/// Fixed power-of-two bucket count for [`SharedPackOutlines`]'s lock-free prefix trees.
const PACK_OUTLINE_BUCKETS: usize = 512;

/// Only the builder releases the slot. Consume the waiter mark and publish the
/// outcome in one operation, including on uncached returns, errors and unwind.
struct InFlightGuard<'a> {
    state: &'a core::sync::atomic::AtomicU64,
    published: bool,
}

impl Drop for InFlightGuard<'_> {
    fn drop(&mut self) {
        release_slot(self.state, self.published, blaze_core::wait::wake_shared);
    }
}

fn release_slot(
    state: &core::sync::atomic::AtomicU64,
    published: bool,
    wake_all: impl FnOnce(&core::sync::atomic::AtomicU64),
) {
    let next = if published { SLOT_READY } else { SLOT_EMPTY };
    // The swap reads the immediately preceding modification of the same word.
    // No separate waiter-count load can race the registration CAS.
    if state.swap(next, core::sync::atomic::Ordering::Release) == SLOT_CONTENDED {
        wake_all(state);
    }
}

enum SlotBuild<T, U> {
    Publish(T),
    Uncached(U),
}

enum SlotGot<'s, T, U> {
    Cached(&'s T),
    Uncached(U),
}

#[derive(Debug)]
enum SlotError {
    Stopped,
    TimedOut,
    InvalidState { what: &'static str, state: u64 },
    Publication,
    Park(WaitError),
}

impl SlotError {
    // Record readers retain a static reason. Cancellation and expiry are routine,
    // so retain formatted text only for an invalid state or a system error.
    fn describe(self, heap: &'static blaze_own::Heap) -> &'static str {
        match self {
            Self::Stopped => "singleflight wait interrupted",
            Self::TimedOut => "singleflight wait timed out",
            Self::InvalidState { what, state } => crate::engine_head_notes::leak(heap.alloc(), format_args!("{what}: invalid singleflight state {state}")),
            Self::Publication => "inconsistent singleflight publication",
            Self::Park(error) => crate::engine_head_notes::leak(heap.alloc(), format_args!("{error}")),
        }
    }
}

/// Register before parking. If completion wins the CAS, recheck the slot.
/// If it wins after registration the kernel either sees the changed word or
/// wakes us. Even if a later builder's waiters restore CONTENDED before
/// we park, that builder must consume the same mark and broadcast again.
fn wait_slot_in_flight(
    what: &'static str,
    state: &core::sync::atomic::AtomicU64,
    clock: Option<&bstd::clock::Clock>,
    budget: &mut Option<(Monotonic, Option<Deadline>)>,
    stopped: Option<&dyn Fn() -> bool>,
    mut park: impl FnMut(&'static str, &core::sync::atomic::AtomicU64, u32, Deadline, &Monotonic) -> Result<Waited<()>, WaitError>,
) -> Result<(), SlotError> {
    use blaze_core::wait::Clock;
    use core::sync::atomic::Ordering::Acquire;

    // Start once on contention. A failed builder can leave EMPTY only briefly
    // before another worker claims it. Losing that race cannot renew the wait.
    // A simulated caller clock may stand still while the real worker is parked.
    let (wall, end) = *budget.get_or_insert_with(|| {
        (Monotonic::new(), clock.map(|c| Deadline::after(c.now().since_start(), PACK_OUTLINE_WAIT_LIMIT)))
    });
    let limit = Deadline::at(PACK_OUTLINE_WAIT_LIMIT);
    let caller = clock.zip(end);
    let mut spin = bstd::sync::SpinWait::new();
    while state.load(Acquire) == SLOT_IN_FLIGHT && spin.pause() {}
    loop {
        let now = wall.now();
        if stopped.map_or(false, |check| check()) {
            return Err(SlotError::Stopped);
        }
        if limit.passed(now) || caller.map_or(false, |(c, end)| end.passed(c.now().since_start())) {
            return Err(SlotError::TimedOut);
        }
        match state.load(Acquire) {
            SLOT_EMPTY | SLOT_READY => return Ok(()),
            SLOT_IN_FLIGHT => {
                if state.compare_exchange(SLOT_IN_FLIGHT, SLOT_CONTENDED, Acquire, Acquire).is_err() {
                    continue;
                }
            }
            SLOT_CONTENDED => {}
            state => return Err(SlotError::InvalidState { what, state }),
        }
        let until = if stopped.is_some() || caller.is_some() {
            Deadline::at(now.saturating_add(CANCEL_INTERVAL).min(limit.get()))
        } else {
            limit
        };
        match park(what, state, CONTENDED_WORD, until, &wall).map_err(SlotError::Park)? {
            Waited::Deadline if until == limit => return Err(SlotError::TimedOut),
            Waited::Ready(()) | Waited::Deadline => {}
        }
    }
}

/// Single-slot singleflight cell built on [`bstd::sync::PublishOnce`] + atomic `EMPTY`/`IN_FLIGHT`/`CONTENDED`/`READY`
/// state machine:
/// - Published fast path: one `Acquire` load (`PublishOnce::get`), zero locks, zero syscalls.
/// - Cold miss: strictly one worker claims `EMPTY -> IN_FLIGHT` while peers wait boundedly.
/// - Panic/error safety (Rule 20): [`InFlightGuard`] releases `IN_FLIGHT -> EMPTY` on unwind or
///   error with zero poisoning.
struct SingleflightSlot<T> {
    value: bstd::sync::PublishOnce<T>,
    state: core::sync::atomic::AtomicU64,
}

impl<T> SingleflightSlot<T> {
    const fn new() -> Self {
        Self {
            value: bstd::sync::PublishOnce::new(),
            state: core::sync::atomic::AtomicU64::new(SLOT_EMPTY),
        }
    }

    #[inline]
    fn get(&self) -> Option<&T> {
        self.value.get()
    }

    fn get_or_init(&self, what: &'static str, clock: Option<&bstd::clock::Clock>, make: impl FnOnce() -> T) -> Result<&T, SlotError> {
        match self.get_or_try_make::<core::convert::Infallible, _>(
            what, clock, None, || Ok(SlotBuild::Publish(make())), |error| error,
        )? {
            SlotGot::Cached(value) => Ok(value),
            SlotGot::Uncached(never) => match never {},
        }
    }

    fn get_or_try_make<'s, U, E>(
        &'s self,
        what: &'static str,
        clock: Option<&bstd::clock::Clock>,
        stopped: Option<&dyn Fn() -> bool>,
        make: impl FnOnce() -> Result<SlotBuild<T, U>, E>,
        on_error: impl Fn(SlotError) -> E,
    ) -> Result<SlotGot<'s, T, U>, E> {
        use core::sync::atomic::Ordering;
        let invalid = || on_error(SlotError::Publication);
        if let Some(v) = self.value.get() {
            return Ok(SlotGot::Cached(v));
        }
        let mut make = Some(make);
        let mut budget = None;
        loop {
            if stopped.map_or(false, |check| check()) {
                return Err(on_error(SlotError::Stopped));
            }
            if let Some(v) = self.value.get() {
                return Ok(SlotGot::Cached(v));
            }
            match self.state.compare_exchange(SLOT_EMPTY, SLOT_IN_FLIGHT, Ordering::Acquire, Ordering::Acquire) {
                Ok(_) => {
                    let mut guard = InFlightGuard { state: &self.state, published: false };
                    if let Some(v) = self.value.get() {
                        guard.published = true;
                        return Ok(SlotGot::Cached(v));
                    }
                    let Some(f) = make.take() else {
                        return Err(invalid());
                    };
                    match f()? {
                        SlotBuild::Uncached(u) => return Ok(SlotGot::Uncached(u)),
                        SlotBuild::Publish(entry) => {
                            if self.value.set(entry).is_err() {
                                return Err(invalid());
                            }
                            guard.published = true;
                            return self.value.get().map(SlotGot::Cached).ok_or_else(invalid);
                        }
                    }
                }
                Err(SLOT_READY) => {}
                Err(_) => {
                    wait_slot_in_flight(what, &self.state, clock, &mut budget, stopped, wait_shared).map_err(&on_error)?;
                }
            }
        }
    }
}

/// Immutable 16-aligned `[plain_head | file_items]` CAS record buffer for a cold-outlined pack
/// file, shared zero-copy via `Arc` between [`SharedPackOutlines`] (`Heads`/`Bodies` readers) and
/// `DependencyFiles` (deterministic CAS persistence at `Bodies` merge).
pub(crate) struct OwnedPackRecord {
    // Drop the proof before the allocation it describes.
    check: FileItemsCheck,
    /// Backing allocation sized `record_len + 15` (never reallocated), storing
    /// `[plain_head | file_items]` starting at `start` (16-aligned). Because `plain_head` is
    /// padded to `blaze_drive::record::PAYLOAD_ALIGN` (16), `bytes[start + head_len..start + record_len]`
    /// is also 16-aligned `FileItems` bytes ready for zero-copy `FileItemsView::read`.
    bytes: std::vec::Vec<u8, SharedAlloc<'static>>,
    start: usize,
    head_len: usize,
    record_len: usize,
}

impl OwnedPackRecord {
    pub(crate) fn from_record(file: u32, head: &[u8], raw: &[u8], alloc: SharedAlloc<'static>) -> Result<Self, ItemsRecordError> {
        let head_len = head.len();
        let overflow = || ItemsRecordError::FileItemsUnavailable {
            file, what: "aligned pack record exceeds allocation limit", why: OpenRefusal::Found,
        };
        let record_len = head_len.checked_add(raw.len()).ok_or_else(overflow)?;
        let cap = record_len.checked_add(15).filter(|&n| isize::try_from(n).is_ok()).ok_or_else(overflow)?;
        let mut bytes: std::vec::Vec<u8, _> = std::vec::Vec::new_in(alloc);
        bytes.try_reserve_exact(cap).map_err(|_| {
            ItemsRecordError::FileItemsUnavailable { file, what: "could not allocate aligned pack record", why: OpenRefusal::Found }
        })?;
        let start = bytes.as_ptr().addr().wrapping_neg() & 15;
        bytes.resize(start, 0);
        bytes.extend_from_slice(head);
        bytes.extend_from_slice(raw);
        Ok(Self { check: FileItemsCheck::default(), bytes, start, head_len, record_len })
    }

    #[expect(unsafe_code, reason = "the pack owns one fixed immutable payload range")]
    pub(crate) fn file_items(&self, file: u32) -> Result<blaze_surface::FileItemsView<'_>, ItemsRecordError> {
        let bytes = self.file_items_bytes().ok_or(ItemsRecordError::FileItemsUnavailable {
            file,
            what: "cached pack FileItems slice bounds invalid (front_load.rs)",
            why: OpenRefusal::Found,
        })?;
        // SAFETY: from_record fixes the payload range and owns its immutable allocation.
        // Moving or sharing the owner leaves that allocation and its private cell together.
        unsafe { self.check.read(bytes) }.map_err(|why| ItemsRecordError::FileItemsRead { file, why })
    }

    pub(crate) fn record_bytes(&self) -> Option<&[u8]> {
        let end = self.start.checked_add(self.record_len)?;
        self.bytes.get(self.start..end)
    }

    pub(crate) fn file_items_bytes(&self) -> Option<&[u8]> {
        let from = self.start.checked_add(self.head_len)?;
        let end = self.start.checked_add(self.record_len)?;
        self.bytes.get(from..end)
    }
}

/// The store snapshot's refusal of the read of a `FileItems` record at `key`, as blaze-scope's
/// plain [`OpenRefusal`]: each variant of the store's error (and of its owner's, for `Lent`)
/// named, none read as absent, so the store's reason reaches the message.
pub(crate) fn store_refusal(key: Key, error: blaze_cas::plain::SnapshotError) -> OpenRefusal {
    use blaze_cas::plain::{LentError, SnapshotError};
    let why = match error {
        SnapshotError::Lent { doing, why } => StoreRefusal::Lent {
            doing,
            lent: match why {
                LentError::Store { .. } => "the plain store stopped",
                LentError::TwoValues { .. } => "two values under one key",
                LentError::Arena { .. } => "the arena's allocator refused a record",
                LentError::ArenaReserve { .. } => "the shared arena could not take more",
                LentError::NotWritable { .. } => "a namespace this store does not write",
                LentError::PointerTag { .. } => "a pointer met where a record was asked",
                LentError::PointsAtNothing { .. } => "a pointer to a target the store does not hold",
                LentError::TargetGone { .. } => "a pointer whose target the store let go",
                LentError::TargetTag { .. } => "a pointer whose target has another tag",
                LentError::PointerForm { .. } => "a pointer record whose payload is not one key",
            },
        },
        SnapshotError::NotWhole { generation } => StoreRefusal::NotWhole { generation },
        SnapshotError::TooManySegments { generation, segments, most } => StoreRefusal::TooManySegments { generation, segments, most },
        SnapshotError::Alloc { segments } => StoreRefusal::Alloc { segments },
        SnapshotError::PointerTag { key: _ } => StoreRefusal::PointerTag,
        SnapshotError::Unpublished { key: _ } => StoreRefusal::Unpublished,
        SnapshotError::LazyMap { segment, generation, why: _ } => StoreRefusal::LazyMap { segment, generation },
    };
    OpenRefusal::StoreRead { key: key.0, why }
}

/// One immutable pack file's cached `FileItems` entry: either a zero-copy CAS snapshot hit
/// (no heap buffer copied) or an in-memory 16-aligned `[plain_head | file_items]` record built
/// once under singleflight on a CAS miss.
pub(crate) enum CachedPackFileItems {
    Snapshot {
        edition: u8,
        key: Key,
        text_digest: ContentId,
        surface: ContentId,
    },
    Owned {
        edition: u8,
        key: Key,
        text_digest: ContentId,
        surface: ContentId,
        record: blaze_own::Arc<OwnedPackRecord, SharedAlloc<'static>>,
    },
}

impl CachedPackFileItems {
    fn edition(&self) -> u8 {
        match self {
            CachedPackFileItems::Snapshot { edition, .. } | CachedPackFileItems::Owned { edition, .. } => *edition,
        }
    }

    pub(crate) fn key(&self) -> Key {
        match self {
            CachedPackFileItems::Snapshot { key, .. } | CachedPackFileItems::Owned { key, .. } => *key,
        }
    }

    pub(crate) fn text_digest(&self) -> ContentId {
        match self {
            CachedPackFileItems::Snapshot { text_digest, .. } | CachedPackFileItems::Owned { text_digest, .. } => *text_digest,
        }
    }

    pub(crate) fn surface(&self) -> ContentId {
        match self {
            CachedPackFileItems::Snapshot { surface, .. } | CachedPackFileItems::Owned { surface, .. } => *surface,
        }
    }

    pub(crate) fn owned_record(&self) -> Option<&blaze_own::Arc<OwnedPackRecord, SharedAlloc<'static>>> {
        match self {
            CachedPackFileItems::Snapshot { .. } => None,
            CachedPackFileItems::Owned { record, .. } => Some(record),
        }
    }

    fn open<'s>(&'s self, snapshot: Option<&'s StoreSnapshot>, file: u32, text: &'s str, expected_surface: ContentId) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        match self {
            CachedPackFileItems::Snapshot { key, text_digest, .. } => {
                let Some(snapshot) = snapshot else {
                    return Some(Err(ItemsRecordError::FileItemsUnavailable {
                        file,
                        what: "a snapshot-backed FileItems slot lost its store owner",
                        why: OpenRefusal::Found,
                    }));
                };
                let bytes = match snapshot.get_pack(*key) {
                    Ok(Some(bytes)) => bytes,
                    Ok(None) => {
                        return Some(Err(ItemsRecordError::FileItemsUnavailable {
                            file,
                            what: "cached pack FileItems record disappeared from committed snapshot (front_load.rs)",
                            why: OpenRefusal::Found,
                        }));
                    }
                    Err(error) => {
                        return Some(Err(ItemsRecordError::FileItemsUnavailable {
                            file,
                            what: "reading cached pack FileItems record from committed snapshot failed (front_load.rs)",
                            why: store_refusal(*key, error),
                        }));
                    }
                };
                match bytes.open(file, *text_digest, expected_surface) {
                    Ok((surface, view)) => Some(Ok(CurrentFile { text, surface, view })),
                    Err(err) => Some(Err(err)),
                }
            }
            CachedPackFileItems::Owned { surface, record, .. } => {
                if *surface != expected_surface {
                    return Some(Err(ItemsRecordError::FileItemsSurfaceConflict {
                        file,
                        expected: expected_surface,
                        found: *surface,
                    }));
                }
                Some(record.file_items(file).map(|view| CurrentFile { text, surface: *surface, view }))
            }
        }
    }
}

// A .bl file enables Blaze extensions while retaining the package's Rust
// syntax. The extension byte alone cannot distinguish those parser inputs.
pub(crate) fn pack_edition(edition: FileEdition) -> u16 {
    u16::from_le_bytes([edition.syntax.byte(), edition.byte()])
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PackOutlineKey {
    world_at: usize,
    file: u32,
    edition: u16,
}

impl PackOutlineKey {
    fn bucket(self) -> usize {
        let idx = usize::try_from(self.file).unwrap_or(0);
        let h = self
            .world_at
            .wrapping_mul(0x9E37_79B9)
            ^ idx.wrapping_mul(0x85EB_CA6B)
            ^ usize::from(self.edition).wrapping_mul(0xC2B2_AE35);
        (h ^ (h >> 16)) & (PACK_OUTLINE_BUCKETS - 1)
    }

    // Every key has a unique path. Even a bucket of adversarial collisions
    // visits at most one node per bit of the key, independent of pack size.
    fn branches(self) -> impl Iterator<Item = usize> {
        self.file.to_le_bytes().into_iter()
            .chain(self.world_at.to_le_bytes())
            .chain(self.edition.to_le_bytes())
            .flat_map(|byte| (0..8).map(move |bit| usize::from((byte >> bit) & 1)))
    }
}

struct PackOutlineNode {
    key: PackOutlineKey,
    slot: SingleflightSlot<CachedPackFileItems>,
    children: [bstd::sync::PublishOnce<blaze_own::Box<PackOutlineNode, SharedAlloc<'static>>>; 2],
}

/// The result cannot borrow the task frame, even on an early return.
pub(crate) fn with_scratch_bump<R>(tag: blaze_mem::Tag, f: impl FnOnce(ScratchBump<'_>) -> R) -> R {
    blaze_mem::frame::task(tag, |frame| f(ScratchBump::from_scoped(Bump::of(frame))))
}

pub(crate) fn encode_file_items<'s>(
    file: u32, text: &str, edition: FileEdition, digest: ContentId, scratch: ScratchBump<'s>,
) -> Result<(ContentId, blaze_surface::RecordBytes<'s>), ItemsRecordError> {
    let outline = blaze_zir::file_items::outline_with_extensions(
        text, edition.syntax, blaze_zir::Bodies::Skipped, edition.extensions(text), scratch.alloc(),
    );
    let encoded = outline.to_file_items(text, digest, scratch.alloc())
        .map_err(|why| ItemsRecordError::FileItemsBuild { file, why })?;
    Ok((outline.surface(), encoded))
}

/// Only the aligned columns backing the returned view outlive this read.
pub(crate) fn outline_current_file<'n>(
    file: u32, text: &'n str, edition: FileEdition, digest: ContentId, scratch: ScratchBump<'_>, stretch: StretchBump<'n>,
) -> Result<CurrentFile<'n>, ItemsRecordError> {
    let (surface, encoded) = encode_file_items(file, text, edition, digest, scratch)?;
    let view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(&encoded, stretch.retained_bump()))
        .map_err(|why| ItemsRecordError::FileItemsRead { file, why })?;
    Ok(CurrentFile { text, surface, view })
}

/// Everything a pack worker needs. Path lookup, the mutable text cache and all
/// snapshot access stay on the requesting task.
#[derive(Clone, Copy)]
struct PackFile<'a> {
    file: u32,
    edition: FileEdition,
    text: &'a str,
    digest: ContentId,
    key: Key,
    surface: ContentId,
}

impl<'a> PackFile<'a> {
    fn new(file: u32, edition: FileEdition, text: &'a str, digest: ContentId, surface: ContentId) -> Result<Self, ItemsRecordError> {
        Ok(Self { file, edition, text, digest, key: pack_file_items_key(file, edition, digest)?, surface })
    }

    fn unavailable(self, what: &'static str) -> ItemsRecordError {
        ItemsRecordError::FileItemsUnavailable { file: self.file, what, why: OpenRefusal::Found }
    }

    fn stopped(self, why: bstd::Stopped) -> ItemsRecordError {
        self.unavailable(match why {
            bstd::Stopped::Cancelled { .. } => "pack outline cancelled",
            bstd::Stopped::Deadline { .. } => "pack outline deadline expired",
            bstd::Stopped::Stalled { .. } => "pack outline stalled",
            bstd::Stopped::OutOfMemory { .. } => "pack outline ran out of memory",
        })
    }

    fn stored<'s>(self, snapshot: &'s StoreSnapshot) -> Result<Option<crate::store::SnapshotPack<'s>>, ItemsRecordError> {
        snapshot.get_pack(self.key).map_err(|why| ItemsRecordError::FileItemsUnavailable {
            file: self.file,
            what: "reading cached pack FileItems record from committed snapshot failed (front_load.rs)",
            why: store_refusal(self.key, why),
        })
    }

    fn checked(self, bytes: crate::store::SnapshotPack<'_>) -> Result<CachedPackFileItems, ItemsRecordError> {
        let Self { file, edition, digest, key, surface, .. } = self;
        bytes.open(file, digest, surface)?;
        Ok(CachedPackFileItems::Snapshot { edition: edition.byte(), key, text_digest: digest, surface })
    }
}

type SharedRecord = blaze_own::Arc<OwnedPackRecord, SharedAlloc<'static>>;

/// Only lazy runs need a publication journal. Stage caches already have
/// DependencyFiles as their writer. No references into worker frames escape.
struct PackJournal {
    dirty: std::vec::Vec<(Key, SharedRecord), SharedAlloc<'static>>,
    // None is a checkout file. Only a pack slot can enter the public toolchain root.
    pins: std::vec::Vec<(Option<usize>, blaze_cas::Key), SharedAlloc<'static>>,
}

impl PackJournal {
    fn new(heap: &'static blaze_own::Heap) -> Self {
        Self { dirty: std::vec::Vec::new_in(heap.shared()), pins: std::vec::Vec::new_in(heap.shared()) }
    }
}

/// Output of [`SharedPackOutlines::get_or_outline`]: the opened [`CurrentFile`] plus the
/// published [`CachedPackFileItems`] entry (if cached; `None` for an uncached cold surface
/// mismatch) so `Bodies` (`DependencyFiles`) can share and persist cold-outlined records to CAS
/// without re-outlining or copying bytes.
pub(crate) struct PackOutlineHit<'s> {
    pub(crate) current: CurrentFile<'s>,
    pub(crate) entry: Option<&'s CachedPackFileItems>,
}

/// Command-scoped singleflight cache of pack `FileItems` outlines, shared across `Heads` and
/// `Bodies` within one command and dropped at command end (zero cross-command state, Rule 51).
///
/// Complexity (Rule 16):
/// - Old: `O(W)` concurrent cold outlines per `(world_at, file)` across `W` workers (unlocked
///   `OnceLock::get()/set()`), plus `2x` re-outlining across stage-isolated `Heads`/`Bodies`
///   `ScopeRecords` / `DependencyFiles`.
/// - New: `O(1)` expected bucket lookup + strictly `O(1)` outlines per `(world_at, file, edition)`
///   across all `W` workers and across both `Heads` and `Bodies` within one command.
pub(crate) struct SharedPackOutlines {
    heap: &'static blaze_own::Heap,
    journal: Option<bstd::sync::RwLock<PackJournal>>,
    #[cfg(test)]
    outlines: core::sync::atomic::AtomicUsize,
    buckets: SingleflightSlot<
        std::vec::Vec<bstd::sync::PublishOnce<blaze_own::Box<PackOutlineNode, SharedAlloc<'static>>>, SharedAlloc<'static>>,
    >,
}

impl SharedPackOutlines {
    #[cfg(test)]
    pub(crate) fn outline_count(&self) -> usize {
        self.outlines.load(core::sync::atomic::Ordering::Relaxed)
    }

    pub(crate) fn new(heap: &'static blaze_own::Heap) -> Self {
        Self {
            heap,
            buckets: SingleflightSlot::new(),
            journal: None,
            #[cfg(test)]
            outlines: core::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// Called only by the winning singleflight builder, after all validation
    /// and before releasing its slot. A stale outline cannot take this path.
    fn publish<U>(&self, owner: Option<usize>, entry: CachedPackFileItems) -> SlotBuild<CachedPackFileItems, U> {
        if let Some(journal) = &self.journal {
            let mut log = journal.write();
            log.pins.push((owner, blaze_cas::Key(entry.key().0)));
            if let Some(record) = entry.owned_record() {
                log.dirty.push((entry.key(), blaze_own::Share::share(record)));
            }
        }
        SlotBuild::Publish(entry)
    }

    fn outline<U>(
        &self,
        owner: Option<usize>,
        request: PackFile<'_>,
        stale: impl FnOnce(ContentId, &[u8]) -> Result<U, ItemsRecordError>,
    ) -> Result<SlotBuild<CachedPackFileItems, U>, ItemsRecordError> {
        let PackFile { file, text, edition, digest, key, surface: expected } = request;
        with_scratch_bump(blaze_mem::Tag::Parse, |scratch| {
            let alloc = scratch.alloc();
            #[cfg(test)]
            self.outlines.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            let (surface, encoded) = encode_file_items(file, text, edition, digest, scratch)?;
            if surface != expected {
                return stale(surface, &encoded).map(SlotBuild::Uncached);
            }
            let head = pack_file_items_head(key, digest, surface, encoded.len(), alloc);
            let head = head.try_as_slice().map_err(|error| pack_head_refusal(file, error))?;
            let owned = OwnedPackRecord::from_record(file, head, &encoded, self.heap.shared())?;
            owned.file_items(file)?;
            let record = blaze_own::Arc::new_in(owned, self.heap.shared());
            Ok(self.publish(owner, CachedPackFileItems::Owned {
                edition: edition.byte(), key, text_digest: digest, surface, record,
            }))
        })
    }

    /// The iterator starts with the demanded file and discovers siblings lazily.
    /// On a hit we never even ask for another path. A preparation error follows
    /// all earlier worker results in request order, regardless of scheduling.
    fn outline_window<'a>(
        &self,
        cx: &Cx,
        snapshot: &StoreSnapshot,
        world_at: usize,
        krate: CrateItemKey,
        requests: impl Iterator<Item = Result<PackFile<'a>, ItemsRecordError>>,
    ) -> Result<(), ItemsRecordError> {
        let mut cold = with alloc = self.heap.alloc() { crate::guarded::Scratch::new() };
        let mut prepared = Ok(());
        let bound = cx.bound();
        for (at, next) in requests.enumerate() {
            let prepare = || {
                let file = next?;
                bound.check().map_err(|why| file.stopped(why))?;
                let key = PackOutlineKey { world_at, file: file.file, edition: pack_edition(file.edition) };
                let node = self.node_for(key, None).map_err(|what| file.unavailable(what))?;
                if node.slot.get().is_some() {
                    return Ok(None);
                }
                if let Some(bytes) = file.stored(snapshot)? {
                    // Only a demanded hit needs decoding and a retention lease.
                    // An unrelated sibling's stale surface cannot fail this read.
                    if at != 0 {
                        return Ok(None);
                    }
                    let hit = file.checked(bytes)?;
                    node.slot.get_or_try_make(
                        "pack_file_items.snapshot", None, Some(&|| bound.check().is_err()),
                        || Ok(self.publish::<()>(Some(world_at), hit)),
                        |error| file.unavailable(error.describe(self.heap)),
                    )?;
                    return Ok(None);
                }
                Ok(Some((file, node, at == 0, Ok(()))))
            };
            match prepare() {
                Ok(None) if at == 0 => return Ok(()),
                Ok(None) => {}
                Ok(Some(job)) => with alloc = self.heap.alloc() { cold.push(job) },
                Err(error) => {
                    prepared = Err(error);
                    break;
                }
            }
        }
        let Some(&(first, ..)) = cold.first() else { return prepared };
        let workers = core::num::NonZeroU32::new(cx.workers()).unwrap_or(core::num::NonZeroU32::MIN);
        // The CAS Par adapter asserts that joining succeeded. This path must
        // instead propagate a failed worker, deadline or frame reservation.
        bstd::par::try_for_each_mut_with(
            cx, workers, cold.as_mut_slice(), 1, "run: cold pack outlines", bstd::mem::TASK_FRAME,
            || Ok::<(), bstd::task::TaskError>(()),
            |_, _, chunk, ()| {
                for (file, node, demanded, result) in chunk {
                    let file = *file;
                    *result = bound.check().map_err(|why| file.stopped(why)).and_then(|()| {
                        node.slot.get_or_try_make(
                            "pack_file_items.cold", None, Some(&|| bound.check().is_err()),
                            || self.outline(Some(world_at), file, |found, _| {
                                if *demanded {
                                    return Err(ItemsRecordError::Stale {
                                        krate, file: Some(file.file), call: None, saw: file.surface, found,
                                    });
                                }
                                // Leave the slot empty. A demand checks its own surface.
                                Ok(())
                            }),
                            |error| file.unavailable(error.describe(self.heap)),
                        )?;
                        bound.check().map_err(|why| file.stopped(why))
                    });
                }
                Ok(())
            },
        ).map_err(|error| match error.why {
            bstd::task::TaskWhy::OutOfMemory(why) | bstd::task::TaskWhy::Unended { stopped: why, .. } => first.stopped(why),
            bstd::task::TaskWhy::Failed(_) => first.unavailable("cold pack outline task failed"),
            bstd::task::TaskWhy::Panicked(_) => first.unavailable("cold pack outline task panicked"),
        })?;
        for (_, _, _, result) in cold {
            result?;
        }
        prepared
    }

    fn node_for(&self, key: PackOutlineKey, clock: Option<&bstd::clock::Clock>) -> Result<&PackOutlineNode, &'static str> {
        let buckets = self.buckets.get_or_init("pack_file_items.buckets", clock, || {
            let mut buckets = std::vec::Vec::with_capacity_in(PACK_OUTLINE_BUCKETS, self.heap.shared());
            buckets.resize_with(PACK_OUTLINE_BUCKETS, bstd::sync::PublishOnce::new);
            buckets
        }).map_err(|error| error.describe(self.heap))?;
        let mut slot = buckets.get(key.bucket()).ok_or("pack outline bucket outside table")?;
        let mut branches = key.branches();
        let mut pending: Option<blaze_own::Box<PackOutlineNode, SharedAlloc<'static>>> = None;
        loop {
            if let Some(node) = slot.get() {
                if node.key == key {
                    return Ok(node);
                }
                let branch = branches.next().ok_or("distinct pack keys have identical paths")?;
                slot = node.children.get(branch).ok_or("pack outline branch outside node")?;
                continue;
            }
            let candidate = pending.take().unwrap_or_else(|| {
                blaze_own::Box::new_in(
                    PackOutlineNode {
                        key,
                        slot: SingleflightSlot::new(),
                        children: core::array::from_fn(|_| bstd::sync::PublishOnce::new()),
                    },
                    self.heap.shared(),
                )
            });
            match slot.set(candidate) {
                Ok(()) => return slot.get().map(|node| &**node).ok_or("pack outline node missing after publication"),
                Err(returned) => {
                    pending = Some(returned);
                    // Another thread won `EMPTY -> WRITING` on this tree edge. Wait the few
                    // instructions for `WRITING -> READY` so we inspect the winning node's key
                    // and guarantee at most one node per key in the tree.
                    bstd::sync::SpinWait::until("pack_file_items.chain_node", || slot.get().is_some());
                }
            }
        }
    }

    /// Singleflight lookup or cold outline of `(world_at, file, edition)`.
    #[expect(clippy::too_many_arguments, reason = "pack file items singleflight lookup: snapshot, identity, surface, edition, text, digest, flags, clock, cx, bump")]
    pub(crate) fn get_or_outline<'s>(
        &'s self,
        snapshot: &'s StoreSnapshot,
        world_at: usize,
        file: u32,
        expected_surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        clock: Option<&bstd::clock::Clock>,
        cx: Option<&Cx>,
        bump: Bump<'s>,
    ) -> Option<Result<PackOutlineHit<'s>, ItemsRecordError>> {
        self.get_or_outline_inner(Some(snapshot), world_at, file, expected_surface, edition, text, known_digest, verify_digest, clock, cx, bump, None)
    }

    /// Native scope records freeze texts and Items proofs, without a command
    /// snapshot. Keep the encoded columns alive across worker frame resets.
    pub(crate) fn native_file_items<'s>(
        &'s self,
        krate: usize,
        file: u32,
        surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        bump: Bump<'s>,
    ) -> Result<CurrentFile<'s>, ItemsRecordError> {
        self.get_or_outline_inner(None, krate, file, surface, edition, text, None, false, None, None, bump, None)
            .ok_or(ItemsRecordError::FileItemsUnavailable {
                file,
                what: "native FileItems slot unavailable for frozen source",
                why: OpenRefusal::Found,
            })?
            .map(|hit| hit.current)
    }

    #[cfg(test)]
    #[expect(clippy::too_many_arguments, reason = "test hook for singleflight pack file items lookup")]
    fn get_or_outline_with_hook<'s>(
        &'s self,
        snapshot: &'s StoreSnapshot,
        world_at: usize,
        file: u32,
        expected_surface: ContentId,
        edition: blaze_surface::Edition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        clock: Option<&bstd::clock::Clock>,
        cx: Option<&Cx>,
        bump: Bump<'s>,
        on_outline: &dyn Fn(),
    ) -> Option<Result<PackOutlineHit<'s>, ItemsRecordError>> {
        self.get_or_outline_inner(Some(snapshot), world_at, file, expected_surface, edition.into(), text, known_digest, verify_digest, clock, cx, bump, Some(on_outline))
    }

    #[cfg(test)]
    fn is_slot_empty(&self, world_at: usize, file: u32, edition: blaze_surface::Edition) -> bool {
        let key = PackOutlineKey { world_at, file, edition: pack_edition(edition.into()) };
        let Some(buckets) = self.buckets.get() else {
            return true;
        };
        let Some(mut slot) = buckets.get(key.bucket()) else {
            return true;
        };
        let mut branches = key.branches();
        while let Some(node) = slot.get() {
            if node.key == key {
                return node.slot.get().is_none();
            }
            slot = &node.children[branches.next().expect("distinct pack keys have distinct paths")];
        }
        true
    }

    #[expect(clippy::too_many_arguments, reason = "pack file items singleflight lookup implementation")]
    fn get_or_outline_inner<'s>(
        &'s self,
        snapshot: Option<&'s StoreSnapshot>,
        world_at: usize,
        file: u32,
        expected_surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        clock: Option<&bstd::clock::Clock>,
        cx: Option<&Cx>,
        bump: Bump<'s>,
        on_outline: Option<&dyn Fn()>,
    ) -> Option<Result<PackOutlineHit<'s>, ItemsRecordError>> {
        let bound = cx.map(Cx::bound);
        let stopped = || bound.as_ref().map_or(false, |bound| bound.check().is_err());
        let refused = || ItemsRecordError::FileItemsUnavailable {
            file,
            what: "pack FileItems lookup stopped or timed out (front_load.rs)",
            why: OpenRefusal::Found,
        };
        if stopped() {
            return Some(Err(refused()));
        }
        let node = match self.node_for(PackOutlineKey { world_at, file, edition: pack_edition(edition) }, clock) {
            Ok(node) => node,
            Err(what) => return Some(Err(ItemsRecordError::FileItemsUnavailable { file, what, why: OpenRefusal::Found })),
        };
        let known_digest = known_digest.or_else(|| verify_digest.then(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes())));
        let open_cached = |entry: &'s CachedPackFileItems| -> Option<Result<PackOutlineHit<'s>, ItemsRecordError>> {
            if entry.edition() != edition.byte() {
                return None;
            }
            if let Some(digest) = known_digest {
                if entry.text_digest() != digest {
                    if !verify_digest {
                        return Some(Err(ItemsRecordError::FileItemsUnavailable {
                            file,
                            what: "immutable pack file changed digest in its shared outline slot",
                            why: OpenRefusal::Found,
                        }));
                    }
                    return None;
                }
            }
            if entry.surface() != expected_surface {
                return Some(Err(ItemsRecordError::FileItemsSurfaceConflict {
                    file,
                    expected: expected_surface,
                    found: entry.surface(),
                }));
            }
            let opened = entry.open(snapshot, file, text, expected_surface)?;
            Some(opened.map(|current| PackOutlineHit { current, entry: Some(entry) }))
        };
        if let Some(entry) = node.slot.get() {
            return open_cached(entry);
        }
        let got = node.slot.get_or_try_make(
            "pack_file_items.singleflight",
            clock,
            if bound.is_some() { Some(&stopped) } else { None },
            || {
                let digest = known_digest.unwrap_or_else(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()));
                let request = PackFile::new(file, edition, text, digest, expected_surface)?;
                // Checkout reads keep their digest checks and a private launch
                // lease even when the run has no planned checkout outlines.
                let owner = (!verify_digest).then_some(world_at);
                if let Some(snapshot) = snapshot {
                    if let Some(bytes) = request.stored(snapshot)? {
                        return Ok(self.publish(owner, request.checked(bytes)?));
                    }
                }
                if let Some(hook) = on_outline {
                    hook();
                }
                self.outline(owner, request, |surface, encoded| {
                    // Return the fresh uncached view so ItemsRecord reports Stale
                    // without repeating the outline or poisoning the shared slot.
                    let view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(encoded, bump))
                        .map_err(|why| ItemsRecordError::FileItemsRead { file, why })?;
                    Ok(CurrentFile { text, surface, view })
                })
            },
            |error| ItemsRecordError::FileItemsUnavailable {
                file, what: error.describe(self.heap), why: OpenRefusal::Found,
            },
        );
        match got {
            Ok(_) if stopped() => Some(Err(refused())),
            Ok(SlotGot::Cached(entry)) => open_cached(entry),
            Ok(SlotGot::Uncached(current)) => Some(Ok(PackOutlineHit { current, entry: None })),
            Err(err) => Some(Err(err)),
        }
    }
}

struct OpenedCrate<'r> {
    records: CrateRecords<'r>,
    /// Names and exports have distinct module ranges and validation rules.
    module_cache: VerifiedModules<'r, SharedAlloc<'static>>,
    exports_cache: VerifiedModules<'r, SharedAlloc<'static>>,
}

struct HeadsSnapNode {
    snap: crate::store::SharedSnapshot,
    next: core::cell::OnceCell<blaze_own::Box<HeadsSnapNode, blaze_own::Alloc<'static>>>,
}

/// Append-only snapshot pin list for [`ScopeRecords`] across pipelined `Names` -> `Heads` waves.
///
/// Each pushed [`crate::store::SharedSnapshot`] lives in its own heap node behind `OnceCell`, so
/// every `&StoreSnapshot` reference handed out stays valid for the lifetime of `HeadsSnaps` with
/// zero `unsafe`, while [`ScopeRecords::advance_snapshot`] advances the active read snapshot after
/// a `Names` wave without dropping previously opened `core`/`alloc`/`std`/dep slots.
pub(crate) struct HeadsSnaps {
    head: core::cell::OnceCell<blaze_own::Box<HeadsSnapNode, blaze_own::Alloc<'static>>>,
}

impl HeadsSnaps {
    pub(crate) fn new() -> Self {
        Self { head: core::cell::OnceCell::new() }
    }

    /// Returns the most recently pushed snapshot, if any.
    pub(crate) fn latest(&self) -> Option<&StoreSnapshot> {
        let mut cur = self.head.get()?;
        while let Some(next) = cur.next.get() {
            cur = next;
        }
        Some(cur.snap.as_ref())
    }

    /// Appends `snap` and returns a `&StoreSnapshot` pinned for `&self`.
    pub(crate) fn push(
        &self,
        snap: crate::store::SharedSnapshot,
        alloc: Alloc<'static>,
    ) -> &StoreSnapshot {
        let mut cur = &self.head;
        while let Some(node) = cur.get() {
            cur = &node.next;
        }
        let node = cur.get_or_init(|| {
            blaze_own::Box::new_in(HeadsSnapNode { snap, next: core::cell::OnceCell::new() }, alloc)
        });
        node.snap.as_ref()
    }

    /// Returns the latest snapshot, or pushes `make()` when empty.
    pub(crate) fn latest_or_push(
        &self,
        alloc: Alloc<'static>,
        make: impl FnOnce() -> crate::store::SharedSnapshot,
    ) -> &StoreSnapshot {
        if let Some(existing) = self.latest() {
            return existing;
        }
        self.push(make(), alloc)
    }
}

impl Drop for HeadsSnaps {
    fn drop(&mut self) {
        let mut cur = self.head.take();
        while let Some(mut node) = cur {
            cur = node.next.take();
        }
    }
}

pub(crate) struct ScopeRecords<'r> {
    snapshot: &'r StoreSnapshot,
    live: Option<&'r dyn crate::engine_names::LiveNames>,
    heap: &'static blaze_own::Heap,
    crates: usize,
    /// Allocated lazily on first `records()` ask so unused `ScopeRecords` (e.g. `groups` setup
    /// when no dependency crate is opened) perform zero heap allocations.
    slots: SingleflightSlot<std::vec::Vec<SingleflightSlot<Result<OpenedCrate<'r>, &'static str>>, blaze_own::SharedAlloc<'static>>>,
    /// Shared per-`(world_at, file, edition)` singleflight `FileItems` outline cache across all
    /// workers and across `Heads` and `Bodies` within one command (Rule 51: dropped at command end).
    pack_outlines: blaze_own::Arc<SharedPackOutlines, blaze_own::SharedAlloc<'static>>,
    /// Optional command/stage-scoped expansion cache shared across `Heads` and `Bodies` loaders
    /// opened via [`OpenByNeed`] (Rule 18 bounded, Rule 51 dropped at command end).
    expansion_cache: Option<blaze_own::Arc<SharedExpansionCache, blaze_own::SharedAlloc<'static>>>,
    /// Command clock for bounded singleflight backoff waits (Rule 18, Rule 75).
    clock: Option<&'r bstd::clock::Clock>,
    /// Hot counters isolated onto separate 128-byte cache lines ([`CachePadded`], rule 86) so
    /// 128 workers opening scope crates never false-share `asks`/`opened`/`bytes` with `slots`.
    asks: CachePadded<core::sync::atomic::AtomicU64>,
    opened: CachePadded<core::sync::atomic::AtomicU64>,
    bytes: CachePadded<core::sync::atomic::AtomicU64>,
}

/// What a request's [`ScopeRecords`] did: asks of it, records opened (each once) and their bytes.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct ByNeedCounts {
    pub(crate) asks: u64,
    pub(crate) opened: u64,
    pub(crate) bytes: u64,
}

impl<'r> ScopeRecords<'r> {
    /// The lazy program has no BodiesStage merge. Keep a private journal until
    /// the program releases its borrow of the command store.
    pub(crate) fn for_run(snapshot: &'r StoreSnapshot, crates: usize, heap: &'static blaze_own::Heap) -> Self {
        let mut outlines = SharedPackOutlines::new(heap);
        outlines.journal = Some(bstd::sync::RwLock::new("run pack FileItems", PackJournal::new(heap)));
        Self::with_pack_outlines(snapshot, crates, blaze_own::Arc::new_in(outlines, heap.shared()), None, heap)
    }

    /// Sort only new records, never the slot table. Validate the entire batch
    /// before the first write. Keep the journal intact on any store refusal.
    pub(crate) fn persist_pack_outlines(
        &self,
        cx: &Cx,
        store: &mut dyn Store<'_>,
        lent: &crate::store::CommandLent,
        launch: ContentId,
        toolchain: blaze_toolchain::ToolchainId,
        is_toolchain: impl Fn(usize) -> bool,
    ) -> Result<(), CliError> {
        use crate::engine_start::StartError;
        let journal = self.pack_outlines.journal.as_ref().ok_or_else(|| CliError::Start(StartError::NoPackJournal))?;
        // Detach just this batch. Store and classification callbacks can open
        // another file, whose pin belongs to the next batch even on failure.
        let mut log = core::mem::replace(&mut *journal.write(), PackJournal::new(self.heap));
        let result = Self::persist_batch(&mut log, cx, store, lent, launch, toolchain, is_toolchain);
        if result.is_err() {
            let mut pending = journal.write();
            pending.dirty.append(&mut log.dirty);
            pending.pins.append(&mut log.pins);
        }
        result
    }

    fn persist_batch(
        log: &mut PackJournal,
        cx: &Cx,
        store: &mut dyn Store<'_>,
        lent: &crate::store::CommandLent,
        launch: ContentId,
        toolchain: blaze_toolchain::ToolchainId,
        is_toolchain: impl Fn(usize) -> bool,
    ) -> Result<(), CliError> {
        use crate::engine_start::StartError;
        use blaze_cas::plain::ROOT_LIFE_NS;
        let alloc = log.dirty.allocator().local();
        // A launch lease is private, like member rows. Dependency keys must
        // never leak into the public toolchain root. An unopened warm launch
        // renews the previous lease without visiting a single cached file.
        let root = blaze_own::text::format(cx.frame(), core::format_args!("pack.{launch:x}"));
        log.dirty.sort_unstable_by_key(|(key, _)| *key);
        let tag = blaze_keyed::kind::ReservedTag::Drive.tag();
        let mut batch = with alloc = alloc { crate::guarded::Scratch::with_capacity(log.dirty.len()) };
        for (key, record) in log.dirty.iter() {
            let bytes = record.record_bytes().ok_or_else(|| CliError::Start(StartError::PackBounds { key: *key }))?;
            if let Some(&(prev, _, other, _)) = batch.last() {
                if prev == *key {
                    if other != bytes {
                        return Err(CliError::Start(StartError::PackConflict { key: *key }));
                    }
                    continue;
                }
            }
            with alloc = alloc {
                batch.push((*key, tag, bytes, blaze_cas::plain::record_crc(&key.0, tag, bytes)));
            }
        }
        if !batch.is_empty() {
            store.put_local_batch_with_crc(cx, &batch)?;
        }
        drop(batch);
        let (mut tools, mut deps) = with alloc = alloc {
            (crate::guarded::Scratch::new(), crate::guarded::Scratch::new())
        };
        for &(world_at, key) in log.pins.iter() {
            if world_at.map_or(false, &is_toolchain) {
                with alloc = alloc { tools.push(key); }
            } else {
                with alloc = alloc { deps.push(key); }
            }
        }
        let cache = |why| CliError::Start(StartError::Cache { what: "retaining run pack FileItems", why });
        use blaze_keyed::kind::ReservedTag;
        let read_keys = |key: blaze_cas::Key, tag: ReservedTag| {
            let malformed = || CliError::Start(StartError::PackIndex { key: Key(key.0) });
            let held = lent.get(&key).map_err(cache)?.ok_or_else(malformed)?;
            if !tag.is(held.tag) {
                return Err(malformed());
            }
            blaze_own::pod::cast_slice::<u8, [u8; 32]>(held.bytes).map_err(|_| malformed())
        };
        // A hit can come from a different launch or toolchain. Renew only
        // after proving every pin is already reachable from this root. Probe
        // the sorted CAS indexes in place, moving covered pins to the end so
        // a miss (including expiry during renewal) still publishes every pin.
        let renew_covered = |name: &str, life, pins: &mut [blaze_cas::Key]| -> Result<bool, CliError> {
            if !log.dirty.is_empty() && pins.iter().any(|key| {
                log.dirty.binary_search_by_key(&Key(key.0), |(dirty, _)| *dirty).is_ok()
            }) {
                return Ok(false);
            }
            let Some(base) = lent.root_named(name) else { return Ok(false) };
            let mut remaining = pins.len();
            for &raw in read_keys(base, ReservedTag::IndexedRoot)? {
                let keys = read_keys(blaze_cas::Key(ContentId(raw)), ReservedTag::Index)?;
                let mut at = 0;
                while at < remaining {
                    if keys.binary_search(&pins[at].0.0).is_ok() {
                        remaining -= 1;
                        pins.swap(at, remaining);
                    } else {
                        at += 1;
                    }
                }
                if remaining == 0 {
                    // root_named reads the committed manifest. renew_root
                    // can instead find a pending replacement or deletion.
                    // Only the exact index set just probed proves coverage.
                    return Ok(lent.renew_root(name, life).key() == Some(base));
                }
            }
            Ok(false)
        };
        if !tools.is_empty() && !renew_covered(
            crate::store::roots::RootName::toolchain(toolchain).as_str(),
            crate::store::roots::TOOLCHAIN_LIFE_NS,
            &mut tools,
        )? {
            // The answer's keep_with_toolchain queue was already flushed before
            // launch. Merge directly into the same indexed toolchain root.
            crate::store::roots::keep_toolchain(lent, toolchain, &tools, &[])
                .map_err(|why| CliError::Store(crate::store::StoreFailure::Root(why)))?;
        }
        if deps.is_empty() {
            match lent.renew_root(root.as_str(), ROOT_LIFE_NS) {
                blaze_cas::plain::Renewed::Fresh(_) | blaze_cas::plain::Renewed::Extended(_)
                | blaze_cas::plain::Renewed::Missing => {}
            }
        } else if !renew_covered(root.as_str(), ROOT_LIFE_NS, &mut deps)? {
            // Two runs of one launch can demand disjoint subsets. Preserve
            // prior indexes and let CAS merge any concurrent publisher's delta.
            let expected_base = lent.root_named(root.as_str());
            let mut indexes = with alloc = alloc { crate::guarded::Scratch::new() };
            if let Some(key) = expected_base {
                for &raw in read_keys(key, ReservedTag::IndexedRoot)? {
                    with alloc = alloc { indexes.push(blaze_cas::Key(ContentId(raw))); }
                }
            }
            let added = [lent.index(&deps).map_err(cache)?];
            with alloc = alloc { indexes.extend_from_slice(&added); }
            let union = blaze_cas::plain::IndexedRootUnion { indexes: &indexes, added: &added, expected_base };
            lent.root_through_union(root.as_str(), union, ROOT_LIFE_NS).map_err(cache)?;
        }
        Ok(())
    }

    /// No crate opened yet, for a crate list of `crates` crates, over the committed `snapshot`.
    pub(crate) fn new(snapshot: &'r StoreSnapshot, crates: usize, heap: &'static blaze_own::Heap) -> ScopeRecords<'r> {
        let pack_outlines = blaze_own::Arc::new_in(SharedPackOutlines::new(heap), heap.shared());
        Self::with_pack_outlines(snapshot, crates, pack_outlines, None, heap)
    }

    /// [`ScopeRecords::new`] sharing a command-scoped [`SharedPackOutlines`] cache (and optional
    /// command clock for bounded backoff waits) across stages of one command.
    pub(crate) fn with_pack_outlines(
        snapshot: &'r StoreSnapshot,
        crates: usize,
        pack_outlines: blaze_own::Arc<SharedPackOutlines, blaze_own::SharedAlloc<'static>>,
        clock: Option<&'r bstd::clock::Clock>,
        heap: &'static blaze_own::Heap,
    ) -> ScopeRecords<'r> {
        ScopeRecords {
            snapshot,
            live: None,
            heap,
            crates,
            slots: SingleflightSlot::new(),
            pack_outlines,
            expansion_cache: None,
            clock,
            asks: CachePadded::new(core::sync::atomic::AtomicU64::new(0)),
            opened: CachePadded::new(core::sync::atomic::AtomicU64::new(0)),
            bytes: CachePadded::new(core::sync::atomic::AtomicU64::new(0)),
        }
    }

    /// Attaches a command/stage-scoped [`SharedExpansionCache`] so every [`StoreLoad`] opened
    /// through this [`ScopeRecords`] shares decoded compressed and uncompressed expansion records.
    pub(crate) fn with_expansion_cache(
        mut self,
        cache: blaze_own::Arc<SharedExpansionCache, blaze_own::SharedAlloc<'static>>,
    ) -> Self {
        self.expansion_cache = Some(cache);
        self
    }

    /// Advances the active store snapshot used for future unopened crate slots and pack-outline
    /// lookups while preserving all previously opened `CrateRecords` slots (whose bytes remain
    /// pinned by earlier snapshots in [`HeadsSnaps`]).
    pub(crate) fn advance_snapshot(&mut self, snapshot: &'r StoreSnapshot) {
        self.snapshot = snapshot;
    }

    /// Build or fetch cached `CurrentFile` for file `(world_at, file)` (sized by `nfiles`).
    /// Checks the committed CAS snapshot first (zero-copy `FileItemsView` without re-outlining)
    /// before outlining at most once under singleflight in a task frame and sharing across all
    /// workers and stages of the command.
    #[expect(clippy::too_many_arguments, reason = "pack file items lookup: crate slot, file, expected surface, edition, text, verify flag, bump")]
    pub(crate) fn cached_pack_file_items<'s>(
        &'s self,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: impl Into<FileEdition>,
        text: &'s str,
        verify_digest: bool,
        bump: Bump<'s>,
    ) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        self.cached_pack_file_items_cx(None, world_at, nfiles, file, expected_surface, edition.into(), text, None, verify_digest, bump)
    }

    /// [`Self::cached_pack_file_items`] carrying the worker's [`Cx`] and an optional precomputed
    /// digest (`known_digest`, e.g. pack-stored BLAKE3) so singleflight waits stop promptly on
    /// cancellation/deadline and pack files skip redundant full-file BLAKE3 hashing.
    #[expect(clippy::too_many_arguments, reason = "pack file items lookup: cx, crate slot, file, expected surface, edition, text, digest, verify flag, bump")]
    pub(crate) fn cached_pack_file_items_cx<'s>(
        &'s self,
        cx: Option<&Cx>,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        bump: Bump<'s>,
    ) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        if world_at >= self.crates || usize::try_from(file).map_or(true, |f| f >= nfiles) {
            return None;
        }
        self.pack_outlines
            .get_or_outline(
                self.snapshot,
                world_at,
                file,
                expected_surface,
                edition,
                text,
                known_digest,
                verify_digest,
                self.clock,
                cx,
                bump,
            )
            .map(|res| res.map(|hit| hit.current))
    }

    /// What it did so far.
    pub(crate) fn counts(&self) -> ByNeedCounts {
        use core::sync::atomic::Ordering::Relaxed;
        ByNeedCounts { asks: self.asks.load(Relaxed), opened: self.opened.load(Relaxed), bytes: self.bytes.load(Relaxed) }
    }

    /// Crate `one`'s records: opened at the first ask, the same after; `Err`: the words of why
    /// its record did not open, the same for every ask.
    fn records<'s>(&'s self, one: &Unopened) -> Result<CrateRecords<'s>, &'static str> {
        use core::sync::atomic::Ordering::Relaxed;
        self.asks.fetch_add(1, Relaxed);
        let slots = self.slots.get_or_init("scope_records.slots", self.clock, || {
            let mut slots = std::vec::Vec::with_capacity_in(self.crates, self.heap.shared());
            slots.resize_with(self.crates, SingleflightSlot::new);
            slots
        }).map_err(|error| error.describe(self.heap))?;
        let Some(slot) = slots.get(one.world_at) else {
            return Err("its place is past the request's crate list (front_load.rs `ScopeRecords`)");
        };
        let opened = slot.get_or_init("scope_records.crate_open", self.clock, || {
            let mut counts = crate::engine_records::ReadCounts::default();
            let read = self.read(one, &mut counts);
            self.opened.fetch_add(counts.records, Relaxed);
            self.bytes.fetch_add(counts.bytes, Relaxed);
            read.map(|records| {
                let module_cache = records.names_proof.new_module_cache(self.heap.shared());
                let exports_cache = records.exports_proof.new_module_cache(self.heap.shared());
                OpenedCrate { records, module_cache, exports_cache }
            })
            .map_err(|why| {
                let said = crate::engine_head_notes::leak(self.heap.alloc(), format_args!("{why}"));
                bstd::error::ignored(why, Ignore::SaidInSlot);
                said
            })
        }).map_err(|error| error.describe(self.heap))?;
        opened
            .as_ref()
            .map(|o| CrateRecords {
                names_proof: o.records.names_proof.bind_cache(&o.module_cache),
                exports_proof: o.records.exports_proof.bind_cache(&o.exports_cache),
                ..o.records
            })
            .map_err(|&e| e)
    }

    pub(crate) fn with_live_names(mut self, live: &'r dyn crate::engine_names::LiveNames) -> Self {
        self.live = Some(live);
        self
    }

    /// The append-only request index sees later waves without advancing the
    /// snapshot. A newly published payload needs no store framing or copy.
    fn read(&self, one: &Unopened, counts: &mut crate::engine_records::ReadCounts) -> Result<CrateRecords<'r>, ByNeedError> {
        let name = one.input.name;
        if let Some(parts) = self.live.and_then(|live| live.sections(one.input)) {
            return checked_records_lazy(name, one.key, parts.exports, parts.names, parts.items, parts.expansions)
                .map_err(|error| ByNeedError::Read(error.into()));
        }
        let bytes = self.snapshot.get(one.input.at).map_err(|error| ByNeedError::Snapshot { name, at: one.input.at, error })?;
        let bytes = bytes.ok_or_else(|| ByNeedError::Read(LoadError::NotInStore { name, at: one.input.at }.into()))?;
        let record = blaze_cas::plain::Aligned16::new(bytes).map_err(|why| ByNeedError::Read(crate::engine_records::ReadError::NotInPlace { name, why: blaze_cas::plain::NotInPlace::Misaligned(why) }))?;
        crate::engine_records::open_record::<crate::engine_records::InPlace>(name, record, one.key, counts, self.heap.alloc()).map_err(ByNeedError::Read)
    }
}

/// Whether crate `one`'s record is in the committed `snapshot` where a reader can take it in
/// place, without opening it: what a scope made by need checks of each crate, so a cut at a
/// crate whose record is gone is made at the setup as the whole scope's read makes it
/// (engine_bodies.rs `scope_by_need`). `Err`: the snapshot's own refusal, the caller's to stop on.
pub(crate) fn present(snapshot: &StoreSnapshot, one: &Unopened) -> Result<Result<(), crate::engine_records::ReadError>, blaze_cas::plain::SnapshotError> {
    let name = one.input.name;
    Ok(match snapshot.get(one.input.at)? {
        None => Err(LoadError::NotInStore { name, at: one.input.at }.into()),
        Some(bytes) => blaze_cas::plain::Aligned16::new(bytes).map(|_| ()).map_err(|why| crate::engine_records::ReadError::NotInPlace { name, why: blaze_cas::plain::NotInPlace::Misaligned(why) }),
    })
}

/// Per-phase cache of crate records opened through [`crate::engine_records::EngineRecords`]
/// (`slots`) and lazy snapshot presence checks (`present`), indexed by world crate index
/// (`0..list.len()`).
///
/// Shared by `engine_bodies` (`scope_of` / `scope_of_cached`) and `engine_heads`
/// (`scope_by_need_heads`, `member_subjects`, `HeadsScopeRecords`), so building check scopes
/// across overlapping dependency closures asks `EngineRecords` or `StoreSnapshot` at most once
/// per unique crate per phase.
pub(crate) struct CrateRecordsCache<'r> {
    slots: crate::guarded::Scratch<'static, Option<(Input, CrateRecords<'r>)>>,
    present: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Option<Unopened>>>,
}

impl<'r> CrateRecordsCache<'r> {
    pub(crate) fn new(len: usize, alloc: Alloc<'static>) -> CrateRecordsCache<'r> {
        with alloc = alloc {
            let mut slots = crate::guarded::Scratch::new();
            slots.resize(len, None);
            CrateRecordsCache { slots, present: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc) }
        }
    }

    /// Read-only view of opened `(Input, CrateRecords)` slots indexed by world crate index.
    pub(crate) fn slots(&self) -> &[Option<(Input, CrateRecords<'r>)>] {
        &self.slots
    }

    #[expect(clippy::too_many_arguments, reason = "coordinator record cache lookup")]
    pub(crate) fn records_of(
        &mut self,
        read: &mut crate::engine_records::EngineRecords<'r>,
        cx: &Cx,
        store: &mut dyn Store<'r>,
        names: crate::engine_names::NamesInputs<'_, '_>,
        list: &blaze_world::crate_list::CrateList<'static>,
        at: usize,
        g: Alloc<'static>,
    ) -> Result<(Input, CrateRecords<'r>), crate::engine_bodies::ScopeRefusal> {
        if let Some(cached) = self.slots.get(at).copied().flatten() {
            return Ok(cached);
        }
        let name = blaze_drive::key::crate_scope_name(&list.key(at));
        let krate = blaze_world::crate_list::CrateGraph::name(list, at);
        let input = names
            .input_of(name)
            .ok_or_else(|| crate::engine_bodies::ScopeRefusal::NoNamesRecord { krate, at, failed: names.failed(name) })?;
        let records = read
            .scope_records(cx, store, &input, list.key(at), krate, g)
            .map_err(|error| crate::engine_bodies::ScopeRefusal::Records { krate, at, error })?;
        if let Some(slot) = self.slots.get_mut(at) {
            *slot = Some((input, records));
        }
        Ok((input, records))
    }

    pub(crate) fn unopened_of(
        &mut self,
        snapshot: &StoreSnapshot,
        names: crate::engine_names::NamesInputs<'_, '_>,
        list: &blaze_world::crate_list::CrateList<'static>,
        at: usize,
        unreadable: Option<&'static str>,
    ) -> Result<Result<Unopened, crate::engine_bodies::CutWhy>, CliError> {
        if self.present.0.is_empty() && !self.slots.is_empty() {
            with alloc = self.present.1 { self.present.0.resize(self.slots.len(), None); }
        }
        if let Some(cached) = self.present.0.get(at).copied().flatten() {
            return Ok(Ok(cached));
        }
        let scope_name = blaze_drive::key::crate_scope_name(&list.key(at));
        let Some(input) = names.input_of(scope_name) else {
            return Ok(Err(crate::engine_bodies::CutWhy::NoNamesRecord { failed: names.failed(scope_name) }));
        };
        let name = blaze_world::crate_list::CrateGraph::name(list, at);
        if unreadable.map_or(false, |planted| planted == name) {
            return Ok(Err(crate::engine_bodies::CutWhy::unreadable(
                LoadError::NotInStore { name: input.name, at: input.at }.into(),
                self.present.1,
            )));
        }
        let unopened = Unopened { input, key: list.key(at), world_at: at, name, package: list.shown_from(at) };
        let present = if names.live_names().sections(input).is_some() { Ok(Ok(())) } else { present(snapshot, &unopened) };
        match present {
            Ok(Ok(())) => {
                if let Some(slot) = self.present.0.get_mut(at) {
                    *slot = Some(unopened);
                }
                Ok(Ok(unopened))
            }
            Ok(Err(error)) => Ok(Err(crate::engine_bodies::CutWhy::unreadable(error, self.present.1))),
            Err(why) => Err(CliError::Store(crate::store::StoreFailure::SnapshotRead {
                reading: "check scope's names record (front_load.rs `present`)",
                of: name,
                key: input.at,
                why,
            })),
        }
    }
}

/// Why a crate's record opened by need was not served ([`ScopeRecords`]).
#[derive(Debug)]
enum ByNeedError {
    /// The committed snapshot refused the read at the record's key.
    Snapshot { name: Name, at: Key, error: blaze_cas::plain::SnapshotError },
    /// Not in the store, not in place, or it does not open (engine_records.rs `open_record`).
    Read(crate::engine_records::ReadError),
}

impl core::fmt::Display for ByNeedError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ByNeedError::Snapshot { name, at, error } => write!(f, "the store's snapshot did not read the record of {name:?} at key {at:?}: {error:?} (front_load.rs `ScopeRecords`)"),
            ByNeedError::Read(error) => write!(f, "{error}"),
        }
    }
}

/// A source of scope records opened by need, each borrowed for as long as the source is: the
/// request's [`ScopeRecords`] behind a lifetime-free object, so a job's frame-lived reader and
/// every view of the run (engine_bodies.rs `BodyRunner`, `Shared`) borrow the request's slots
/// at their own shorter life (a `ScopeRecords<'r>` itself is invariant in `'r`: its slots are
/// cells).
pub(crate) trait OpenByNeed: Sync {
    fn open<'s>(&'s self, one: &Unopened) -> Result<CrateRecords<'s>, &'static str>;

    /// Only the lazy run owns its own cold-batch planner.
    fn run_pack_cache(&self) -> Option<(&SharedPackOutlines, &StoreSnapshot)> {
        None
    }

    /// Cached `FileItems` view keyed by `(world_at, file)` (sized by `nfiles`), validated
    /// against `expected_surface`. When `verify_digest` is `true`, also validates the cached
    /// entry's `text_digest` against `text`. Returns `None` if no matching cache slot is available.
    #[expect(clippy::too_many_arguments, reason = "pack file items lookup: crate slot, file, expected surface, edition, text, verify flag, bump")]
    fn pack_file_items<'s>(
        &'s self,
        _world_at: usize,
        _nfiles: usize,
        _file: u32,
        _expected_surface: ContentId,
        _edition: FileEdition,
        _text: &'s str,
        _verify_digest: bool,
        _bump: Bump<'s>,
    ) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        None
    }

    /// [`OpenByNeed::pack_file_items`] carrying the worker's [`Cx`] and an optional precomputed
    /// digest (`known_digest`) so singleflight waits stop promptly on cancellation/deadline and
    /// packed files reuse pack-stored BLAKE3 digests without re-hashing full file texts.
    #[expect(clippy::too_many_arguments, reason = "pack file items lookup: cx, crate slot, file, expected surface, edition, text, digest, verify flag, bump")]
    fn pack_file_items_with_cx<'s>(
        &'s self,
        _cx: Option<&Cx>,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        _known_digest: Option<ContentId>,
        verify_digest: bool,
        bump: Bump<'s>,
    ) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        self.pack_file_items(world_at, nfiles, file, expected_surface, edition, text, verify_digest, bump)
    }

    /// Optional command/stage-scoped expansion cache shared across `Heads` and `Bodies` loaders
    /// opened through this [`OpenByNeed`] source.
    fn expansion_cache(&self) -> Option<&SharedExpansionCache> {
        None
    }
}

impl OpenByNeed for ScopeRecords<'_> {
    fn run_pack_cache(&self) -> Option<(&SharedPackOutlines, &StoreSnapshot)> {
        self.pack_outlines.journal.as_ref()?;
        Some((&self.pack_outlines, self.snapshot))
    }

    fn open<'s>(&'s self, one: &Unopened) -> Result<CrateRecords<'s>, &'static str> {
        self.records(one)
    }

    fn pack_file_items<'s>(
        &'s self,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        verify_digest: bool,
        bump: Bump<'s>,
    ) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        self.cached_pack_file_items(world_at, nfiles, file, expected_surface, edition, text, verify_digest, bump)
    }

    fn pack_file_items_with_cx<'s>(
        &'s self,
        cx: Option<&Cx>,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: FileEdition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        bump: Bump<'s>,
    ) -> Option<Result<CurrentFile<'s>, ItemsRecordError>> {
        self.cached_pack_file_items_cx(cx, world_at, nfiles, file, expected_surface, edition, text, known_digest, verify_digest, bump)
    }

    fn expansion_cache(&self) -> Option<&SharedExpansionCache> {
        self.expansion_cache.as_deref()
    }
}

/// The crates a [`StoreLoad`] serves, in reader order (the own crate at 0): THE SEAM of piece C
/// (a) (rule 78). [`CratesFrom::Opened`]: every crate opened before the reader is made (the
/// Heads stage, `blaze run`, the oracle arm of the Bodies stage); [`CratesFrom::ByNeed`]: the own
/// crate opened, every other opened at its first question ([`ScopeRecords`]). Both answer every
/// question alike: tested equal by the bodies' oracle (engine_bodies.rs `Whole` against
/// `ByNeed`).
#[derive(Clone, Copy)]
pub(crate) enum CratesFrom<'n> {
    Opened(&'n [CrateRecords<'n>]),
    ByNeed { own: CrateRecords<'n>, own_world_at: usize, rest: &'n [Unopened], records: &'n dyn OpenByNeed },
}

impl<'n> CratesFrom<'n> {
    pub(crate) fn len(&self) -> usize {
        match self {
            CratesFrom::Opened(crates) => crates.len(),
            CratesFrom::ByNeed { rest, .. } => rest.len() + 1,
        }
    }

    /// Reader crate `k`'s key, known without its record.
    pub(crate) fn key(&self, k: usize) -> Option<CrateItemKey> {
        match self {
            CratesFrom::Opened(crates) => crates.get(k).map(|one| one.key),
            CratesFrom::ByNeed { own, rest, .. } => match k {
                0 => Some(own.key),
                k => rest.get(k - 1).map(|one| one.key),
            },
        }
    }

    /// Reader crate `k`'s records, opened by need on [`CratesFrom::ByNeed`]: `Err` names why
    /// its record did not open.
    pub(crate) fn records(&self, k: usize) -> Option<Result<CrateRecords<'n>, &'static str>> {
        match self {
            CratesFrom::Opened(crates) => crates.get(k).copied().map(Ok),
            CratesFrom::ByNeed { own, rest, records, .. } => match k {
                0 => Some(Ok(*own)),
                k => rest.get(k - 1).map(|one| records.open(one)),
            },
        }
    }
}

/// Number of hash buckets in [`SharedExpansionCache`] (power of two).
const EXPANSION_CACHE_BUCKETS: usize = 4096;
/// Maximum distinct decompressed expansion records held in [`SharedExpansionCache`] (Rule 18).
const MOST_CACHED_EXPANSIONS: usize = 32_768;
/// Maximum total decompressed bytes (`text + column`) held in [`SharedExpansionCache`] (Rule 18).
const MOST_CACHED_EXPANSION_BYTES: usize = 256 << 20;

/// Owned decompressed macro expansion record (`text` + `column`) stored behind an `Arc` inside
/// [`SharedExpansionCache`] so 5,540+ expansion demands across stretches decompress each distinct
/// record at most once and allocate 0 bytes in `BODIES_FRAME`.
pub(crate) struct DecompressedExpansion {
    text: blaze_own::Box<str, SharedAlloc<'static>>,
    column: blaze_own::Box<[u8], SharedAlloc<'static>>,
}

impl DecompressedExpansion {
    fn as_record(&self) -> ExpansionRecord<'_> {
        ExpansionRecord { text: &self.text, column: &self.column }
    }
}

struct ExpansionCacheNode {
    key: Key,
    slot: SingleflightSlot<blaze_own::Arc<DecompressedExpansion, SharedAlloc<'static>>>,
    next: bstd::sync::PublishOnce<blaze_own::Box<ExpansionCacheNode, SharedAlloc<'static>>>,
}

impl Drop for ExpansionCacheNode {
    fn drop(&mut self) {
        // Iterative teardown avoids deep recursive drop stacks on long chains.
        let mut next = core::mem::replace(&mut self.next, bstd::sync::PublishOnce::new()).into_inner();
        while let Some(mut node) = next {
            next = core::mem::replace(&mut node.next, bstd::sync::PublishOnce::new()).into_inner();
        }
    }
}

/// Bounded stage-wide cache mapping expansion record [`Key`] -> `Arc<DecompressedExpansion>`
/// with lock-free singleflight deduplication across workers (Rule 18 bounded, Rule 70 stage-drop).
pub(crate) struct SharedExpansionCache {
    heap: &'static blaze_own::Heap,
    clock: Option<&'static bstd::clock::Clock>,
    buckets: SingleflightSlot<std::vec::Vec<bstd::sync::PublishOnce<blaze_own::Box<ExpansionCacheNode, SharedAlloc<'static>>>, SharedAlloc<'static>>>,
    entries: CachePadded<core::sync::atomic::AtomicUsize>,
    bytes: CachePadded<core::sync::atomic::AtomicUsize>,
}

impl SharedExpansionCache {
    pub(crate) fn new(heap: &'static blaze_own::Heap) -> Self {
        Self {
            heap,
            clock: None,
            buckets: SingleflightSlot::new(),
            entries: CachePadded::new(core::sync::atomic::AtomicUsize::new(0)),
            bytes: CachePadded::new(core::sync::atomic::AtomicUsize::new(0)),
        }
    }

    fn bucket_of(key: Key) -> usize {
        let mut word = [0u8; 8];
        word.copy_from_slice(&key.0.0[..8]);
        let h = u64::from_le_bytes(word);
        usize::try_from(h ^ (h >> 16)).unwrap_or(0) & (EXPANSION_CACHE_BUCKETS - 1)
    }

    fn node_for(&self, key: Key, size: usize) -> Result<Option<&ExpansionCacheNode>, ExpansionRecordsError> {
        use core::sync::atomic::Ordering::{Acquire, Relaxed};
        let buckets = self.buckets.get_or_init("expansion_cache.buckets", self.clock, || {
            let mut buckets = std::vec::Vec::with_capacity_in(EXPANSION_CACHE_BUCKETS, self.heap.shared());
            buckets.resize_with(EXPANSION_CACHE_BUCKETS, bstd::sync::PublishOnce::new);
            buckets
        }).map_err(|error| ExpansionRecordsError::Short {
            what: error.describe(self.heap), len: 0, want: 1,
        })?;
        let mut slot = buckets.get(Self::bucket_of(key)).ok_or(ExpansionRecordsError::Short {
            what: "expansion cache buckets", len: buckets.len(), want: EXPANSION_CACHE_BUCKETS,
        })?;
        loop {
            if let Some(node) = slot.get() {
                if node.key == key {
                    return Ok(Some(node));
                }
                slot = &node.next;
                continue;
            }
            // Admission applies only to a vacant link. A worker that consumed the
            // remaining budget may already be publishing this key in the chain.
            // Acquire the maker's byte reservation before rechecking the link.
            if size > MOST_CACHED_EXPANSION_BYTES.saturating_sub(self.bytes.load(Acquire))
                || self.entries.fetch_update(Relaxed, Relaxed, |count| {
                    (count < MOST_CACHED_EXPANSIONS).then_some(count + 1)
                }).is_err()
            {
                if slot.get().is_some() {
                    continue;
                }
                return Ok(None);
            }
            let candidate = blaze_own::Box::new_in(
                ExpansionCacheNode {
                    key,
                    slot: SingleflightSlot::new(),
                    next: bstd::sync::PublishOnce::new(),
                },
                self.heap.shared(),
            );
            match slot.set(candidate) {
                Ok(()) => return slot.get().map(|node| Some(&**node)).ok_or(ExpansionRecordsError::Short {
                    what: "published expansion cache node", len: 0, want: 1,
                }),
                Err(_) => {
                    self.entries.fetch_sub(1, Relaxed);
                    bstd::sync::SpinWait::until("expansion_cache.chain_node", || slot.get().is_some());
                }
            }
        }
    }

    /// Lock-free O(1) lookup for an already-cached expansion record (compressed or uncompressed)
    /// without touching `StoreSnapshot` or allocating a bucket chain node on miss.
    fn get(&self, key: Key) -> Option<ExpansionRecord<'_>> {
        let buckets = self.buckets.get()?;
        let mut slot = buckets.get(Self::bucket_of(key))?;
        while let Some(node) = slot.get() {
            if node.key == key {
                return node.slot.get().map(|arc| arc.as_record());
            }
            slot = &node.next;
        }
        None
    }

    /// Returns a command/stage-lived [`ExpansionRecord`] for compressed or uncompressed record
    /// `bytes` under the directory entry's record key, opening admitted records once into
    /// `SharedAlloc<'static>` (0 bytes in `BODIES_FRAME`/`HEADS_FRAME`). Returns `Ok(None)` when
    /// the cache has reached its cap so the loader can retain just the decoded payload.
    fn get_or_open<'s>(
        &'s self,
        entry: ExpansionEntry<'_>,
        bytes: &[u8],
        cx: Option<&Cx>,
    ) -> Result<Option<ExpansionRecord<'s>>, ExpansionRecordsError> {
        use core::sync::atomic::Ordering::{Relaxed, Release};
        let size = usize::try_from(u64::from(entry.text_len) + u64::from(entry.column_len))
            .map_err(|_| ExpansionRecordsError::TooBig { what: "expansion text and column", bytes: usize::MAX })?;
        let Some(node) = self.node_for(Key(entry.record), size)? else {
            return Ok(None);
        };
        if let Some(arc) = node.slot.get() {
            return Ok(Some(arc.as_record()));
        }
        let shared = self.heap.shared();
        let stopped = || cx.map_or(false, |cx| cx.check().is_err());
        let got = node.slot.get_or_try_make(
            "expansion_cache.singleflight",
            self.clock,
            if cx.is_some() { Some(&stopped) } else { None },
            || {
                // Only the maker needs room. Waiters can reuse its result even
                // when that result fills the cache.
                if size > MOST_CACHED_EXPANSION_BYTES.saturating_sub(self.bytes.load(Relaxed)) {
                    return Ok(SlotBuild::Uncached(()));
                }
                with_scratch_bump(blaze_mem::Tag::Expand, |scratch| {
                    let record = ExpansionRecord::open_in_scratch(bytes, scratch)?;
                    let payload_bytes = record.text.len().saturating_add(record.column.len());
                    if self.bytes.fetch_update(Release, Relaxed, |used| {
                        used.checked_add(payload_bytes).filter(|&total| total <= MOST_CACHED_EXPANSION_BYTES)
                    }).is_err() {
                        return Ok(SlotBuild::Uncached(()));
                    }
                    let text = blaze_own::String::from_str_in(record.text, shared).into_boxed_str();
                    let column = blaze_own::Box::from_slice_in(record.column, shared);
                    let arc = blaze_own::Arc::new_in(DecompressedExpansion { text, column }, shared);
                    Ok(SlotBuild::Publish(arc))
                })
            },
            |error| ExpansionRecordsError::Short {
                what: error.describe(self.heap), len: 0, want: 1,
            },
        )?;
        match got {
            SlotGot::Cached(arc) => Ok(Some(arc.as_record())),
            SlotGot::Uncached(()) => Ok(None),
        }
    }
}

/// Optional lookup of precomputed checkout file digests (`crate::sweep::FILE_DOMAIN`) and
/// pack-stored file digests (`PackView::find_entry`), implemented by
/// [`crate::job_texts::JobTexts`].
pub(crate) trait DigestLookup {
    fn checkout_digest(&self, inner: &str) -> Option<ContentId>;
    fn pack_digest(&self, _full: &str) -> Option<ContentId> {
        None
    }
}

/// Parses a packed dependency world path `"/<tree>/<inner>"` (`tree >= 1`) and returns the
/// pack-stored BLAKE3 digest (`FileEntry::blake3`) without re-hashing the file's bytes.
pub(crate) fn pack_entry_digest(texts: &crate::job_texts::JobTexts<'_>, full: &str) -> Option<ContentId> {
    let rest = full.strip_prefix('/')?;
    let (tree_str, inner) = rest.split_once('/')?;
    let tree: usize = tree_str.parse().ok()?;
    if tree == 0 {
        return None;
    }
    if texts.corrected.iter().any(|&(t, p, _)| usize::try_from(t).ok() == Some(tree) && p == inner) {
        return None;
    }
    let pack = texts.packs.tree(texts.cx, texts.frame, tree)?;
    let entry = pack.find_entry(inner)?;
    Some(ContentId(entry.blake3.0))
}

impl DigestLookup for crate::job_texts::JobTexts<'_> {
    fn checkout_digest(&self, inner: &str) -> Option<ContentId> {
        crate::job_texts::JobTexts::checkout_digest(self, inner)
    }

    fn pack_digest(&self, full: &str) -> Option<ContentId> {
        pack_entry_digest(self, full)
    }
}

/// Source texts accepted by [`StoreLoad::from_crates`]: either a plain `&dyn SourceTexts` or a
/// [`crate::job_texts::JobTexts`] that also exposes cached `FILE_DOMAIN` checkout digests and the
/// worker's [`Cx`].
pub(crate) trait StoreTexts<'n> {
    fn split(self) -> (&'n dyn SourceTexts<'n>, Option<&'n dyn DigestLookup>, Option<&'n Cx>);
}

impl<'a: 'n, 'n> StoreTexts<'n> for &'a (dyn SourceTexts<'n> + 'n) {
    fn split(self) -> (&'n dyn SourceTexts<'n>, Option<&'n dyn DigestLookup>, Option<&'n Cx>) {
        (self, None, None)
    }
}

impl<'a: 'n, 'n> StoreTexts<'n> for &'a crate::job_texts::JobTexts<'n> {
    fn split(self) -> (&'n dyn SourceTexts<'n>, Option<&'n dyn DigestLookup>, Option<&'n Cx>) {
        (self, Some(self), Some(self.cx))
    }
}

/// Rule 18 cap on cached `CurrentFile` outlines per [`StoreLoad`] under `CratesFrom::Opened`
/// (prevents re-lexing & re-outlining large `core`/`alloc`/dep source files on every lookup).
const MOST_OPENED_FILE_ITEMS: usize = 4096;

/// front2's [`Load`] over crates read from the store: `crates`' crate `i` is the reader's crate
/// `i` (the program's own at 0, as `Records::new`'s keys), `texts` the world's trees.
pub(crate) struct StoreLoad<'n> {
    crates: CratesFrom<'n>,
    /// The first crate (by its reader place) whose record a question asked and that did not
    /// open, with the words why ([`CratesFrom::ByNeed`] only): sticky, since front2 keeps a
    /// crate it was refused as none for its job (blaze-scope names_record.rs `RecordNames`), so
    /// every body of the job after it is refused by these words ([`StoreLoad::refused`]).
    refused: core::cell::Cell<Option<(usize, &'static str)>>,
    /// `packages[i]`: the directory the world placed reader crate `i`'s package at (its
    /// `CrateInput::shown_from`): a record's package path is joined onto it to read (D96).
    packages: &'n [&'n str],
    texts: &'n dyn SourceTexts<'n>,
    digests: Option<&'n dyn DigestLookup>,
    cx: Option<&'n Cx>,
    snapshot: Option<&'n StoreSnapshot>,
    expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
    expansion_cache: Option<&'n SharedExpansionCache>,
    /// One retained decode per distinct compressed record outside the stage cache.
    /// The directory supplies each call's own header, even when calls share a payload.
    /// Keep the first miss inline so a single decode needs no table allocation.
    first_expansion: core::cell::Cell<Option<(Key, ExpansionRecord<'n>)>>,
    local_expansions: RefCell<crate::guarded::Guarded<'n, blaze_hash::cap::Map<Key, ExpansionRecord<'n>>>>,
    outlines: Option<&'n [crate::engine_tasks::Outlined<'n>]>,
    /// Bounded per-loader cache of outlined `CurrentFile` views for `CratesFrom::Opened` (e.g.
    /// `blaze run`), keyed by `(krate, file_index, edition_byte)`.
    opened_file_items: RefCell<crate::guarded::Guarded<'n, blaze_hash::cap::Map<(usize, u32, u16), CurrentFile<'n>>>>,
    /// Each (crate, call) whose expansion was asked and none was served, with why when its
    /// directory names one ([`ExpansionRecordsError::Missing`]: the store lacks its record; a
    /// damaged row); `None`: the crate made no text for the call.
    unserved: RefCell<crate::guarded::Scratch<'n, Unserved>>,
    alloc: Alloc<'n>,
    stretch: StretchBump<'n>,
}

/// One expansion a question asked that was not served ([`StoreLoad::unserved`]).
#[derive(Clone, Debug)]
pub(crate) struct Unserved {
    pub(crate) krate: usize,
    pub(crate) call: ItemKey,
    pub(crate) why: Option<ExpansionReadError>,
}

#[derive(Clone, Debug)]
pub(crate) enum ExpansionReadError {
    Record(ExpansionRecordsError),
    NoSnapshot { call: ItemKey, key: Key },
    Snapshot { call: ItemKey, key: Key, error: blaze_cas::plain::SnapshotError },
}

impl core::fmt::Display for ExpansionReadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Record(error) => write!(f, "{error}"),
            Self::NoSnapshot { call, key } => write!(f, "no committed snapshot for expansion {key:?} of call {call:?}"),
            Self::Snapshot { call, key, error } => write!(f, "reading expansion {key:?} of call {call:?}: {error}"),
        }
    }
}

impl<'n> StoreLoad<'n> {
    #[cfg(test)]
    pub(crate) fn new(crates: &'n [CrateRecords<'n>], packages: &'n [&'n str], texts: &'n dyn SourceTexts<'n>, bump: Bump<'n>, alloc: Alloc<'n>) -> StoreLoad<'n> {
        Self::from_parts(crates, packages, texts, None, None, None, bump, alloc)
    }

    /// Both (the merge of two lanes, 2026-11-18): the snapshot for lazy expansion texts and
    /// the outlines for current file ranges. The engine's Bodies path passes both.
    #[expect(clippy::too_many_arguments, reason = "test and driver loader inputs, each one handle")]
    pub(crate) fn from_parts(
        crates: &'n [CrateRecords<'n>],
        packages: &'n [&'n str],
        texts: &'n dyn SourceTexts<'n>,
        snapshot: Option<&'n StoreSnapshot>,
        expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
        outlines: Option<&'n [crate::engine_tasks::Outlined<'n>]>,
        bump: Bump<'n>,
        alloc: Alloc<'n>,
    ) -> Self {
        Self::from_crates(CratesFrom::Opened(crates), packages, texts, snapshot, expansion_keys, outlines, bump, alloc)
    }

    /// [`StoreLoad::from_parts`] over either source of crates ([`CratesFrom`]).
    #[expect(clippy::too_many_arguments, reason = "loader inputs, each one handle")]
    pub(crate) fn from_crates(
        crates: CratesFrom<'n>,
        packages: &'n [&'n str],
        texts: impl StoreTexts<'n>,
        snapshot: Option<&'n StoreSnapshot>,
        expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
        outlines: Option<&'n [crate::engine_tasks::Outlined<'n>]>,
        bump: Bump<'n>,
        alloc: Alloc<'n>,
    ) -> Self {
        Self::from_crates_in_stretch(
            crates, packages, texts, snapshot, expansion_keys, outlines, StretchBump::from_stretch(bump), alloc,
        )
    }

    #[expect(clippy::too_many_arguments, reason = "loader inputs, each one handle")]
    pub(crate) fn from_crates_in_stretch(
        crates: CratesFrom<'n>,
        packages: &'n [&'n str],
        texts: impl StoreTexts<'n>,
        snapshot: Option<&'n StoreSnapshot>,
        expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
        outlines: Option<&'n [crate::engine_tasks::Outlined<'n>]>,
        stretch: StretchBump<'n>,
        alloc: Alloc<'n>,
    ) -> Self {
        let (texts, digests, cx) = texts.split();
        let bump = stretch.retained_bump();
        let crates = match crates {
            CratesFrom::ByNeed { mut own, own_world_at, rest, records } => {
                if own.names_proof.needs_module_cache() {
                    own.names_proof = own.names_proof.bind_bump_cache(bump);
                }
                CratesFrom::ByNeed { own, own_world_at, rest, records }
            }
            CratesFrom::Opened(list) if list.iter().any(|one| one.names_proof.needs_module_cache()) => {
                CratesFrom::Opened(blaze_own::Arena::of(bump).put_iter(list.iter().map(|&one| {
                    CrateRecords { names_proof: one.names_proof.bind_bump_cache(bump), ..one }
                })))
            }
            CratesFrom::Opened(list) => CratesFrom::Opened(list),
        };
        let expansion_cache = match crates {
            CratesFrom::ByNeed { records, .. } => records.expansion_cache(),
            CratesFrom::Opened(_) => None,
        };
        StoreLoad {
            crates,
            refused: core::cell::Cell::new(None),
            packages,
            texts,
            digests,
            cx,
            snapshot,
            expansion_keys,
            expansion_cache,
            first_expansion: core::cell::Cell::new(None),
            local_expansions: RefCell::new(crate::guarded::guard(blaze_hash::cap::Map::new(), stretch.alloc())),
            outlines,
            opened_file_items: RefCell::new(crate::guarded::guard(blaze_hash::cap::Map::new(), alloc)),
            unserved: RefCell::new(with alloc = alloc { crate::guarded::Scratch::new() }),
            alloc,
            stretch,
        }
    }

    /// Admitted records are shared across stretches. Unadmitted raw records borrow the
    /// snapshot and compressed records share one retained payload per loader and key.
    pub(crate) fn with_expansion_cache(mut self, cache: &'n SharedExpansionCache) -> Self {
        self.expansion_cache = Some(cache);
        self
    }

    /// The crates' keys in reader order: `Records::new`'s `keys`.
    pub(crate) fn keys(&self, frame: &'n Frame) -> &'n [CrateItemKey] {
        let mut keys = std::vec::Vec::with_capacity_in(self.crates.len(), frame);
        keys.extend((0..self.crates.len()).filter_map(|k| self.crates.key(k)));
        keys.leak()
    }

    /// The first crate (its reader place) a question of this job asked whose record did not
    /// open by need, and why: every body checked from the first such ask on is refused by it.
    pub(crate) fn refused(&self) -> Option<(usize, &'static str)> {
        self.refused.get()
    }

    /// Reader crate `k`'s records, opened by need: a record that did not open is kept as this
    /// job's refusal ([`StoreLoad::refused`]) and answered none.
    fn records_of(&self, k: usize) -> Option<CrateRecords<'n>> {
        match self.crates.records(k)? {
            Ok(records) => Some(records),
            Err(why) => {
                if self.refused.get().is_none() {
                    self.refused.set(Some((k, why)));
                }
                None
            }
        }
    }

    /// The macro calls whose expansion a question asked and none was served, in asked order.
    #[cfg_attr(not(test), expect(dead_code, reason = "inspected by front_load tests; engine paths use `unserved_len` / `with_first_unserved_error_since`"))]
    pub(crate) fn unserved(&self) -> core::cell::Ref<'_, [Unserved]> {
        core::cell::Ref::map(self.unserved.borrow(), |list| list.as_slice())
    }

    /// Number of unserved expansion lookups recorded so far on this loader.
    pub(crate) fn unserved_len(&self) -> usize {
        self.unserved.borrow().len()
    }

    /// Release the log borrow before calling `f`: it may trigger another expansion read.
    pub(crate) fn with_first_unserved_error_since<R>(&self, since: usize, f: impl FnOnce(&ExpansionReadError) -> R) -> Option<R> {
        let err = self.unserved.borrow().get(since..)?.iter().find_map(|entry| entry.why.clone())?;
        let out = f(&err);
        bstd::error::ignored(err, Ignore::UnservedErrorCopy);
        Some(out)
    }

    /// `answer` for the call `call` of crate `krate`: `Some` served, else filed unserved.
    fn served<T>(&self, krate: usize, call: ItemKey, answer: Result<Option<T>, ExpansionReadError>) -> Option<T> {
        // Each arm moves its refusal where it goes: a refused read is filed with its cause, never
        // held past a test that the pass cannot read as "no error here".
        let why = match answer {
            Ok(Some(value)) => return Some(value),
            Ok(None) => None,
            Err(error) => Some(error),
        };
        with alloc = self.alloc {
            self.unserved.borrow_mut().push(Unserved { krate, call, why });
        }
        None
    }

    fn expansion_entry(&self, krate: usize, call: ItemKey) -> Result<Option<ExpansionEntry<'n>>, ExpansionReadError> {
        let Some(records) = self.records_of(krate) else { return Ok(None) };
        records.expansions.entry(call).map_err(ExpansionReadError::Record)
    }

    /// Only the final text and column must live as long as the items reader. Decoder tables,
    /// intermediate delta streams and growth buffers die at the end of this read.
    fn expansion_payload(&self, entry: ExpansionEntry<'n>) -> Result<ExpansionRecord<'n>, ExpansionReadError> {
        let call = entry.call;
        let key = Key(entry.record);
        let snapshot = self.snapshot.ok_or_else(|| ExpansionReadError::NoSnapshot { call, key })?;
        if let Some(keys) = self.expansion_keys {
            keys.pin().insert(key);
        }
        if let Some(record) = self.expansion_cache.and_then(|cache| cache.get(key)) {
            return Ok(record);
        }
        if let Some((first, record)) = self.first_expansion.get() {
            if key == first {
                return Ok(record);
            }
            if let Some(record) = self.local_expansions.borrow().0.get(&key).copied() {
                return Ok(record);
            }
        }
        let bytes = snapshot
            .expansion_get(key)
            .map_err(|error| ExpansionReadError::Snapshot { call, key, error })?
            .ok_or_else(|| ExpansionReadError::Record(ExpansionRecordsError::Missing { call, key: entry.record }))?;
        if let Some(cache) = self.expansion_cache {
            if let Some(record) = cache.get_or_open(entry, bytes, self.cx).map_err(ExpansionReadError::Record)? {
                return Ok(record);
            }
        }
        let record = match ExpansionRecord::open_raw(bytes).map_err(ExpansionReadError::Record)? {
            OpenedExpansion::Raw(record) => return Ok(record),
            OpenedExpansion::NeedsDecode => with_scratch_bump(blaze_mem::Tag::Expand, |scratch| {
                ExpansionRecord::open_into_stretch(bytes, scratch, self.stretch)
            }).map_err(ExpansionReadError::Record)?,
        };
        if self.first_expansion.get().is_none() {
            self.first_expansion.set(Some((key, record)));
        } else {
            with alloc = self.stretch.alloc() {
                self.local_expansions.borrow_mut().0.insert(key, record);
            }
        }
        Ok(record)
    }

    fn expansion_read(&self, krate: usize, call: ItemKey) -> Result<Option<LoadedExpansion<'n>>, ExpansionReadError> {
        let Some(entry) = self.expansion_entry(krate, call)? else { return Ok(None) };
        let record = self.expansion_payload(entry)?;
        let text = entry.text(&record).map_err(ExpansionReadError::Record)?;
        Ok(Some(LoadedExpansion { text, origins: Some((entry.call_part, record.column)) }))
    }
}

/// The owning crate is at slot zero in a stretch's records.
pub(crate) struct OwnExpansionSlices<'n>(pub(crate) &'n StoreLoad<'n>);

impl<'n> blaze_scope::resolve::ExpansionSlices<'n> for OwnExpansionSlices<'n> {
    fn expansion(&self, call: ItemKey) -> Option<blaze_scope::resolve::ExpansionSlice<'n>> {
        let LoadedExpansion { text, origins } = self.0.expansion(0, call)?;
        Some(blaze_scope::resolve::ExpansionSlice { text, origins })
    }
}

impl<'n> Load<'n> for StoreLoad<'n> {
    fn names(&self, krate: usize) -> Option<&'n [u8]> {
        self.records_of(krate).map(|c| c.names)
    }

    fn names_verified(&self, krate: usize) -> Option<Verified<'n>> {
        self.records_of(krate).map(|c| c.names_proof)
    }

    fn items(&self, krate: usize) -> Option<&'n [u8]> {
        self.records_of(krate).map(|c| c.items)
    }

    fn items_verified(&self, krate: usize) -> Option<VerifiedItems<'n>> {
        self.records_of(krate).map(|c| c.items_proof)
    }

    fn file(&self, krate: usize, path: PackagePath<'_>) -> Option<&'n str> {
        with_scratch_bump(blaze_mem::Tag::Parse, |scratch| {
            let at = path.in_package(self.packages.get(krate)?, scratch.alloc())?;
            self.texts.read(krate, &at)
        })
    }

    fn expansion(&self, krate: usize, call: ItemKey) -> Option<LoadedExpansion<'n>> {
        self.served(krate, call, self.expansion_read(krate, call))
    }

    fn expansion_call_part(&self, krate: usize, call: ItemKey) -> Option<Option<&'n [u8]>> {
        let entry = self.served(krate, call, self.expansion_entry(krate, call))?;
        Some(Some(entry.call_part))
    }

    fn file_items(&self, krate: usize, index: u32, path: PackagePath<'_>, surface: ContentId, syntax: blaze_surface::Edition, blaze: Option<edition::BlazeEdition>, bump: Bump<'n>) -> Result<Option<CurrentFile<'n>>, ItemsRecordError> {
        with_scratch_bump(blaze_mem::Tag::Parse, |scratch| {
            let Some(package) = self.packages.get(krate) else { return Ok(None) };
            let Some(full) = path.in_package(package, scratch.alloc()) else { return Ok(None) };
            self.file_items_in(krate, index, &full, surface, FileEdition { syntax, blaze }, bump, scratch)
        })
    }
}

impl<'n> StoreLoad<'n> {
    #[expect(clippy::too_many_arguments, reason = "file identity, expected surface, edition, retained storage and path scratch")]
    pub(crate) fn file_items_in(
        &self, krate: usize, index: u32, full: &str, surface: ContentId,
        edition: FileEdition, bump: Bump<'n>, scratch: ScratchBump<'_>,
    ) -> Result<Option<CurrentFile<'n>>, ItemsRecordError> {
        let Some(package) = self.packages.get(krate) else { return Ok(None) };
        let Some(text) = self.texts.read(krate, full) else { return Ok(None) };
        // The outline planner covers checkout sources. The packed libraries and the
        // text-only driver supply immutable texts from which the view is made once.
        let (Some(outlines), Some(real)) = (self.outlines, full.strip_prefix("/0/")) else {
            let package_edition = edition;
            let edition = package_edition.for_path(full);
            let checkout = full.strip_prefix("/0/");
            let known_digest = || match checkout {
                Some(real) => self.digests.and_then(|d| d.checkout_digest(real)),
                None => self.digests.and_then(|d| d.pack_digest(full)),
            };
            if let CratesFrom::ByNeed { own, own_world_at, rest, records } = self.crates {
                let target = if krate == 0 {
                    Some((own_world_at, own.items_proof))
                } else {
                    krate.checked_sub(1).and_then(|i| rest.get(i)).and_then(|one| {
                        Some((one.world_at, self.records_of(krate)?.items_proof))
                    })
                };
                if let Some((world_at, proof)) = target {
                    let nfiles = proof.files();
                    let known_digest = known_digest();
                    let window = (checkout.is_none() && nfiles > 1).then(|| records.run_pack_cache()).flatten();
                    if let (Some((cache, snapshot)), Some(cx), Some(digest)) = (window, self.cx, known_digest) {
                        // One bounded, aligned window per cold request. Never read
                        // checkout files speculatively or move JobTexts to a worker.
                        const WINDOW: u32 = 16;
                        let first = PackFile::new(index, edition, text, digest, surface)?;
                        let start = index - index % WINDOW;
                        let items = blaze_scope::items_record::ItemsRecord::from_verified(proof, scratch.alloc());
                        let others = (start..start.saturating_add(WINDOW)).filter_map(|file| {
                            if file == index {
                                return None;
                            }
                            let row = match items.file_surface(file) {
                                Ok(row) => row?,
                                Err(error) => return Some(Err(error)),
                            };
                            let path = row.path.in_package(package, scratch.alloc())?;
                            let digest = self.digests?.pack_digest(&path)?;
                            let text = self.texts.read(krate, &path)?;
                            Some(PackFile::new(file, package_edition.for_path(&path), text, digest, row.surface))
                        });
                        cache.outline_window(cx, snapshot, world_at, proof.key(), core::iter::once(Ok(first)).chain(others))?;
                    }
                    if let Some(res) = records.pack_file_items_with_cx(self.cx, world_at, nfiles, index, surface, edition, text, known_digest, checkout.is_some(), bump) {
                        return res.map(Some);
                    }
                }
            }
            let cache_key = (krate, index, pack_edition(edition));
            // Both immutable strings live for 'n. Compare the full slice,
            // including its length, and the caller's expected surface.
            if let Some(&cached) = self.opened_file_items.borrow().0.get(&cache_key) {
                if core::ptr::eq(cached.text, text) && cached.surface == surface {
                    return Ok(Some(cached));
                }
            }
            // Opened crates have no ScopeRecords singleflight table. Their
            // reader can still borrow verified columns from its own snapshot.
            let known = known_digest();
            let file_digest = || ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
            let digest = known.unwrap_or_else(file_digest);
            let stored = if let Some(snapshot) = self.snapshot {
                let request = PackFile::new(index, edition, text, digest, surface)?;
                request.stored(snapshot)?.map(|bytes| bytes.open(index, digest, surface)).transpose()?
            } else {
                None
            };
            let built = match stored {
                Some((surface, view)) => CurrentFile { text, surface, view },
                None => {
                    // Pack keys use plain BLAKE3. A freshly outlined CurrentFile
                    // needs the domain-separated FileItemsId, as in from_text_with_edition.
                    let file_id = if checkout.is_none() && known.is_some() { file_digest() } else { digest };
                    outline_current_file(index, text, edition, file_id, scratch, self.stretch)?
                }
            };
            let mut cache = self.opened_file_items.borrow_mut();
            if cache.0.len() < MOST_OPENED_FILE_ITEMS {
                with alloc = self.alloc {
                    cache.0.insert(cache_key, built);
                }
            }
            return Ok(Some(built));
        };
        let one = crate::job_texts::checkout_outline(outlines, real, Some(edition.byte()), scratch.alloc())
            .ok_or(ItemsRecordError::FileItemsUnavailable { file: index, what: "the checkout path has no planned file outline", why: OpenRefusal::Found })?;
        if one.edition != edition.byte() {
            return Err(ItemsRecordError::FileItemsUnavailable { file: index, what: "the planned outline has a different edition", why: OpenRefusal::Found });
        }
        let record = one.made.as_ref().map_err(|_| ItemsRecordError::FileItemsUnavailable { file: index, what: "the outline task failed", why: OpenRefusal::Found })?;
        let physical = crate::signature::SignatureFile::new(real.as_bytes());
        let expected = blaze_ids::Hasher::new(crate::work::FILE_SURFACE_PHYSICAL_DOMAIN).id(&physical.subject()).id(&surface).finish();
        let found = crate::engine_tasks::surface_of(record).ok_or(ItemsRecordError::FileItemsUnavailable { file: index, what: "the planned outline has no surface", why: OpenRefusal::Found })?;
        let Some(key) = self.crates.key(krate) else { return Ok(None) };
        let stale = |saw, found| ItemsRecordError::Stale { krate: key, file: Some(index), call: None, saw, found };
        let checked = record.file_items().map_err(|released| ItemsRecordError::FileItemsUnavailable { file: index, what: "the planned outline payload is unavailable", why: OpenRefusal::Released { bytes: released.bytes } })?;
        let view = checked.map_err(|why| ItemsRecordError::FileItemsRead { file: index, why })?;
        let digest = self.digests.and_then(|d| d.checkout_digest(real)).unwrap_or_else(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()));
        if view.file() != digest { return Err(stale(view.file(), digest)); }
        if found != expected { return Err(stale(expected, found)); }
        Ok(Some(CurrentFile { text, surface, view }))
    }
}

#[cfg(test)]
#[path = "names/origins_parts_tests.rs"]
mod origins_parts_tests;

#[cfg(test)]
pub(crate) mod tests {
    //! Piece 6's proof: crates solved in memory, their sections written as names.rs `run`
    //! writes them (`sections::write`), read back through [`StoreLoad`] under `Records`: every
    //! answer about every item equals the in-memory names' (the comparison of blaze-ladder's
    //! tests/front2_records.rs `answers`, cut to the questions a body's check asks of an item);
    //! a record the store lacks is "not in the store"; a section read under another crate's
    //! key is caught.
    //!
    //! Prints `front load: N items equal over the store`.

    use super::{
        Alloc, Bump, CachedPackFileItems, CliError, CrateItemKey, CrateRecords, CratesFrom, Cx,
        Deadline, ExpansionEntry, ExpansionReadError, ExpansionRecord, ExpansionRecordsError,
        FileEdition, HeadsSnaps, InFlightGuard, Input, ItemKey, ItemsRecordError, Key, Load,
        LoadError, MOST_CACHED_EXPANSIONS, MOST_CACHED_EXPANSION_BYTES, Monotonic, Name,
        OpenByNeed, OpenedExpansion, OwnedPackRecord, PackFile, PackOutlineKey, PackagePath, SLOT_CONTENDED,
        SLOT_EMPTY, SLOT_IN_FLIGHT, SLOT_READY, ScopeRecords, SharedExpansionCache,
        SharedPackOutlines, SingleflightSlot, SlotBuild, SlotGot, SourceTexts, Store, StoreLoad,
        StoreSnapshot, Unopened, Unserved, Waited, crate_records, is_lang_crate_name,
        lang_places_of, pack_edition, pack_file_items_head, pack_file_items_key,
        pack_file_items_key_with_producer, pack_file_items_key_with_producer_and_version,
        pack_payload, read_crate, release_slot, sections, wait_slot_in_flight,
    };
    use blaze_drive::Kind;
    use blaze_ids::ContentId;
    use blaze_ladder::front2::source::{Log, NamesSource, Records};
    use bstd::mem::Frame;
    use blaze_scope::graph::Sysroot;
    use blaze_scope::resolve::{CrateInput, Names};
    use blaze_surface::{Edition, Namespace};
    use blaze_unit_graph::{Implicit, Prelude, StdIs};
    use bstd::io::{Io, Limits, SimWorld};

    /// `made` and `Made` are written by a macro call (piece 16): their text is the call's
    /// expansion, read through [`StoreLoad::expansion`] from the record's expansion texts.
    const LIB: &str = "#![no_core]\npub mod m {\n    pub struct Thing;\n    pub fn make() -> Thing { Thing }\n}\npub use m::Thing;\nfn hidden() {}\nmacro_rules! write_two {\n    () => {\n        pub struct Made;\n        pub fn made() -> Made { Made }\n    };\n}\nwrite_two!();\n";
    const APP: &str = "#![no_core]\nuse lib::m::make;\npub struct Own;\nfn main() { make(); }\nmod inner { pub fn g() {} }\n";

    /// The files of the two crates, at their world paths.
    pub(super) struct Files;

    impl<'a> SourceTexts<'a> for Files {
        fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
            match path {
                "/0/app/lib.rs" => Some(APP),
                "/1/lib/lib.rs" => Some(LIB),
                _ => None,
            }
        }
    }

    const RUST: Implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };

    fn input(name: &'static str, root: &'static str, deps: &'static [(&'static str, usize)]) -> CrateInput<'static> {
        CrateInput {
            name,
            key: CrateItemKey(ContentId::of("blaze-cli front load test crate", name.as_bytes())),
            edition: Edition::E2021,
            implicit: RUST,
            root,
            shown_from: "/",
            features: &[],
            deps,
            cfg: &[],
            script: None,
        }
    }

    pub(crate) fn solved() -> Names<'static> {
        let inputs = [input("app", "/0/app/lib.rs", &[("lib", 1)]), input("lib", "/1/lib/lib.rs", &[])];
        let sysroot = Sysroot::default();
        let names = blaze_scope::resolve::resolve_crates(&inputs, sysroot, &Files, &blaze_scope::task::Serial, blaze_own::testing::bump());
        names.unwrap_or_else(|e| panic!("the two crates' names: {e:?}"))
    }

    #[test]
    fn checkout_mutation_after_outline_uses_the_pin_or_reports_both_digests() {
        use bstd::fs::{Content, Durable};
        use bstd::path::Path;
        use crate::{engine_tasks, run_names, sweep, work};

        let io = Io::simulated(SimWorld::new(197, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("path")).expect("workspace");
        let heap = blaze_own::testing::heap();
        let slot = "app/lib.rs";
        let path = Path::new(slot).expect("file path");
        root.publish(&cx, &path, Content::bytes(APP.as_bytes()), Durable::No).expect("write source");
        let stamps = sweep::FromMeta::now(&io.need_clock().expect("clock"));
        let Ok((flags, _, expect)) = sweep::probe_slot(&cx, &root, &stamps, slot, false, cx.frame()) else {
            panic!("probe source");
        };
        let name = Name::file(slot.as_bytes());
        let edition = Edition::E2021.byte();
        let job = work::Job { name, slot, flags, edition, expect, lints: None };
        let Ok(Ok(made)) = work::outline_file(&cx, &root, &job, cx.frame(), heap.shared()) else {
            panic!("outline source");
        };
        let source = engine_tasks::edition_source(expect, edition);
        let mut outlines = [engine_tasks::Outlined {
            name, edition, source, outline_source: engine_tasks::outline_source(source, flags, false),
            path: engine_tasks::Outlined::path_in(slot, flags, heap.shared()), made: Ok(made),
        }];
        let changed = "pub fn changed() {}\n";
        root.publish(&cx, &path, Content::bytes(changed.as_bytes()), Durable::No).expect("mutate checkout");
        let observed = ContentId::of(sweep::FILE_DOMAIN, changed.as_bytes());
        // Put the newer version in the same bucket before the first regional read.
        let Ok((_, _, now)) = sweep::probe_slot(&cx, &root, &stamps, slot, false, cx.frame()) else {
            panic!("probe changed source");
        };
        assert_eq!(now, observed);
        let names = solved();
        let bytes = payloads(&names);
        let at = names.crates().iter().position(|c| c.name == "app").expect("app");
        let key = names.crates()[at].key;
        #[derive(Clone, Copy)]
        enum Read { Direct, Region, Preloaded, Unpinned }
        for mode in [Read::Direct, Read::Region, Read::Preloaded, Read::Unpinned] {
            let record = outlines[0].made.as_mut().expect("outline");
            let mut preload = std::vec::Vec::new();
            match mode {
                Read::Direct => assert!(matches!(record.outlined_text.get(), Some(Some(_)))),
                Read::Region => record.outlined_text = std::sync::OnceLock::new(),
                Read::Preloaded => preload.push((slot, Some(changed))),
                Read::Unpinned => record.outlined_text = std::sync::OnceLock::from(None),
            }
            let frame = Frame::new(bstd::mem::Tag::Other).expect("reader frame");
            let erased = blaze_own::Erased::new(&frame);
            let records = crate_records(scope_name(key), &bytes[at], key, erased.bump()).expect("read app");
            let crates = [run_names::Crate { records, name: "app", package: "/", world_at: at }];
            let opened = run_names::names_records_with_snapshot(
                &cx, &root, &crates, (crate::job_texts::Packs::Open(&[]), Some(&outlines)),
                &[], None, preload, None, None, None, &frame, heap.alloc(),
            ).expect("open after mutation");
            let read = opened.records.try_file_now(0, 0);
            if matches!(mode, Read::Preloaded | Read::Unpinned) {
                let Err(ItemsRecordError::Stale { file: Some(0), saw, found, .. }) = read else {
                    panic!("a changed checkout must fail as Stale");
                };
                assert_eq!((saw, found), (expect, observed));
                assert_eq!(opened.sources.0.stale_checkout(), Some(slot));
                let why = opened.records.first_failure().expect("typed source failure");
                let message = std::format!("{why}");
                assert!(message.contains(slot) && message.contains(&std::format!("{expect:x}")) && message.contains(&std::format!("{observed:x}")));
            } else {
                assert_eq!(read.expect("pinned bytes"), APP);
                assert_eq!(opened.sources.0.stale_checkout(), None);
                assert!(opened.records.errors().is_empty());
            }
        }
    }

    /// The same solved directory can be read against a complete generation or one with
    /// its expansion puts deliberately omitted.
    pub(super) fn kept(names: &Names<'_>, texts: bool) -> crate::store::SharedSnapshot {
        kept_with_extra(names, texts, None)
    }

    fn kept_with_extra(names: &Names<'_>, texts: bool, extra: Option<&[u8]>) -> crate::store::SharedSnapshot {
        use crate::store::{CommandStore, Facts, Home};
        let io = Io::simulated(SimWorld::new(31, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h"))).expect("the test home");
        let alloc = blaze_own::testing::heap().alloc();
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 31 }, alloc).expect("the store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("the command store");
        if texts {
            for krate in names.crates() {
                let split = blaze_scope::expansion_records::write(krate, alloc).expect("the expansion records");
                for record in &split.records {
                    store.put_record(&cx, Key(record.key), blaze_keyed::kind::ReservedTag::Expansion.tag(), &[], &record.bytes).expect("the expansion put");
                }
            }
        }
        if let Some(bytes) = extra {
            let key = Key(blaze_scope::expansion_records::record_key(bytes));
            store.put_record(&cx, key, blaze_keyed::kind::ReservedTag::Expansion.tag(), &[], bytes).expect("the extra expansion put");
        }
        store.commit_for_body_reads().expect("the committed test snapshot")
    }

    /// Each crate's `CrateScope` payload as names.rs `run` writes it.
    pub(super) fn payloads(names: &Names<'_>) -> std::vec::Vec<blaze_own::Box<[u8], std::alloc::Global>> {
        let g = Alloc::global();
        let mut out = std::vec::Vec::new();
        for c in names.crates().iter() {
            let e = blaze_scope::crate_scope::error_record(c.key, c.name, c.edition, g).unwrap_or_else(|e| panic!("exports record of `{}`: {e:?}", c.name));
            let n = blaze_scope::names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("names record of `{}`: {e:?}", c.name));
            let i = blaze_scope::items_record::encode(c, g).unwrap_or_else(|e| panic!("items record of `{}`: {e:?}", c.name));
            let split = blaze_scope::expansion_records::write(c, g).unwrap_or_else(|e| panic!("expansions of `{}`: {e}", c.name));
            out.push(sections::write(0, [&e[..], &[], &n[..], &i[..], &[], &split.directory[..], &[], &[]]));
        }
        out
    }

    pub(super) fn scope_name(key: CrateItemKey) -> Name {
        blaze_drive::key::crate_scope_name(&key)
    }

    /// Every answer about every item of every crate, as text: one function over both sources.
    fn answers<'n, S: NamesSource<'n>>(names: S) -> std::vec::Vec<std::string::String> {
        let mut out = std::vec::Vec::new();
        for krate in 0..names.crate_count() {
            let mut items = std::vec::Vec::new();
            names.each_item(krate, &mut |key, module| items.push((key, module)));
            items.sort();
            for (key, module) in items {
                let name = names.name_of(key);
                let text = names.text_of(key).map(|t| t.text);
                let binds = name.map(|n| (names.binds(module, Namespace::Types, n), names.binds(module, Namespace::Values, n)));
                out.push(format!(
                    "crate {krate} item {key:?} in {module:?}: name {name:?} kind {:?} home {:?} place {:?} text {text:?} binds {binds:?}",
                    names.kind_of_item(key),
                    names.home_of(key),
                    names.place_of(key),
                ));
            }
        }
        out
    }

    /// The answers in memory, the answers over the store load, whether the reader logged, and
    /// the calls whose texts the load could not serve.
    fn both(texts: bool) -> (std::vec::Vec<std::string::String>, std::vec::Vec<std::string::String>, bool, std::vec::Vec<Unserved>) {
        let names = solved();
        let solved_answers = answers(&names);
        let keys: std::vec::Vec<CrateItemKey> = names.crates().iter().map(|c| c.key).collect();
        let payloads = payloads(&names);
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let g = bump.alloc();
        let read: std::vec::Vec<_> = keys
            .iter()
            .zip(payloads.iter())
            .map(|(key, payload)| crate_records(scope_name(*key), payload, *key, bump).unwrap_or_else(|e| panic!("{e}")))
            .collect();
        let packages = vec!["/"; read.len()];
        let snapshot = kept(&names, texts);
        // The load and the log go in the frame, as the command places them (run_names.rs
        // `names_records_with_snapshot`): the reader takes both for the one lifetime it lives
        // for, which a stack value that is dropped cannot give.
        let load: &StoreLoad<'_> = frame.alloc(StoreLoad::from_parts(&read, &packages, &Files, Some(&snapshot), None, None, bump, g));
        let crate_names: std::vec::Vec<_> = names.crates().iter().map(|c| c.name).collect();
        let log: &Log<'_> = frame.alloc(Log::new(&crate_names, g));
        let records = frame.alloc(Records::new(load.keys(&frame), load, log, &frame, g));
        let over_store = answers(&*records);
        let unserved = load.unserved().to_vec();
        (solved_answers, over_store, log.is_empty(), unserved)
    }

    /// Piece 16, B3: an item a macro call wrote (`lib`'s `made`, `Made`) is read through the
    /// command's loader from its crate's directory and the expansion record it names, its text
    /// equal to the solve's; the loader leaves no call unserved. PLANTED BUG: the same records
    /// with the expansion records' puts skipped: the crates still open (nothing re-expands), the
    /// macro's items' answers differ (no text) and each unserved call is `Missing`, naming the
    /// record's key, while every item no macro wrote answers as before.
    /// Prints `front load: N items equal over the store, M of them written by a macro call`.
    #[test]
    fn an_item_a_macro_call_wrote_is_read_through_the_store_load() {
        let (solved_answers, over_store, quiet, unserved) = both(true);
        let by_macro = solved_answers.iter().filter(|a| a.contains("pub fn made") || a.contains("pub struct Made")).count();
        assert!(by_macro >= 2, "the macro's two items are among the answers: {solved_answers:?}");
        assert!(quiet, "the reader logged over the records with texts");
        assert!(unserved.is_empty(), "a call's text was not served: {unserved:?}");
        assert_eq!(solved_answers, over_store, "an answer differs over the store");
        let (_, without, _, unserved) = both(false);
        let differ = solved_answers.iter().zip(without.iter()).filter(|(a, b)| a != b).count();
        // The two items the call wrote (the crate's root text also holds the macro's rules, so
        // `by_macro` counts more answers than the call's own).
        assert!(differ >= 2 && !unserved.is_empty(), "CONTROL: without the expansion records the macro's items still answered ({differ} differ, {unserved:?})");
        for one in unserved.iter() {
            assert!(
                matches!(&one.why, Some(ExpansionReadError::Record(ExpansionRecordsError::Missing { call, .. })) if *call == one.call),
                "an unserved call is the record the store lacks, naming the call: {one:?}"
            );
        }
        let same = solved_answers.iter().zip(without.iter()).filter(|(a, b)| a == b).count();
        assert_eq!(same + differ, solved_answers.len(), "every answer is compared");
        assert!(same >= solved_answers.len() - by_macro, "CONTROL: an item no macro wrote answered otherwise without the expansion records ({same} of {})", solved_answers.len());
        println!("front load: {} items equal over the store, {by_macro} of them written by a macro call", over_store.len());
    }

    #[test]
    fn sections_read_through_the_store_load_answer_as_the_solved_names() {
        let (solved_answers, over_store, quiet, unserved) = both(true);
        assert!(quiet && unserved.is_empty(), "a read failed over the committed records: {unserved:?}");
        assert!(solved_answers.len() >= 8, "the two crates hold their items: {solved_answers:?}");
        for (at, (solved, stored)) in solved_answers.iter().zip(over_store.iter()).enumerate() {
            assert_eq!(solved, stored, "answer {at} differs over the store");
        }
        assert_eq!(solved_answers.len(), over_store.len());
        println!("front load: {} items equal over the store", solved_answers.len());
    }

    /// PLANTED BUG: the `lib` crate's payload read under `app`'s name and key is refused at the
    /// read, naming both crates; no reader ever answers from it.
    #[test]
    fn a_section_read_under_another_crates_key_is_caught() {
        let names = solved();
        let keys: std::vec::Vec<CrateItemKey> = names.crates().iter().map(|c| c.key).collect();
        let payloads = payloads(&names);
        match crate_records(scope_name(keys[0]), &payloads[1], keys[0], blaze_own::testing::bump()) {
            Err(LoadError::OtherCrate { asked, found, which: "names", .. }) => assert_eq!((asked, found), (keys[0], keys[1])),
            other => panic!("lib's record under app's key was {other:?}"),
        }
    }

    /// THE TWO ROUTES OPEN ONE RECORD (engine_records.rs, rule 78), AND A COPY IS COUNTED: each
    /// crate's whole `CrateScope` record laid at a multiple of sixteen, as a segment lays it, and
    /// opened in place and by the copying route: the same sections' bytes; in place, each section
    /// borrowed from inside the record and 0 bytes counted copied; copying, from outside it, every
    /// section byte counted. The control for `engine_check_reads_records_in_place`'s 0. Prints
    /// `engine records: N crates opened in place (B bytes, 0 copied) and by copying (C copied)`.
    #[test]
    fn the_copying_route_counts_every_byte_it_copies() {
        use crate::engine_records::{Copying, InPlace, ReadCounts, open_record};
        use blaze_cas::plain::Aligned16;
        let names = solved();
        let keys: std::vec::Vec<CrateItemKey> = names.crates().iter().map(|c| c.key).collect();
        let payloads = payloads(&names);
        let g = Alloc::global();
        let (mut in_place, mut copying) = (ReadCounts::default(), ReadCounts::default());
        for (key, payload) in keys.iter().zip(payloads.iter()) {
            let name = scope_name(*key);
            let head = blaze_drive::record::write_plain_head(name, ContentId::of("blaze-cli engine records test", b"source"), ContentId::of("blaze-cli engine records test", b"out"), &[], payload.len(), g);
            let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
            let mut whole = std::vec::Vec::new();
            whole.extend_from_slice(head);
            whole.extend_from_slice(payload);
            let laid: &'static [u8] = blaze_scope::resolve::aligned(&whole, blaze_own::testing::bump());
            let record = Aligned16::new(laid).unwrap_or_else(|e| panic!("the laid record: {e}"));
            // Both routes open the same directory without reading the records it names.
            let read = match open_record::<InPlace>(name, record, *key, &mut in_place, g) {
                Ok(opened) => opened,
                Err(e) => panic!("in place: {e}"),
            };
            let copied = match open_record::<Copying>(name, record, *key, &mut copying, g) {
                Ok(opened) => opened,
                Err(e) => panic!("copying: {e}"),
            };
            assert_eq!((read.names, read.items), (copied.names, copied.items), "the two routes read other bytes");
            assert_eq!(read.expansions.len(), copied.expansions.len(), "the two routes' directories hold other rows");
            let inside = laid.as_ptr_range();
            assert!(inside.contains(&read.names.as_ptr()) && inside.contains(&read.items.as_ptr()), "in place: a section not borrowed from its record");
            assert!(!inside.contains(&copied.names.as_ptr()) && !inside.contains(&copied.items.as_ptr()), "copying: a section borrowed, not copied");
        }
        let sections: usize = payloads.iter().map(|payload| {
            let parts = sections::sections(payload).unwrap_or_else(|e| panic!("{e}"));
            parts.names.len() + parts.items.len() + parts.expansions.len()
        }).sum();
        assert_eq!(in_place.records, u64::try_from(keys.len()).expect("crate count"));
        assert_eq!(in_place.copied, 0, "in place: a byte counted copied");
        assert_eq!(copying.copied, u64::try_from(sections).expect("section byte count"), "CONTROL: the copying route's copy is counted, every section byte");
        println!("engine records: {} crates opened in place ({} bytes, 0 copied) and by copying ({} copied)", keys.len(), in_place.bytes, copying.copied);
    }

    /// A store without the record: "not in the store", naming the key; nothing is made here.
    #[test]
    fn a_record_the_store_lacks_is_not_in_the_store() {
        struct Empty;
        impl<'m> Store<'m> for Empty {
            fn get(&mut self, _cx: &Cx, _key: Key) -> Result<Option<crate::store::Held<'m>>, CliError> {
                Ok(None)
            }
            fn put(&mut self, _cx: &Cx, _key: Key, _bytes: &[u8]) -> Result<(), CliError> {
                Ok(())
            }
            fn map_all_for_maintenance(&mut self, _cx: &Cx) -> Result<(), CliError> {
                Ok(())
            }
            fn after_answer(&mut self, _cx: &Cx, _profile: &mut blaze_drive::profile::Profile) -> Result<(), CliError> {
                Ok(())
            }
            fn public_crates(&mut self, _subjects: &[ContentId]) {}
            fn toolchain_crates(&mut self, _subjects: &[ContentId]) {}
            fn keep_with_toolchain(&mut self, _key: Key) -> Result<(), CliError> {
                Ok(())
            }
            fn index_beside(&mut self, _cx: &Cx, _owner: Key, _keys: &[Key]) -> Result<(), CliError> {
                Ok(())
            }
            fn put_parts(&mut self, _cx: &Cx, _key: Key, _parts: &[&[u8]]) -> Result<(), CliError> {
                Ok(())
            }
            fn put_record(&mut self, _cx: &Cx, _key: Key, _tag: blaze_keyed::kind::Tag, _owner: &[&[u8]], _bytes: &[u8]) -> Result<blaze_keyed::store::Put, CliError> {
                Ok(blaze_keyed::store::Put::Written)
            }
            fn kept(&self) -> crate::store::StoreKept {
                crate::store::StoreKept::default()
            }
        }
        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let key = CrateItemKey(ContentId::of("blaze-cli front load test crate", b"absent"));
        let name = scope_name(key);
        assert_eq!(name.kind, Kind::CrateScope);
        let at = Key(ContentId::of("blaze-cli front load test key", b"absent"));
        let input = Input { name, at, out: ContentId::of("blaze-cli front load test out", b"absent") };
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let erased = blaze_own::Erased::new(&frame);
        match read_crate(&cx, &mut Empty, &input, key, erased.bump()) {
            Err(error @ LoadError::NotInStore { .. }) => assert!(error.to_string().starts_with("not in the store: "), "{error}"),
            other => panic!("an empty store gave {other:?}"),
        }
    }

    /// The prelude reached through TWO crates' globs, as hello world reaches `Result`: the
    /// program's implicit prelude is `std::prelude::rust_2021` (the Rust Reference, "Preludes":
    /// the standard library prelude is `std::prelude::rust_20xx`, glob-imported into every
    /// module), which globs `core::prelude::rust_2021`, itself a glob of `core::prelude::v1`
    /// (the pinned library's own library/std/src/prelude/mod.rs and library/core/src/prelude/
    /// mod.rs). `Result` and `Option` resolve at the program's root through the command's
    /// loader as they do in the solved names.
    const PRE_CORE: &str = "#![no_core]\npub mod result { pub enum Result<T, E> { Ok(T), Err(E) } }\npub mod option { pub enum Option<T> { None, Some(T) } }\npub mod prelude {\n    pub mod v1 {\n        pub use crate::option::Option::{self, None, Some};\n        pub use crate::result::Result::{self, Err, Ok};\n    }\n    pub mod rust_2021 { pub use super::v1::*; }\n}\n";
    const PRE_STD: &str = "#![no_core]\npub mod prelude {\n    pub mod rust_2021 { pub use core::prelude::rust_2021::*; }\n}\n";
    const PRE_APP: &str = "pub fn head() -> Result<(), ()> { loop {} }\n";

    struct PreludeFiles;

    impl<'a> SourceTexts<'a> for PreludeFiles {
        fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
            match path {
                "/0/app/lib.rs" => Some(PRE_APP),
                "/1/std/lib.rs" => Some(PRE_STD),
                "/2/core/lib.rs" => Some(PRE_CORE),
                _ => None,
            }
        }
    }

    /// Prints `front load: Result and Option through two preludes' globs, solved and over the store`.
    #[test]
    fn a_prelude_through_two_crates_globs_resolves_over_the_store() {
        let inputs = [input("app", "/0/app/lib.rs", &[]), input("std", "/1/std/lib.rs", &[("core", 2)]), input("core", "/2/core/lib.rs", &[])];
        let sysroot = Sysroot { core: Some(blaze_scope::graph::CrateId(2)), std: Some(blaze_scope::graph::CrateId(1)), ..Sysroot::default() };
        let b = blaze_own::testing::bump();
        let names = blaze_scope::resolve::resolve_crates(&inputs, sysroot, &PreludeFiles, &blaze_scope::task::Serial, b)
            .unwrap_or_else(|e| panic!("the three crates' names: {e:?}"));
        let names: &'static Names<'static> = std::boxed::Box::leak(std::boxed::Box::new(names));
        let keys: std::vec::Vec<CrateItemKey> = names.crates().iter().map(|c| c.key).collect();
        let payloads: &'static [blaze_own::Box<[u8], std::alloc::Global>] = std::vec::Vec::leak(payloads(names));
        let g = Alloc::global();
        // The readers in the command's order (body_types.rs `prepare`): the owner, then its
        // dependencies, then the sysroot's crates; here app, core, std, not the world's order.
        let order = [0usize, 2, 1];
        let read: std::vec::Vec<CrateRecords<'static>> = order
            .iter()
            .map(|at| crate_records(scope_name(keys[*at]), &payloads[*at], keys[*at], b).unwrap_or_else(|e| panic!("{e}")))
            .collect();
        let read: &'static [CrateRecords<'static>] = std::vec::Vec::leak(read);
        let packages: &'static [&'static str] = std::vec::Vec::leak(order.iter().map(|_| "/").collect());
        let load: &'static StoreLoad<'static> = std::boxed::Box::leak(std::boxed::Box::new(StoreLoad::new(read, packages, &PreludeFiles, b, g)));
        let crate_names: &'static [&'static str] = std::vec::Vec::leak(order.iter().map(|at| &*std::string::String::from(names.crates()[*at].name).leak()).collect());
        let log: &'static Log<'static> = std::boxed::Box::leak(std::boxed::Box::new(Log::new(crate_names, g)));
        let frame: &'static Frame = std::boxed::Box::leak(std::boxed::Box::new(Frame::new(bstd::mem::Tag::Other).expect("a frame")));
        let records: &'static Records<'static> = std::boxed::Box::leak(std::boxed::Box::new(Records::new(load.keys(frame), load, log, frame, g)));
        let app = names.crates().iter().position(|c| c.name == "app").expect("the app crate");
        let stored_app = order.iter().position(|at| *at == app).expect("app among the readers");
        for word in ["Result", "Option"] {
            let segments = [word];
            let written = blaze_scope::names::Written { kind: blaze_surface::PathKind::Plain, segments: &segments[..] };
            let solved_root = NamesSource::root_module(names, app).expect("the solved root");
            let solved = NamesSource::walk(names, solved_root, Namespace::Types, written);
            let stored_root = NamesSource::root_module(records, stored_app).expect("the stored root");
            let stored = NamesSource::walk(records, stored_root, Namespace::Types, written);
            assert!(solved.is_ok(), "`{word}` in the solved names: {solved:?}");
            assert_eq!(format!("{solved:?}"), format!("{stored:?}"), "`{word}` over the store differs from the solved names; the reader logged {:?}", &*log.errors());
        }
        println!("front load: Result and Option through two preludes' globs, solved and over the store");
    }

    #[test]
    fn pack_file_items_key_moves_when_items_record_version_changes() {
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, b"pub fn versioned() -> u32 { 1 }\n");
        let current = pack_file_items_key(0, Edition::E2024, digest).expect("pack key");
        let explicit = pack_file_items_key_with_producer_and_version(
            Edition::E2024,
            digest,
            crate::producers::pack_file_items_source().expect("pack producer"),
            blaze_scope::items_record::VERSION,
        );
        let bumped = pack_file_items_key_with_producer_and_version(
            Edition::E2024,
            digest,
            crate::producers::pack_file_items_source().expect("pack producer"),
            blaze_scope::items_record::VERSION + 1,
        );
        assert_eq!(current, explicit, "pack_file_items_key must bind items_record::VERSION");
        assert_ne!(current, bumped, "Rule 21: changing items_record::VERSION must change pack_file_items_key");

        let strict = FileEdition::of_package(edition::PackageEdition::of_manifest("blaze-2026.11").unwrap());
        let next = FileEdition::of_package(edition::PackageEdition::of_manifest("blaze-2027").unwrap());
        let strict_key = pack_file_items_key(0, strict, digest).expect("pack key");
        let next_key = pack_file_items_key(0, next, digest).expect("pack key");
        assert_ne!(current, strict_key);
        assert_ne!(current, next_key);
        assert_ne!(strict_key, next_key);
        let older = FileEdition::from(Edition::E2021).for_path("mixed.bl");
        let newer = FileEdition::from(Edition::E2024).for_path("mixed.bl");
        assert_eq!(older.byte(), newer.byte());
        assert_ne!(pack_edition(older), pack_edition(newer));
        assert_ne!(pack_file_items_key(0, older, digest).expect("pack key"), pack_file_items_key(0, newer, digest).expect("pack key"));
    }

    #[test]
    fn pack_file_items_cas_round_trips_zero_copy_and_checks_every_input() {
        use crate::store::{CommandStore, Facts, Home};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let text = "pub fn add(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\npub struct Pair(pub u64, pub u64);\n";
        let other_text = "pub fn add(a: u64, b: u64) -> u64 { a.wrapping_sub(b) }\n";
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
        let other_digest = ContentId::of(crate::sweep::FILE_DOMAIN, other_text.as_bytes());
        let k2021 = pack_file_items_key(0, Edition::E2021, digest).expect("pack key");
        let k2024 = pack_file_items_key(0, Edition::E2024, digest).expect("pack key");
        let k_other = pack_file_items_key(0, Edition::E2021, other_digest).expect("pack key");
        let k_old_producer = pack_file_items_key_with_producer(Edition::E2021, digest, [0x11; 32]);
        let k_new_producer = pack_file_items_key_with_producer(Edition::E2021, digest, [0x22; 32]);
        assert_ne!(k2021, k2024, "pack FileItems CAS key must distinguish editions (rule 21)");
        assert_ne!(k2021, k_other, "pack FileItems CAS key must distinguish file digests (rule 21)");
        assert_ne!(
            k_old_producer, k_new_producer,
            "pack FileItems CAS key must distinguish compiler-crate producer digests (rule 21, rule 54)"
        );
        assert_eq!(
            k2021,
            pack_file_items_key_with_producer(Edition::E2021, digest, crate::producers::pack_file_items_source().expect("pack producer")),
            "pack_file_items_key must bind pack_file_items_source()"
        );
        let k_bumped_items_ver = pack_file_items_key_with_producer_and_version(
            Edition::E2021,
            digest,
            crate::producers::pack_file_items_source().expect("pack producer"),
            blaze_scope::items_record::VERSION + 1,
        );
        assert_ne!(
            k2021, k_bumped_items_ver,
            "pack FileItems CAS key must change when items_record::VERSION changes (rule 21)"
        );

        let outline = blaze_zir::file_items::outline(text, Edition::E2021, alloc);
        let raw = outline.to_file_items(text, digest, alloc).expect("to_file_items");
        let surface = outline.surface();
        let encode = |k| {
            let head = pack_file_items_head(k, digest, surface, raw.len(), alloc);
            let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
            assert_eq!(head.len() % blaze_drive::record::PAYLOAD_ALIGN, 0, "record head must be 16-aligned");
            let mut buf = blaze_run::guarded::GuardedVec::with_capacity_in(head.len() + raw.len(), shared.local());
            buf.extend_from_slice(head);
            buf.extend_from_slice(&raw);
            buf
        };
        let encoded_a = encode(k2021);
        let encoded_b = encode(k2021);
        assert_eq!(encoded_a.as_slice(), encoded_b.as_slice(), "encoding must be deterministic (rule 25)");

        let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h"))).expect("test home");
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 71 }, alloc).expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store");
        store.put(&cx, k2021, &encoded_a).expect("put cached pack FileItems");
        let snapshot = store.commit_for_body_reads().expect("committed snapshot");
        let stored_bytes = snapshot.get_pack(k2021).expect("snapshot get").expect("present in snapshot");

        let (got_surface, view) = stored_bytes.open(0, digest, surface).expect("zero-copy open");
        assert_eq!(got_surface, surface);
        assert_eq!(view.file(), digest);
        assert_eq!(view.len(), outline.items().len());

        snapshot.get_pack(k2021).expect("repeat snapshot read").expect("cached pack")
            .open(0, digest, surface).expect("repeat zero-copy open");
        assert_eq!(snapshot.pack_validations(), 1);
        let head = pack_file_items_head(k2021, digest, surface, raw.len(), alloc);
        let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
        let Ok(owned) = OwnedPackRecord::from_record(0, head, &raw, shared) else { panic!("pack record") };
        for _ in 0..3 {
            assert_eq!(owned.file_items(0).expect("owned pack").file(), digest);
        }
        assert_eq!(owned.check.validations(), 1);
        let Ok(truncated) = OwnedPackRecord::from_record(0, head, &raw[..blaze_format::HEADER_LEN], shared) else { panic!("pack record") };
        assert!(matches!(truncated.file_items(0), Err(ItemsRecordError::FileItemsRead { .. })));
        assert_eq!(truncated.check.validations(), 1);

        // Stale / mismatched digest, conflicting surface, or corrupt record must be refused (rule 3, rule 21).
        match stored_bytes.open(0, other_digest, surface) {
            Err(ItemsRecordError::FileItemsUnavailable { file: 0, .. }) => {}
            Ok(_) => panic!("mismatched digest must be refused"),
            Err(other) => panic!("mismatched digest must be refused as FileItemsUnavailable, got {other:?}"),
        }
        assert!(matches!(pack_payload(&encoded_a, k2024, 0, digest), Err(ItemsRecordError::FileItemsUnavailable { .. })));
        match pack_payload(&encoded_a[..8], k2021, 0, digest) {
            Err(ItemsRecordError::FileItemsUnavailable { file: 0, .. }) => {}
            Ok(_) => panic!("truncated bytes must be refused"),
            Err(other) => panic!("truncated bytes must be refused as FileItemsUnavailable, got {other:?}"),
        }
        let wrong_surface = ContentId([0xEE; 32]);
        match stored_bytes.open(0, digest, wrong_surface) {
            Err(ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found }) => {
                assert_eq!((expected, found), (wrong_surface, surface));
            }
            Ok(_) => panic!("conflicting surface must return typed FileItemsSurfaceConflict"),
            Err(other) => panic!("expected FileItemsSurfaceConflict, got {other:?}"),
        }

        // Lazy `ScopeRecords::slots` stays unallocated until first crate ask.
        let scope_records = ScopeRecords::new(&snapshot, 16, heap);
        assert!(scope_records.slots.get().is_none(), "unused ScopeRecords must not allocate slots");
    }

    /// Regression test for the #2861 (`lowered_one_by_one` on `Trait`/`Impl`) stale pack
    /// `FileItems` CAS bug (`ItemsRecordError::Stale` -> `HeadError::NoText` on `alloc::string::String`
    /// and `core::clone::Clone`):
    /// - Positive: a stale record with an old `surface` digest stored under a previous producer's
    ///   key is ignored by `ScopeRecords::cached_pack_file_items`, which misses the stale entry,
    ///   re-outlines the file fresh, and returns the current `surface`.
    /// - Negative (Rule 23 causal control): planting the same stale `surface` record under the
    ///   CURRENT key returns the stale `surface` (mismatching the fresh outline's `surface`),
    ///   reproducing the exact `ItemsRecordError::Stale` mismatch that caused `HeadError::NoText`.
    #[test]
    fn stale_pack_file_items_under_prior_producer_key_never_poisons_current_surface() {
        use crate::store::{CommandStore, Facts, Home};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        // Mirrors `library/alloc/src/string.rs` and `library/core/src/clone.rs`: a type/trait
        // whose `impl` block has an associated method carrying `#[cfg_attr(...)]`.
        let text = "#![no_core]\npub struct String;\nimpl String {\n    #[cfg_attr(debug_assertions, track_caller)]\n    pub fn new() -> Self { String }\n}\n";
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
        let outline = blaze_zir::file_items::outline(text, Edition::E2024, alloc);
        let raw = outline.to_file_items(text, digest, alloc).expect("to_file_items");
        let fresh_surface = outline.surface();
        let stale_surface = ContentId([0xaa; 32]);
        assert_ne!(stale_surface, fresh_surface, "control stale surface must differ from current surface");

        let old_producer = [0x01; 32];
        assert_ne!(old_producer, crate::producers::pack_file_items_source().expect("pack producer"));
        let stale_key = pack_file_items_key_with_producer(Edition::E2024, digest, old_producer);
        let current_key = pack_file_items_key(0, Edition::E2024, digest).expect("pack key");
        assert_ne!(stale_key, current_key, "prior producer key must not collide with current key");

        let encode_with_surface = |key: Key, surface: ContentId| {
            let head = pack_file_items_head(key, digest, surface, raw.len(), alloc);
            let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
            let mut buf = blaze_run::guarded::GuardedVec::with_capacity_in(head.len() + raw.len(), shared.local());
            buf.extend_from_slice(head);
            buf.extend_from_slice(&raw);
            buf
        };

        // Positive case: stale surface record sits in CAS under the old producer's key.
        // `ScopeRecords::cached_pack_file_items` must miss it and compute `fresh_surface`.
        let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-pos"))).expect("test home");
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 72 }, alloc).expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store");
        let stale_old_bytes = encode_with_surface(stale_key, stale_surface);
        store.put(&cx, stale_key, &stale_old_bytes).expect("put stale record under old producer key");
        let snap_pos = store.commit_for_body_reads().expect("commit positive snapshot");
        let scope_pos = ScopeRecords::new(&snap_pos, 4, heap);
        let bump_pos = blaze_own::testing::bump();
        let opened_pos = scope_pos
            .cached_pack_file_items(1, 2, 0, fresh_surface, Edition::E2024, text, false, bump_pos)
            .expect("cached_pack_file_items must return Some")
            .expect("positive path must succeed");
        assert_eq!(
            opened_pos.surface, fresh_surface,
            "stale pack FileItems under prior producer key must not poison current surface"
        );

        // Negative causal control (Rule 23): planting a conflicting surface under `current_key`
        // must fail loudly with typed `FileItemsSurfaceConflict` instead of returning a stale
        // surface or silently re-outlining on every command.
        let io_neg = Io::simulated(SimWorld::new(73, Limits::USUAL));
        let cx_neg = io_neg.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err_neg = io_neg.need_err().expect("stderr");
        let home_neg = Home::of(&cx_neg, &io_neg.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-neg"))).expect("test home");
        let lent_neg = home_neg.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 73 }, alloc).expect("store");
        let mut store_neg = CommandStore::new(&cx_neg, &lent_neg, false, 0, None, io_neg.need_clock().expect("clock"), &err_neg, alloc).expect("command store");
        let stale_cur_bytes = encode_with_surface(current_key, stale_surface);
        store_neg.put(&cx_neg, current_key, &stale_cur_bytes).expect("put stale record under current key");
        let snap_neg = store_neg.commit_for_body_reads().expect("commit negative snapshot");
        let scope_neg = ScopeRecords::new(&snap_neg, 4, heap);
        let bump_neg = blaze_own::testing::bump();
        match scope_neg
            .cached_pack_file_items(1, 2, 0, fresh_surface, Edition::E2024, text, false, bump_neg)
            .expect("cached_pack_file_items must return Some")
        {
            Err(ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found }) => {
                assert_eq!((expected, found), (fresh_surface, stale_surface));
            }
            Ok(_) => panic!("conflicting CAS surface under current_key must return typed error"),
            Err(other) => panic!("expected FileItemsSurfaceConflict, got {other:?}"),
        }
    }

    #[test]
    fn linked_drop_with_reaches_the_lang_index() {
        // The library deliberately shares a name with an excluded toolchain support crate.
        struct Graph;
        impl blaze_world::crate_list::CrateGraph<'static> for Graph {
            fn len(&self) -> usize { 2 }
            fn name(&self, at: usize) -> &'static str { ["app", "libc"][at] }
            fn side(&self, _: usize) -> blaze_world::Side { blaze_world::Side::Target }
            fn proc_macro(&self, _: usize) -> bool { false }
            fn toolchain(&self, _: usize) -> bool { false }
            fn member_package(&self, at: usize) -> Option<&'static str> { (at == 0).then_some("app") }
            fn refused(&self, _: usize) -> bool { false }
            fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
                (at == 0).then_some(1).into_iter()
            }
            fn sysroot(&self) -> [Option<usize>; 5] { [None; 5] }
        }
        struct Sources;
        impl<'a> SourceTexts<'a> for Sources {
            fn read(&self, _: usize, path: &str) -> Option<&'a str> {
                match path {
                    "/0/app/lib.rs" => Some("#![no_core]\n"),
                    "/1/lib/lib.rs" => Some("#![no_core]\n#[blaze::drop_with] pub trait DropWith<C> {}"),
                    _ => None,
                }
            }
        }
        let inputs = [input("app", "/0/app/lib.rs", &[("libc", 1)]), input("libc", "/1/lib/lib.rs", &[])];
        let bump = blaze_own::testing::bump();
        let names = blaze_scope::resolve::resolve_crates(&inputs, Sysroot::default(), &Sources, &blaze_scope::task::Serial, bump)
            .expect("linked names");
        let scope = blaze_world::check_scope::check_scope_in(&Graph, 0, true, bump.alloc()).expect("scope");
        let mut places = blaze_run::guarded::GuardedVec::with_capacity_in(inputs.len(), bump.alloc());
        lang_places_of(&scope, &Graph, |place| places.push(place));
        assert_eq!(places.as_slice(), &[0, 1]);
        let index = blaze_ladder::front2::index::Index::from_source_in(&names, places.as_slice(), bump.alloc()).expect("lang index");
        assert!(index.lang("blaze_drop_with").is_some());
    }

    #[test]
    fn workspace_shadows_only_the_matching_pinned_lang_provider() {
        use blaze_ladder::front2::index::Index;
        use blaze_world::crate_list::CrateGraph;

        #[derive(Clone, Copy)]
        struct Graph {
            lib: &'static str,
            package: &'static str,
            app_deps: &'static [usize],
            extra_pinned: bool,
        }
        impl CrateGraph<'static> for Graph {
            fn len(&self) -> usize { 5 }
            fn name(&self, at: usize) -> &'static str { ["app", self.lib, self.lib, self.lib, "bridge"][at] }
            fn side(&self, _: usize) -> blaze_world::Side { blaze_world::Side::Target }
            fn proc_macro(&self, _: usize) -> bool { false }
            fn toolchain(&self, at: usize) -> bool { at == 1 || (at == 3 && self.extra_pinned) }
            fn member_package(&self, at: usize) -> Option<&'static str> {
                [Some("app"), None, Some(self.package), (!self.extra_pinned).then_some(self.package), Some("bridge")][at]
            }
            fn refused(&self, _: usize) -> bool { false }
            fn deps(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
                [self.app_deps, &[], &[1], &[], &[2]][at].iter().copied()
            }
            fn sysroot(&self) -> [Option<usize>; 5] {
                [None, None, None, None, (self.lib == "bstd").then_some(1)]
            }
        }
        struct Sources;
        impl<'a> SourceTexts<'a> for Sources {
            fn read(&self, _: usize, path: &str) -> Option<&'a str> {
                if matches!(path, "/0/app/lib.rs" | "/0/bridge/lib.rs") {
                    return Some("");
                }
                matches!(path, "/62/crates/blaze-own/src/lib.rs" | "/0/crates/blaze-own/src/lib.rs" | "/2/crates/blaze-own/src/lib.rs")
                    .then_some("#![no_core]\n#[blaze::drop_with] pub trait DropWith<C> {}\n#[lang = \"blaze_soa\"] pub struct Soa<C>(C);")
            }
        }
        let mut pinned = input("blaze_own", "/62/crates/blaze-own/src/lib.rs", &[]);
        pinned.key = CrateItemKey(ContentId::of("blaze-cli front load test crate", b"pinned blaze_own"));
        let mut extra = input("blaze_own", "/2/crates/blaze-own/src/lib.rs", &[]);
        extra.key = CrateItemKey(ContentId::of("blaze-cli front load test crate", b"extra blaze_own"));
        let inputs = [
            input("app", "/0/app/lib.rs", &[("pinned", 1), ("blaze_own", 2)]),
            pinned,
            input("blaze_own", "/0/crates/blaze-own/src/lib.rs", &[]),
            extra,
            input("bridge", "/0/bridge/lib.rs", &[("blaze_own", 2)]),
        ];
        let bump = blaze_own::testing::bump();
        let names = blaze_scope::resolve::resolve_crates(&inputs, Sysroot::default(), &Sources, &blaze_scope::task::Serial, bump)
            .expect("distinct shelf and workspace records");
        let select = |graph: Graph, owner, expected: &[usize]| {
            let scope = blaze_world::check_scope::check_scope_in(&graph, owner, false, bump.alloc()).expect("scope");
            let mut places = blaze_own::FixedVec::<usize, 5>::new();
            lang_places_of(&scope, &graph, |place| places.push(place).expect("one place per reader"));
            assert_eq!(places.as_slice(), expected);
            // Resolved names use world indices, whereas the records path uses reader positions.
            for place in places.iter_mut() {
                *place = scope.readers()[*place].0;
            }
            places
        };
        let index = |graph, owner, expected: &[usize]| {
            let places = select(graph, owner, expected);
            Index::from_source_in(&names, places.as_slice(), bump.alloc())
        };
        let own = Graph { lib: "blaze_own", package: "blaze-own", app_deps: &[1, 2], extra_pinned: false };
        for (lib, package) in [("bstd", "blaze-std"), ("blaze_machine", "blaze-machine")] {
            let graph = Graph { lib, package, ..own };
            assert_eq!(select(graph, 0, &[0, 2]).as_slice(), &[0, 2]);
        }
        // A different package can export the same library name. Both declarations must reach the index.
        let Err(conflict) = index(Graph { package: "unrelated", ..own }, 0, &[0, 1, 2]) else {
            panic!("unrelated DropWith declarations must conflict");
        };
        assert_eq!(conflict.name, "blaze_drop_with");
        assert_ne!(conflict.first, conflict.second);
        let shelf = index(Graph { app_deps: &[1], ..own }, 0, &[0, 1]).expect("shelf alone");
        assert_eq!(shelf.lang("blaze_drop_with"), Some(conflict.first));
        for linked in [
            index(own, 0, &[0, 2]),
            index(own, 2, &[0]),
            index(Graph { app_deps: &[1, 4], ..own }, 0, &[0, 2, 3]),
        ] {
            let linked = linked.expect("self-build");
            assert_eq!(linked.lang("blaze_drop_with"), Some(conflict.second));
            assert_ne!(linked.lang("blaze_soa").expect("member Soa"), shelf.lang("blaze_soa").expect("pinned Soa"));
        }
        for duplicate in [
            index(Graph { app_deps: &[1, 2, 3], ..own }, 0, &[0, 2, 3]),
            index(Graph { app_deps: &[1, 3], extra_pinned: true, ..own }, 0, &[0, 1, 2]),
            index(Graph { app_deps: &[1, 2, 3], extra_pinned: true, ..own }, 0, &[0, 1, 2, 3]),
        ] {
            let Err(twice) = duplicate else { panic!("same-side duplicates must conflict") };
            assert_eq!(twice.name, "blaze_drop_with");
            assert_ne!(twice.first, twice.second);
        }
    }

    #[test]
    fn lang_crate_filter_keeps_sysroot_and_skips_pure_toolchain_deps() {
        for keep in ["core", "alloc", "std", "bstd", "blaze_std", "blaze_own", "panic_unwind", "panic_abort"] {
            assert!(is_lang_crate_name(keep), "`{keep}` must be kept as a lang/incoherent crate");
        }
        for skip in [
            "libc",
            "gimli",
            "object",
            "addr2line",
            "hashbrown",
            "miniz_oxide",
            "adler2",
            "memchr",
            "rustc_demangle",
            "cfg_if",
            "unwind",
            "std_detect",
            "rustc_std_workspace_core",
            "rustc_std_workspace_alloc",
            "rustc_std_workspace_std",
            "compiler_builtins",
            "test",
            "proc_macro",
        ] {
            assert!(!is_lang_crate_name(skip), "pure toolchain dep `{skip}` must be skipped");
        }
    }

    #[test]
    fn crate_records_and_lazy_reject_stale_exports_version_and_accept_current() {
        use crate::engine_records::{InPlace, ReadCounts, ReadError, open_record};
        use blaze_cas::plain::Aligned16;
        use blaze_scope::crate_scope::RecordRead;

        let names = solved();
        let c = &names.crates()[0];
        let g = blaze_own::testing::heap().alloc();
        let bump = blaze_own::testing::bump();
        let mut exports = blaze_scope::crate_scope::error_record(c.key, c.name, c.edition, g).expect("exports");
        let names_sec = blaze_scope::names_record::encode(blaze_own::Arena::of(bump), c).expect("names");
        let items_sec = blaze_scope::items_record::encode(c, g).expect("items");
        let split = blaze_scope::expansion_records::write(c, g).expect("expansions");

        let wrap_record = |payload: &[u8]| -> &'static [u8] {
            let name = scope_name(c.key);
            let head = blaze_drive::record::write_plain_head(
                name,
                ContentId::of("blaze-cli front load exports version test", b"source"),
                ContentId::of("blaze-cli front load exports version test", b"out"),
                &[],
                payload.len(),
                g,
            );
            let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
            let mut whole = blaze_run::guarded::GuardedVec::with_capacity_in(head.len() + payload.len(), g);
            whole.extend_from_slice(head);
            whole.extend_from_slice(payload);
            blaze_scope::resolve::aligned(&whole, bump)
        };

        // Positive control: current `scope_record::VERSION` opens cleanly on both eager and lazy paths.
        let current_payload = sections::write(0, [&exports[..], &[], &names_sec[..], &items_sec[..], &[], &split.directory[..], &[], &[]]);
        // A `match` (not `.is_ok()`): the `Err` side holds a must-handle `LoadError`, consumed by the
        // panic arm that shows it.
        match crate_records(scope_name(c.key), &current_payload, c.key, bump) {
            Ok(_) => {}
            Err(error) => panic!("current exports VERSION must open, got {error:?}"),
        }
        let mut counts = ReadCounts::default();
        let current_aligned = Aligned16::new(wrap_record(&current_payload)).expect("aligned");
        match open_record::<InPlace>(scope_name(c.key), current_aligned, c.key, &mut counts, g) {
            Ok(_) => {}
            Err(error) => panic!("lazy InPlace must open current exports VERSION, got {error:?}"),
        }

        // Negative control: downgrade `scope_record::VERSION` from 10 -> 9 (pre-`083ffadb3` stale CrateScope).
        let current_ver = u32::from_le_bytes([exports[4], exports[5], exports[6], exports[7]]);
        let stale_ver = current_ver - 1;
        exports[4..8].copy_from_slice(&stale_ver.to_le_bytes());
        let stale_payload = sections::write(0, [&exports[..], &[], &names_sec[..], &items_sec[..], &[], &split.directory[..], &[], &[]]);
        match crate_records(scope_name(c.key), &stale_payload, c.key, bump) {
            Err(LoadError::Exports { error: RecordRead::NotThisRecord, .. }) => {}
            other => panic!("stale exports VERSION {stale_ver} must be rejected as LoadError::Exports(NotThisRecord), got {other:?}"),
        }
        let stale_aligned = Aligned16::new(wrap_record(&stale_payload)).expect("aligned");
        match open_record::<InPlace>(scope_name(c.key), stale_aligned, c.key, &mut counts, g) {
            Err(ReadError::Load(LoadError::Exports { error: RecordRead::NotThisRecord, .. })) => {}
            other => panic!("lazy InPlace must reject stale exports VERSION {stale_ver}, got {other:?}"),
        }
    }

    #[test]
    fn cached_pack_file_items_validates_surface_and_rejects_conflicting_cas_entry() {
        use crate::store::{CommandStore, Facts, Home};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let text = "pub fn surface_guard(x: u32) -> u32 { x + 7 }\n";
        let ed = Edition::E2021;
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
        let cas_key = pack_file_items_key(0, ed, digest).expect("pack key");
        let outline = blaze_zir::file_items::outline(text, ed, alloc);
        let real_surface = outline.surface();
        let stale_surface = ContentId([0x5C; 32]);
        assert_ne!(real_surface, stale_surface);
        let raw = outline.to_file_items(text, digest, alloc).expect("to_file_items");

        let make_record = |surface: ContentId| {
            let head = pack_file_items_head(cas_key, digest, surface, raw.len(), alloc);
            let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
            let mut buf = blaze_run::guarded::GuardedVec::with_capacity_in(head.len() + raw.len(), alloc);
            buf.extend_from_slice(head);
            buf.extend_from_slice(&raw);
            buf
        };

        let io = Io::simulated(SimWorld::new(79, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h"))).expect("test home");
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 79 }, alloc).expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store");

        // Negative control: CAS holds a conflicting `FileItems` record with `stale_surface != real_surface`
        // under the current `pack_file_items_key`: must fail loudly with typed `FileItemsSurfaceConflict`
        // instead of silently re-outlining.
        store.put(&cx, cas_key, &make_record(stale_surface)).expect("put stale record");
        let stale_snap = store.commit_for_body_reads().expect("stale snapshot");
        let bump = blaze_own::testing::bump();
        let scope_records = ScopeRecords::new(&stale_snap, 4, heap);
        match scope_records
            .cached_pack_file_items(0, 2, 0, real_surface, ed, text, false, bump)
            .expect("must return Some(Err)")
        {
            Err(ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found }) => {
                assert_eq!((expected, found), (real_surface, stale_surface));
            }
            Ok(_) => panic!("conflicting CAS surface must fail loudly"),
            Err(other) => panic!("expected FileItemsSurfaceConflict, got {other:?}"),
        }

        // Cold CAS miss where `ItemsRecord` expects a stale surface (`stale_surface != real_surface`):
        // must return `Some(Ok(CurrentFile { surface: real_surface, .. }))` directly (never `None`,
        // avoiding a second outline via `CurrentFile::from_text`), while leaving the shared cell
        // empty so a matching caller still populates the cell cleanly.
        let home_cold = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-cold"))).expect("test home cold");
        let lent_cold = home_cold.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 81 }, alloc).expect("store cold");
        let mut store_cold = CommandStore::new(&cx, &lent_cold, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store cold");
        let empty_snap = store_cold.commit_for_body_reads().expect("empty snapshot");
        let cold_records = ScopeRecords::new(&empty_snap, 4, heap);
        let uncached_mismatch = cold_records
            .cached_pack_file_items(0, 2, 0, stale_surface, ed, text, false, bump)
            .expect("cold mismatched surface must return Some(Ok(CurrentFile)) directly without falling back to None")
            .expect("valid uncached CurrentFile");
        assert_eq!(uncached_mismatch.surface, real_surface);
        assert_eq!(uncached_mismatch.view.len(), outline.items().len());
        assert!(
            cold_records.pack_outlines.is_slot_empty(0, 0, ed),
            "cold mismatched outline must not populate the shared cell"
        );
        let cold_match = cold_records
            .cached_pack_file_items(0, 2, 0, real_surface, ed, text, false, bump)
            .expect("matching cold outline must succeed")
            .expect("valid CurrentFile");
        assert_eq!(cold_match.surface, real_surface);

        // Positive control: a fresh store holds a matching `real_surface` record and serves it directly.
        let home2 = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h2"))).expect("test home 2");
        let lent2 = home2.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 80 }, alloc).expect("store 2");
        let mut store2 = CommandStore::new(&cx, &lent2, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store 2");
        store2.put(&cx, cas_key, &make_record(real_surface)).expect("put fresh record");
        let fresh_snap = store2.commit_for_body_reads().expect("fresh snapshot");
        let fresh_records = ScopeRecords::new(&fresh_snap, 4, heap);
        let hit = fresh_records
            .cached_pack_file_items(0, 2, 0, real_surface, ed, text, false, bump)
            .expect("matching CAS record")
            .expect("valid CurrentFile");
        assert_eq!(hit.surface, real_surface);
        assert_eq!(hit.view.len(), outline.items().len());

        // Negative control (in-memory cell): querying the populated slot with a mismatched surface
        // must fail loudly with typed `FileItemsSurfaceConflict`.
        match fresh_records
            .cached_pack_file_items(0, 2, 0, stale_surface, ed, text, false, bump)
            .expect("must return Some(Err)")
        {
            Err(ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found }) => {
                assert_eq!((expected, found), (stale_surface, real_surface));
            }
            Ok(_) => panic!("mismatched in-memory surface must fail loudly"),
            Err(other) => panic!("expected FileItemsSurfaceConflict, got {other:?}"),
        }
    }

    /// The lazy run has no planned outlines. Recreate the reader, the entire
    /// command cache and the committed snapshot between the two launches.
    fn checkout_runs(text: &str, ask: impl for<'n> Fn(&'n Records<'n>, &'n Frame, CrateItemKey)) {
        use core::sync::atomic::Ordering;
        use crate::store::{CommandStore, Facts, Home};

        const PATH: &str = "/0/app/lib.rs";
        struct Checkout<'t>(&'t str);
        impl<'t: 'a, 'a> SourceTexts<'a> for Checkout<'t> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == PATH).then_some(self.0)
            }
        }

        let files = Checkout(text);
        let app = input("app", PATH, &[]);
        let solve = Frame::new(bstd::mem::Tag::Other).expect("solve frame");
        let storage = blaze_own::Erased::new(&solve);
        let names = blaze_scope::resolve::resolve_crates(
            &[app], Sysroot::default(), &files, &blaze_scope::task::Serial, storage.bump(),
        ).expect("resolve checkout");
        let bytes = payloads(&names);
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(95, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-checkout"))).expect("home");
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 95 }, heap.alloc()).expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, heap.alloc()).expect("command store");
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
        let key = pack_file_items_key(0, Edition::E2021, digest).expect("pack key");
        for warm in [false, true] {
            let snapshot = if warm {
                StoreSnapshot::from_lent(&lent).expect("committed snapshot")
            } else {
                store.commit_for_body_reads().expect("initial snapshot")
            };
            assert_eq!(snapshot.get_pack(key).expect("checkout record").is_some(), warm);
            let scope = ScopeRecords::for_run(&snapshot, 1, heap);
            let frame = Frame::new(bstd::mem::Tag::Other).expect("run frame");
            let erased = blaze_own::Erased::new(&frame);
            let bump = erased.bump();
            let own = crate_records(scope_name(app.key), &bytes[0], app.key, bump).expect("open app");
            let from = CratesFrom::ByNeed { own, own_world_at: 0, rest: &[], records: &scope };
            let texts: &dyn SourceTexts<'_> = &files;
            let load: &StoreLoad<'_> = frame.alloc(StoreLoad::from_crates(
                from, &["/"], texts, Some(&snapshot), None, None, bump, bump.alloc(),
            ));
            let log: &Log<'_> = frame.alloc(Log::new(&["app"], bump.alloc()));
            let records: &Records<'_> = frame.alloc(Records::new(load.keys(&frame), load, log, &frame, bump.alloc()));
            ask(records, &frame, app.key);
            assert!(log.is_empty());
            assert_eq!(scope.pack_outlines.outlines.load(Ordering::Relaxed), usize::from(!warm));
            assert_eq!(snapshot.pack_validations(), usize::from(warm));
            let launch = ContentId([77; 32]);
            let toolchain = blaze_toolchain::ToolchainId([78; 32]);
            scope.persist_pack_outlines(&cx, &mut store, &lent, launch, toolchain, |_| true)
                .expect("retain checkout outline");
            lent.commit().expect("commit launch");
            let root = blaze_own::text::format(cx.frame(), core::format_args!("pack.{launch:x}"));
            assert!(lent.root_named(root.as_str()).is_some());
            assert!(lent.root_named(crate::store::roots::RootName::toolchain(toolchain).as_str()).is_none());
        }
    }

    #[test]
    fn warm_run_roots_opens_the_checkout_record_without_outlining() {
        checkout_runs("#![no_core]\nfn main() {}\n", |records, frame, _| {
            let alloc = blaze_own::testing::heap().alloc();
            let roots = blaze_ladder::run::special::run_roots(
                records, &[], blaze_ladder::code_records::PanicStrategy::Abort, &[], frame, alloc, alloc,
            ).expect("resolve the entry over stored names");
            assert_eq!(roots.len(), 1);
        });
    }

    #[test]
    fn a_hundred_written_local_positions_share_one_checkout_outline() {
        use core::fmt::Write;
        use blaze_ladder::front2::keys::checker_of;

        let mut text = std::string::String::from("#![no_core]\n");
        for index in 0..100 {
            writeln!(text, "fn f{index}() {{\n    fn local() {{}}\n}}").expect("fixture source");
        }
        checkout_runs(&text, |records, _, krate| {
            let mut seen = [false; 100];
            assert!(records.each_item(0, &mut |parent, _| {
                let name = records.name_of(parent).expect("enclosing function");
                let index = name.strip_prefix('f').expect("function prefix").parse::<usize>().expect("function index");
                assert!(!core::mem::replace(&mut seen[index], true));
                // Use the written declaration key, so every lookup goes through
                // cached_local_start, including the first enclosing_keys walk.
                let mut local = blaze_scope::task::key_of(krate, parent, "written local fn", "local", 0);
                local.0.0[8] |= ItemKey::INNER;
                let line = 3 + 3 * u32::try_from(index).expect("line index");
                assert_eq!(records.source_position(checker_of(local), 0, blaze_own::testing::heap().alloc()), Ok((line, 5)));
            }));
            assert!(seen.into_iter().all(|hit| hit));
        });
    }

    #[test]
    fn lazy_run_pack_windows_persist_and_reopen_without_outlining() {
        use core::num::NonZeroU32;
        use core::sync::atomic::Ordering;
        use crate::store::{CommandStore, Facts, Home};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let io = Io::simulated(SimWorld::new(94, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-run"))).expect("home");
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 94 }, alloc).expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store");
        let empty = store.commit_for_body_reads().expect("empty snapshot");
        let launch = ContentId([44; 32]);
        let toolchain = blaze_toolchain::ToolchainId([46; 32]);
        let krate = CrateItemKey(ContentId([45; 32]));
        let make = |file, edition, text: &'static str| {
            let surface = blaze_zir::file_items::outline(text, edition, alloc).surface();
            let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
            PackFile::new(file, edition.into(), text, digest, surface).expect("pack file")
        };
        let a = make(0, Edition::E2021, "pub fn a() -> u32 { 1 }");
        let b = make(1, Edition::E2021, "pub fn b() -> u32 { 2 }");
        let count = |scope: &ScopeRecords<'_>| scope.pack_outlines.outlines.load(Ordering::Relaxed);
        let serial = ScopeRecords::for_run(&empty, 1, heap);
        let parallel = ScopeRecords::for_run(&empty, 1, heap);
        for (scope, workers) in [(&serial, 1), (&parallel, 4)] {
            io.with_test_workers(NonZeroU32::new(workers).expect("workers"), |pool| {
                scope.pack_outlines.outline_window(pool, &empty, 0, krate, [Ok(a), Ok(b), Ok(a)].into_iter())
                    .expect("cold batch with a repeated file");
            });
            assert_eq!(count(scope), 2);
        }
        for file in [a, b] {
            let key = PackOutlineKey { world_at: 0, file: file.file, edition: pack_edition(file.edition) };
            let bytes = |scope: &ScopeRecords<'_>| {
                let slot = scope.pack_outlines.node_for(key, None).expect("file slot");
                let record = slot.slot.get().and_then(CachedPackFileItems::owned_record).expect("owned cold bytes");
                blaze_run::guarded::GuardedVec::from_slice_in(record.record_bytes().expect("encoded record"), heap.alloc())
            };
            assert_eq!(bytes(&serial).as_slice(), bytes(&parallel).as_slice());
        }
        parallel.persist_pack_outlines(&cx, &mut store, &lent, launch, toolchain, |_| false).expect("publish outlines");
        lent.commit().expect("commit run 1 records and root");
        let root = blaze_own::text::format(cx.frame(), core::format_args!("pack.{launch:x}"));
        for run in 2..=3 {
            let snapshot = StoreSnapshot::from_lent(&lent).expect("fresh committed snapshot");
            assert!(lent.root_named(root.as_str()).is_some());
            let scope = ScopeRecords::for_run(&snapshot, 1, heap);
            let frame = Frame::new(bstd::mem::Tag::Other).expect("run frame");
            let erased = blaze_own::Erased::new(&frame);
            // A later run can demand a strict subset of the original index.
            for file in [a, b].into_iter().take(if run == 2 { 2 } else { 1 }) {
                scope.pack_outlines.outline_window(&cx, &snapshot, 0, krate, core::iter::once(Ok(file))).expect("probe");
                let hit = scope.cached_pack_file_items(0, 2, file.file, file.surface, file.edition, file.text, false, erased.bump())
                    .expect("published slot").expect("read committed FileItems");
                assert_eq!(hit.view.file(), file.digest);
            }
            assert_eq!(count(&scope), 0, "run {run} must not outline");
            let indexed = lent.named().indexed;
            let generation = lent.generation();
            scope.persist_pack_outlines(&cx, &mut store, &lent, launch, toolchain, |_| false).expect("retain reads");
            assert_eq!(lent.named().indexed, indexed, "clean pins should only renew the lease");
            assert!(!lent.needs_commit());
            lent.commit().expect("commit read lease");
            assert_eq!(lent.generation(), generation);
        }
        let snapshot = StoreSnapshot::from_lent(&lent).expect("committed read lease");
        // A second launch can hit the same two immutable records before it
        // has rooted either one. Each disjoint demand must extend its reach.
        let other = ContentId([47; 32]);
        let other_root = blaze_own::text::format(cx.frame(), core::format_args!("pack.{other:x}"));
        for file in [a, b] {
            let before = lent.root_named(other_root.as_str());
            let scope = ScopeRecords::for_run(&snapshot, 1, heap);
            scope.pack_outlines.outline_window(&cx, &snapshot, 0, krate, core::iter::once(Ok(file))).expect("shared hit");
            assert_eq!(count(&scope), 0);
            scope.persist_pack_outlines(&cx, &mut store, &lent, other, toolchain, |_| false).expect("retain shared hit");
            lent.commit().expect("publish disjoint reach");
            let after = lent.root_named(other_root.as_str()).expect("other launch lease");
            assert_ne!(before, Some(after));
        }
        // The committed root covers a and b, but a replacement pending in
        // this command covers only b. A clean hit on a must restore its pin.
        let both = lent.root_named(other_root.as_str()).expect("both indexes");
        let only_b = lent.index(&[blaze_cas::Key(b.key.0)]).expect("index b");
        let replacement = lent.root_through(other_root.as_str(), &[only_b], blaze_cas::plain::ROOT_LIFE_NS)
            .expect("stage replacement");
        assert_ne!(replacement, both);
        let scope = ScopeRecords::for_run(&snapshot, 1, heap);
        scope.pack_outlines.outline_window(&cx, &snapshot, 0, krate, core::iter::once(Ok(a))).expect("shared hit");
        scope.persist_pack_outlines(&cx, &mut store, &lent, other, toolchain, |_| false).expect("retain a");
        lent.commit().expect("publish restored pin");
        assert_eq!(lent.root_named(other_root.as_str()), Some(both));
        let mut changed_producer = a;
        changed_producer.key = pack_file_items_key_with_producer(a.edition.syntax, a.digest, [0x73; 32]);
        assert_ne!(a.key, changed_producer.key);
        for changed in [
            make(0, Edition::E2021, "pub fn a() -> u32 { 3 }"),
            make(0, Edition::E2024, a.text),
            changed_producer,
        ] {
            let scope = ScopeRecords::for_run(&snapshot, 1, heap);
            scope.pack_outlines.outline_window(&cx, &snapshot, 0, krate, [Ok(changed), Ok(b)].into_iter()).expect("one miss");
            assert_eq!(count(&scope), 1);
            let log = scope.pack_outlines.journal.as_ref().expect("journal").read();
            assert_eq!(log.dirty.len(), 1);
            assert_eq!(log.dirty[0].0, changed.key);
            assert_eq!(log.pins.len(), 1, "an undemanded warm sibling was not opened");
        }

        // A scalar demand (one-file crate) and a different world slot sharing
        // the same record must agree byte for byte and merge into one CAS put.
        let scalar = ScopeRecords::for_run(&empty, 2, heap);
        let frame = Frame::new(bstd::mem::Tag::Other).expect("scalar frame");
        let erased = blaze_own::Erased::new(&frame);
        let checkout = ScopeRecords::for_run(&empty, 1, heap);
        checkout.cached_pack_file_items(0, 1, 0, a.surface, a.edition, a.text, true, erased.bump())
            .expect("local slot").expect("local read");
        {
            let log = checkout.pack_outlines.journal.as_ref().expect("journal").read();
            assert_eq!(log.dirty.len(), 1);
            assert_eq!(log.pins.as_slice(), &[(None, blaze_cas::Key(a.key.0))]);
        }
        // A body-only edit preserves the surface. Neither the old in-process
        // slot nor the old launch's committed record may supply its ranges.
        let edited = make(0, Edition::E2021, "pub fn a() -> u32 { 12345 }");
        assert_eq!(a.surface, edited.surface);
        assert!(checkout.cached_pack_file_items(0, 1, 0, edited.surface, edited.edition, edited.text, true, erased.bump()).is_none());
        let next = ScopeRecords::for_run(&snapshot, 1, heap);
        let current = next.cached_pack_file_items(0, 1, 0, edited.surface, edited.edition, edited.text, true, erased.bump())
            .expect("edited checkout slot").expect("edited checkout read");
        assert_eq!(current.view.file(), edited.digest);
        assert_eq!(count(&next), 1);
        for world_at in 0..2 {
            scalar.cached_pack_file_items(world_at, 1, 0, a.surface, a.edition, a.text, false, erased.bump())
                .expect("scalar slot").expect("scalar record");
        }
        scalar.persist_pack_outlines(&cx, &mut store, &lent, launch, toolchain, |_| {
            let pending = scalar.pack_outlines.journal.as_ref().expect("journal").read();
            assert!(pending.pins.is_empty());
            true
        }).expect("toolchain pins");
        let tool_root = crate::store::roots::RootName::toolchain(toolchain);
        lent.commit().expect("commit toolchain lease");
        let tool_snapshot = StoreSnapshot::from_lent(&lent).expect("committed toolchain lease");
        assert!(lent.root_named(tool_root.as_str()).is_some());
        assert!(tool_snapshot.get_pack(a.key).expect("pack lookup").is_some());

        let cancelled = ScopeRecords::for_run(&empty, 1, heap);
        let source = bstd::cx::CancelSource::new();
        let stopped = cx.with_cancel_token(&source.token());
        source.cancel();
        let result = cancelled.pack_outlines.outline_window(&stopped, &empty, 0, krate, [Ok(a), Ok(b)].into_iter());
        assert!(matches!(result, Err(ItemsRecordError::FileItemsUnavailable { file: 0, .. })));
        assert_eq!(count(&cancelled), 0);

        let stale = ScopeRecords::for_run(&empty, 1, heap);
        let bad = PackFile { surface: ContentId([99; 32]), ..a };
        let result = stale.pack_outlines.outline_window(&cx, &empty, 0, krate, [Ok(bad), Err(ItemsRecordError::Unaligned)].into_iter());
        assert!(matches!(result, Err(ItemsRecordError::Stale { file: Some(0), .. })));
        assert!(stale.pack_outlines.is_slot_empty(0, 0, a.edition.syntax));
        assert!(stale.pack_outlines.journal.as_ref().expect("journal").read().pins.is_empty());
        stale.pack_outlines.outline_window(&cx, &empty, 0, krate, [Ok(b), Ok(bad)].into_iter())
            .expect("a speculative stale sibling must not fail a valid demand");
        assert!(stale.pack_outlines.is_slot_empty(0, 0, a.edition.syntax));
        assert!(!stale.pack_outlines.is_slot_empty(0, 1, b.edition.syntax));
        let result = stale.pack_outlines.outline_window(&cx, &empty, 0, krate, core::iter::once(Ok(bad)));
        assert!(matches!(result, Err(ItemsRecordError::Stale { file: Some(0), .. })));

        // Plant two different payloads under the same key. Neither may win
        // by scheduling order or by being first in an unstable key sort.
        let conflict = ScopeRecords::for_run(&empty, 1, heap);
        let alias = PackFile { key: a.key, ..b };
        conflict.pack_outlines.outline_window(&cx, &empty, 0, krate, [Ok(a), Ok(alias)].into_iter()).expect("planted collision");
        let error = conflict.persist_pack_outlines(&cx, &mut store, &lent, launch, toolchain, |_| false)
            .expect_err("conflicting outlines");
        assert!(matches!(&error, CliError::Start(crate::engine_start::StartError::PackConflict { key }) if *key == a.key));
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        let pending = conflict.pack_outlines.journal.as_ref().expect("journal").read();
        assert_eq!(pending.dirty.len(), 2);
        assert_eq!(pending.pins.len(), 2);
    }

    #[test]
    fn singleflight_cancellation_and_deadline_leave_the_builder_in_charge() {
        use core::cell::Cell;
        use core::sync::atomic::{AtomicU64, Ordering};
        let state = AtomicU64::new(SLOT_IN_FLIGHT);
        let cancelled = Cell::new(false);
        let stopped = || cancelled.get();
        assert!(wait_slot_in_flight("cancelled", &state, None, &mut None, Some(&stopped), |_, _, _, _, _| {
            cancelled.set(true);
            Ok(Waited::Deadline)
        }).is_err());
        assert!(wait_slot_in_flight("expired", &state, None, &mut None, None, |_, _, _, _, _| Ok(Waited::Deadline)).is_err());
        assert_eq!(state.load(Ordering::Acquire), SLOT_CONTENDED);
        drop(InFlightGuard { state: &state, published: false });
        assert_eq!(state.load(Ordering::Acquire), SLOT_EMPTY);
        let slot = SingleflightSlot::<u32>::new();
        let got = slot.get_or_try_make::<(), _>("cancelled retry", None, Some(&stopped),
            || panic!("cancelled waiter became builder"), |_| "stopped");
        assert!(matches!(got, Err("stopped")));

        let io = Io::simulated(SimWorld::new(93, Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let mut expired = Some((Monotonic::new(), Some(Deadline::PASSED)));
        state.store(SLOT_IN_FLIGHT, Ordering::Release);
        assert!(wait_slot_in_flight("reclaimed", &state, Some(&clock), &mut expired, None,
            |_, _, _, _, _| panic!("another builder renewed the wait")).is_err());
    }

    #[test]
    fn singleflight_wakes_parked_peers_and_rechecks_a_late_park() {
        use core::sync::atomic::{AtomicU64, Ordering::Acquire};
        use blaze_sim::{Broke, Config};
        // Model the kernel queue at the compare-and-park boundary. No thread
        // has to reach a barrier before another thread can finish the test.
        blaze_sim::control(Config::cases(32), false, true, "stranded peer", |tape, wake_one| {
            let state = AtomicU64::new(SLOT_IN_FLIGHT);
            let published = tape.below(2, "publish or abandon") == 1;
            let mut spurious = tape.below(5, "early wakes");
            let mut parked = 2 + tape.below(7, "already parked peers");
            let mut released = false;
            let done = wait_slot_in_flight("late park", &state, None, &mut None, None, |_, word, expected, _, _| {
                assert_eq!(word.load(Acquire), SLOT_CONTENDED);
                assert_eq!(u64::from(expected), SLOT_CONTENDED);
                if spurious > 0 {
                    spurious -= 1;
                } else {
                    release_slot(word, published, |at| {
                        assert!(core::ptr::eq(at, word));
                        parked = if wake_one { parked - 1 } else { 0 };
                    });
                    released = true;
                    // The last peer reaches the kernel after the broadcast.
                    assert_ne!(word.load(Acquire), u64::from(expected));
                }
                Ok(Waited::Ready(()))
            });
            assert!(done.is_ok() && released);
            assert_eq!(state.load(Acquire), if published { SLOT_READY } else { SLOT_EMPTY });
            if parked != 0 {
                return Err(Broke::Oracle("stranded peer".into()));
            }
            Ok(())
        });
    }

    #[test]
    fn singleflight_retries_after_error_or_uncached_return() {
        use core::sync::atomic::Ordering::Acquire;
        for (case, result) in [(0, Err("error")), (1, Ok(SlotBuild::Uncached(()))), (2, Ok(SlotBuild::Publish(7)))] {
            let slot = SingleflightSlot::new();
            let got = slot.get_or_try_make("builder", None, None, || {
                assert!(wait_slot_in_flight("peer", &slot.state, None, &mut None, None, |_, _, _, _, _| Ok(Waited::Deadline)).is_err());
                assert_eq!(slot.state.load(Acquire), SLOT_CONTENDED);
                result
            }, |_| "timeout");
            assert!(matches!((case, got),
                (0, Err("error")) | (1, Ok(SlotGot::Uncached(()))) | (2, Ok(SlotGot::Cached(&7)))
            ));
            let expected = if case == 2 { 7 } else { 9 };
            assert_eq!(*slot.get_or_init("retry", None, || 9).expect("retry"), expected);
        }
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn singleflight_unwind_releases_a_contended_slot() {
        use core::sync::atomic::Ordering::Acquire;
        use std::panic::{AssertUnwindSafe, catch_unwind};
        let slot = SingleflightSlot::<u32>::new();
        let mut contended = false;
        let result = catch_unwind(AssertUnwindSafe(|| slot.get_or_init("panic", None, || {
            let done = wait_slot_in_flight("peer", &slot.state, None, &mut None, None, |_, _, _, _, _| Ok(Waited::Deadline));
            contended = done.is_err() && slot.state.load(Acquire) == SLOT_CONTENDED;
            panic!("builder unwind")
        })));
        assert!(contended && result.is_err());
        assert_eq!(slot.state.load(Acquire), SLOT_EMPTY);
        assert_eq!(*slot.get_or_init("retry", None, || 9).expect("retry"), 9);
    }

    /// Singleflight concurrency proof (Wave 5-L2): 8 threads racing on the exact same cold pack
    /// file outline it **exactly once** (`outlines == 1`), all 8 receive identical `FileItemsView`
    /// bytes, and a second stage's `ScopeRecords` sharing the same `SharedPackOutlines` reuses
    /// the cached outline with zero additional outlines.
    #[test]
    fn cached_pack_file_items_singleflight_outlines_exactly_once_across_8_threads() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use crate::store::{CommandStore, Facts, Home};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared_alloc = heap.shared();

        let io = Io::simulated(SimWorld::new(91, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-sf"))).expect("test home");
        let lent = home
            .open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 91 }, alloc)
            .expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc)
            .expect("command store");
        let empty_snap = store.commit_for_body_reads().expect("empty committed snapshot");

        let text = "pub struct Point { pub x: i64, pub y: i64 }\n\
            impl Point {\n\
                pub const fn new(x: i64, y: i64) -> Self { Self { x, y } }\n\
                pub fn manhattan(&self) -> i64 { self.x.abs() + self.y.abs() }\n\
            }\n\
            pub fn origin() -> Point { Point::new(0, 0) }\n";
        let ed = Edition::E2021;
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
        let reference = blaze_zir::file_items::outline(text, ed, alloc);
        let expected_surface = reference.surface();
        let expected_items = reference.items().len();
        let expected_raw = reference.to_file_items(text, digest, alloc).expect("reference to_file_items");

        let shared_outlines = blaze_own::Arc::new_in(SharedPackOutlines::new(heap), shared_alloc);
        let outline_calls = AtomicUsize::new(0);
        let arrived = AtomicUsize::new(0);
        const THREADS: usize = 8;

        let shared_ref = &shared_outlines;
        let snap_ref: &StoreSnapshot = empty_snap.as_ref();
        let outline_calls_ref = &outline_calls;
        let arrived_ref = &arrived;

        let mut results =
            blaze_run::guarded::GuardedVec::with_capacity_in(THREADS, shared_alloc.local());
        io.with_test_workers(
            core::num::NonZeroU32::new(u32::try_from(THREADS + 1).expect("worker count fits u32")).expect("nonzero"),
            |pool_cx| {
                let scope = pool_cx.scope();
                let mut handles = with alloc = alloc { blaze_own::cap::Vec::with_capacity(THREADS) };
                let mut spawned = Ok(());
                for _ in 0..THREADS {
                    match scope.must_overlap(
                        "singleflight test worker",
                        bstd::mem::TASK_FRAME,
                        move |_wcx: &bstd::Cx| -> Result<_, core::convert::Infallible> {
                            arrived_ref.fetch_add(1, Ordering::AcqRel);
                            bstd::sync::SpinWait::until("singleflight test start gate", || {
                                arrived_ref.load(Ordering::Acquire) >= THREADS
                            });
                            let frame = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
                            let erased = blaze_own::Erased::new(&frame);
                            let hit = shared_ref
                                .get_or_outline_with_hook(
                                    snap_ref,
                                    3,
                                    7,
                                    expected_surface,
                                    ed,
                                    text,
                                    None,
                                    false,
                                    None,
                                    None,
                                    erased.bump(),
                                    &|| {
                                        outline_calls_ref.fetch_add(1, Ordering::SeqCst);
                                        // Give peers time to arrive and contend on `SLOT_IN_FLIGHT`.
                                        let mut spin = bstd::sync::SpinWait::new();
                                        while spin.spin() {}
                                    },
                                )
                                .expect("must return Some")
                                .expect("singleflight outline must succeed");
                            let record = hit
                                .entry
                                .and_then(CachedPackFileItems::owned_record)
                                .expect("an owned FileItems record");
                            assert_eq!(record.check.validations(), 1);
                            let bytes = record.file_items_bytes().expect("owned FileItems bytes must be present");
                            let copied = blaze_own::Box::from_slice_in(bytes, shared_alloc);
                            Ok((hit.current.surface, hit.current.view.file(), hit.current.view.len(), copied))
                        },
                    ) {
                        Ok(handle) => with alloc = alloc { handles.push(handle); },
                        Err(why) => {
                            // Release peers even if a late worker has yet to increment the counter.
                            arrived_ref.store(THREADS, Ordering::Release);
                            spawned = Err(why);
                            break;
                        }
                    }
                }
                // Every worker makes the same request, so join in drain order.
                handles.drop_with_fn(alloc, |handle| results.push(handle.join(pool_cx)));
                scope.join(pool_cx).expect("singleflight test scope must join");
                spawned.expect("8 workers must overlap in test pool");
            },
        );

        assert_eq!(
            outline_calls.load(Ordering::SeqCst),
            1,
            "8 concurrent workers requesting the same cold pack file must outline it exactly once"
        );
        assert_eq!(results.len(), THREADS);
        for (idx, result) in results.iter().enumerate() {
            let (surface, file_digest, items_len, raw_bytes) = result.as_ref().expect("worker task must not panic");
            assert_eq!(*surface, expected_surface, "thread {idx} surface mismatch");
            assert_eq!(*file_digest, digest, "thread {idx} file digest mismatch");
            assert_eq!(*items_len, expected_items, "thread {idx} item count mismatch");
            assert_eq!(&raw_bytes[..], expected_raw.as_slice(), "thread {idx} FileItemsView bytes mismatch");
        }

        // Cross-stage reuse (simulating `Heads` -> `Bodies` via a fresh `ScopeRecords` sharing
        // `SharedPackOutlines`): 0 additional outlines and identical `FileItemsView`.
        let bodies_scope = ScopeRecords::with_pack_outlines(&empty_snap, 8, blaze_own::Share::share(&shared_outlines), None, heap);
        let frame2 = Frame::new(bstd::mem::Tag::Other).expect("bodies frame");
        let erased2 = blaze_own::Erased::new(&frame2);
        let reused = bodies_scope
            .cached_pack_file_items(3, 16, 7, expected_surface, ed, text, false, erased2.bump())
            .expect("shared ScopeRecords must hit")
            .expect("shared hit must succeed");
        assert_eq!(reused.surface, expected_surface);
        assert_eq!(reused.view.file(), digest);
        assert_eq!(reused.view.len(), expected_items);
        assert_eq!(outline_calls.load(Ordering::SeqCst), 1, "cross-stage reuse must perform 0 additional outlines");
    }

    /// Panic-safety proof (Rule 20): if the singleflight owner panics while outlining a cold pack
    /// file, `InFlightGuard` releases `SLOT_IN_FLIGHT -> SLOT_EMPTY` on unwind so no waiter hangs
    /// and subsequent callers cleanly claim, outline once, and succeed without poisoning.
    #[cfg(panic = "unwind")]
    #[test]
    fn cached_pack_file_items_singleflight_recovers_after_outliner_panic() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use crate::store::{CommandStore, Facts, Home};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared_alloc = heap.shared();

        let io = Io::simulated(SimWorld::new(92, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root context");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h-panic"))).expect("test home");
        let lent = home
            .open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 92 }, alloc)
            .expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc)
            .expect("command store");
        let empty_snap = store.commit_for_body_reads().expect("empty committed snapshot");

        let text = "pub fn recover_me(v: u32) -> u32 { v.wrapping_mul(3) }\n";
        let ed = Edition::E2021;
        let expected_surface = blaze_zir::file_items::outline(text, ed, alloc).surface();
        let shared_outlines = blaze_own::Arc::new_in(SharedPackOutlines::new(heap), shared_alloc);

        // First caller panics inside the singleflight claim.
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let frame = Frame::new(bstd::mem::Tag::Other).expect("panic frame");
            let erased = blaze_own::Erased::new(&frame);
            shared_outlines.get_or_outline_with_hook(
                &empty_snap,
                2,
                1,
                expected_surface,
                ed,
                text,
                None,
                false,
                None,
                None,
                erased.bump(),
                &|| panic!("simulated outliner panic"),
            ).transpose().map(|hit| hit.is_some())
        }));
        assert!(panicked.is_err(), "simulated panic must unwind, got {panicked:?}");
        assert!(shared_outlines.is_slot_empty(2, 1, ed), "panicked claim must leave slot empty, not poisoned");

        // Second caller cleanly claims, outlines once, and succeeds.
        let calls = AtomicUsize::new(0);
        let frame2 = Frame::new(bstd::mem::Tag::Other).expect("recovery frame");
        let erased2 = blaze_own::Erased::new(&frame2);
        let hit = shared_outlines
            .get_or_outline_with_hook(
                &empty_snap,
                2,
                1,
                expected_surface,
                ed,
                text,
                None,
                false,
                None,
                None,
                erased2.bump(),
                &|| {
                    calls.fetch_add(1, Ordering::SeqCst);
                },
            )
            .expect("recovery lookup must return Some")
            .expect("recovery outline must succeed");
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert_eq!(hit.current.surface, expected_surface);
        assert!(!shared_outlines.is_slot_empty(2, 1, ed));
    }

    /// `SharedExpansionCache` caches both compressed and uncompressed expansion records by
    /// `Key(entry.record)` and serves subsequent reads without touching `StoreSnapshot`, and
    /// `ScopeRecords::with_expansion_cache` wires it automatically into `StoreLoad::from_crates`.
    #[test]
    fn shared_expansion_cache_caches_uncompressed_and_skips_snapshot_on_hit() {
        use core::sync::atomic::Ordering::Relaxed;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let names = solved();
        let keys: std::vec::Vec<CrateItemKey> = names.crates().iter().map(|c| c.key).collect();
        let payloads = payloads(&names);
        let full_snap = kept(&names, true);
        let empty_snap = kept(&names, false);
        let cache = blaze_own::Arc::new_in(SharedExpansionCache::new(heap), heap.shared());

        let frame = Frame::new(bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let g = bump.alloc();
        let read: std::vec::Vec<_> = keys
            .iter()
            .zip(payloads.iter())
            .map(|(key, payload)| crate_records(scope_name(*key), payload, *key, bump).unwrap_or_else(|e| panic!("{e}")))
            .collect();
        let packages = vec!["/"; read.len()];

        // Find the macro call recorded in `lib` (crate 1), which is small/uncompressed.
        let lib_krate = names.crates()[1];
        let split = blaze_scope::expansion_records::write(lib_krate, alloc).expect("expansion records");
        let first_rec = split.records.first().expect("macro expansion record present");
        let rec_key = Key(first_rec.key);
        let call_key = lib_krate
            .expansions
            .iter()
            .find_map(|(&call, exp)| exp.made.is_some().then_some(call))
            .expect("macro-expanded item call");

        // Worker A misses, then worker B publishes the last admissible payload
        // before A reaches get_or_open with its snapshot bytes.
        let entry = read[1].expansions.entry(call_key).expect("directory").expect("entry");
        assert_eq!(Key(entry.record), rec_key);
        let size = usize::try_from(u64::from(entry.text_len) + u64::from(entry.column_len)).expect("fixture size");
        assert!(size > 0);
        cache.bytes.store(MOST_CACHED_EXPANSION_BYTES - size, Relaxed);
        cache.entries.store(MOST_CACHED_EXPANSIONS - 1, Relaxed);
        assert!(cache.get(rec_key).is_none());
        let load1 = StoreLoad::from_parts(&read, &packages, &Files, Some(&full_snap), None, None, bump, g)
            .with_expansion_cache(&cache);
        let first = load1.expansion(1, call_key).expect("first expansion read must succeed");
        assert!(load1.unserved().is_empty());
        assert!(cache.get(rec_key).is_some(), "uncompressed expansion record must be cached");
        assert_eq!(cache.bytes.load(Relaxed), MOST_CACHED_EXPANSION_BYTES);
        assert_eq!(cache.entries.load(Relaxed), MOST_CACHED_EXPANSIONS);
        let resumed = cache.get_or_open(entry, &first_rec.bytes, None).expect("resume").expect("published record");
        assert!(core::ptr::eq(resumed.text, first.text));

        // The second read against `empty_snap` (which lacks the expansion record!) hits `cache`
        //    directly without touching `StoreSnapshot` and returns identical `(text, origins)`.
        let scope_records = ScopeRecords::new(&empty_snap, read.len(), heap)
            .with_expansion_cache(blaze_own::Share::share(&cache));
        assert!(scope_records.expansion_cache().is_some());
        let load2 = StoreLoad::from_parts(&read, &packages, &Files, Some(&empty_snap), None, None, bump, g)
            .with_expansion_cache(&cache);
        let second = load2.expansion(1, call_key).expect("cached hit must bypass StoreSnapshot");
        assert!(load2.unserved().is_empty());
        assert_eq!(second.text, first.text);
        assert_eq!(second.origins, first.origins);
    }

    #[test]
    fn file_lookups_retain_only_the_aligned_columns() {
        let frame = Frame::new(bstd::mem::Tag::Infer).expect("stretch");
        let bump = Bump::of(&frame);
        let alloc = blaze_own::testing::heap().alloc();
        // Keep the loader's index separate to measure the view's backing alone.
        let load = StoreLoad::new(&[], &["/0/app"], &Files, bump, alloc);
        let path = PackagePath::new("lib.rs").expect("relative path");
        let digest = ContentId::of(crate::sweep::FILE_DOMAIN, APP.as_bytes());
        let outline = blaze_zir::file_items::outline(APP, Edition::E2021, alloc);
        let encoded = outline.to_file_items(APP, digest, alloc).expect("reference columns");
        let reference = Frame::new(bstd::mem::Tag::Infer).expect("aligned reference");
        let columns = blaze_scope::resolve::aligned(&encoded, Bump::of(&reference));
        let expected = blaze_surface::FileItemsView::read(columns).expect("aligned view");
        for _ in 0..256 {
            assert_eq!(load.file(0, path), Some(APP));
            let file = load.file_items(0, 0, path, outline.surface(), Edition::E2021, None, bump)
                .expect("file lookup").expect("current file");
            assert_eq!(file.view.file(), digest);
            assert_eq!(file.view.len(), expected.len());
            assert_eq!(frame.used(), reference.used());
        }
    }

    /// A signature's file lookup needs only the directory, even when no text has been loaded.
    #[test]
    fn repeated_call_text_reads_the_directory_without_the_expansion_payload() {
        let names = solved();
        let payloads = payloads(&names);
        let empty = kept(&names, false);
        let frame = Frame::new(bstd::mem::Tag::Infer).expect("stretch");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let key = names.crates()[1].key;
        let read = [crate_records(scope_name(key), &payloads[1], key, bump).expect("lib records")];
        let call = read[0].expansions.call_at(0).expect("write_two call");
        let expected = read[0].expansions.call(call).expect("directory").expect("entry").expect("call part").text;
        let load: &StoreLoad<'_> = frame.alloc(StoreLoad::from_parts(&read, &["/"], &Files, Some(&empty), None, None, bump, alloc));
        let log: &Log<'_> = frame.alloc(Log::new(&["lib"], alloc));
        let records: &Records<'_> = frame.alloc(Records::new(load.keys(&frame), load, log, &frame, alloc));
        let before = frame.used();
        for _ in 0..256 {
            assert_eq!(records.call_text(0, call), Some(expected));
        }
        assert_eq!(frame.used(), before);
        assert_eq!(empty.expansion_demands(), 0);
        assert!(log.is_empty());
        assert!(load.unserved().is_empty());
        assert!(load.expansion(0, call).is_none(), "control: payload is absent");
        assert_eq!(load.unserved_len(), 1);
        assert_eq!(load.with_first_unserved_error_since(0, |_| load.expansion(0, call).is_none()), Some(true));
        assert_eq!(load.unserved_len(), 2);
    }

    /// Once the stage cache stops admitting records, repeated full reads in one stretch
    /// must still share a single decode. Check the loader without a stage cache too.
    #[test]
    fn repeated_compressed_expansion_reads_stop_growing_the_stretch() {
        struct Repeated;
        impl<'a> SourceTexts<'a> for Repeated {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                (path == "/lib.rs").then_some(r#"#![no_core]
                    macro_rules! write_const {
                        () => { pub const TEXT: &str = "abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyz"; };
                    }
                    write_const!();
                "#)
            }
        }
        let heap = blaze_own::testing::heap();
        let inputs = [input("lib", "/lib.rs", &[])];
        let names = blaze_scope::resolve::resolve_crates(
            &inputs, Sysroot::default(), &Repeated, &blaze_scope::task::Serial, blaze_own::testing::bump(),
        ).expect("macro fixture");
        let payloads = payloads(&names);
        // Force raw encoding independently of compression thresholds and origin formats.
        let alloc = heap.alloc();
        let mut raw = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        with alloc = alloc { ExpansionRecord::write_raw("raw", &[], &mut raw.0) }.expect("raw record");
        let raw_key = blaze_scope::expansion_records::record_key(raw.0.as_slice());
        let snapshot = kept_with_extra(&names, true, Some(raw.0.as_slice()));
        let key = names.crates()[0].key;
        let full = SharedExpansionCache::new(heap);
        full.entries.store(MOST_CACHED_EXPANSIONS, core::sync::atomic::Ordering::Relaxed);
        let tight = SharedExpansionCache::new(heap);
        tight.bytes.store(MOST_CACHED_EXPANSION_BYTES - 1, core::sync::atomic::Ordering::Relaxed);
        let mut stretch = Frame::new(bstd::mem::Tag::Infer).expect("stretch");
        for stage in [Some(&full), Some(&tight), None] {
            assert_eq!(stretch.used(), 0);
            let cycle = stretch.reset_guard(0);
            let erased = blaze_own::Erased::new(cycle.frame());
            let bump = erased.bump();
            let read = [crate_records(scope_name(key), &payloads[0], key, bump).expect("lib records")];
            let call = read[0].expansions.call_at(0).expect("write_const call");
            let entry = read[0].expansions.entry(call).expect("directory").expect("entry");
            let bytes = snapshot.get(Key(entry.record)).expect("read").expect("payload");
            let load = StoreLoad::from_parts(&read, &["/"], &Repeated, Some(&snapshot), None, None, bump, bump.alloc());
            let load = match stage {
                Some(cache) => load.with_expansion_cache(cache),
                None => load,
            };
            let raw_entry = ExpansionEntry { record: raw_key, text_len: 3, column_len: 0, call_part: &[], ..entry };
            let raw_bytes = snapshot.get(Key(raw_key)).expect("read raw").expect("raw payload");
            let OpenedExpansion::Raw(expected) = ExpansionRecord::open_raw(raw_bytes).expect("raw header") else {
                panic!("raw fixture compressed");
            };
            let before = cycle.used();
            for _ in 0..256 {
                let record = load.expansion_payload(raw_entry).expect("raw expansion");
                assert!(core::ptr::eq(record.text, expected.text));
            }
            assert_eq!(cycle.used(), before);
            assert_eq!(ExpansionRecord::open_raw(bytes).expect("header"), OpenedExpansion::NeedsDecode);
            let first = load.expansion(0, entry.call).expect("first read");
            let retained = usize::try_from(u64::from(entry.text_len) + u64::from(entry.column_len)).expect("fixture size");
            assert_eq!(cycle.used() - before, retained);
            let demands = snapshot.expansion_demands();
            let used = cycle.used();
            for _ in 0..256 {
                let next = load.expansion(0, entry.call).expect("repeat read");
                assert!(core::ptr::eq(next.text, first.text));
                assert_eq!(next.origins, first.origins);
            }
            assert_eq!(cycle.used(), used);
            assert_eq!(snapshot.expansion_demands(), demands);
            assert!(stage.map_or(true, |cache| cache.get(Key(entry.record)).is_none()));
            assert!(load.unserved().is_empty());
        }
        assert_eq!(stretch.used(), 0);
        assert_eq!(tight.entries.load(core::sync::atomic::Ordering::Relaxed), 0, "oversized record left an empty cache node");
    }

    /// Rule 23 causal test: `HeadsSnaps` + `ScopeRecords::advance_snapshot` preserve already-opened
    /// `core`/`std`/dep `ScopeRecords` slots across pipelined `Names` waves (`reopens == 0`), while
    /// newly written crates in the subsequent snapshot open seamlessly on demand.
    #[test]
    fn heads_snaps_and_advance_snapshot_preserve_opened_crates_across_names_waves() {
        use crate::store::{CommandStore, Facts, Home};
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let names = solved();
        let keys: std::vec::Vec<CrateItemKey> = names.crates().iter().map(|c| c.key).collect();
        let payloads = payloads(&names);
        assert!(keys.len() >= 2, "fixture must contain at least 2 crates");

        let io = Io::simulated(SimWorld::new(37, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let err = io.need_err().expect("stderr");
        let home = Home::of(&cx, &io.need_fs().expect("files"), Some(crate::store::HomeRoot::UserHome("/h"))).expect("test home");
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 37 }, alloc).expect("store");
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, alloc).expect("command store");

        let make_unopened = |idx: usize, store: &mut CommandStore<'_, '_, _, _>| -> Unopened {
            let krate = keys[idx];
            let name = scope_name(krate);
            let out = ContentId::of("front_load advance_snapshot test out", &krate.0.0);
            let payload = &payloads[idx][..];
            let head = blaze_drive::record::write_plain_head(name, ContentId([0; 32]), out, &[], payload.len(), alloc);
            let Ok(head) = head.try_as_slice() else { panic!("encode record head") };
            let mut full = blaze_run::guarded::GuardedVec::with_capacity_in(head.len() + payload.len(), alloc);
            full.extend_from_slice(head);
            full.extend_from_slice(payload);
            let key = Key(ContentId::of("front_load advance_snapshot test key", &full));
            store.put(&cx, key, &full).expect("put CrateScope record");
            Unopened {
                input: Input { name, at: key, out },
                key: krate,
                world_at: idx,
                name: if idx == 0 { "crate0" } else { "crate1" },
                package: "/",
            }
        };

        // Wave 1: only crate 0 exists in Snapshot 1.
        let crate0 = make_unopened(0, &mut store);
        let snap1 = store.commit_for_body_reads().expect("snap1");
        let heads_snaps = HeadsSnaps::new();
        let s1 = heads_snaps.push(snap1, alloc);
        let mut scope_records = ScopeRecords::new(s1, keys.len(), heap);

        let opened0 = scope_records.open(&crate0).expect("crate 0 opens from snap1");
        assert_eq!(opened0.key, keys[0]);
        let counts_after_wave1 = scope_records.counts();
        assert_eq!(counts_after_wave1.opened, 1, "wave 1 opens crate 0 once");
        assert_eq!(counts_after_wave1.asks, 1);

        // Wave 2: crate 1 is written by a later `Names` wave into Snapshot 2; advance snapshot
        // WITHOUT dropping `scope_records`!
        let crate1 = make_unopened(1, &mut store);
        let snap2 = store.commit_for_body_reads().expect("snap2");
        let s2 = heads_snaps.push(snap2, alloc);
        scope_records.advance_snapshot(s2);

        // Re-asking crate 0 must hit its already-opened slot with ZERO re-opens!
        let reopened0 = scope_records.open(&crate0).expect("crate 0 stays cached across advance_snapshot");
        assert_eq!(reopened0.key, keys[0]);
        let counts_after_reask = scope_records.counts();
        assert_eq!(counts_after_reask.opened, 1, "re-asking crate 0 after advance_snapshot must have 0 reopens");
        assert_eq!(counts_after_reask.asks, 2);

        // Asking crate 1 (only present in snap2) must open cleanly from the advanced snapshot!
        let opened1 = scope_records.open(&crate1).expect("crate 1 opens from advanced snap2");
        assert_eq!(opened1.key, keys[1]);
        let counts_after_wave2 = scope_records.counts();
        assert_eq!(counts_after_wave2.opened, 2, "only crate 1 opens in wave 2 (crate 0 reopens == 0)");
        assert_eq!(counts_after_wave2.asks, 3);
    }
}
