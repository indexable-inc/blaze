//! What every record starts with, the roots of the kinds, the fact vocabulary, and the one home
//! of a fact id's layout: how an ask is routed to the table that answers it.
//!
//! A record is one blaze-format buffer: its header, then its arrays, then its root, whose first
//! field is a [`RecordHead`] holding the full 32-byte key it is filed under, the kind's tag and
//! version. The store's index may key by fewer bits; [`open`] checks the full key against the
//! head, so an index collision is a typed refusal, never a wrong record.
//!
//! **Read-addressed records** (docs/plan/design/read-addressed.md). A body's and a surface's
//! record is filed at its *address*: [`address`] of its key (what it is: its own text and
//! settings) and its *shape* with the digests its work saw (the facts it asked for, sorted by id,
//! each once, absences included). Its root is a [`Traced`]: `reads` is the shape with those
//! digests, `facts` the facts the work makes (a surface's table; a body's const value, hidden
//! type, escaped items, effects), `payload` its value. A changed fact is a new address; an undone
//! one is the old address again; a fact the work never asked for moves nothing.
//!
//! **The fact id** ([`fact`]): 32 bytes, laid out so that the id alone routes an ask
//! ([`route`]), with no table of ids and no scan:
//!
//! | bytes | what |
//! |---|---|
//! | `0..8` | the [`Owner`]: the first eight bytes of the key of the crate whose records hold the fact; [`Owner::ASKER`] for what the asking unit sees; [`Owner::OUTSIDE`] for a late read |
//! | `8..10` | the front end's query code, little-endian ([`code_of`]) |
//! | `10` | the [`FactKind`] byte ([`kind_of`]): whether the owner's surface or one of its bodies makes it |
//! | `11..32` | the hash of the kind, the subject's stable id and the object ([`fact_id`]) |

#![blaze::sans_io]

use alloc::vec::Vec;
use core::{alloc::Allocator, fmt, mem::offset_of};

use blaze_format::{FormatError, Record, Slice, Writer, WriterOpts};
use blaze_ids::{ContentId, Hasher};

use crate::kind::{Key, Kind, Shape, Tag, UnitChunk, UnitManifest};
use crate::{index, wide};

blaze_format::record! {
    /// The first field of every root.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct RecordHead: 1 {
        pub key: ContentId,
        pub tag: u16,
        pub version: u16,
        pub flags: u32,
    }
}

blaze_format::record! {
    /// One fact and its digest: a row of a surface's table, a fact a body makes, or one ask of a
    /// shape with the digest the work saw.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
    pub struct Fact: 1 {
        pub id: ContentId,
        pub digest: ContentId,
    }
}

blaze_format::record! {
    /// The root of a traced kind (read-addressed or outside): the shape the work asked with the
    /// digests it saw (sorted by id, each once), the facts it makes (sorted by id, each once), and
    /// the payload.
    #[derive(Clone, Copy, Debug)]
    pub struct Traced: 1 {
        pub head: RecordHead,
        pub reads: Slice<Fact>,
        pub facts: Slice<Fact>,
        pub payload: Slice<u8>,
    }
}

blaze_format::record! {
    /// The root of a kind whose payload is its own business.
    #[derive(Clone, Copy, Debug)]
    pub struct Opaque: 1 {
        pub head: RecordHead,
        pub payload: Slice<u8>,
    }
}

blaze_format::record! {
    /// One plain array of a [`Layout::Plain`](crate::kind::Layout::Plain) record: `len` bytes at
    /// `at` from the buffer's start, of elements `elem` bytes wide.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Section: 1 {
        pub at: u64,
        pub len: u64,
        pub id: u32,
        pub elem: u32,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    pub struct Sections: 1 {
        pub head: RecordHead,
        pub sections: Slice<Section>,
    }
}

blaze_format::record! {
    /// One node of a key's shape trie ([`crate::kind::Shape`]): the ids of a shape some run of
    /// the key asked, sorted, each once.
    #[derive(Clone, Copy, Debug)]
    pub struct ShapeRoot: 1 {
        pub head: RecordHead,
        pub ids: Slice<ContentId>,
    }
}

blaze_format::record! {
    /// A unit's mark ([`crate::kind::Mark`]): the manifest its text and view name, the address of
    /// its surface, and its universe digest ([`universe`]).
    #[derive(Clone, Copy, Debug)]
    pub struct MarkRoot: 1 {
        pub head: RecordHead,
        pub manifest: ContentId,
        pub surface: ContentId,
        pub universe: ContentId,
    }
}

/// The address and result of the [`Entry`] of a silent item: one the key task names (text) and
/// its unit's surface does not (no maker row: text the def map does not reach, such as an item
/// only an unused macro arm holds). No body task runs for it and no record is filed; its shape
/// is empty. Not a digest of anything, so no record is ever filed at it.
pub const SILENT: ContentId = ContentId([0; 32]);

blaze_format::record! {
    /// One item of a unit's chunk: its stable id, its key, the address its record is filed at,
    /// the record's result digest ([`result_digest`]), its shape (`shape_len` ordinals into the
    /// chunk's dictionary at `shape_at` of `shapes`) and its kind. A silent item's address and
    /// result are [`SILENT`].
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Entry: 1 {
        pub item: ContentId,
        pub key: ContentId,
        pub address: ContentId,
        pub result: ContentId,
        pub shape_at: u32,
        pub shape_len: u32,
        pub tag: u16,
        pub pad: u16,
        pub pad2: u32,
    }
}

blaze_format::record! {
    /// One file's chunk of a unit manifest ([`crate::kind::UnitChunk`]): the entries of the
    /// file's items in stable-id order, their shapes as ordinals into the chunk's own
    /// dictionary, and the postings (dictionary ordinal to entries reading it). The chunk holds
    /// no digest, so it moves only when one of its items' key, address or shape does.
    #[derive(Clone, Copy, Debug)]
    pub struct ChunkRoot: 1 {
        pub head: RecordHead,
        /// The unit's identity and the file's key: what the shared cache indexes a chunk by.
        pub unit: ContentId,
        pub file: ContentId,
        pub entries: Slice<Entry>,
        pub shapes: Slice<u32>,
        /// Fact ids, sorted, each once.
        pub dictionary: Slice<ContentId>,
        /// Entry indices: the readers of ordinal `k` are `postings[posting_at[k]..posting_at[k + 1]]`.
        pub postings: Slice<u32>,
        pub posting_at: Slice<u32>,
    }
}

blaze_format::record! {
    /// A file of a unit manifest: its key, its chunk's address, the digest of its items' keys
    /// ([`keys_digest`]: equal now, and no item of the file moved key, so the chunk need not be
    /// read to know it) and how many items it holds.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct FileChunk: 1 {
        pub file: ContentId,
        pub chunk: ContentId,
        pub keys: ContentId,
        pub items: u32,
        pub pad: u32,
    }
}

blaze_format::record! {
    /// A unit manifest's root ([`crate::kind::UnitManifest`]), filed by content: the unit's
    /// surface, a chunk per file, the dictionary of every fact the unit's records read (with the
    /// digest they saw, and which chunks read it), and the facts its bodies make with their makers.
    #[derive(Clone, Copy, Debug)]
    pub struct ManifestRoot: 1 {
        pub head: RecordHead,
        /// The manifest's key, from text ([`crate::kind::UnitInputs`]).
        pub key: ContentId,
        pub surface_key: ContentId,
        pub surface: ContentId,
        pub surface_result: ContentId,
        pub files: Slice<FileChunk>,
        /// Sorted by id, each once: every fact a record of the unit read, with the digest seen.
        pub dictionary: Slice<Fact>,
        /// Chunk indices reading row `r`: `readers[reader_at[r]..reader_at[r + 1]]`; the index
        /// `files.len()` is the surface.
        pub readers: Slice<u32>,
        pub reader_at: Slice<u32>,
        /// The surface's shape, as ordinals into `dictionary`.
        pub surface_shape: Slice<u32>,
        /// The facts the unit's bodies make, sorted by id, each once; `makers[i]` made `made[i]`.
        pub made: Slice<Fact>,
        pub makers: Slice<ContentId>,
    }
}

/// A root: a record whose first field is its [`RecordHead`].
pub trait Headed: Record {
    fn head(&self) -> &RecordHead;
}

/// A root that carries a payload: [`Opaque`] and [`Traced`]. What [`crate::proof::payload`]
/// reads by proof.
pub trait HasPayload: Headed {
    fn payload(&self) -> &Slice<u8>;
}

impl HasPayload for Opaque {
    fn payload(&self) -> &Slice<u8> {
        &self.payload
    }
}

impl HasPayload for Traced {
    fn payload(&self) -> &Slice<u8> {
        &self.payload
    }
}

const _: () = {
    assert!(offset_of!(Traced, head) == 0);
    assert!(offset_of!(Opaque, head) == 0);
    assert!(offset_of!(Sections, head) == 0);
    assert!(offset_of!(ShapeRoot, head) == 0);
    assert!(offset_of!(MarkRoot, head) == 0);
    assert!(offset_of!(ChunkRoot, head) == 0);
    assert!(offset_of!(ManifestRoot, head) == 0);
};

impl Headed for Traced {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

impl Headed for Opaque {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

impl Headed for Sections {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

impl Headed for ShapeRoot {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

impl Headed for MarkRoot {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

impl Headed for ChunkRoot {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

impl Headed for ManifestRoot {
    fn head(&self) -> &RecordHead {
        &self.head
    }
}

// `PlanPayload` and `ProgramKeptRoot` are payloads inside a headed record, not roots: no head.

/// What an item is across edits: the hash of its path and its kind. Never a position, never a
/// dense id.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StableId(pub ContentId);

impl StableId {
    pub fn of(path: &[u8], item_kind: u8) -> StableId {
        let mut hasher = Hasher::new("blaze-keyed stable id");
        hasher.update(&[item_kind]).part(path);
        StableId(hasher.finish())
    }
}

/// What is read of an item, at item grain. The byte is stamped at byte 10 of a fact's id
/// ([`fact`]); [`FactKind::made_by_body`] says which kinds a body makes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum FactKind {
    /// A record's own row: a surface's own inputs.
    Own = 1,
    Signature = 2,
    Fields = 3,
    Layout = 4,
    /// The impl rows for one (trait, simplified self type head).
    ImplRows = 5,
    /// What a name is bound to in one scope; unbound is a digest too.
    Binding = 6,
    /// A const's value, as const evaluation reads it: made by the const's (or `const fn`'s) body.
    ConstValue = 7,
    /// An inlinable body's code key: read by code records only, never by a check.
    InlineCode = 8,
    /// A late input (`env!`, `include!`): answered by the host's outside answerer.
    Late = 9,
    /// An opaque type's hidden type with its auto traits (return-position `impl Trait`, an
    /// `async fn`'s future, a `#[define_opaque]` alias): made by the body that defines it.
    HiddenType = 10,
    /// The items and impls declared inside a body (after expansion), as one digest: made by the
    /// body.
    Escaped = 11,
    /// A body's own effect and purity summary, its callees by item: made by the body.
    Effects = 12,
    /// The kinds a front end's tasks read (blaze-front, not built on main yet).
    Attrs = 13,
    CrateRoot = 14,
    TraitsInScope = 15,
    WholeScope = 16,
    CrateNames = 17,
    FieldOrder = 18,
    Setting = 19,
    InherentAssocTypes = 20,
    Name = 21,
    Coherence = 22,
    Specializes = 23,
    DropCheck = 24,
    Target = 25,
    RpititTys = 26,
    StepInfer = 27,
    StepMir = 28,
    StepLower = 29,
    MatchCheck = 30,
    Hashes = 31,
    Method = 32,
    Vtable = 33,
    InherentImpls = 34,
    TraitImpls = 35,
    TraitsNamed = 36,
    ScopeTraitsNamed = 37,
    BlockImpls = 38,
    /// A surface's exports: the digest of its other rows.
    Exports = 39,
    /// What the asking unit sees as a whole ([`seen_id`]): the row an [`Owner::ASKER`] fact the
    /// asker's table has no row of is answered by.
    Seen = 40,
    /// Another crate's settings (its `Crate` input's content id): a row of that crate's
    /// surface, as its surface key covers its settings.
    CrateSettings = 41,
    // Byte 42 is retired, unused forever: it was `BlockScope`, a block's def map as one fact.
    // A body that reads its own block now lists the block's lookups as ordinary rows
    // (`Resolves`, `TraitsInScope`, `WholeScope`, `Modules`, `CrateNames`), so nothing makes
    // or asks it; an id persisted with byte 42 is no kind.
    /// Every module of a crate (a walk of them): a row of the crate's surface.
    Modules = 43,
    /// Which body makes the facts about a subject: one row of the subject's crate's surface per
    /// body-bearing definition, its id [`maker_row`] of the subject (formed from any made
    /// fact's id about it by [`maker_row_of`]), its digest the body's text id (the
    /// [`StableId`] the unit's key task gives the item). What a driver finds a demanded maker
    /// by when the maker's unit's bodies are not checked; no task reads it.
    Maker = 44,
    /// What a plan reads of a body: the body record's result digest ([`result_digest`]), its
    /// subject the body's item ([`mir_id`]). Made by the body, so a plan of an item of a unit
    /// whose bodies are not asked demands its maker as a body's reader does a const's value. No
    /// unit's made table holds it (a body edit moves no universe digest, so no dependent's
    /// mark): the driver answers it from the bodies it settled or the manifests that name them.
    Mir = 45,
    /// A file of a unit as a span table reads it: its id [`span_file_id`] of the unit's owner
    /// and the name the program prints for the file ([`printed_name`]), its digest
    /// [`span_file_digest`] of the file's image key, so a read covers the file's text (every
    /// base and position a table holds) and its printed name. Owned by the unit and answered by
    /// the driver alone from the unit's key rows this request ([`crate::front::Keyed::names`]):
    /// no table holds it ([`crate::front::Unanswerable::DriverOwn`]). Only span records read it.
    SpanFile = 46,
}

impl FactKind {
    /// The persisted kind byte. Never reuse a retired byte or renumber a kind.
    const fn byte(self) -> u8 {
        match self {
            Self::Own => 1,
            Self::Signature => 2,
            Self::Fields => 3,
            Self::Layout => 4,
            Self::ImplRows => 5,
            Self::Binding => 6,
            Self::ConstValue => 7,
            Self::InlineCode => 8,
            Self::Late => 9,
            Self::HiddenType => 10,
            Self::Escaped => 11,
            Self::Effects => 12,
            Self::Attrs => 13,
            Self::CrateRoot => 14,
            Self::TraitsInScope => 15,
            Self::WholeScope => 16,
            Self::CrateNames => 17,
            Self::FieldOrder => 18,
            Self::Setting => 19,
            Self::InherentAssocTypes => 20,
            Self::Name => 21,
            Self::Coherence => 22,
            Self::Specializes => 23,
            Self::DropCheck => 24,
            Self::Target => 25,
            Self::RpititTys => 26,
            Self::StepInfer => 27,
            Self::StepMir => 28,
            Self::StepLower => 29,
            Self::MatchCheck => 30,
            Self::Hashes => 31,
            Self::Method => 32,
            Self::Vtable => 33,
            Self::InherentImpls => 34,
            Self::TraitImpls => 35,
            Self::TraitsNamed => 36,
            Self::ScopeTraitsNamed => 37,
            Self::BlockImpls => 38,
            Self::Exports => 39,
            Self::Seen => 40,
            Self::CrateSettings => 41,
            Self::Modules => 43,
            Self::Maker => 44,
            Self::Mir => 45,
            Self::SpanFile => 46,
        }
    }

    /// Decode a persisted kind. Zero, retired byte 42 and unknown bytes have no kind.
    pub const fn of_byte(byte: u8) -> Option<FactKind> {
        match byte {
            1 => Some(Self::Own),
            2 => Some(Self::Signature),
            3 => Some(Self::Fields),
            4 => Some(Self::Layout),
            5 => Some(Self::ImplRows),
            6 => Some(Self::Binding),
            7 => Some(Self::ConstValue),
            8 => Some(Self::InlineCode),
            9 => Some(Self::Late),
            10 => Some(Self::HiddenType),
            11 => Some(Self::Escaped),
            12 => Some(Self::Effects),
            13 => Some(Self::Attrs),
            14 => Some(Self::CrateRoot),
            15 => Some(Self::TraitsInScope),
            16 => Some(Self::WholeScope),
            17 => Some(Self::CrateNames),
            18 => Some(Self::FieldOrder),
            19 => Some(Self::Setting),
            20 => Some(Self::InherentAssocTypes),
            21 => Some(Self::Name),
            22 => Some(Self::Coherence),
            23 => Some(Self::Specializes),
            24 => Some(Self::DropCheck),
            25 => Some(Self::Target),
            26 => Some(Self::RpititTys),
            27 => Some(Self::StepInfer),
            28 => Some(Self::StepMir),
            29 => Some(Self::StepLower),
            30 => Some(Self::MatchCheck),
            31 => Some(Self::Hashes),
            32 => Some(Self::Method),
            33 => Some(Self::Vtable),
            34 => Some(Self::InherentImpls),
            35 => Some(Self::TraitImpls),
            36 => Some(Self::TraitsNamed),
            37 => Some(Self::ScopeTraitsNamed),
            38 => Some(Self::BlockImpls),
            39 => Some(Self::Exports),
            40 => Some(Self::Seen),
            41 => Some(Self::CrateSettings),
            43 => Some(Self::Modules),
            44 => Some(Self::Maker),
            45 => Some(Self::Mir),
            46 => Some(Self::SpanFile),
            _ => None,
        }
    }

    /// Whether a body's task makes facts of this kind (its readers ask them of the maker's
    /// unit manifest); else the owner's surface does (they are rows of its table).
    pub const fn made_by_body(self) -> bool {
        matches!(self, FactKind::ConstValue | FactKind::HiddenType | FactKind::Escaped | FactKind::Effects | FactKind::Mir)
    }

    /// Whether an id of this kind of no object names its subject by [`maker_tag`] rather than
    /// by a hash ([`fact`]): the made kinds and [`FactKind::Maker`], so a made fact's id turns
    /// into its maker row's by its code and kind bytes alone ([`maker_row_of`]).
    pub const fn tags_subject(self) -> bool {
        self.made_by_body() || matches!(self, FactKind::Maker)
    }
}

/// The unit whose records hold a fact: the first eight bytes of its crate key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Owner(pub [u8; 8]);

impl Owner {
    /// What the asking unit sees (a listing across the crates it loads, a fact of the whole
    /// build): answered from the asking unit's own surface. No crate key begins with it.
    pub const ASKER: Owner = Owner([0xff; 8]);
    /// A late read (`env!`, `include!`): answered by the host's outside answerer, never by a
    /// table. No crate key begins with it.
    pub const OUTSIDE: Owner = Owner([0xfe; 8]);

    /// The owner of a fact whose subject is `subject`, an item, module or crate key: its first
    /// eight bytes, its crate key's.
    pub fn of_subject(subject: &ContentId) -> Owner {
        let mut prefix = [0; 8];
        prefix.copy_from_slice(&subject.0[..8]);
        Owner(prefix)
    }

    /// The owner stamped in `id` ([`fact`]).
    pub fn of_id(id: &ContentId) -> Owner {
        Owner::of_subject(id)
    }

    /// Whether a crate key may own facts: not one of the reserved prefixes.
    pub fn is_crate(self) -> bool {
        self != Owner::ASKER && self != Owner::OUTSIDE
    }
}

/// A fact's unstamped hash: its kind, the item's stable id, and what of the item (a scope's
/// name, a (trait, self head) pair) for the kinds that need it. [`fact`] stamps its first eleven
/// bytes; an id used as a fact's is always [`fact`]'s.
pub fn fact_id(kind: FactKind, item: &StableId, what: &[u8]) -> ContentId {
    let mut hasher = Hasher::new("blaze-keyed fact id");
    hasher.update(&[kind.byte()]).id(&item.0).part(what);
    hasher.finish()
}

/// The id of a fact of `kind` about `item` (`what` of it), owned by `owner` and of the front
/// end's query code `code`: [`fact_id`] with the owner, the code and the kind stamped over its
/// first eleven bytes. The one id function every side (the surface, the body task, the driver)
/// writes ids through.
///
/// A fact a body makes ([`FactKind::made_by_body`]) of no object (`what` empty, as every made
/// fact is: blaze-front refuses a made kind with an object), and a [`FactKind::Maker`] row,
/// name their subject instead of a hash: the last 21 bytes are [`maker_tag`] of `item`, so a
/// driver asked such a fact of a unit whose bodies it does not check forms the id of the
/// subject's maker row ([`maker_row_of`]) and finds the body there.
pub fn fact(kind: FactKind, owner: Owner, code: u16, item: &StableId, what: &[u8]) -> ContentId {
    let mut id = match kind.tags_subject() && what.is_empty() {
        true => {
            let mut id = ContentId([0; 32]);
            id.0[11..].copy_from_slice(&maker_tag(item));
            id
        }
        false => fact_id(kind, item, what),
    };
    id.0[..8].copy_from_slice(&owner.0);
    id.0[8..10].copy_from_slice(&code.to_le_bytes());
    id.0[10] = kind.byte();
    id
}

/// The bytes a made fact's id and its maker row's id name their subject by: bytes 8..29 of the
/// subject (a blaze-items item key), whose first eight bytes are its crate's [`Owner`], already
/// in the id, and whose next 21 are the item's own hash.
pub fn maker_tag(subject: &StableId) -> [u8; 21] {
    let mut tag = [0; 21];
    tag.copy_from_slice(&subject.0.0[8..29]);
    tag
}

/// The query code a [`FactKind::Maker`] row is stamped with: no query reads it, so it is one
/// of the codes the front end keeps for its own rows (blaze-front's `facts::MAKER`).
pub const MAKER_CODE: u16 = 0xf005;

/// The id of the maker row of `subject` (a body-bearing definition's item key): a row of the
/// subject's crate's surface, its digest the body's text id.
pub fn maker_row(subject: &StableId) -> ContentId {
    fact(FactKind::Maker, Owner::of_subject(&subject.0), MAKER_CODE, subject, b"")
}

/// The id of the maker row of the subject made fact `id` is about: `id` with the maker code and
/// kind stamped over its bytes 8..11 (both name the subject by [`maker_tag`]). `None` for an
/// id of a kind no body makes. Floor: O(1), no table.
pub fn maker_row_of(id: &ContentId) -> Option<ContentId> {
    if !kind_of(id)?.made_by_body() {
        return None;
    }
    let mut row = *id;
    row.0[8..10].copy_from_slice(&MAKER_CODE.to_le_bytes());
    row.0[10] = FactKind::Maker.byte();
    Some(row)
}

/// The query code a [`FactKind::Mir`] fact is stamped with: no front-end query makes it; the
/// driver answers it ([`mir_id`]).
pub const MIR_CODE: u16 = 0xf006;

/// The id of the fact "the body of `subject`", as a plan reads it: a made fact of the subject's
/// crate, so [`maker_row_of`] names the subject's maker row and a body not asked is demanded by
/// it. Its digest is the body record's result digest.
pub fn mir_id(subject: &StableId) -> ContentId {
    fact(FactKind::Mir, Owner::of_subject(&subject.0), MIR_CODE, subject, b"")
}

/// The query code a [`FactKind::SpanFile`] fact is stamped with: no front-end query makes it;
/// the driver answers it ([`span_file_id`]).
pub const SPAN_FILE_CODE: u16 = 0xf007;

/// The id of a printed file name (`file!()`, a panic's location: a std file's
/// `/rustc/<commit>/library/...`, a workspace member's path from the checkout), whole: what a
/// front end's [`crate::front::Keyed::names`] holds per file. Never `ZERO`, which says a file
/// has no printed name.
pub fn printed_name(name: &[u8]) -> ContentId {
    ContentId::of("blaze-keyed printed file name", name)
}

/// The id of the fact "the file of unit `owner` the program prints as `name`" ([`printed_name`]
/// of it), as a span table reads it. By name, not by the file's place in the unit, so a file
/// added before it moves nothing, and a file renamed is another fact (its old id answers
/// `absent`). Floor: one hash.
pub fn span_file_id(owner: Owner, name: &ContentId) -> ContentId {
    fact(FactKind::SpanFile, owner, SPAN_FILE_CODE, &StableId(*name), b"")
}

/// The digest of a [`FactKind::SpanFile`] fact: the file's image key, which covers its text,
/// so every base and position a table of it holds. The name is the id's.
pub fn span_file_digest(image: &Key<crate::kind::FileImage>) -> ContentId {
    image.id()
}

blaze_format::record! {
    /// One edge of a plan ([`PlanPayload`]): an instance the planned code calls or refers to (a
    /// static, a vtable's method, drop glue), by item and its type arguments' bytes
    /// (`args[args_at..args_at + args_len]` of the payload), and what the edge is (`kind`, the
    /// codegen's own byte: the driver reads none of it). The driver keys the callee's plan from
    /// these alone ([`crate::kind::PlanRecordInputs`]), with no database.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct PlanEdge: 1 {
        pub item: ContentId,
        pub args_at: u32,
        pub args_len: u32,
        pub kind: u16,
        pub pad: u16,
        pub pad2: u32,
    }
}

blaze_format::record! {
    /// A plan record's payload: its edges, the bytes their type arguments are in, and the
    /// codegen's own description of the instance (`describe`, opaque to the driver: what a code
    /// task reads, the layouts and impls it was planned with included, so a code key over the
    /// plan's result covers them).
    #[derive(Clone, Copy, Debug)]
    pub struct PlanPayload: 1 {
        pub edges: Slice<PlanEdge>,
        pub args: Slice<u8>,
        pub describe: Slice<u8>,
    }
}

/// A plan's payload, read in place: what the driver and a walker read of a plan record.
#[derive(Clone, Copy, Debug)]
pub struct PlanView<'a> {
    pub edges: &'a [PlanEdge],
    pub args: &'a [u8],
    pub describe: &'a [u8],
}

impl<'a> PlanView<'a> {
    /// The type arguments of edge `edge`, or `None` past the payload's bytes.
    pub fn args_of(&self, edge: &PlanEdge) -> Option<&'a [u8]> {
        let start = index(edge.args_at);
        self.args.get(start..start.checked_add(index(edge.args_len))?)
    }
}

/// The bytes of a plan's payload, in `alloc`. Floor: one copy of its parts.
pub fn write_plan_payload<A: Allocator>(edges: &[PlanEdge], args: &[u8], describe: &[u8], alloc: A) -> Vec<u8, A> {
    let mut out = Writer::new(WriterOpts { schema: PlanPayload::SCHEMA, alloc: alloc, capacity: None });
    let edges_at = out.push_slice(edges);
    // Bytes go in as buffers, as a traced record's payload does.
    let args_at = out.push_buffer(args);
    let describe_at = out.push_buffer(describe);
    let at = out.next::<PlanPayload>();
    let field = |offset: usize| at + wide(offset);
    let root = PlanPayload {
        edges: Slice::between(field(offset_of!(PlanPayload, edges)), edges_at, edges.len()),
        args: Slice::between(field(offset_of!(PlanPayload, args)), args_at, args.len()),
        describe: Slice::between(field(offset_of!(PlanPayload, describe)), describe_at, describe.len()),
    };
    let root_at = out.push(&root);
    out.finish(root_at)
}

/// A plan record's payload (a [`Traced`] record's `payload`, 16-aligned in place: it is pushed as
/// a buffer), opened: every edge's arguments inside the payload's bytes.
pub fn read_plan_payload(payload: &[u8]) -> Result<PlanView<'_>, RecordError> {
    let root = blaze_format::open::<PlanPayload>(payload).map_err(RecordError::Format)?;
    let view = PlanView {
        edges: root.edges.follow(payload).map_err(RecordError::Format)?,
        args: root.args.follow(payload).map_err(RecordError::Format)?,
        describe: root.describe.follow(payload).map_err(RecordError::Format)?,
    };
    if let Some(at) = view.edges.iter().position(|edge| view.args_of(edge).is_none()) {
        return Err(RecordError::Malformed { at: row_number(at)?, what: "plan edge arguments" });
    }
    Ok(view)
}

blaze_format::record! {
    /// One row of a kept program ([`ProgramKeptRoot`]): an instance (its plan's key), the plan's
    /// address and result, the code record's key and tier, what its code refers to as instance
    /// keys (`targets[target_at..target_at + target_len]`: first the `call_len` it calls, then
    /// the statics it reads, each part sorted, each once), and the front end's ask its plan task
    /// was given (`asks[ask_at..ask_at + ask_len]`), so a moved instance is asked by itself.
    /// What a walker's prior reads.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct KeptRow: 2 {
        pub instance: ContentId,
        pub item: ContentId,
        pub plan: ContentId,
        pub result: ContentId,
        pub code: ContentId,
        pub shape_at: u32,
        pub shape_len: u32,
        pub target_at: u32,
        pub target_len: u32,
        pub call_len: u32,
        /// The tier the walker's code key holds (blaze-program's `Tier`, by its number): the
        /// seam carries it, its meaning is the walker's.
        pub tier: u32,
        pub ask_at: u32,
        pub ask_len: u32,
    }
}

blaze_format::record! {
    /// One span table a kept program's rows name ([`ProgramKeptRoot`]): its anchor, its
    /// [`crate::kind::SpanTable`] key, its owner (the item whose span task makes it), the
    /// address its record is filed at, its result digest (what the link step was given), and
    /// the files it read with the digests seen (`span_reads[read_at..read_at + read_len]`,
    /// sorted by id; the tables of one owner share one range).
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct KeptSpan: 1 {
        pub anchor: ContentId,
        pub key: ContentId,
        pub owner: ContentId,
        pub address: ContentId,
        pub digest: ContentId,
        pub read_at: u32,
        pub read_len: u32,
    }
}

blaze_format::record! {
    /// A program's kept state, the payload of its [`crate::kind::ProgramManifest`]: its rows
    /// sorted by instance, each plan's shape as ordinals into the dictionary of every fact a plan
    /// read (with the digest seen), the postings (dictionary ordinal to rows reading it), every
    /// row's ask bytes, the unit manifests its reads of bodies were answered against
    /// (`manifests`, sorted, each once), the span tables its rows name (`spans`, sorted by
    /// anchor, each once, with their reads in `span_reads`; row `r`'s are the ordinals
    /// `row_spans[row_span_at[r]..row_span_at[r + 1]]`), and the linker's own state (`linker`,
    /// opaque here).
    #[derive(Clone, Copy, Debug)]
    pub struct ProgramKeptRoot: 3 {
        pub program: ContentId,
        pub manifests: Slice<ContentId>,
        pub rows: Slice<KeptRow>,
        pub targets: Slice<ContentId>,
        pub asks: Slice<u8>,
        pub shapes: Slice<u32>,
        pub dictionary: Slice<Fact>,
        pub postings: Slice<u32>,
        pub posting_at: Slice<u32>,
        pub spans: Slice<KeptSpan>,
        pub span_reads: Slice<Fact>,
        pub row_spans: Slice<u32>,
        pub row_span_at: Slice<u32>,
        pub linker: Slice<u8>,
    }
}

/// The parts of a kept program ([`ProgramKeptRoot`]).
#[derive(Clone, Copy, Debug)]
pub struct KeptParts<'a> {
    pub program: ContentId,
    /// Every unit manifest (by address) whose bodies the rows' reads were answered against:
    /// a body of a unit whose manifest now is one of them stands without being read again.
    pub manifests: &'a [ContentId],
    pub rows: &'a [KeptRow],
    pub targets: &'a [ContentId],
    pub asks: &'a [u8],
    pub shapes: &'a [u32],
    pub dictionary: &'a [Fact],
    pub postings: &'a [u32],
    pub posting_at: &'a [u32],
    /// The span tables the rows name, sorted by anchor, each once.
    pub spans: &'a [KeptSpan],
    pub span_reads: &'a [Fact],
    /// Ordinals into `spans`: row `r`'s are `row_spans[row_span_at[r]..row_span_at[r + 1]]`,
    /// sorted, each once (`row_span_at` has one more entry than `rows`).
    pub row_spans: &'a [u32],
    pub row_span_at: &'a [u32],
    pub linker: &'a [u8],
}

/// Kept offsets and their endpoints must fit the wire word even on a 64-bit host.
pub(crate) fn kept_range<T>(rows: &[T], at: u32, len: u32) -> Option<&[T]> {
    rows.get(index(at)..index(at.checked_add(len)?))
}

impl<'a> KeptParts<'a> {
    /// The kept span of `anchor` (one binary search).
    pub fn span(&self, anchor: &ContentId) -> Option<&'a KeptSpan> {
        match self.spans.binary_search_by(|span| span.anchor.cmp(anchor)) {
            Ok(at) => self.spans.get(at),
            Err(_) => None,
        }
    }

    /// The files `span` read, or `None` if the range leaves the table.
    pub fn span_reads_of(&self, span: &KeptSpan) -> Option<&'a [Fact]> {
        kept_range(self.span_reads, span.read_at, span.read_len)
    }

    /// The span ordinals for row `r`, or `None` for an invalid row or range.
    pub fn spans_of_row(&self, r: usize) -> Option<&'a [u32]> {
        self.rows.get(r)?;
        let start = *self.row_span_at.get(r)?;
        let end = *self.row_span_at.get(r.checked_add(1)?)?;
        self.row_spans.get(index(start)..index(end))
    }

    pub(crate) fn shape(&self, row: &KeptRow) -> Option<&'a [u32]> {
        kept_range(self.shapes, row.shape_at, row.shape_len)
    }
}

/// The bytes of a kept program's payload, in `alloc`. Floor: one copy of its parts.
pub fn write_kept<A: Allocator>(parts: &KeptParts<'_>, alloc: A) -> Vec<u8, A> {
    let mut out = Writer::new(WriterOpts { schema: ProgramKeptRoot::SCHEMA, alloc: alloc, capacity: None });
    let manifests_at = out.push_slice(parts.manifests);
    let rows_at = out.push_slice(parts.rows);
    let targets_at = out.push_slice(parts.targets);
    let asks_at = out.push_buffer(parts.asks);
    let shapes_at = out.push_slice(parts.shapes);
    let dictionary_at = out.push_slice(parts.dictionary);
    let postings_at = out.push_slice(parts.postings);
    let posting_at_at = out.push_slice(parts.posting_at);
    let spans_at = out.push_slice(parts.spans);
    let span_reads_at = out.push_slice(parts.span_reads);
    let row_spans_at = out.push_slice(parts.row_spans);
    let row_span_at_at = out.push_slice(parts.row_span_at);
    let linker_at = out.push_buffer(parts.linker);
    let at = out.next::<ProgramKeptRoot>();
    let field = |offset: usize| at + wide(offset);
    let root = ProgramKeptRoot {
        program: parts.program,
        manifests: Slice::between(field(offset_of!(ProgramKeptRoot, manifests)), manifests_at, parts.manifests.len()),
        rows: Slice::between(field(offset_of!(ProgramKeptRoot, rows)), rows_at, parts.rows.len()),
        targets: Slice::between(field(offset_of!(ProgramKeptRoot, targets)), targets_at, parts.targets.len()),
        asks: Slice::between(field(offset_of!(ProgramKeptRoot, asks)), asks_at, parts.asks.len()),
        shapes: Slice::between(field(offset_of!(ProgramKeptRoot, shapes)), shapes_at, parts.shapes.len()),
        dictionary: Slice::between(field(offset_of!(ProgramKeptRoot, dictionary)), dictionary_at, parts.dictionary.len()),
        postings: Slice::between(field(offset_of!(ProgramKeptRoot, postings)), postings_at, parts.postings.len()),
        posting_at: Slice::between(field(offset_of!(ProgramKeptRoot, posting_at)), posting_at_at, parts.posting_at.len()),
        spans: Slice::between(field(offset_of!(ProgramKeptRoot, spans)), spans_at, parts.spans.len()),
        span_reads: Slice::between(field(offset_of!(ProgramKeptRoot, span_reads)), span_reads_at, parts.span_reads.len()),
        row_spans: Slice::between(field(offset_of!(ProgramKeptRoot, row_spans)), row_spans_at, parts.row_spans.len()),
        row_span_at: Slice::between(field(offset_of!(ProgramKeptRoot, row_span_at)), row_span_at_at, parts.row_span_at.len()),
        linker: Slice::between(field(offset_of!(ProgramKeptRoot, linker)), linker_at, parts.linker.len()),
    };
    let root_at = out.push(&root);
    out.finish(root_at)
}

/// Reopen the slices of an immutable payload previously validated by [`read_kept`].
pub(crate) fn kept_slices(payload: &[u8]) -> Result<KeptParts<'_>, RecordError> {
    let root = blaze_format::open::<ProgramKeptRoot>(payload).map_err(RecordError::Format)?;
    let f = RecordError::Format;
    Ok(KeptParts {
        program: root.program,
        manifests: root.manifests.follow(payload).map_err(f)?,
        rows: root.rows.follow(payload).map_err(f)?,
        targets: root.targets.follow(payload).map_err(f)?,
        asks: root.asks.follow(payload).map_err(f)?,
        shapes: root.shapes.follow(payload).map_err(f)?,
        dictionary: root.dictionary.follow(payload).map_err(f)?,
        postings: root.postings.follow(payload).map_err(f)?,
        posting_at: root.posting_at.follow(payload).map_err(f)?,
        spans: root.spans.follow(payload).map_err(f)?,
        span_reads: root.span_reads.follow(payload).map_err(f)?,
        row_spans: root.row_spans.follow(payload).map_err(f)?,
        row_span_at: root.row_span_at.follow(payload).map_err(f)?,
        linker: root.linker.follow(payload).map_err(f)?,
    })
}

/// A kept program's payload, opened: every part in bounds, the rows sorted by instance, the
/// dictionary by id, every ordinal and posting inside its table.
pub fn read_kept(payload: &[u8]) -> Result<KeptParts<'_>, RecordError> {
    let parts = kept_slices(payload)?;
    sorted(parts.dictionary)?;
    sorted_ids(parts.manifests)?;
    if let Some(at) = adjacent(parts.rows).position(|(a, b)| a.instance >= b.instance) {
        return Err(RecordError::Unsorted { at: row_number(at + 1)? });
    }
    if let Some(at) = parts.rows.iter().position(|row| {
        parts.shape(row).is_none()
            || kept_range(parts.targets, row.target_at, row.target_len).is_none()
            || row.call_len > row.target_len
            || kept_range(parts.asks, row.ask_at, row.ask_len).is_none()
    }) {
        return Err(RecordError::Malformed { at: row_number(at)?, what: "kept program row" });
    }
    if let Some(at) = parts.shapes.iter().position(|&ord| index(ord) >= parts.dictionary.len()) {
        return Err(RecordError::Malformed { at: row_number(at)?, what: "kept program shape" });
    }
    if parts.posting_at.len() != parts.dictionary.len() + 1
        || parts.posting_at.first() != Some(&0)
        || parts.posting_at.last().is_some_and(|&end| index(end) != parts.postings.len())
    {
        return Err(RecordError::Malformed { at: 0, what: "kept program postings" });
    }
    // The driver revisits only posted rows. Each distinct (row, ordinal) in a
    // shape needs a posting, even when every index in the record is in bounds.
    let mut remaining = parts.postings.len();
    for (r, row) in parts.rows.iter().enumerate() {
        let error = RecordError::Malformed { at: row_number(r)?, what: "kept program shape" };
        let Some(shape) = parts.shape(row) else { return Err(error) };
        if shape.len() > remaining || adjacent(shape).any(|(a, b)| a >= b) {
            return Err(error);
        }
        remaining -= shape.len();
    }
    if remaining != 0 {
        return Err(RecordError::Malformed { at: 0, what: "kept program postings" });
    }
    for (ord, (&start, &end)) in adjacent(parts.posting_at).enumerate() {
        let ord = row_number(ord)?;
        let error = RecordError::Malformed { at: ord, what: "kept program postings" };
        let Some(rows) = parts.postings.get(index(start)..index(end)) else { return Err(error) };
        if adjacent(rows).any(|(a, b)| a >= b) || rows.iter().any(|&r| {
            let shape = parts.rows.get(index(r)).and_then(|row| parts.shape(row));
            !shape.is_some_and(|ords| ords.binary_search(&ord).is_ok())
        }) {
            return Err(error);
        }
    }
    if let Some(at) = adjacent(parts.spans).position(|(a, b)| a.anchor >= b.anchor) {
        return Err(RecordError::Unsorted { at: row_number(at + 1)? });
    }
    if let Some(at) = parts.spans.iter().position(|span| {
        let Some(reads) = parts.span_reads_of(span) else { return true };
        adjacent(reads).any(|(a, b)| a.id >= b.id)
            || reads.iter().any(|read| kind_of(&read.id) != Some(FactKind::SpanFile))
    }) {
        return Err(RecordError::Malformed { at: row_number(at)?, what: "kept program span table" });
    }
    if parts.row_span_at.len() != parts.rows.len() + 1
        || parts.row_span_at.first() != Some(&0)
        || parts.row_span_at.last().is_some_and(|&end| index(end) != parts.row_spans.len())
        || parts.row_spans.iter().any(|&span| index(span) >= parts.spans.len())
        || (0..parts.rows.len()).any(|r| {
            !parts.spans_of_row(r).is_some_and(|ords| adjacent(ords).all(|(a, b)| a < b))
        })
    {
        return Err(RecordError::Malformed { at: 0, what: "kept program row spans" });
    }
    Ok(parts)
}

/// The query code stamped in `id`.
pub fn code_of(id: &ContentId) -> u16 {
    u16::from_le_bytes([id.0[8], id.0[9]])
}

/// The kind stamped in `id`, if it is one.
pub fn kind_of(id: &ContentId) -> Option<FactKind> {
    FactKind::of_byte(id.0[10])
}

/// The id of a late read: `which` macro (its [`crate::kind::Late`] byte) of `name`. It names no
/// unit, and need not: every table it is looked up in (a unit's dictionary, a record's reads, a
/// task's universe, whose late table is its own unit's) is one unit's, so two units that read
/// one name with two values never meet under it. A table that mixed units would need the unit
/// in the id.
pub fn late_id(which: u8, name: &[u8]) -> ContentId {
    let what = [which];
    let mut hasher = Hasher::new("blaze-keyed late read");
    hasher.update(&what).part(name);
    fact(FactKind::Late, Owner::OUTSIDE, 0, &StableId(hasher.finish()), b"")
}

/// The id of the row every surface holds for what its unit sees as a whole: what an
/// [`Owner::ASKER`] fact its table has no row of is answered by.
pub fn seen_id() -> ContentId {
    fact(FactKind::Seen, Owner::ASKER, 0xffff, &StableId(ContentId([0; 32])), b"")
}

/// Where the answer to an ask is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Route {
    /// The asking unit's own surface table (its row, else its [`seen_id`] row).
    Asker,
    /// The host's outside answers (a late read).
    Outside,
    /// A row of the owner's surface table.
    Surface(Owner),
    /// A fact one of the owner's bodies makes: the owner's manifest's `made` table (or, in the
    /// owner's own unit, the facts its settled bodies made).
    Made(Owner),
}

/// Why an id routes nowhere.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unrouted {
    pub id: ContentId,
    /// The unknown kind byte, or one incompatible with this owner.
    pub kind: u8,
}

/// The table that answers `id`: from its bytes alone. Floor: O(1).
pub fn route(id: &ContentId) -> Result<Route, Unrouted> {
    let error = Unrouted { id: *id, kind: id.0[10] };
    let kind = kind_of(id).ok_or(error)?;
    let owner = Owner::of_id(id);
    if (owner == Owner::OUTSIDE) != (kind == FactKind::Late) {
        return Err(error);
    }
    Ok(match owner {
        Owner::ASKER => Route::Asker,
        Owner::OUTSIDE => Route::Outside,
        owner if kind.made_by_body() => Route::Made(owner),
        owner => Route::Surface(owner),
    })
}

/// The digest of a fact whose owner is in the asker's universe and holds no row of it: a value,
/// never a hole. Every side writes an absence as this.
pub fn absent(id: &ContentId) -> ContentId {
    ContentId::of("blaze-keyed absent", &id.0[8..11])
}

/// The digest of a fact whose owner is not in the asker's universe at all.
pub const GONE: ContentId = ContentId([0; 32]);

/// A fact's digest: the hash of its value's bytes.
pub fn digest(bytes: &[u8]) -> ContentId {
    ContentId::of("blaze-keyed fact digest", bytes)
}

/// The address the record of key `key` is filed at when its work asked `reads` (sorted by id,
/// each once) and saw their digests: one hash, no allocation. Floor: O(|reads|).
pub fn address<K: Kind>(key: Key<K>, reads: &[Fact]) -> Key<K> {
    let mut hasher = Hasher::new("blaze-keyed address 2");
    hasher.update(&K::TAG.0.to_le_bytes()).id(&key.id()).update(&wide(reads.len()).to_le_bytes());
    for read in reads {
        hasher.id(&read.id).id(&read.digest);
    }
    Key::from_id(hasher.finish())
}

/// The first node of `key`'s shape trie: the shape the first run of the key filed.
pub fn shape_root<K: Kind>(key: Key<K>) -> Key<Shape> {
    let mut hasher = Hasher::new("blaze-keyed shape root");
    hasher.update(&K::TAG.0.to_le_bytes()).id(&key.id());
    Key::from_id(hasher.finish())
}

/// The node after a missed `address`: the shape a run filed whose answers to the shape that
/// made `address` were those that made it, and which asked another shape.
pub fn shape_next<K: Kind>(address: Key<K>) -> Key<Shape> {
    let mut hasher = Hasher::new("blaze-keyed shape next");
    hasher.update(&K::TAG.0.to_le_bytes()).id(&address.id());
    Key::from_id(hasher.finish())
}

/// The digest of a record's result, apart from its key and reads: what a dependent sees of it
/// (a surface's in its unit's universe digest, a body's in an instance plan's key).
pub fn result_digest(root: &Traced, buffer: &[u8]) -> Result<ContentId, RecordError> {
    let facts = root.facts.follow(buffer).map_err(RecordError::Format)?;
    let payload = root.payload.follow(buffer).map_err(RecordError::Format)?;
    Ok(result_of(facts, payload))
}

/// [`result_digest`] of `facts` and `payload`.
pub fn result_of(facts: &[Fact], payload: &[u8]) -> ContentId {
    let mut hasher = Hasher::new("blaze-keyed result");
    hasher.update(&wide(facts.len()).to_le_bytes());
    for fact in facts {
        hasher.id(&fact.id).id(&fact.digest);
    }
    hasher.part(payload);
    hasher.finish()
}

/// The digest of a sorted table of facts (a unit's `made`).
pub fn table_digest(facts: &[Fact]) -> ContentId {
    result_of(facts, &[])
}

/// A unit's universe digest: its surface's result, the facts its bodies make, and each direct
/// dependency's universe digest in plan order. Made once per unit; equal exactly when nothing a
/// dependent can read of the unit or below it moved.
pub fn universe(surface_result: ContentId, made: ContentId, deps: &[ContentId]) -> ContentId {
    let mut hasher = Hasher::new("blaze-keyed universe");
    hasher.id(&surface_result).id(&made).update(&wide(deps.len()).to_le_bytes());
    deps.iter().for_each(|dep| {
        hasher.id(dep);
    });
    hasher.finish()
}

/// The digest of a file's items with their keys, in the file's order: what a
/// [`FileChunk::keys`] holds.
pub fn keys_digest<K>(items: &[(StableId, Key<K>)]) -> ContentId {
    let mut hasher = Hasher::new("blaze-keyed file keys");
    hasher.update(&wide(items.len()).to_le_bytes());
    for (item, key) in items {
        hasher.id(&item.0).id(&key.id());
    }
    hasher.finish()
}

/// A unit's view: its direct dependencies' universe digests in plan order: with its manifest
/// key, what its mark is filed under.
pub fn view(deps: &[ContentId]) -> ContentId {
    let mut hasher = Hasher::new("blaze-keyed view");
    hasher.update(&wide(deps.len()).to_le_bytes());
    deps.iter().for_each(|dep| {
        hasher.id(dep);
    });
    hasher.finish()
}

/// Why a buffer is not the record it was asked as.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RecordError {
    Format(FormatError),
    /// A head of another kind.
    Kind { found: Tag, wanted: Tag },
    /// A head of another version of the kind.
    Version { found: u16, wanted: u16 },
    /// A head of another key: an index collision, or a wrong record filed.
    Key { found: ContentId, wanted: ContentId },
    /// A read-addressed record whose head is not the address of its key and its reads.
    Address { found: ContentId, wanted: ContentId },
    /// A shape or a table not sorted by id, or holding an id twice, at row `at`.
    Unsorted { at: u32 },
    /// Invalid layout, index or fact id at row `at` of the table `what`.
    Malformed { at: u32, what: &'static str },
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecordError::Format(error) => write!(f, "a record that does not open: {error}"),
            RecordError::Kind { found, wanted } => {
                write!(f, "a record of kind {} asked as kind {}", found.0, wanted.0)
            }
            RecordError::Version { found, wanted } => {
                write!(f, "a record of version {found} asked as version {wanted}")
            }
            RecordError::Key { found, wanted } => {
                write!(f, "the record of key {found:?} filed under key {wanted:?}")
            }
            RecordError::Address { found, wanted } => write!(
                f,
                "a record headed {found:?} whose key and reads address {wanted:?} (rule keys-cover-every-input)"
            ),
            RecordError::Unsorted { at } => {
                write!(f, "a shape or table not sorted by id, each once, at row {at}")
            }
            RecordError::Malformed { at, what } => {
                write!(f, "invalid row {at} of a record's {what}")
            }
        }
    }
}

/// The root of `buffer` as a record of kind `K` under `key`: schema, kind, version and the full
/// key checked. `buffer` is 16-aligned (a `Store::Held`, a mapped record, an `Aligned`).
pub fn open<'b, K: Kind>(buffer: &'b [u8], key: &Key<K>) -> Result<&'b K::Root, RecordError> {
    let root = blaze_format::open::<K::Root>(buffer).map_err(RecordError::Format)?;
    let head = root.head();
    if head.tag != K::TAG.0 {
        return Err(RecordError::Kind { found: Tag(head.tag), wanted: K::TAG });
    }
    if head.version != K::VERSION {
        return Err(RecordError::Version { found: head.version, wanted: K::VERSION });
    }
    if head.key != key.id() {
        return Err(RecordError::Key { found: head.key, wanted: key.id() });
    }
    Ok(root)
}

pub(crate) fn adjacent<T>(rows: &[T]) -> impl Iterator<Item = (&T, &T)> {
    rows.iter().zip(rows.iter().skip(1))
}

fn row_number(at: usize) -> Result<u32, RecordError> {
    match u32::try_from(at) {
        Ok(row) => Ok(row),
        Err(_) => Err(RecordError::Format(FormatError::Bound {
            at: 0, what: "record row number", found: wide(at), bound: u64::from(u32::MAX),
        })),
    }
}

/// Whether `facts` is sorted by id, each once: the first row out of order if not.
pub fn sorted(facts: &[Fact]) -> Result<(), RecordError> {
    match adjacent(facts).position(|(a, b)| a.id >= b.id) {
        Some(at) => Err(RecordError::Unsorted { at: row_number(at + 1)? }),
        None => Ok(()),
    }
}

/// Whether `ids` is sorted, each once: the first id out of order if not.
pub fn sorted_ids(ids: &[ContentId]) -> Result<(), RecordError> {
    match adjacent(ids).position(|(a, b)| a >= b) {
        Some(at) => Err(RecordError::Unsorted { at: row_number(at + 1)? }),
        None => Ok(()),
    }
}

/// A record a task wrote for key `key`, read-addressed: it opens as a [`Traced`] of kind `K`, its
/// shape and its facts are sorted by id, each once, and its head is the address its key and
/// shape make. What the driver checks of every record a task gives it. Floor: O(|reads|).
pub fn check_read<'b, K: Kind<Root = Traced>>(buffer: &'b [u8], key: Key<K>) -> Result<(Key<K>, &'b Traced), RecordError> {
    let root = blaze_format::open::<Traced>(buffer).map_err(RecordError::Format)?;
    if root.head.tag != K::TAG.0 {
        return Err(RecordError::Kind { found: Tag(root.head.tag), wanted: K::TAG });
    }
    if root.head.version != K::VERSION {
        return Err(RecordError::Version { found: root.head.version, wanted: K::VERSION });
    }
    let reads = root.reads.follow(buffer).map_err(RecordError::Format)?;
    sorted(reads)?;
    sorted(root.facts.follow(buffer).map_err(RecordError::Format)?)?;
    root.payload.follow(buffer).map_err(RecordError::Format)?;
    let at = address(key, reads);
    if root.head.key != at.id() {
        return Err(RecordError::Address { found: root.head.key, wanted: at.id() });
    }
    Ok((at, root))
}

fn head_of<K: Kind>(key: &Key<K>) -> RecordHead {
    RecordHead { key: key.id(), tag: K::TAG.0, version: K::VERSION, flags: 0 }
}

/// A [`Traced`] record of kind `K` filed at `key`, written into `alloc`.
pub fn write_traced<K: Kind<Root = Traced>, A: Allocator>(
    key: &Key<K>,
    reads: &[Fact],
    facts: &[Fact],
    payload: &[u8],
    alloc: A,
) -> Vec<u8, A> {
    let mut out = Writer::new(WriterOpts { schema: Traced::SCHEMA, alloc, capacity: None });
    let reads_at = out.push_slice(reads);
    let facts_at = out.push_slice(facts);
    // Aligned as a buffer is: a payload that is itself a blaze-format buffer (a surface's
    // sections, a file image) is opened in place, where the record is mapped.
    let payload_at = out.push_buffer(payload);
    let at = out.next::<Traced>();
    let field = |offset: usize| at + wide(offset);
    let root = Traced {
        head: head_of(key),
        reads: Slice::between(field(offset_of!(Traced, reads)), reads_at, reads.len()),
        facts: Slice::between(field(offset_of!(Traced, facts)), facts_at, facts.len()),
        payload: Slice::between(field(offset_of!(Traced, payload)), payload_at, payload.len()),
    };
    let root_at = out.push(&root);
    debug_assert_eq!(root_at, at);
    out.finish(root_at)
}

/// A read-addressed record of kind `K` for key `key`: filed at [`address`]`(key, reads)`, which
/// it returns with the bytes in `alloc`. `reads` and `facts` sorted by id, each once. What a
/// front end's task writes.
pub fn write_read<K: Kind<Root = Traced>, A: Allocator>(
    key: Key<K>,
    reads: &[Fact],
    facts: &[Fact],
    payload: &[u8],
    alloc: A,
) -> (Key<K>, Vec<u8, A>) {
    let at = address(key, reads);
    (at, write_traced(&at, reads, facts, payload, alloc))
}

/// An [`Opaque`] record of kind `K`, written into `alloc`.
pub fn write_opaque<K: Kind<Root = Opaque>, A: Allocator>(key: &Key<K>, payload: &[u8], alloc: A) -> Vec<u8, A> {
    let mut out = Writer::new(WriterOpts { schema: Opaque::SCHEMA, alloc, capacity: None });
    // Aligned as a buffer is: a payload that is itself a blaze-format buffer (a surface's
    // sections, a file image) is opened in place, where the record is mapped.
    let payload_at = out.push_buffer(payload);
    let at = out.next::<Opaque>();
    let root = Opaque {
        head: head_of(key),
        payload: Slice::between(at + wide(offset_of!(Opaque, payload)), payload_at, payload.len()),
    };
    let root_at = out.push(&root);
    out.finish(root_at)
}

/// A shape trie node at `at` holding `ids` (sorted, each once), written into `alloc`.
pub fn write_shape<A: Allocator>(at: &Key<Shape>, ids: &[ContentId], alloc: A) -> Vec<u8, A> {
    let mut out = Writer::new(WriterOpts { schema: ShapeRoot::SCHEMA, alloc, capacity: None });
    let ids_at = out.push_slice(ids);
    let at_root = out.next::<ShapeRoot>();
    let root = ShapeRoot {
        head: head_of(at),
        ids: Slice::between(at_root + wide(offset_of!(ShapeRoot, ids)), ids_at, ids.len()),
    };
    let root_at = out.push(&root);
    out.finish(root_at)
}

/// A mark at `at`, written into `alloc`.
pub fn write_mark<K: Kind<Root = MarkRoot>, A: Allocator>(
    at: &Key<K>,
    manifest: ContentId,
    surface: ContentId,
    universe: ContentId,
    alloc: A,
) -> Vec<u8, A> {
    let mut out = Writer::new(WriterOpts { schema: MarkRoot::SCHEMA, alloc, capacity: None });
    let root = MarkRoot { head: head_of(at), manifest, surface, universe };
    let root_at = out.push(&root);
    out.finish(root_at)
}

/// The parts of a unit's chunk ([`ChunkRoot`]).
#[derive(Clone, Copy, Debug)]
pub struct ChunkParts<'a> {
    pub unit: ContentId,
    pub file: ContentId,
    pub entries: &'a [Entry],
    pub shapes: &'a [u32],
    pub dictionary: &'a [ContentId],
    pub postings: &'a [u32],
    pub posting_at: &'a [u32],
}

fn hash_u32s(hasher: &mut Hasher, values: &[u32]) {
    hasher.update(&wide(values.len()).to_le_bytes());
    values.iter().for_each(|value| {
        hasher.update(&value.to_le_bytes());
    });
}

/// A chunk, filed by content: its address and its bytes in `alloc`. Floor: one pass over its parts.
pub fn write_chunk<A: Allocator>(parts: &ChunkParts<'_>, alloc: A) -> Result<(Key<UnitChunk>, Vec<u8, A>), RecordError> {
    let mut hasher = Hasher::new("blaze-keyed unit chunk");
    hasher.id(&parts.unit).id(&parts.file).update(&wide(parts.entries.len()).to_le_bytes());
    for (at, entry) in parts.entries.iter().enumerate() {
        if entry.pad != 0 || entry.pad2 != 0 {
            return Err(RecordError::Malformed { at: row_number(at)?, what: "chunk entry padding" });
        }
        hasher.id(&entry.item).id(&entry.key).id(&entry.address).id(&entry.result);
        hasher.update(&entry.shape_at.to_le_bytes()).update(&entry.shape_len.to_le_bytes()).update(&entry.tag.to_le_bytes());
    }
    hash_u32s(&mut hasher, parts.shapes);
    hasher.update(&wide(parts.dictionary.len()).to_le_bytes());
    parts.dictionary.iter().for_each(|id| {
        hasher.id(id);
    });
    hash_u32s(&mut hasher, parts.postings);
    hash_u32s(&mut hasher, parts.posting_at);
    let key: Key<UnitChunk> = Key::from_id(hasher.finish());
    let mut out = Writer::new(WriterOpts { schema: ChunkRoot::SCHEMA, alloc, capacity: None });
    let entries_at = out.push_slice(parts.entries);
    let shapes_at = out.push_slice(parts.shapes);
    let dictionary_at = out.push_slice(parts.dictionary);
    let postings_at = out.push_slice(parts.postings);
    let posting_at_at = out.push_slice(parts.posting_at);
    let at = out.next::<ChunkRoot>();
    let field = |offset: usize| at + wide(offset);
    let root = ChunkRoot {
        head: head_of(&key),
        unit: parts.unit,
        file: parts.file,
        entries: Slice::between(field(offset_of!(ChunkRoot, entries)), entries_at, parts.entries.len()),
        shapes: Slice::between(field(offset_of!(ChunkRoot, shapes)), shapes_at, parts.shapes.len()),
        dictionary: Slice::between(field(offset_of!(ChunkRoot, dictionary)), dictionary_at, parts.dictionary.len()),
        postings: Slice::between(field(offset_of!(ChunkRoot, postings)), postings_at, parts.postings.len()),
        posting_at: Slice::between(field(offset_of!(ChunkRoot, posting_at)), posting_at_at, parts.posting_at.len()),
    };
    let root_at = out.push(&root);
    Ok((key, out.finish(root_at)))
}

/// The parts of a unit manifest's root ([`ManifestRoot`]).
#[derive(Clone, Copy, Debug)]
pub struct ManifestParts<'a> {
    pub key: Key<UnitManifest>,
    pub surface_key: ContentId,
    pub surface: ContentId,
    pub surface_result: ContentId,
    pub files: &'a [FileChunk],
    pub dictionary: &'a [Fact],
    pub readers: &'a [u32],
    pub reader_at: &'a [u32],
    pub surface_shape: &'a [u32],
    pub made: &'a [Fact],
    pub makers: &'a [ContentId],
}

/// A manifest root, filed by content: its address and its bytes in `alloc`. Floor: one pass over its parts.
pub fn write_manifest<A: Allocator>(parts: &ManifestParts<'_>, alloc: A) -> Result<(Key<UnitManifest>, Vec<u8, A>), RecordError> {
    if parts.made.len() != parts.makers.len() {
        let at = row_number(parts.made.len().min(parts.makers.len()))?;
        return Err(RecordError::Malformed { at, what: "manifest fact/maker pairing" });
    }
    let mut hasher = Hasher::new("blaze-keyed unit manifest");
    hasher.id(&parts.key.id()).id(&parts.surface_key).id(&parts.surface).id(&parts.surface_result);
    hasher.update(&wide(parts.files.len()).to_le_bytes());
    for (at, file) in parts.files.iter().enumerate() {
        if file.pad != 0 {
            return Err(RecordError::Malformed { at: row_number(at)?, what: "manifest file padding" });
        }
        hasher.id(&file.file).id(&file.chunk).id(&file.keys).update(&file.items.to_le_bytes());
    }
    hasher.update(&wide(parts.dictionary.len()).to_le_bytes());
    for row in parts.dictionary {
        hasher.id(&row.id).id(&row.digest);
    }
    hash_u32s(&mut hasher, parts.readers);
    hash_u32s(&mut hasher, parts.reader_at);
    hash_u32s(&mut hasher, parts.surface_shape);
    hasher.update(&wide(parts.made.len()).to_le_bytes());
    for (row, maker) in parts.made.iter().zip(parts.makers) {
        hasher.id(&row.id).id(&row.digest).id(maker);
    }
    let key: Key<UnitManifest> = Key::from_id(hasher.finish());
    let mut out = Writer::new(WriterOpts { schema: ManifestRoot::SCHEMA, alloc, capacity: None });
    let files_at = out.push_slice(parts.files);
    let dictionary_at = out.push_slice(parts.dictionary);
    let readers_at = out.push_slice(parts.readers);
    let reader_at_at = out.push_slice(parts.reader_at);
    let shape_at = out.push_slice(parts.surface_shape);
    let made_at = out.push_slice(parts.made);
    let makers_at = out.push_slice(parts.makers);
    let at = out.next::<ManifestRoot>();
    let field = |offset: usize| at + wide(offset);
    let root = ManifestRoot {
        head: head_of(&key),
        key: parts.key.id(),
        surface_key: parts.surface_key,
        surface: parts.surface,
        surface_result: parts.surface_result,
        files: Slice::between(field(offset_of!(ManifestRoot, files)), files_at, parts.files.len()),
        dictionary: Slice::between(field(offset_of!(ManifestRoot, dictionary)), dictionary_at, parts.dictionary.len()),
        readers: Slice::between(field(offset_of!(ManifestRoot, readers)), readers_at, parts.readers.len()),
        reader_at: Slice::between(field(offset_of!(ManifestRoot, reader_at)), reader_at_at, parts.reader_at.len()),
        surface_shape: Slice::between(field(offset_of!(ManifestRoot, surface_shape)), shape_at, parts.surface_shape.len()),
        made: Slice::between(field(offset_of!(ManifestRoot, made)), made_at, parts.made.len()),
        makers: Slice::between(field(offset_of!(ManifestRoot, makers)), makers_at, parts.makers.len()),
    };
    let root_at = out.push(&root);
    Ok((key, out.finish(root_at)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::alloc::Global;
    use blaze_format::Aligned;

    #[test]
    fn padding_cannot_change_chunk_bytes_under_one_address() {
        let id = ContentId([1; 32]);
        let entry = Entry {
            item: id, key: id, address: id, result: id, shape_at: 0, shape_len: 0,
            tag: crate::kind::Body::TAG.0, pad: 1, pad2: 0,
        };
        let result = write_chunk(&ChunkParts {
            unit: id, file: id, entries: &[entry], shapes: &[], dictionary: &[], postings: &[], posting_at: &[0],
        }, Global);
        assert!(matches!(result, Err(RecordError::Malformed { at: 0, what: "chunk entry padding" })));
    }

    #[test]
    fn padding_cannot_change_manifest_bytes_under_one_address() {
        let id = ContentId([1; 32]);
        let file = FileChunk { file: id, chunk: id, keys: id, items: 0, pad: 1 };
        let result = write_manifest(&ManifestParts {
            key: Key::from_id(id), surface_key: id, surface: id, surface_result: id,
            files: &[file], dictionary: &[], readers: &[], reader_at: &[0], surface_shape: &[],
            made: &[], makers: &[],
        }, Global);
        assert!(matches!(result, Err(RecordError::Malformed { at: 0, what: "manifest file padding" })));
    }

    #[test]
    fn fact_kind_bytes_round_trip_without_reusing_retired_values() {
        for byte in 0..=u8::MAX {
            let decoded = FactKind::of_byte(byte);
            assert_eq!(decoded.is_some(), matches!(byte, 1..=41 | 43..=46));
            if let Some(kind) = decoded {
                assert_eq!(kind.byte(), byte);
            }
        }
    }

    #[test]
    fn late_reads_can_only_route_outside() {
        let mut id = late_id(1, b"ENV");
        assert_eq!(route(&id), Ok(Route::Outside));
        id.0[0] = 1;
        assert!(route(&id).is_err());
        id.0[0] = Owner::OUTSIDE.0[0];
        id.0[10] = FactKind::Signature.byte();
        assert!(route(&id).is_err());
    }

    #[test]
    fn kept_postings_must_name_the_actual_reader() {
        let id = ContentId([1; 32]);
        let reader = KeptRow {
            instance: id, item: id, plan: id, result: id, code: id,
            shape_at: 0, shape_len: 1, target_at: 0, target_len: 0, call_len: 0,
            tier: 0, ask_at: 0, ask_len: 0,
        };
        let other = KeptRow { instance: ContentId([2; 32]), shape_at: 1, shape_len: 0, ..reader };
        let mut parts = KeptParts {
            program: id, manifests: &[], rows: &[reader, other], targets: &[], asks: &[],
            shapes: &[0], dictionary: &[Fact { id, digest: id }], postings: &[0], posting_at: &[0, 1],
            spans: &[], span_reads: &[], row_spans: &[], row_span_at: &[0, 0, 0], linker: &[],
        };
        let good = Aligned::copy_from(&write_kept(&parts, Global));
        assert!(read_kept(&good).is_ok());
        assert!(matches!(parts.spans_of_row(0), Some([])));
        assert_eq!(parts.spans_of_row(usize::MAX), None);
        parts.row_span_at = &[0, 1, 0];
        assert_eq!(parts.spans_of_row(0), None);
        let wrong_span = Aligned::copy_from(&write_kept(&parts, Global));
        assert!(matches!(read_kept(&wrong_span), Err(RecordError::Malformed { .. })));
        parts.row_span_at = &[0, 0, 0];
        parts.postings = &[1];
        let wrong = Aligned::copy_from(&write_kept(&parts, Global));
        assert!(matches!(read_kept(&wrong), Err(RecordError::Malformed { .. })));
        parts.postings = &[];
        parts.posting_at = &[0, 0];
        let missing = Aligned::copy_from(&write_kept(&parts, Global));
        assert!(matches!(read_kept(&missing), Err(RecordError::Malformed { .. })));
    }

    #[test]
    fn manifest_never_hashes_a_truncated_pairing() {
        let id = ContentId([1; 32]);
        let parts = ManifestParts {
            key: Key::from_id(id), surface_key: id, surface: id, surface_result: id,
            files: &[], dictionary: &[], readers: &[], reader_at: &[0], surface_shape: &[],
            made: &[Fact { id, digest: id }], makers: &[],
        };
        let result = write_manifest(&parts, Global);
        assert!(matches!(result, Err(RecordError::Malformed { at: 0, what: "manifest fact/maker pairing" })));
    }
}
