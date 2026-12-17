//! THE BODY TASK (end-state.md D157): [`check_body`] checks one body over the read-only view
//! ([`Tables`]) and answers the engine's [`Done`]: what it found, the cells it read with the
//! digest each held, what it offers readers, and the records it made inline ([`Made`]). It is
//! a function of `(tables, task, frame, make)` alone, callable from any worker.
//!
//! NOTHING IS SHARED OR KEPT. The checker's mutable world (its key map, head store, impl index,
//! constants and prepared macros: `ProjectWorld`) is made for this one body and dropped with
//! it, so a body's answer and its read list are the same whichever bodies ran before it, in
//! which order, on how many workers. The recorder is the task's own. The engine takes the
//! distinct keys through [`check_body_reads`] and sorts the combined row after placement.
//!
//! TWO ALLOCATORS ([`check_body_split`], lane BD3): `work`, where the check works (the recorder,
//! its `seen` set, the cells before the engine widens them, the verdict's words and bytes),
//! which the caller frees as the body ends; and `out`, where what outlives the body goes (the
//! records made inline). The row is the caller's, copied from the answer's cells at its length.
//!
//! THE BODY is found by its item's cells (`Item{key}`; a member's `Members{owner}` too), never
//! by listing the crate: the task's name's subject is the body's item key.
//!
//! WHAT IS READ, as cells:
//! - every names question through the view, cell by cell (view.rs);
//! - each head, constant and ADT fact the check asked (the body's `facts`, front2 reads.rs),
//!   as a `Signature` cell of the item by its checker key and the fact's kind;
//! - each impl table bucket a lookup read (the `CrateBucket` facts), as an `ImplBucket` cell.
//!
//! Each cell's digest is asked of [`Make`]: the engine's view for a cell an earlier phase made,
//! a record made inline (a [`Made`]) for one no phase made yet. The task never stops to wait
//! for a need: it is entered once and gives one result (entries per result: 1).
//!
//! INTERIM (until lane FH's frozen heads): the heads a body needs are made in its own store
//! from the view, so a body's reads also hold the cells those heads read (a superset: never a
//! read missed, sometimes a body dirtied by a head's text it did not need).

use core::cell::RefCell;
use core::fmt::Write as _;

use blaze_drive::cells::Cell;
use blaze_drive::key::{ABSENT, Kind, Name};
use blaze_engine::{CellId, Done, Made, SVec, Task};
use blaze_id::{ContentId, ItemKey};
use blaze_own::{Alloc, SharedAlloc, cap::{String as CapString, Vec as CapVec}, replace_linear};
use blaze_hash::cap::{Map as CapMap, Set as CapSet};
use crate::guarded::{Covariant, SharedVec};
use blaze_scope::names_cells::NameCell;
use blaze_surface::ItemKind;

use super::super::Front2;
use super::super::borrows::{BorrowRefused, BorrowVerdict, KeptAt};
use super::super::buckets::impl_tables_name;
use super::super::index::{Index, LangTwice};
use super::super::keys::{Keys, MemberKind, member_kind};
use super::super::project::{BodyRef, BodyVerdict, ProjectWorld};
use super::super::project::every_body::Reached;
use super::super::project_records::Listed;
use super::super::reads::{FactKind, ReadsError};
use super::super::by_origin::{FactHolder, fact_holder, kind_of_key};
use super::super::item_shown::{FactDefinition, ItemShown};
use super::super::source::{NamesSource, Records};
use super::head::{FreezeError, FreezeFailure, cell_id as head_cell_id, fact_cell};
use super::super::texts::Texts;
use super::super::heads::NeedsMet;
use super::cost::{Cost, Part};
use super::seeds::{HeadSeed, SeedError};
use super::recorder::{CoarseRead, PlacedCell, ReadOf, ReadSink, ReadsFull, Recorder, RecorderOpts, TableRead};
use super::view::Tables;

/// The domain of a body result's `out`.
const OUT_DOMAIN: &str = "blaze-ladder front2 body task out 1";
/// The one cell a body's record offers its readers: its verdict (`out`).
pub const VERDICT_CELL: Cell = Cell([0; 16]);

/// What a body task is asked to make inline and what the engine knows: the digest a cell holds
/// today. A cell an earlier phase made is the engine's (`View::cell`); one no phase has made
/// yet is made here, its record pushed to `made`. `ABSENT`: no such cell (an empty bucket, a
/// head never written), which a later write moves.
pub trait Make<'a> {
    fn make(&self, want: &CellId, made: &mut SVec<'a, Made<'a>>) -> Result<ContentId, MakeRefused>;
}

/// [`Make`] could not give a cell's digest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MakeRefused {
    pub want: CellId,
}

/// What a body task runs in.
pub struct BodyFrame<'n> {
    /// The frame a body's lowering keeps its local items and expansions in.
    pub frame: &'n blaze_mem::Frame,
    /// Where the body's world and its result live.
    pub alloc: Alloc<'static>,
    /// PLANTED BUG, tests only: the recorder drops every read of this cell.
    #[doc(hidden)]
    pub plant_drop: Option<NameCell>,
    /// The worker's meter (cost.rs), when one measures where a body's time goes.
    pub cost: Option<&'n Cost<'n>>,
    /// How heads' needs are met (heads.rs `NeedsMet::All` outside the equality test).
    #[doc(hidden)]
    pub needs: NeedsMet,
    /// The request's frozen heads (seeds.rs [`FrozenTable`](super::seeds::FrozenTable), read
    /// only and shared): every head the body needs is filed from them, none lowered. `None`:
    /// the body's store lowers each head it needs (the path before frozen heads).
    pub heads: Option<&'n dyn HeadSeed<'n>>,
    /// What the body's macro calls expand with (body_host.rs `BodySources`: the owner's
    /// environment, the expansion texts, the proc-macro runner), as `check`'s path sets them
    /// (project.rs `set_body_sources`). `None`: each body `env!`, include and proc macro is
    /// refused by name.
    pub sources: Option<&'n dyn super::super::body_host::BodySources>,
    /// The group's shared canonical goal answers, including ground projection bindings.
    /// The same table serves every body in a stretch and survives stretch store rollover.
    /// When absent, the body's solver keeps its own answers.
    pub goals: Option<&'n dyn blaze_solve::share::GoalShare>,
    /// Stretch-scoped declarative macro preparation table shared across bodies in a stretch so
    /// each body allocates 0 bytes in `frame` for `Prepares`. `None`: `ProjectWorld::over`
    /// allocates a fresh one in `frame`.
    pub prepared: Option<&'n blaze_scope::body_macros::Prepares<'n>>,
    /// Group-scoped lang-item [`Index`] and receiver [`Pointers`] with their exact recorded
    /// reads, shared across stretches and bodies of a member group so each body replays ~10 reads
    /// instead of rebuilding two `Global` hash maps and scanning all lang items from scratch.
    pub front: Option<&'n StretchFront>,
    /// Pre-parsed D189 per-body scope records (`RecordBodyScopes`): when present, `Locals` reads
    /// block-local items directly from the held `BodiesRecord` instead of re-parsing the body's
    /// source text. `None`: falls back to parsing the body text on demand.
    pub body_scopes: Option<&'n (dyn super::super::locals::BodyScopes + 'n)>,
}

/// Magic header for persisted `BSF1` [`StretchFront`] CAS records (format v1).
pub const STRETCH_FRONT_MAGIC: &[u8; 4] = b"BSF1";

/// The known `receiver::Pointer::Unknown` static reason strings (receiver.rs), mapped to stable
/// 1-byte tags `2..=5` in `BSF1` so `Pointer::Unknown` round-trips with zero allocation or leaks.
const UNKNOWN_POINTER_REASONS: [&str; 4] = [
    "the head store was made without the program's receiver pointer types (`receiver::Pointers::find`)",
    "alloc's `Box` is in no module the names library knows",
    "alloc's `rc::Rc` or `sync::Arc` names no struct",
    "alloc's `rc::Rc` or `sync::Arc` does not resolve",
];

/// Why `BSF1` [`StretchFront`] bytes could not be encoded or decoded (rule 3, rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StretchFrontError {
    /// Input ended before the expected bytes could be read.
    Short { need: usize, left: usize },
    /// Leading 4-byte magic does not match [`STRETCH_FRONT_MAGIC`] (`b"BSF1"`).
    Magic { found: [u8; 4] },
    /// A list or string length does not fit in a `u32` (or exceeds remaining bytes).
    CountOverflow { what: &'static str, count: usize },
    /// A lang-crate index does not fit in a `u32` (or `usize`).
    IndexOverflow { value: usize },
    /// Encoded lang items are non-empty while `scope` is empty.
    ScopeEmptyWithLangs { langs: u32 },
    /// `scope` indices are not strictly ascending.
    UnsortedScope { at: usize },
    /// `langs` names are not strictly ascending.
    UnsortedLangs { at: usize },
    /// `reads` entries are not strictly ascending.
    UnsortedReads { at: usize },
    /// A lang item name is not valid UTF-8.
    InvalidUtf8 { at: usize },
    /// Unrecognized `receiver::Pointer` discriminant tag.
    PointerTag { tag: u8 },
    /// `receiver::Pointer::Unknown` carried a reason string not in [`UNKNOWN_POINTER_REASONS`].
    UnknownPointerReason,
    /// Unrecognized `TableRead` discriminant tag.
    ReadTag { tag: u8 },
    /// Unrecognized `NameCell` discriminant tag.
    NameCellTag { tag: u8 },
    /// Unrecognized `Section` discriminant tag.
    SectionTag { tag: u8 },
    /// `reads` count exceeds [`super::recorder::MOST_READS`].
    TooManyReads { count: u32 },
    /// Unexpected bytes remained after the end of the `BSF1` payload.
    Trailing { extra: usize },
    /// Conflicting lang item entries could not be loaded into [`super::super::index::IndexIn`].
    LangConflict,
}

impl core::fmt::Display for StretchFrontError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Short { need, left } => write!(f, "BSF1 stretch front truncated: needed {need} bytes, only {left} left (front2 tables/task.rs)"),
            Self::Magic { found } => write!(f, "BSF1 stretch front has magic {found:?}, expected {STRETCH_FRONT_MAGIC:?} (front2 tables/task.rs)"),
            Self::CountOverflow { what, count } => write!(f, "BSF1 stretch front {what} count {count} overflows limit (front2 tables/task.rs)"),
            Self::IndexOverflow { value } => write!(f, "BSF1 stretch front crate index {value} overflows u32 (front2 tables/task.rs)"),
            Self::ScopeEmptyWithLangs { langs } => write!(f, "BSF1 stretch front has {langs} lang items with empty scope (front2 tables/task.rs)"),
            Self::UnsortedScope { at } => write!(f, "BSF1 stretch front scope is not strictly ascending at entry {at} (front2 tables/task.rs)"),
            Self::UnsortedLangs { at } => write!(f, "BSF1 stretch front langs are not strictly ascending at entry {at} (front2 tables/task.rs)"),
            Self::UnsortedReads { at } => write!(f, "BSF1 stretch front reads are not strictly ascending at entry {at} (front2 tables/task.rs)"),
            Self::InvalidUtf8 { at } => write!(f, "BSF1 stretch front lang name at entry {at} is not valid UTF-8 (front2 tables/task.rs)"),
            Self::PointerTag { tag } => write!(f, "BSF1 stretch front has unknown pointer tag {tag} (front2 tables/task.rs)"),
            Self::UnknownPointerReason => f.write_str("BSF1 stretch front encountered an unrecognized Pointer::Unknown reason (front2 tables/task.rs)"),
            Self::ReadTag { tag } => write!(f, "BSF1 stretch front has unknown TableRead tag {tag} (front2 tables/task.rs)"),
            Self::NameCellTag { tag } => write!(f, "BSF1 stretch front has unknown NameCell tag {tag} (front2 tables/task.rs)"),
            Self::SectionTag { tag } => write!(f, "BSF1 stretch front has unknown Section tag {tag} (front2 tables/task.rs)"),
            Self::TooManyReads { count } => write!(f, "BSF1 stretch front read count {count} exceeds MOST_READS (front2 tables/task.rs)"),
            Self::Trailing { extra } => write!(f, "BSF1 stretch front has {extra} trailing bytes (front2 tables/task.rs)"),
            Self::LangConflict => f.write_str("BSF1 stretch front lang entries conflicted while building IndexIn (front2 tables/task.rs)"),
        }
    }
}

struct BsfReader<'a> {
    bytes: &'a [u8],
}

impl<'a> BsfReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    fn remaining(&self) -> usize {
        self.bytes.len()
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], StretchFrontError> {
        if n > self.bytes.len() {
            return Err(StretchFrontError::Short { need: n, left: self.bytes.len() });
        }
        let (head, rest) = self.bytes.split_at(n);
        self.bytes = rest;
        Ok(head)
    }

    fn take_array<const N: usize>(&mut self) -> Result<[u8; N], StretchFrontError> {
        let slice = self.take(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    fn take_u8(&mut self) -> Result<u8, StretchFrontError> {
        let [byte] = self.take_array::<1>()?;
        Ok(byte)
    }

    fn take_u32(&mut self) -> Result<u32, StretchFrontError> {
        Ok(u32::from_le_bytes(self.take_array::<4>()?))
    }

    fn take_item_key(&mut self) -> Result<ItemKey, StretchFrontError> {
        Ok(ItemKey(ContentId(self.take_array::<32>()?)))
    }
}

fn encode_pointer(pointer: super::super::receiver::Pointer, out: &mut impl blaze_format::WriteBuffer) -> Result<(), StretchFrontError> {
    use super::super::receiver::Pointer;
    match pointer {
        Pointer::Absent => out.extend_from_slice(&[0]),
        Pointer::At(key) => {
            out.extend_from_slice(&[1]);
            out.extend_from_slice(&key.0.0);
        }
        Pointer::Unknown(why) => {
            let Some(pos) = UNKNOWN_POINTER_REASONS.iter().position(|&known| known == why) else {
                return Err(StretchFrontError::UnknownPointerReason);
            };
            let tag = u8::try_from(pos).ok().and_then(|v| v.checked_add(2)).ok_or(StretchFrontError::UnknownPointerReason)?;
            out.extend_from_slice(&[tag]);
        }
    }
    Ok(())
}

fn decode_pointer(r: &mut BsfReader<'_>) -> Result<super::super::receiver::Pointer, StretchFrontError> {
    use super::super::receiver::Pointer;
    match r.take_u8()? {
        0 => Ok(Pointer::Absent),
        1 => Ok(Pointer::At(r.take_item_key()?)),
        tag @ 2..=5 => {
            let idx = usize::from(tag - 2);
            let reason = UNKNOWN_POINTER_REASONS.get(idx).copied().ok_or(StretchFrontError::PointerTag { tag })?;
            Ok(Pointer::Unknown(reason))
        }
        tag => Err(StretchFrontError::PointerTag { tag }),
    }
}

fn encode_name_cell(cell: NameCell, out: &mut impl blaze_format::WriteBuffer) {
    use blaze_scope::names_cells::Section;
    match cell {
        NameCell::Binding { module, name } => {
            out.extend_from_slice(&[1]);
            out.extend_from_slice(&module.0.0);
            out.extend_from_slice(&name.0);
        }
        NameCell::Module { module } => {
            out.extend_from_slice(&[2]);
            out.extend_from_slice(&module.0.0);
        }
        NameCell::Root { krate } => {
            out.extend_from_slice(&[3]);
            out.extend_from_slice(&krate);
        }
        NameCell::Variants { owner } => {
            out.extend_from_slice(&[4]);
            out.extend_from_slice(&owner.0.0);
        }
        NameCell::Item { key } => {
            out.extend_from_slice(&[5]);
            out.extend_from_slice(&key.0.0);
        }
        NameCell::Members { owner } => {
            out.extend_from_slice(&[6]);
            out.extend_from_slice(&owner.0.0);
        }
        NameCell::Expansion { call } => {
            out.extend_from_slice(&[7]);
            out.extend_from_slice(&call.0.0);
        }
        NameCell::Whole { krate, section } => {
            let sec = match section {
                Section::Names => 1u8,
                Section::Items => 2u8,
                Section::Expansions => 3u8,
            };
            out.extend_from_slice(&[8]);
            out.extend_from_slice(&krate);
            out.extend_from_slice(&[sec]);
        }
        NameCell::MemberOf { member } => {
            out.extend_from_slice(&[9]);
            out.extend_from_slice(&member.0.0);
        }
        NameCell::VariantOf { variant } => {
            out.extend_from_slice(&[10]);
            out.extend_from_slice(&variant.0.0);
        }
        NameCell::Beginning { first } => {
            out.extend_from_slice(&[11]);
            out.extend_from_slice(&first);
        }
        NameCell::Lang { krate } => {
            out.extend_from_slice(&[12]);
            out.extend_from_slice(&krate);
        }
        NameCell::Incoherent { krate } => {
            out.extend_from_slice(&[13]);
            out.extend_from_slice(&krate);
        }
        NameCell::Textual { module } => {
            out.extend_from_slice(&[14]);
            out.extend_from_slice(&module.0.0);
        }
        NameCell::InternalSymbols { krate } => {
            out.extend_from_slice(&[15]);
            out.extend_from_slice(&krate);
        }
        NameCell::Links { krate } => {
            out.extend_from_slice(&[16]);
            out.extend_from_slice(&krate);
        }
        NameCell::ImplRows { krate } => {
            out.extend_from_slice(&[17]);
            out.extend_from_slice(&krate);
        }
        NameCell::Files { krate } => {
            out.extend_from_slice(&[18]);
            out.extend_from_slice(&krate);
        }
        NameCell::Extensions { krate } => {
            out.extend_from_slice(&[19]);
            out.extend_from_slice(&krate);
        }
        NameCell::CfgAtoms { krate } => {
            out.extend_from_slice(&[20]);
            out.extend_from_slice(&krate);
        }
        NameCell::Exports { krate } => {
            out.extend_from_slice(&[21]);
            out.extend_from_slice(&krate);
        }
    }
}

fn decode_name_cell(r: &mut BsfReader<'_>) -> Result<NameCell, StretchFrontError> {
    use blaze_scope::cell_key::CellKey;
    use blaze_scope::names_cells::Section;
    match r.take_u8()? {
        1 => Ok(NameCell::Binding { module: r.take_item_key()?, name: CellKey(r.take_array::<16>()?) }),
        2 => Ok(NameCell::Module { module: r.take_item_key()? }),
        3 => Ok(NameCell::Root { krate: r.take_array::<8>()? }),
        4 => Ok(NameCell::Variants { owner: r.take_item_key()? }),
        5 => Ok(NameCell::Item { key: r.take_item_key()? }),
        6 => Ok(NameCell::Members { owner: r.take_item_key()? }),
        7 => Ok(NameCell::Expansion { call: r.take_item_key()? }),
        8 => {
            let krate = r.take_array::<8>()?;
            let section = match r.take_u8()? {
                1 => Section::Names,
                2 => Section::Items,
                3 => Section::Expansions,
                tag => return Err(StretchFrontError::SectionTag { tag }),
            };
            Ok(NameCell::Whole { krate, section })
        }
        9 => Ok(NameCell::MemberOf { member: r.take_item_key()? }),
        10 => Ok(NameCell::VariantOf { variant: r.take_item_key()? }),
        11 => Ok(NameCell::Beginning { first: r.take_array::<16>()? }),
        12 => Ok(NameCell::Lang { krate: r.take_array::<8>()? }),
        13 => Ok(NameCell::Incoherent { krate: r.take_array::<8>()? }),
        14 => Ok(NameCell::Textual { module: r.take_item_key()? }),
        15 => Ok(NameCell::InternalSymbols { krate: r.take_array::<8>()? }),
        16 => Ok(NameCell::Links { krate: r.take_array::<8>()? }),
        17 => Ok(NameCell::ImplRows { krate: r.take_array::<8>()? }),
        18 => Ok(NameCell::Files { krate: r.take_array::<8>()? }),
        19 => Ok(NameCell::Extensions { krate: r.take_array::<8>()? }),
        20 => Ok(NameCell::CfgAtoms { krate: r.take_array::<8>()? }),
        21 => Ok(NameCell::Exports { krate: r.take_array::<8>()? }),
        tag => Err(StretchFrontError::NameCellTag { tag }),
    }
}

fn encode_table_read(read: TableRead, out: &mut impl blaze_format::WriteBuffer) {
    match read {
        TableRead::Names(cell) => {
            out.extend_from_slice(&[0]);
            encode_name_cell(cell, out);
        }
        TableRead::Signature { key } => {
            out.extend_from_slice(&[1]);
            out.extend_from_slice(&key.0.0);
        }
        TableRead::Text { key } => {
            out.extend_from_slice(&[2]);
            out.extend_from_slice(&key.0.0);
        }
        TableRead::Head { item, part } => {
            out.extend_from_slice(&[3]);
            out.extend_from_slice(&item);
            out.extend_from_slice(&[part]);
        }
        TableRead::Impls { krate, bucket } => {
            out.extend_from_slice(&[4]);
            out.extend_from_slice(&krate);
            out.extend_from_slice(&bucket);
        }
        TableRead::File { krate, file } => {
            out.extend_from_slice(&[5]);
            out.extend_from_slice(&krate);
            out.extend_from_slice(&file.to_le_bytes());
        }
    }
}

fn decode_table_read(r: &mut BsfReader<'_>) -> Result<TableRead, StretchFrontError> {
    match r.take_u8()? {
        0 => Ok(TableRead::Names(decode_name_cell(r)?)),
        1 => Ok(TableRead::Signature { key: r.take_item_key()? }),
        2 => Ok(TableRead::Text { key: r.take_item_key()? }),
        3 => Ok(TableRead::Head { item: r.take_array::<16>()?, part: r.take_u8()? }),
        4 => Ok(TableRead::Impls { krate: r.take_array::<16>()?, bucket: r.take_array::<16>()? }),
        5 => Ok(TableRead::File { krate: r.take_array::<8>()?, file: r.take_u32()? }),
        tag => Err(StretchFrontError::ReadTag { tag }),
    }
}

/// Minimal `NamesSource` adapter used solely to hydrate [`super::super::index::IndexIn`] from
/// validated `BSF1` `(name, key)` entries without modifying `front2/index.rs`.
#[derive(Clone, Copy)]
struct DecodeLangSource<'n> {
    first_crate: Option<usize>,
    langs: &'n [(&'n str, ItemKey)],
}

impl<'n> NamesSource<'n> for DecodeLangSource<'n> {
    fn solved(self) -> Option<&'n blaze_scope::resolve::Names<'n>> { None }
    fn head_lowerings(self) -> Option<&'n super::super::heads::HeadLowerings> { None }
    fn gap(self, _question: &'static str, _key: Option<ItemKey>) {}
    fn crate_count(self) -> usize { 0 }
    fn crate_of(self, _key: ItemKey) -> Option<usize> { None }
    fn crate_key(self, _krate: usize) -> Option<blaze_id::CrateItemKey> { None }
    fn root_module(self, _krate: usize) -> Option<ItemKey> { None }
    fn edition_of(self, _krate: usize) -> Option<blaze_surface::Edition> { None }
    fn cfg_atoms(self, _krate: usize) -> Option<&'n [(&'n str, Option<&'n str>)]> { None }
    fn proc_macro(self, _krate: usize) -> Option<bool> { Some(false) }
    fn std_is(self, _krate: usize) -> Option<blaze_unit_graph::StdIs> { None }
    fn root_attrs(self, _krate: usize) -> Option<blaze_scope::graph::RootAttrs> { None }
    fn has_feature(self, _krate: usize, _name: &str) -> Option<bool> { None }
    fn linked<'a>(self, _roots: &[usize], _alloc: Alloc<'a>) -> Option<Result<super::super::linked::Linked<'a>, super::super::linked::RootsError>> { None }
    fn sysroot_std(self) -> Option<Option<usize>> { None }
    fn may_write_incoherent(self, _krate: usize) -> Option<bool> { None }
    fn walk(self, module: ItemKey, _ns: blaze_surface::Namespace, _written: blaze_scope::names::Written<'_, &str>) -> Result<blaze_scope::names::Resolved, blaze_scope::names::PathError> {
        Err(blaze_scope::names::PathError { module, at: 0, why: blaze_scope::names::Why::NotRead { module, layer: blaze_scope::names::Unheld::Step } })
    }
    fn written_module(self, module: ItemKey, _n: u8) -> Result<ItemKey, blaze_scope::names::PathError> {
        Err(blaze_scope::names::PathError { module, at: 0, why: blaze_scope::names::Why::NotRead { module, layer: blaze_scope::names::Unheld::Step } })
    }
    fn traits_in_scope<'b>(self, module: ItemKey, _alloc: Alloc<'b>) -> Result<impl core::ops::Deref<Target = [ItemKey]>, blaze_scope::names::PathError> {
        Err::<&'static [ItemKey], _>(blaze_scope::names::PathError { module, at: 0, why: blaze_scope::names::Why::NotRead { module, layer: blaze_scope::names::Unheld::Step } })
    }
    fn traits_exported_for<'b>(self, target: ItemKey, caller: ItemKey, _alloc: Alloc<'b>) -> Result<blaze_scope::GuardedVec<'b, ItemKey>, blaze_scope::names::PathError> {
        Err(blaze_scope::names::PathError { module: caller, at: 0, why: blaze_scope::names::Why::NotRead { module: target, layer: blaze_scope::names::Unheld::Step } })
    }
    fn variants(self, _owner: ItemKey) -> Option<super::super::source::VariantRows<'n>> { None }
    fn variant_of(self, _variant: ItemKey) -> Option<(ItemKey, u32)> { None }
    fn has_text(self, _key: ItemKey) -> bool { false }
    fn text_of(self, _key: ItemKey) -> Option<blaze_scope::task::ItemText<'n>> { None }
    fn name_of(self, _key: ItemKey) -> Option<&'n str> { None }
    fn home_of(self, _key: ItemKey) -> Option<ItemKey> { None }
    fn place_of(self, _key: ItemKey) -> Option<blaze_scope::resolve::Place> { None }
    fn item_start(self, _key: ItemKey) -> Option<(blaze_scope::resolve::At, u32)> { None }
    fn file_paths(self, _krate: usize, _file: u32) -> Option<super::super::source::FilePaths<'n>> { None }
    fn file_text(self, _krate: usize, _file: u32) -> Option<&'n str> { None }
    fn call_origin(self, _krate: usize, call: ItemKey) -> Result<super::super::expansion_origin::CallOrigin<'n>, super::super::expansion_origin::Unmapped> {
        Err(super::super::expansion_origin::Unmapped::NotServed { call })
    }
    fn member_beginning(self, _krate: usize, _item: blaze_typeck::ItemKey) -> Result<Option<ItemKey>, crate::seam::PositionGap> { Ok(None) }
    fn enclosing_keys(self, _krate: usize, _visit: impl FnMut(ItemKey) -> Result<(), crate::seam::PositionGap>) -> Result<(), crate::seam::PositionGap> { Ok(()) }
    fn expansion_text(self, _krate: usize, _call: ItemKey) -> Option<&'n str> { None }
    fn text_marks(self, _krate: usize, _call: ItemKey) -> Result<Option<blaze_scope::crate_roots::TextMarks<'n>>, super::super::item_site::MarksLost> { Ok(None) }
    fn extern_abi(self, _key: ItemKey) -> Option<Option<&'n str>> { None }
    fn is_wasm_import(self, _key: ItemKey) -> Option<bool> { None }
    fn attr_value(self, _key: ItemKey, _attr: &'static str) -> Option<Option<blaze_scope::attr_values::RowValue<'n>>> { None }
    fn in_sans_io_scope(self, _key: ItemKey, _module: ItemKey) -> bool { false }
    fn kind_of_item(self, _key: ItemKey) -> Option<ItemKind> { None }
    fn detail_of(self, _key: ItemKey) -> Option<blaze_surface::ItemDetail> { None }
    fn is_ctor(self, _key: ItemKey) -> bool { false }
    fn each_member(self, _owner: ItemKey, _each: &mut dyn FnMut(super::super::source::MemberOf<'n>)) -> bool { false }
    fn member_owner(self, _member: ItemKey) -> Option<(ItemKey, &'n str)> { None }
    fn each_impl(self, _krate: usize, _each: &mut dyn FnMut(super::super::index::ImplAt<'n>)) {}
    fn each_impl_row(self, _krate: usize, _each: &mut dyn FnMut(blaze_scope::items_record::ImplRow<'n>)) -> bool { false }
    fn impl_with_header(self, _krate: usize, _key: ItemKey, _module: ItemKey) -> Option<super::super::index::ImplAt<'n>> { None }
    fn each_lang(self, krate: usize, each: &mut dyn FnMut(&'n str, ItemKey)) {
        if self.first_crate == Some(krate) {
            for &(name, key) in self.langs {
                each(name, key);
            }
        }
    }
    fn macro_body_of(self, module: ItemKey, _written: blaze_scope::names::Written<'_, &str>) -> Result<Option<blaze_scope::task::MacroBody<'n>>, blaze_scope::names::PathError> {
        Err(blaze_scope::names::PathError { module, at: 0, why: blaze_scope::names::Why::NotRead { module, layer: blaze_scope::names::Unheld::Step } })
    }
    fn macro_at(self, module: ItemKey, _written: blaze_scope::names::Written<'_, &str>) -> Result<super::super::source::MacroAt<'n>, blaze_scope::names::PathError> {
        Err(blaze_scope::names::PathError { module, at: 0, why: blaze_scope::names::Why::NotRead { module, layer: blaze_scope::names::Unheld::Step } })
    }
    fn module_path(self, _module: ItemKey) -> Option<&'n str> { None }
    fn failed_call<'b>(self, _call: ItemKey, _bump: blaze_own::Bump<'b>) -> Option<blaze_scope::names_record::FailedRow<'b>>
    where
        'n: 'b,
    {
        None
    }
    fn each_item(self, _krate: usize, _each: &mut dyn FnMut(ItemKey, ItemKey)) -> bool { false }
    fn each_export_candidate(self, _krate: usize, _alloc: Alloc<'_>, _each: &mut dyn FnMut(ItemKey, Option<&'n str>, bool, bool)) -> bool { false }
    fn block_binding(self, _module: ItemKey, _ns: blaze_surface::Namespace, _name: &str) -> Option<Option<blaze_surface::Binding>> { None }
    fn binds(self, _module: ItemKey, _ns: blaze_surface::Namespace, _name: &'n str) -> bool { false }
    fn key_beginning(self, _first: [u8; 16]) -> Option<ItemKey> { None }
    fn declared_lifetimes(self, _key: ItemKey) -> Option<u32> { None }
    fn assoc_lifetimes(self, _trait_: ItemKey, _name: blaze_typeck::Name) -> Option<u32> { None }
}

/// Thread-safe, group-scoped lang-item [`Index`] and receiver
/// [`super::super::receiver::Pointers`] built once per member group alongside the exact
/// `TableRead`s their construction performed, replayed into each body's recorder so read lists
/// remain identical (rule 21).
pub struct StretchFront {
    index: super::super::index::IndexIn,
    /// Canonical sorted `(name, key)` lang entries matching `index`, kept so `encode` writes
    /// deterministic `BSF1` bytes independent of hash-map iteration order (rule 25).
    langs: SharedVec<(blaze_own::String<SharedAlloc<'static>>, ItemKey)>,
    pointers: super::super::receiver::Pointers,
    reads: SharedVec<TableRead>,
}

impl StretchFront {
    pub fn new(tables: Tables<'_, '_>, scratch: Alloc<'_>, alloc: blaze_own::SharedAlloc<'static>) -> Result<Self, TaskError> {
        let mut recorder = Recorder::new(RecorderOpts { alloc: scratch });
        let view = tables.reading_into(&recorder);
        let lang_crates = view.lang_crates();
        let index = super::super::index::IndexIn::from_source_in(view, lang_crates, alloc).map_err(TaskError::Lang)?;
        view.records().name_lang_crates(lang_crates);
        // The borrowed view ends in this block: an `Index<'n>`'s drop glue reaches its
        // `Alloc<'n>` (IndexOwned's tables; Vec's `Drop` takes no `#[may_dangle]` allocator), so
        // a view still in scope where `index` moves into `Self` is a move while borrowed (E0505).
        let (pointers, lang_count) = {
            let borrowed = index.borrow();
            (super::super::receiver::Pointers::find(&borrowed, crate::resolve::Paths { names: view }), borrowed.lang_count())
        };
        let (recorded, _) = recorder.take_item().map_err(TaskError::Full)?;
        let mut reads = SharedVec::from_slice_in(&recorded, alloc);
        reads.sort_unstable();
        let mut langs = SharedVec::with_capacity_in(lang_count, alloc);
        for &krate in lang_crates {
            if tables.records().proc_macro(krate) == Some(true) {
                continue;
            }
            tables.records().each_lang(krate, &mut |name, key| {
                langs.push_in((blaze_own::String::from_str_in(name, alloc), key));
            });
        }
        langs.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()).then_with(|| a.1.cmp(&b.1)));
        // IndexIn already rejected equal names with distinct keys.
        langs.dedup_with(drop);
        Ok(Self { index, langs, pointers, reads })
    }

    /// Encodes `self` into the deterministic `BSF1` binary layout (rule 25):
    /// `BSF1 | scope_len u32 | scope [u32] | langs_len u32 | langs [(len u32, utf8, key 32)] |
    ///  pointers (boxed, rc, arc, pin) | reads_len u32 | reads [TableRead]`.
    pub fn encode<A: core::alloc::Allocator>(&self, out: &mut blaze_own::Vec<u8, A>) -> Result<(), StretchFrontError> {
        self.encode_into(out)
    }

    fn encode_into(&self, out: &mut impl blaze_format::WriteBuffer) -> Result<(), StretchFrontError> {
        let index = self.index.borrow();
        let scope = index.scope();
        let scope_len = u32::try_from(scope.len()).map_err(|_| StretchFrontError::CountOverflow { what: "scope", count: scope.len() })?;
        let langs_len = u32::try_from(self.langs.len()).map_err(|_| StretchFrontError::CountOverflow { what: "langs", count: self.langs.len() })?;
        let reads_len = u32::try_from(self.reads.len()).map_err(|_| StretchFrontError::CountOverflow { what: "reads", count: self.reads.len() })?;
        if scope.is_empty() && !self.langs.is_empty() {
            return Err(StretchFrontError::ScopeEmptyWithLangs { langs: langs_len });
        }
        out.extend_from_slice(STRETCH_FRONT_MAGIC);
        out.extend_from_slice(&scope_len.to_le_bytes());
        for &krate in scope {
            let idx = u32::try_from(krate).map_err(|_| StretchFrontError::IndexOverflow { value: krate })?;
            out.extend_from_slice(&idx.to_le_bytes());
        }
        out.extend_from_slice(&langs_len.to_le_bytes());
        for (name, key) in self.langs.iter() {
            let name_bytes = name.as_bytes();
            let name_len = u32::try_from(name_bytes.len()).map_err(|_| StretchFrontError::CountOverflow { what: "lang name", count: name_bytes.len() })?;
            out.extend_from_slice(&name_len.to_le_bytes());
            out.extend_from_slice(name_bytes);
            out.extend_from_slice(&key.0.0);
        }
        encode_pointer(self.pointers.boxed, out)?;
        encode_pointer(self.pointers.rc, out)?;
        encode_pointer(self.pointers.arc, out)?;
        encode_pointer(self.pointers.pin, out)?;
        out.extend_from_slice(&reads_len.to_le_bytes());
        for &read in self.reads.iter() {
            encode_table_read(read, out);
        }
        Ok(())
    }

    /// Decodes a `BSF1` record into [`StretchFront`] allocated in `alloc`, validating magic,
    /// bounds, UTF-8, strict canonical ordering, and zero trailing bytes once (rule 3, rule 74).
    pub fn decode(bytes: &[u8], alloc: blaze_own::SharedAlloc<'static>) -> Result<Self, StretchFrontError> {
        let mut r = BsfReader::new(bytes);
        let magic = r.take_array::<4>()?;
        if &magic != STRETCH_FRONT_MAGIC {
            return Err(StretchFrontError::Magic { found: magic });
        }
        let scope_len_u32 = r.take_u32()?;
        let scope_len = usize::try_from(scope_len_u32).map_err(|_| StretchFrontError::CountOverflow { what: "scope", count: usize::MAX })?;
        if scope_len > r.remaining() / 4 {
            return Err(StretchFrontError::Short { need: scope_len.saturating_mul(4), left: r.remaining() });
        }
        let mut scope = SharedVec::with_capacity_in(scope_len, alloc);
        let mut prev_scope: Option<usize> = None;
        for at in 0..scope_len {
            let raw = r.take_u32()?;
            let krate = usize::try_from(raw).map_err(|_| StretchFrontError::CountOverflow { what: "scope index", count: usize::MAX })?;
            if prev_scope.is_some_and(|prev| krate <= prev) {
                return Err(StretchFrontError::UnsortedScope { at });
            }
            prev_scope = Some(krate);
            scope.push_in(krate);
        }
        let langs_len_u32 = r.take_u32()?;
        if scope.is_empty() && langs_len_u32 > 0 {
            return Err(StretchFrontError::ScopeEmptyWithLangs { langs: langs_len_u32 });
        }
        let langs_len = usize::try_from(langs_len_u32).map_err(|_| StretchFrontError::CountOverflow { what: "langs", count: usize::MAX })?;
        if langs_len > r.remaining() / 36 {
            return Err(StretchFrontError::Short { need: langs_len.saturating_mul(36), left: r.remaining() });
        }
        let mut borrowed_langs: SharedVec<(&str, ItemKey)> = SharedVec::with_capacity_in(langs_len, alloc);
        let mut prev_lang: Option<&str> = None;
        for at in 0..langs_len {
            let name_len_u32 = r.take_u32()?;
            let name_len = usize::try_from(name_len_u32).map_err(|_| StretchFrontError::CountOverflow { what: "lang name", count: usize::MAX })?;
            let raw_name = r.take(name_len)?;
            let name = core::str::from_utf8(raw_name).map_err(|_| StretchFrontError::InvalidUtf8 { at })?;
            if prev_lang.is_some_and(|prev| name <= prev) {
                return Err(StretchFrontError::UnsortedLangs { at });
            }
            prev_lang = Some(name);
            let key = r.take_item_key()?;
            borrowed_langs.push_in((name, key));
        }
        let pointers = super::super::receiver::Pointers {
            boxed: decode_pointer(&mut r)?,
            rc: decode_pointer(&mut r)?,
            arc: decode_pointer(&mut r)?,
            pin: decode_pointer(&mut r)?,
        };
        let reads_len_u32 = r.take_u32()?;
        let reads_len = usize::try_from(reads_len_u32).map_err(|_| StretchFrontError::TooManyReads { count: reads_len_u32 })?;
        if reads_len > super::recorder::MOST_READS {
            return Err(StretchFrontError::TooManyReads { count: reads_len_u32 });
        }
        if reads_len > r.remaining() / 10 {
            return Err(StretchFrontError::Short { need: reads_len.saturating_mul(10), left: r.remaining() });
        }
        let mut reads = SharedVec::with_capacity_in(reads_len, alloc);
        let mut prev_read: Option<TableRead> = None;
        for at in 0..reads_len {
            let read = decode_table_read(&mut r)?;
            if prev_read.is_some_and(|prev| read <= prev) {
                return Err(StretchFrontError::UnsortedReads { at });
            }
            prev_read = Some(read);
            reads.push_in(read);
        }
        if r.remaining() != 0 {
            return Err(StretchFrontError::Trailing { extra: r.remaining() });
        }
        let source = DecodeLangSource { first_crate: scope.first().copied(), langs: borrowed_langs.as_slice() };
        let index = super::super::index::IndexIn::from_source_in(source, scope.as_slice(), alloc).map_err(|_| StretchFrontError::LangConflict)?;
        let mut langs = SharedVec::with_capacity_in(borrowed_langs.len(), alloc);
        for &(name, key) in borrowed_langs.iter() {
            langs.push_in((blaze_own::String::from_str_in(name, alloc), key));
        }
        Ok(Self { index, langs, pointers, reads })
    }

    /// Borrows the shared lang-item index with zero heap allocation.
    pub fn borrow_index<'n>(&'n self) -> Index<'n> {
        self.index.borrow()
    }

    /// The pre-resolved receiver pointer types (`Box`, `Rc`, `Arc`, `Pin`, `NonNull`, ...).
    pub fn pointers(&self) -> super::super::receiver::Pointers {
        self.pointers
    }

    /// The exact table reads performed while building [`Self`], to replay into a recorder.
    pub fn reads(&self) -> &[TableRead] {
        &self.reads
    }

    /// The canonical sorted `(name, key)` lang entries held by [`Self`].
    pub fn langs(&self) -> &[(blaze_own::String<blaze_own::SharedAlloc<'static>>, ItemKey)] {
        &self.langs
    }
}

/// Configuration for [`StretchStore::new`].
pub struct StretchStoreOpts {
    /// Virtual address-space reservation for the stretch heads frame (e.g. `512 MiB`).
    pub reserve: usize,
    /// Soft live-byte cap on `heads_frame.used()` past which the stretch store rolls over
    /// (drops `Store` + `Keys`, resets `heads_frame`, and trims to `keep`) between bodies.
    pub cap: usize,
    /// Committed bytes retained in `heads_frame` after a rollover trim.
    pub keep: usize,
    /// Allocator for the pinned `Box<blaze_mem::Frame>` and reusable slot header (once per stretch).
    pub alloc: Alloc<'static>,
}

struct StretchStoreInner<'n> {
    store: super::super::heads::Store<'n>,
    keys: Keys,
    facts: blaze_typeck::infer::FactCache<'static>,
    facts_crate: Option<usize>,
    bucket_index: Option<super::super::buckets::BucketIndex>,
    heads_alloc: Alloc<'static>,
}

struct StretchStoreSlot<'n> {
    inner: Option<StretchStoreInner<'n>>,
}

/// Stretch-scoped reusable [`super::super::heads::Store`] and [`Keys`] across consecutive
/// same-group bodies checked over frozen heads (`frame.heads.is_some()`).
///
/// Field order is load-bearing for `Drop`: `slot` drops FIRST (dropping `Store` and `Keys` while
/// `heads_frame` and its embedded `Erased` allocator handle are still alive), and `heads_frame`
/// drops SECOND (unmapping the virtual memory). `heads_frame` is boxed so moving [`StretchStore`]
/// never invalidates the `Erased<&Frame>` handle placed inside `heads_frame`.
pub struct StretchStore<'n> {
    slot: blaze_own::Box<StretchStoreSlot<'n>, Alloc<'static>>,
    heads_frame: blaze_own::Box<blaze_mem::Frame, Alloc<'static>>,
    cap: usize,
    keep: usize,
    rollovers: u64,
}

impl<'n> StretchStore<'n> {
    /// Reserves a dedicated heads frame for reusing imported frozen heads across bodies of one
    /// stretch without allocating into `BODIES_FRAME` or leaking across stretches.
    pub fn new(opts: StretchStoreOpts) -> Result<StretchStore<'n>, blaze_mem::MemError> {
        let frame = blaze_mem::Frame::with_reserve(opts.reserve, blaze_mem::Tag::Infer)?;
        Ok(StretchStore {
            slot: blaze_own::Box::new_in(StretchStoreSlot { inner: None }, opts.alloc),
            heads_frame: blaze_own::Box::new_in(frame, opts.alloc),
            cap: opts.cap,
            keep: opts.keep,
            rollovers: 0,
        })
    }

    /// Bytes currently committed in the stretch heads frame.
    pub fn committed(&self) -> usize {
        self.heads_frame.committed()
    }

    /// Bytes currently live in the stretch heads frame.
    pub fn used(&self) -> usize {
        self.heads_frame.used()
    }

    /// Total virtual reservation of the stretch heads frame.
    pub fn reserved(&self) -> usize {
        self.heads_frame.reserved()
    }

    /// Takes any recorded exhaustion of the stretch heads frame, returning `(used, reserved)`.
    pub fn take_exhaustion(&self) -> Option<(usize, usize)> {
        self.heads_frame.take_refusal().map(|full| (full.used, self.heads_frame.reserved()))
    }

    /// Number of times this stretch store rolled over (due to taint or exceeding `cap`).
    pub fn rollovers(&self) -> u64 {
        self.rollovers
    }

    fn reset_frame(&mut self) {
        // Drop `Store` and `Keys` BEFORE resetting `heads_frame` so every persistent table drops
        // while `heads_frame` and its embedded `Erased` handle are still live.
        drop(self.slot.inner.take());
        self.heads_frame.reset();
        if self.heads_frame.committed() > self.keep {
            self.heads_frame.trim(self.keep);
        }
    }

    #[inline(never)]
    fn take_or_init(
        &mut self,
        sized: Option<ItemKey>,
        pointers: super::super::receiver::Pointers,
        body_frame: &'n blaze_mem::Frame,
    ) -> StretchStoreInner<'n> {
        if let Some(inner) = self.slot.inner.take() {
            return inner;
        }
        if self.heads_frame.used() > 0 {
            self.heads_frame.reset();
            if self.heads_frame.committed() > self.keep {
                self.heads_frame.trim(self.keep);
            }
        }
        let frame_ref: &blaze_mem::Frame = &self.heads_frame;
        let erased: &blaze_own::Erased<&blaze_mem::Frame> = frame_ref.alloc(blaze_own::Erased::new(frame_ref));
        // SAFETY: `self.heads_frame` is boxed at a pinned heap address, `erased` lives inside
        // `self.heads_frame`, `self.slot` drops before `self.heads_frame`, and any taken
        // `StretchStoreInner` is returned or dropped before `reset_frame()` or `Drop` runs via
        // `BodyWorldGuard`.
        let heads_alloc = unsafe { body_world_alloc(erased.handle()) };
        let mut store = super::super::heads::Store::new(sized, body_frame, heads_alloc);
        store.pointers = pointers;
        let keys = Keys::new_in(heads_alloc);
        let facts = blaze_typeck::infer::FactCache::new_in(heads_alloc);
        StretchStoreInner { store, keys, facts, facts_crate: None, bucket_index: None, heads_alloc }
    }

    #[inline(never)]
    fn put_back(&mut self, inner: StretchStoreInner<'n>, status: super::super::heads::ReuseStatus) {
        if status == super::super::heads::ReuseStatus::Clean && self.heads_frame.used() <= self.cap {
            self.slot.inner = Some(inner);
        } else {
            drop(inner);
            self.rollovers = self.rollovers.saturating_add(1);
            self.reset_frame();
        }
    }
}

/// The ask a failed cell belonged to. At import time the checker may have made several
/// distinct asks about the opaque, or none at all. The rows are sorted by fact kind.
#[derive(Debug)]
pub enum CellAsk {
    Fact(FactKind),
    SeedBeforeFact,
    Several { first: FactKind, another: FactKind },
    SeedWithoutReads(ReadsError),
}

impl CellAsk {
    fn during_seed(verdict: &BodyVerdict<'_>, key: blaze_typeck::ItemKey) -> Self {
        let facts = match &verdict.facts {
            Ok(facts) => facts,
            Err(why) => return Self::SeedWithoutReads(*why),
        };
        let mut kinds = facts.rows.iter().filter(|row| row.fact.key == key.0).map(|row| row.fact.kind);
        let Some(first) = kinds.next() else { return Self::SeedBeforeFact };
        match kinds.find(|&kind| kind != first) {
            Some(another) => Self::Several { first, another },
            None => Self::Fact(first),
        }
    }
}

/// Why a body task gave no result: each a fault of the plan or the engine, never of the body
/// (a body's own failure is a [`Done`] with `failed`).
#[derive(Debug)]
pub enum TaskError {
    /// The optional differential check produced two distinct answers for one body.
    #[cfg(feature = "asks-oracle")]
    Oracle(std::string::String),
    /// A head the body needed could not be filed from the request's frozen heads.
    Seed { body: Name, error: SeedError },
    /// No head cell holds the fact of checker key `key`, an item of a kind with a head
    /// (by_origin.rs [`FactHolder::Head`]; head.rs `fact_cell`): `shown` names it by its path
    /// (rule 19).
    Cell { key: blaze_typeck::ItemKey, ask: CellAsk, holder: blaze_typeck::ItemKey, shown: FactDefinition, error: FreezeError },
    /// The task's name is not a body's (`Kind::BodyCheck` of a fn, `const` or `static` item,
    /// or a fn or `const` member).
    NotABody { name: Name },
    /// Two lang items under one name in the lang crates.
    Lang(LangTwice),
    /// The body's read list could not be made into facts.
    Facts(ReadsError),
    /// The body read more than the recorder holds.
    Full(ReadsFull),
    /// A read names a crate the view does not hold.
    NoCrate { prefix: [u8; 8] },
    /// [`Make`] refused a cell.
    Make(MakeRefused),
    /// Writing the result's bytes failed (its allocator).
    Write,
    /// The body's board for the one ask (front2 asks.rs `AsksMet::Once`) could not be made.
    Asks { body: Name, why: blaze_core::claim_table::ClaimError },
    /// The body's clean check could not be written as its checked record (blaze-typeck
    /// checked_record.rs, D163 R1): never a body left without one quietly (rule 3).
    Typed { body: Name, why: blaze_typeck::checked_record::CheckedRecordError },
}

/// Maps a raw table question to the engine cell grain used by its caller's scope.
pub trait ReadKeyer {
    fn key(&self, tables: Tables<'_, '_>, read: TableRead) -> Result<Option<PlacedCell>, TaskError>;

    /// Only certify a cell if its identity and slot are fixed for the entire stretch.
    /// A slot may cover multiple raw questions, but must always denote the same cell.
    fn coarse_key(&self, _read: TableRead) -> Option<CoarseRead> { None }

    /// Module-wide policies can skip deriving a name key. The default asks about
    /// the exact binding so a policy can also certify individual names.
    fn coarse_binding(&self, module: ItemKey, ns: blaze_surface::Namespace, name: &str) -> Option<CoarseRead> {
        let name = blaze_scope::cell_key::cell_key(ns, name);
        self.coarse_key(TableRead::Names(NameCell::Binding { module, name }))
    }

    /// Placement cached across bodies. Keyers adapting to reads in an entry must
    /// override this to exclude that state from the stretch's cached batches.
    fn bulk_key(&self, tables: Tables<'_, '_>, read: TableRead) -> Result<Option<PlacedCell>, TaskError> {
        self.key(tables, read)
    }

    /// The source facets and head parts have their own, injective identities and cannot
    /// alias another kind. Such a caller can leave placement of these reads to its row.
    fn keeps_item_keys(&self) -> bool { false }
}

/// BucketIndex uses the same placement interface for its policy probe and its
/// cached batches. Route both through the stretch's immutable placement policy.
struct BulkKeyer<'k>(&'k dyn ReadKeyer);

impl ReadKeyer for BulkKeyer<'_> {
    fn key(&self, tables: Tables<'_, '_>, read: TableRead) -> Result<Option<PlacedCell>, TaskError> {
        self.0.bulk_key(tables, read)
    }
}

struct ObservedReads<'r, 'a, 't, 'n, 'k> {
    recorder: &'r Recorder<'a>,
    tables: Tables<'t, 'n>,
    keyer: Option<&'k dyn ReadKeyer>,
    item_keyer: Option<&'k dyn ReadKeyer>,
    error: RefCell<Option<TaskError>>,
    alloc: Alloc<'a>,
}

impl<'r, 'a, 't, 'n, 'k> ObservedReads<'r, 'a, 't, 'n, 'k> {
    fn new(
        recorder: &'r Recorder<'a>,
        tables: Tables<'t, 'n>,
        keyer: Option<&'k dyn ReadKeyer>,
        item_keyer: Option<&'k dyn ReadKeyer>,
        alloc: Alloc<'a>,
    ) -> Self {
        Self {
            recorder,
            tables,
            keyer,
            item_keyer,
            error: RefCell::new(None),
            alloc,
        }
    }

    #[inline]
    fn keyer_for(&self, read: TableRead) -> Option<&'k dyn ReadKeyer> {
        match read {
            TableRead::Head { .. } | TableRead::Signature { .. } | TableRead::Text { .. } | TableRead::File { .. } => self.item_keyer,
            TableRead::Names(_) | TableRead::Impls { .. } => self.keyer,
        }
    }

    #[inline]
    fn record_unfiltered(&self, read: TableRead) {
        let Some(keyer) = self.keyer_for(read) else {
            self.recorder.read(read);
            return;
        };
        if let Err(error) = self.recorder.read_mapped(read, || keyer.key(self.tables, read)) {
            self.error.borrow_mut().get_or_insert(error);
        }
    }

    /// A filter hit already accounted for this exact raw question. Do not
    /// duplicate its key in the placement memo. Muted and failed offers never
    /// populate the filter, and clearing Blooms evicts their contributing keys.
    #[inline]
    fn record_filtered<K: Copy + Eq + core::hash::Hash, const N: usize>(
        &self,
        read: TableRead,
        filter: &super::recorder::SeenFilter<'a, K, N>,
        key: K,
        slot: usize,
    ) {
        if filter.contains(key, slot) {
            return;
        }
        if let Some(keyer) = self.keyer_for(read) {
            if let Err(error) = self.recorder.read_filtered(read, || keyer.key(self.tables, read)) {
                self.error.borrow_mut().get_or_insert(error);
                return;
            }
        } else {
            self.recorder.read(read);
        }
        if !self.recorder.in_repeat_ask() {
            filter.insert(key, slot, self.alloc);
        }
    }

    #[inline]
    fn key_slot(key: ItemKey) -> usize {
        let [.., high, low] = key.0.0;
        usize::from(low) ^ (usize::from(high) << 4)
    }
}

impl ReadSink for ObservedReads<'_, '_, '_, '_, '_> {
    fn read(&self, read: TableRead) {
        if self.recorder.has_plant_drop() {
            self.record_unfiltered(read);
            return;
        }
        if let Some(coarse) = self.keyer.and_then(|keyer| keyer.coarse_key(read)) {
            self.recorder.read_coarse(read, coarse);
            return;
        }
        let filters = || self.recorder.filters();
        match read {
            TableRead::Names(NameCell::Item { key }) => self.record_filtered(read, &filters().item, key, Self::key_slot(key)),
            TableRead::Impls { krate, bucket } => {
                let [.., last] = krate;
                let [first, ..] = bucket;
                self.record_filtered(read, &filters().impls, (krate, bucket), usize::from(last ^ first));
            }
            TableRead::Names(NameCell::Root { krate }) => {
                let [.., last] = krate;
                self.record_filtered(read, &filters().root, krate, usize::from(last));
            }
            TableRead::Names(NameCell::Module { module }) => self.record_filtered(read, &filters().module, module, Self::key_slot(module)),
            TableRead::Names(NameCell::Textual { module }) => self.record_filtered(read, &filters().textual, module, Self::key_slot(module)),
            TableRead::Names(NameCell::Members { owner }) => self.record_filtered(read, &filters().members, owner, Self::key_slot(owner)),
            TableRead::Names(NameCell::MemberOf { member }) => self.record_filtered(read, &filters().member_of, member, Self::key_slot(member)),
            TableRead::Names(NameCell::Variants { owner }) => self.record_filtered(read, &filters().variants, owner, Self::key_slot(owner)),
            TableRead::Head { item, part: 0 } => {
                let [.., last] = item;
                self.record_filtered(read, &filters().head, u128::from_be_bytes(item), usize::from(last));
            }
            TableRead::Head { .. } | TableRead::Signature { .. } | TableRead::Text { .. } | TableRead::File { .. }
            | TableRead::Names(
                NameCell::Binding { .. } | NameCell::Expansion { .. } | NameCell::VariantOf { .. }
                | NameCell::Beginning { .. } | NameCell::Lang { .. } | NameCell::Incoherent { .. }
                | NameCell::InternalSymbols { .. } | NameCell::Links { .. } | NameCell::ImplRows { .. }
                | NameCell::Files { .. } | NameCell::Extensions { .. } | NameCell::CfgAtoms { .. }
                | NameCell::Exports { .. } | NameCell::Whole { .. }
            ) => self.record_unfiltered(read),
        }
    }

    fn asking(&self, ask: Option<blaze_typeck::Asking>) {
        ReadSink::asking(self.recorder, ask);
    }

    fn binding(&self, module: ItemKey, ns: blaze_surface::Namespace, name: &str) {
        let filters = if self.recorder.has_plant_drop() {
            None
        } else {
            if let Some(coarse) = self.keyer.and_then(|keyer| keyer.coarse_binding(module, ns, name)) {
                self.recorder.binding_coarse(module, ns, name, coarse);
                return;
            }
            let filters = self.recorder.filters();
            if filters.binding_contains(module, ns, name) {
                return;
            }
            Some(filters)
        };
        if let Some(keyer) = self.keyer {
            let place = |read| keyer.key(self.tables, read);
            let result = if filters.is_some() {
                self.recorder.binding_filtered(module, ns, name, place)
            } else {
                self.recorder.binding_mapped(module, ns, name, place)
            };
            if let Err(error) = result {
                self.error.borrow_mut().get_or_insert(error);
                return;
            }
        } else {
            ReadSink::binding(self.recorder, module, ns, name);
        }
        if let Some(filters) = filters {
            if !self.recorder.in_repeat_ask() {
                filters.binding_insert(module, ns, name);
            }
        }
    }

    fn is_muted(&self) -> bool {
        self.recorder.is_muted()
    }

    fn front_seeded(&self) -> bool {
        self.recorder.front_seeded()
    }
}

impl core::fmt::Display for TaskError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            #[cfg(feature = "asks-oracle")]
            TaskError::Oracle(detail) => f.write_str(detail),
            TaskError::NotABody { name } => write!(f, "the task {name:?} names no body (front2 tables/task.rs)"),
            TaskError::Lang(twice) => write!(f, "two lang items under one name: {twice:?}"),
            TaskError::Facts(error) => write!(f, "the body's read list: {error}"),
            TaskError::Full(full) => write!(f, "{full}"),
            TaskError::NoCrate { prefix } => write!(f, "a read names the crate {prefix:02x?}, which the tables do not hold"),
            TaskError::Make(refused) => write!(f, "no digest for the cell {:?} (front2 tables/task.rs `Make`)", refused.want),
            TaskError::Write => write!(f, "the body's result could not be written"),
            TaskError::Asks { body, why } => write!(f, "body {body:?}: the one ask's board (front2 asks.rs `BOARD_SLOTS`) could not be made: {why:?}"),
            TaskError::Typed { body, why } => write!(f, "body {body:?}: its clean check has no checked record: {why}"),
            TaskError::Seed { body, error } => write!(f, "body {body:?}: a head it needs could not be seeded: {error}"),
            TaskError::Cell { key, ask, holder, shown, error } => {
                writeln!(f, "{shown}")?;
                match ask {
                    CellAsk::Fact(kind) => write!(f, "the body requested {kind:?}")?,
                    CellAsk::SeedBeforeFact => f.write_str("the seed was refused before the checker recorded a fact for this key")?,
                    CellAsk::Several { first, another } => write!(f, "the body requested multiple facts for this key, including {first:?} and {another:?} (the failing ask is ambiguous)")?,
                    CellAsk::SeedWithoutReads(why) => write!(f, "the body's requested facts could not be read: {why}")?,
                }
                write!(f, ", key {:032x}, attempted holder {:032x}: {error}", key.0, holder.0)
            }
        }
    }
}

/// A body task's answer: the engine's result, the records made inline, and what tests compare.
pub struct BodyOut<'a> {
    pub done: Done<'a>,
    pub made: SVec<'a, Made<'a>>,
    /// The verdict's canonical bytes: `done.out` is their digest.
    pub bytes: Covariant<'a, CapVec<u8>>,
    /// The recorder's list (sorted, each once), before it is named as cells.
    pub reads: Covariant<'a, CapVec<TableRead>>,
    /// The head read of each head the body's own store held after the check, with the head's
    /// checker key (sorted): what the read-list control compares `reads` against.
    pub held: Covariant<'a, CapVec<(TableRead, u128)>>,
    /// What the verdict says, as `check` prints it from today's path (front2 said.rs, the one
    /// home of a refusal's words and cause): each type diagnostic, typed lint finding and
    /// borrow finding with its item-relative range, then the reason a body was not checked.
    pub said: Covariant<'a, CapVec<Said<'a>>>,
    /// The shared goals the body's check took (blaze-solve share.rs `GoalHit`: the goal's key
    /// and its read digest), in the order taken: the one read each hit is. TODAY each hit's
    /// own reads are in `reads` too (share.rs, "A HIT IS ONE READ"); the engine names a goal
    /// as a cell of its own once goals are records.
    pub goal_hits: Covariant<'a, CapVec<blaze_solve::share::GoalHit>>,
    /// The reads the body's recorder was offered and kept (recorder.rs [`ReadTally`](super::recorder::ReadTally)):
    /// the Bodies stage's reads line.
    pub read_tally: super::recorder::ReadTally,
}

/// A body task's answer by [`check_body_split`], in TWO allocators (rule 11: by lifetime): what
/// outlives the body (the records made inline, `made`) in the caller's `out`, and every list
/// that is only a step toward the row (the recorder's list, the cells before the engine widens
/// them, the control's `held`, the verdict's words and bytes) in its `work`, which the caller
/// frees as the body ends (blaze-cli engine_bodies.rs: the body's scratch frame, reset per
/// body). The row itself is made by the caller from `cells` ([`BodyChecked::done_in`]), sized
/// to what it keeps: before, the row's list was `cells` (in the request's arena, sized to the
/// recorder's list) and every list beside it was in the request's arena too.
pub struct BodyChecked<'a, 'w> {
    /// The verdict's digest (`Done::out`).
    pub out: ContentId,
    /// Whether the body was refused, left a gap, or its borrows were refused (`Done::failed`).
    pub failed: bool,
    /// The type, lint and borrow findings (`Done::findings`).
    pub findings: u32,
    /// Each cell the body read with the digest [`Make`] gave, sorted by cell and each once.
    pub cells: Covariant<'w, CapVec<(CellId, ContentId)>>,
    pub made: SVec<'a, Made<'a>>,
    /// As [`BodyOut`]'s fields of the same names.
    pub bytes: Covariant<'w, CapVec<u8>>,
    pub reads: Covariant<'w, CapVec<TableRead>>,
    pub held: Covariant<'w, CapVec<(TableRead, u128)>>,
    pub said: Covariant<'w, CapVec<Said<'w>>>,
    pub goal_hits: Covariant<'w, CapVec<blaze_solve::share::GoalHit>>,
    pub read_tally: super::recorder::ReadTally,
    /// What the check's working lists took in `work` ([`WorkBytes`]).
    pub work: WorkBytes,
    /// As [`BodyReads::typed`].
    pub typed: Option<crate::front2::project::CheckedBytes<'w>>,
}

/// The bytes a body's check took in its `work` allocator, by kind, counted from the lists'
/// capacities as they stood (no walk; rule 16: the Bodies stage's memory line, blaze-cli
/// engine_bodies.rs `BodyMem`). Each is freed with the body; each one's floor is said beside it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct WorkBytes {
    /// The recorder's tables at their most, its list and its `seen` set (recorder.rs
    /// [`Recorder::table_bytes`]); floor: its distinct reads as one list
    /// ([`WorkBytes::recorder_floor`]).
    pub recorder: u64,
    /// The recorder's distinct reads as one list: `kept` reads of `size_of::<TableRead>()`.
    pub recorder_floor: u64,
    /// The cells before the engine widens them (`cells`); floor: the same, it is one list.
    pub cells: u64,
    /// The control's instrument (`held`, and the keys it is made from); floor: 0 (only tests read it).
    pub held: u64,
    /// The verdict's lines and their words (`said`); floor: the words.
    pub said: u64,
    /// The verdict's canonical bytes (`bytes`); floor: 0, its digest `out` is what is kept.
    pub verdict: u64,
    /// The shared goals taken (`goal_hits`).
    pub goal_hits: u64,
}

impl<'a, 'w> BodyChecked<'a, 'w> {
    /// The engine's row of this answer for `task` under `name`, in `alloc`: its reads `cells`
    /// as they are (no widening), one block of their length; its one define the verdict cell
    /// unless it failed.
    pub fn done_in<'r>(&self, task: &Task, name: Name, alloc: SharedAlloc<'r>) -> Done<'r> {
        let mut reads: SVec<'r, (CellId, ContentId)> = SVec::with_capacity_in(self.cells.len(), alloc);
        reads.extend_from_slice(&self.cells);
        let mut defines: SVec<'r, (Cell, ContentId)> = SVec::with_capacity_in(usize::from(!self.failed), alloc);
        if !self.failed {
            defines.push((VERDICT_CELL, self.out));
        }
        Done { name, key: task.key, out: self.out, defines, reads, findings: self.findings, failed: self.failed }
    }
}

/// One line of a body's verdict ([`BodyOut::said`]): `start..end` is item-relative (rule 71).
#[derive(Debug)]
pub struct Said<'a> {
    /// Path below the task's root, e.g. `mid::inner`. The root's own lines have no prefix.
    pub within: Option<Covariant<'a, CapString>>,
    pub what: SaidWhat<'a>,
    pub start: u32,
    pub end: u32,
    /// The finding's words; for a body not checked, the words after `body `<name>`: `.
    pub words: Covariant<'a, CapString>,
}

/// Which line a [`Said`] is.
#[derive(Debug)]
pub enum SaidWhat<'a> {
    /// A type error, by its code.
    Type { code: &'static str },
    /// A typed lint's finding, by the lint's name (blaze-lint `Rule::from_name`).
    Lint { lint: &'static str },
    /// A move or borrow error, by its code.
    Borrow { code: &'static str },
    /// The body was not checked: refused or past a gap, grouped under `cause` (said.rs). A
    /// failed macro call's expansion (body_types.rs `failed_calls`) is not split out yet.
    NotChecked { cause: Covariant<'a, CapString> },
    /// The borrow check was refused (not for want of clean types).
    BorrowsNotChecked,
}

/// The body `task` names, checked over `tables` (module docs), every list in `shared`: the
/// tests' form, the answer and its row in one allocator.
pub fn check_body<'n, 'a>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, make: &dyn Make<'a>, shared: SharedAlloc<'a>) -> Result<BodyOut<'a>, TaskError> {
    check_body_in(tables, task, frame, make, shared, Coverage::WithLocals)
}

pub(super) enum Coverage {
    WithLocals,
    #[cfg(test)]
    RootOnly,
}

/// [`check_body`] with its coverage named (local_fns_tests.rs: `RootOnly`, the control), every
/// list in `shared`: [`check_split`] with one allocator for both, its row made from its cells.
pub(super) fn check_body_in<'n, 'a>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, make: &dyn Make<'a>, shared: SharedAlloc<'a>, coverage: Coverage) -> Result<BodyOut<'a>, TaskError> {
    let checked = check_split(tables, task, frame, make, shared.local(), shared, coverage)?;
    let done = checked.done_in(task, task.planned.name, shared);
    let BodyChecked { made, bytes, reads, held, said, goal_hits, read_tally, .. } = checked;
    Ok(BodyOut { done, made, bytes, reads, held, said, goal_hits, read_tally })
}

/// The body `task` names and every local fn it reaches, checked over `tables` (module docs), in
/// two allocators ([`BodyChecked`]): `work`, where the check works and which the caller frees as
/// the body ends, and `out`, where what outlives the body (the records made inline) goes. The
/// row is the caller's to make from the answer's `cells` (the engine widens them first).
pub fn check_body_split<'n, 'a, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, make: &dyn Make<'a>, work: Alloc<'w>, out: SharedAlloc<'a>) -> Result<BodyChecked<'a, 'w>, TaskError> {
    check_split(tables, task, frame, make, work, out, Coverage::WithLocals)
}

/// A verdict and the distinct questions that produced it. No ID has been derived and no
/// engine cell has been looked up. A stretch places and combines these with its other reads.
pub struct BodyReads<'w> {
    pub out: ContentId,
    pub failed: bool,
    pub findings: u32,
    pub reads: Covariant<'w, CapVec<TableRead>>,
    pub said: Covariant<'w, CapVec<Said<'w>>>,
    pub read_tally: super::recorder::ReadTally,
    pub work: WorkBytes,
    /// The defining texts of the constants the body's evaluator read (project.rs
    /// `record_const_texts`): each is a read the engine places beside `reads`.
    pub const_texts: Covariant<'static, CapVec<TableRead>>,
    /// The library key of each fn, const and static declared in a body the check reached (`each_from` past the
    /// root, at any depth), in the order reached: bodies this check checked that are no outline
    /// entry of their own, so the caller lists them in its covers (blaze-cli engine_bodies.rs,
    /// work.rs `covered`) and a call of one finds its row. Empty for `Coverage::RootOnly`.
    pub locals: Covariant<'w, CapVec<ItemKey>>,
    /// The ROOT body's checked record (blaze-typeck checked_record.rs, D163 R1), in `work`:
    /// `Some` for a root whose types are clean, whatever its borrows say (`keeps_typed`; front2
    /// borrows.rs `check_borrows_in` encodes it): the caller puts it as it is, under the body's
    /// check name.
    pub typed: Option<crate::front2::project::CheckedBytes<'w>>,
    /// The root's types are clean but it has no checked record because its check left stalled
    /// goals, decided after the record (front2 stalled_goals.rs): the run meets a `TypedGap`
    /// for it. The run's census sums this flag over its bodies (the engine's Bodies stage, which
    /// reads `BodyReads`), so a tempo run says how many such gaps it has.
    pub typed_stalled: bool,
    bytes: Covariant<'w, CapVec<u8>>,
    held: Covariant<'w, CapVec<(TableRead, u128)>>,
    goal_hits: Covariant<'w, CapVec<blaze_solve::share::GoalHit>>,
    /// What the one ask counted in the body's store (front2 asks.rs; zero under `Again`).
    asked: blaze_ask::Counts,
}

pub fn check_body_reads<'n, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, work: Alloc<'w>) -> Result<BodyReads<'w>, TaskError> {
    record_body(tables, task, frame, work, Coverage::WithLocals, false)
}

/// [`check_body_reads`] while retaining the recorder for the caller when checking unwinds or
/// refuses with [`ReadsFull`].
pub fn check_body_reads_observed<'n, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, work: Alloc<'w>, recorder: &mut Option<Recorder<'w>>, keyer: Option<&dyn ReadKeyer>) -> Result<BodyReads<'w>, TaskError> {
    let active = recorder.get_or_insert_with(|| Recorder::new(RecorderOpts { alloc: work }));
    let body = record_body_observed(tables, task, frame, work, active, keyer, Coverage::WithLocals, ReadReport::Distinct, None)?;
    drop(recorder.take());
    Ok(body)
}

/// One item of an outline entry. Use the same immutable tables and placement policy
/// for every item sharing this recorder. Each item returns the cells it first observed
/// and its own verdict digest before the next item reuses the encoding buffer.
pub fn check_body_item<'n, 'w>(
    tables: Tables<'_, 'n>,
    task: &Task,
    frame: &BodyFrame<'n>,
    work: Alloc<'w>,
    recorder: &mut Recorder<'w>,
    keyer: Option<&dyn ReadKeyer>,
    encoding: &mut Covariant<'w, CapString>,
    stretch_store: Option<&mut StretchStore<'n>>,
) -> Result<BodyReads<'w>, TaskError> {
    record_body_observed(tables, task, frame, work, recorder, keyer, Coverage::WithLocals, ReadReport::Entry(encoding), stretch_store)
}

/// The one check behind [`check_body`], [`check_body_in`] and [`check_body_split`].
fn check_split<'n, 'a, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, make: &dyn Make<'a>, work: Alloc<'w>, out: SharedAlloc<'a>, coverage: Coverage) -> Result<BodyChecked<'a, 'w>, TaskError> {
    let BodyReads { out: digest, failed, findings, reads, bytes, held, said, goal_hits, read_tally, work: mut work_bytes, typed, .. } = record_body(tables, task, frame, work, coverage, true)?;
    let mut made = SVec::new_in(out);
    let mut cells = with alloc = work { Covariant::new(CapVec::with_capacity(reads.len()), work) };
    for read in &reads {
        let Some(id) = cell_id(tables, *read)? else { continue };
        let saw = make.make(&id, &mut made).map_err(TaskError::Make)?;
        with alloc = work { cells.push((id, saw)) };
    }
    cells.sort_unstable_by_key(|pair| pair.0);
    crate::guarded::dedup_sorted_by(&mut cells, |a, b| a.0 == b.0);
    work_bytes.cells = u64::try_from(cells.capacity().saturating_mul(core::mem::size_of::<(CellId, ContentId)>())).unwrap_or(u64::MAX);
    Ok(BodyChecked { out: digest, failed, findings, cells, made, bytes, reads, held, said, goal_hits, read_tally, work: work_bytes, typed })
}

fn record_body<'n, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, work: Alloc<'w>, coverage: Coverage, sorted_report: bool) -> Result<BodyReads<'w>, TaskError> {
    let mut recorder = Recorder::new(RecorderOpts { alloc: work });
    let report = if sorted_report { ReadReport::Sorted } else { ReadReport::Distinct };
    record_body_observed(tables, task, frame, work, &mut recorder, None, coverage, report, None)
}

enum ReadReport<'a, 'w> {
    Sorted,
    Distinct,
    Entry(&'a mut Covariant<'w, CapString>),
}

fn record_body_observed<'n, 'w>(
    tables: Tables<'_, 'n>,
    task: &Task,
    frame: &BodyFrame<'n>,
    work: Alloc<'w>,
    recorder: &mut Recorder<'w>,
    keyer: Option<&dyn ReadKeyer>,
    coverage: Coverage,
    report: ReadReport<'_, 'w>,
    stretch_store: Option<&mut StretchStore<'n>>,
) -> Result<BodyReads<'w>, TaskError> {
    // D161 step 3's oracle over EVERY body any test checks (`--features asks-oracle`): the body
    // run both ways first, their answers equal or the test fails naming both.
    #[cfg(feature = "asks-oracle")]
    if let Err(differ) = compare_asks(tables, task, frame, work, super::super::asks::AsksPlant::Clean) {
        let mut detail = std::string::String::new();
        write!(detail, "{differ}").map_err(|_| TaskError::Write)?;
        return Err(TaskError::Oracle(detail));
    }
    // The run memo's oracle over the same bodies (recorder.rs `Repeats`): a repeated question
    // muted must leave every body's read list byte-equal.
    #[cfg(feature = "asks-oracle")]
    if let Err(differ) = compare_repeats(tables, task, frame, work, RepeatsPlant::Clean) {
        let mut detail = std::string::String::new();
        write!(detail, "{differ}").map_err(|_| TaskError::Write)?;
        return Err(TaskError::Oracle(detail));
    }
    record_body_as(
        tables,
        task,
        frame,
        work,
        recorder,
        keyer,
        coverage,
        report,
        super::super::asks::AsksMet::Once(super::super::asks::AsksPlant::Clean),
        stretch_store,
    )
}

/// Two answers of one body, one per side of D161 step 3's seam (front2 asks.rs `AsksMet`), that
/// differ: the body, what the one ask made by fact, and both results (rule 19).
pub struct AsksDiffer<'w> {
    pub body: Name,
    pub again: BodyReads<'w>,
    pub once: BodyReads<'w>,
    /// The `Once` side's failure, where it failed and the `Again` side did not (or both).
    pub errors: (Option<TaskError>, Option<TaskError>),
}

impl core::fmt::Display for AsksDiffer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        writeln!(f, "D161 step 3 oracle: body {:?} answers differ between `AsksMet::Again` and `AsksMet::Once` (front2 asks.rs)", self.body)?;
        let asked = &self.once.asked;
        write!(f, "the one ask: ")?;
        for fact in blaze_ask::Fact::ALL {
            let i = fact.index();
            let count = *asked.asked.get(i).ok_or(core::fmt::Error)?;
            let made = *asked.made.get(i).ok_or(core::fmt::Error)?;
            if count != 0 || made != 0 {
                write!(f, "{} asked {count} made {made}; ", fact.name())?;
            }
        }
        writeln!(f, "read {} failed {}", asked.read, asked.failed)?;
        if let Some(e) = &self.errors.0 {
            writeln!(f, "again refused: {e}")?;
        }
        if let Some(e) = &self.errors.1 {
            writeln!(f, "once refused: {e}")?;
        }
        for (side, r) in [("again", &self.again), ("once", &self.once)] {
            writeln!(f, "--- {side}: out {:?} failed {} findings {} reads {} locals {}", r.out, r.failed, r.findings, r.reads.len(), r.locals.len())?;
            if let Some(at) = self.again.reads.iter().zip(self.once.reads.iter()).position(|(a, b)| a != b) {
                let read = r.reads.as_slice().get(at).ok_or(core::fmt::Error)?;
                writeln!(f, "first read apart at {at}: {read:?}")?;
            }
            writeln!(f, "{}", core::str::from_utf8(&r.bytes).unwrap_or("(the verdict text is not UTF-8)"))?;
        }
        Ok(())
    }
}

impl core::fmt::Debug for AsksDiffer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self, f)
    }
}

/// Whether the two sides of D161's seam agree on one body (the relation [`compare_asks`] holds):
/// - the same failure, and for a body that checked (clean or with findings) the same verdict
///   digest, findings, verdict bytes (which carry the final round's read-list digest), constant
///   texts, locals and typed record bytes;
/// - the `Once` side's read list a SUBSET of the `Again` side's (both sorted): under `Once`
///   over frozen heads the run stops at its first hole (asks.rs `Store::stops_at_holes`), so
///   every fill it makes is a question its final round asks; `Again` also keeps the reads of
///   the fills it made past a stand-in that its final round never asked (the superset the
///   module doc's INTERIM paragraph names);
/// - a body whose TYPES both sides checked clean (`typed` kept: [`keeps_typed`]) is held to all of
///   the above whatever its borrows say (a refused borrow check fails the task, both sides
///   alike, and its verdict bytes say so equally);
/// - for a body whose types a side did not check clean, the verdict bytes may differ only by
///   the gaps named: `Again` lists every gap of every round, speculative ones included; `Once`
///   the gaps met before its run stopped. Both must fail.
fn asks_agree(a: &BodyReads<'_>, o: &BodyReads<'_>) -> bool {
    let subset = o.reads.as_slice().iter().all(|read| a.reads.as_slice().binary_search(read).is_ok());
    let types_clean = a.typed.is_some() && o.typed.is_some();
    if (a.failed || o.failed) && !types_clean {
        return a.failed == o.failed && subset;
    }
    a.out == o.out
        && a.failed == o.failed
        && a.findings == o.findings
        && a.bytes.as_slice() == o.bytes.as_slice()
        && subset
        && a.const_texts.as_slice() == o.const_texts.as_slice()
        && a.locals.as_slice() == o.locals.as_slice()
        && a.typed.as_ref().map(|b| b.as_slice()) == o.typed.as_ref().map(|b| b.as_slice())
}

/// D161 step 3's ORACLE (rule 78: each instantiation of the seam tested equal): `task`'s body
/// checked under `AsksMet::Again` and under `AsksMet::Once(plant)`, each with a fresh recorder,
/// no keyer, no meter and no shared goal table (a shared table filled by the first run would
/// give the second hits the first never had), its read list sorted, over the frame's heads or,
/// for a frame with none, a fresh frozen seed a side ([`oracle_seed`]); the two agree as
/// [`asks_agree`] says, or both runs refused alike. A seed refusal of the oracle's own seed is
/// said on its own `asks-oracle SEED REFUSED` line and passes (counted apart, not a
/// difference). `plant` is the control's (`AsksPlant::RefuseMade` must differ on a seeded body
/// that imports a head).
pub fn compare_asks<'n, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, work: Alloc<'w>, plant: super::super::asks::AsksPlant) -> Result<(), AsksDiffer<'w>> {
    use super::super::asks::AsksMet;
    let run = |met: AsksMet, heads: Option<&'n dyn HeadSeed<'n>>| {
        let shadow = BodyFrame { frame: frame.frame, alloc: frame.alloc, plant_drop: frame.plant_drop, cost: None, needs: frame.needs, heads, sources: frame.sources, goals: None, prepared: frame.prepared, front: frame.front, body_scopes: frame.body_scopes };
        let mut recorder = Recorder::new(RecorderOpts { alloc: work });
        record_body_as(tables, task, &shadow, work, &mut recorder, None, Coverage::WithLocals, ReadReport::Sorted, met, None)
    };
    // An unseeded body (a lowering store, where `Once` would meet its heads as `Again` does)
    // gets frozen heads of its own, one fresh seed a side ([`oracle_seed`]), so the oracle
    // exercises the one ask on EVERY body. A head the seed cannot freeze (no constant
    // evaluator, receiver pointers not looked up: the record form's known limits) is a seed
    // refusal, said on its own line and counted apart, never a difference.
    let (again, once) = match frame.heads {
        Some(heads) => (run(AsksMet::Again, Some(heads)), run(AsksMet::Once(plant), Some(heads))),
        None => {
            let side = |met: AsksMet| {
                let seed = oracle_seed(tables, frame);
                let got = run(met, Some(seed as &'n dyn HeadSeed<'n>));
                release_oracle_seed(tables, frame, seed);
                got
            };
            let (again, once) = (side(AsksMet::Again), side(AsksMet::Once(plant)));
            if let Some(error) = [&again, &once].into_iter().find_map(|got| got.as_ref().err().filter(|e| matches!(e, TaskError::Seed { .. }))) {
                std::eprintln!("asks-oracle SEED REFUSED (counted apart, not a difference): {error}");
                return Ok(());
            }
            (again, once)
        }
    };
    let empty = || BodyReads {
        out: ContentId([0; 32]),
        failed: true,
        findings: 0,
        reads: Covariant::new(CapVec::new(), work),
        said: Covariant::new(CapVec::new(), work),
        read_tally: Default::default(),
        work: Default::default(),
        const_texts: Covariant::new(CapVec::new(), frame.alloc),
        locals: Covariant::new(CapVec::new(), work),
        typed: None,
        typed_stalled: false,
        bytes: Covariant::new(CapVec::new(), work),
        held: Covariant::new(CapVec::new(), work),
        goal_hits: Covariant::new(CapVec::new(), work),
        asked: blaze_ask::Counts::default(),
    };
    let body = task.planned.name;
    match (again, once) {
        (Ok(a), Ok(o)) => {
            if asks_agree(&a, &o) { Ok(()) } else { Err(AsksDiffer { body, again: a, once: o, errors: (None, None) }) }
        }
        // Both refused: equal when they refuse with one text (`TaskError` has no `Eq`).
        (Err(a), Err(o)) => {
            let mut at = Covariant::new(CapString::new(), work);
            let mut ot = Covariant::new(CapString::new(), work);
            let shown = write!(at, "{a}").is_ok() && write!(ot, "{o}").is_ok();
            if shown && at.as_str() == ot.as_str() { Ok(()) } else { Err(AsksDiffer { body, again: empty(), once: empty(), errors: (Some(a), Some(o)) }) }
        }
        (Ok(a), Err(o)) => Err(AsksDiffer { body, again: a, once: empty(), errors: (None, Some(o)) }),
        (Err(a), Ok(o)) => Err(AsksDiffer { body, again: empty(), once: o, errors: (Some(a), None) }),
    }
}

/// Fresh frozen heads for one side of [`compare_asks`] over a body its frame gives none: the
/// tests' seed (front2_tables_cost.rs's `Freezing`) over the tables' records, with `sized`
/// from the lang crates, no constant evaluator and receiver pointers not looked up (a head
/// that needs either is a seed refusal, counted apart). Placed in the body's frame (`'n`),
/// whose bump never runs its destructor: [`release_oracle_seed`] drops what it froze.
fn oracle_seed<'n>(tables: Tables<'_, 'n>, frame: &BodyFrame<'n>) -> &'n super::seeds::Freezing<'n, 'n, &'n Records<'n>> {
    let names = tables.records();
    frame.frame.alloc(super::seeds::Freezing::new(names, oracle_heads(tables, frame)))
}

/// The empty frozen heads [`oracle_seed`] starts from.
fn oracle_heads<'n>(tables: Tables<'_, 'n>, frame: &BodyFrame<'n>) -> super::head::SeededHeads<'n, 'n, &'n Records<'n>> {
    let names = tables.records();
    let mut sized = None;
    for &at in tables.lang_crates() {
        NamesSource::each_lang(names, at, &mut |name, key| {
            if name == "sized" {
                sized = Some(key);
            }
        });
    }
    super::head::SeededHeads::new(super::head::SeededHeadsOpts { names, sized, pointers: super::super::receiver::Pointers::NOT_LOOKED_UP, frame: frame.frame, scratch: frame.alloc, alloc: frame.alloc, consts: None, known: None, owners: None })
}

/// Drops what an [`oracle_seed`] froze (its cells are in `frame.alloc`, which the frame's bump
/// would never free): its heads are swapped for empty ones, which hold nothing.
fn release_oracle_seed<'n>(tables: Tables<'_, 'n>, frame: &BodyFrame<'n>, seed: &super::seeds::Freezing<'n, 'n, &'n Records<'n>>) {
    drop(seed.heads.replace(oracle_heads(tables, frame)));
}

/// The enter-once cost test's entry (front2 tables/enter_once_tests.rs): `task`'s body on one
/// side of D161's seam, `met`, with the frame as given (its meter included, which
/// [`compare_asks`] drops), a fresh recorder and its read list sorted.
#[cfg(test)]
pub(crate) fn record_body_met<'n, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, work: Alloc<'w>, met: super::super::asks::AsksMet) -> Result<BodyReads<'w>, TaskError> {
    let mut recorder = Recorder::new(RecorderOpts { alloc: work });
    record_body_as(tables, task, frame, work, &mut recorder, None, Coverage::WithLocals, ReadReport::Sorted, met, None)
}

#[cfg(test)]
impl<'w> BodyReads<'w> {
    /// The verdict's bytes (what `out` digests).
    pub(crate) fn verdict_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// What the one ask counted in the body's store (zero under `Again`).
    pub(crate) fn asked_counts(&self) -> blaze_ask::Counts {
        self.asked
    }

    /// The head read of each head the body's store held after the check, with its key.
    pub(crate) fn held_heads(&self) -> &[(TableRead, u128)] {
        self.held.as_slice()
    }

    /// Whether the two sides of D161's seam agree on this body ([`asks_agree`]): `self` the
    /// `Again` side's, `once` the `Once` side's, both with sorted read lists.
    pub(crate) fn agrees_with_once(&self, once: &BodyReads<'_>) -> bool {
        asks_agree(self, once)
    }

    /// What of [`asks_agree`]'s relation fails between `self` (the `Again` side) and `once`, by
    /// field: each a line naming the field and how it differs (the first byte apart, the
    /// lengths, the `Once` reads missing from the `Again` list). Empty when they agree.
    pub(crate) fn once_differs(&self, once: &BodyReads<'_>) -> std::string::String {
        let mut s = std::string::String::new();
        let first_apart = |a: &[u8], b: &[u8]| a.iter().zip(b.iter()).position(|(x, y)| x != y).unwrap_or(a.len().min(b.len()));
        if self.out != once.out {
            let _ = writeln!(s, "out: {:?} against {:?}", self.out, once.out);
        }
        if self.failed != once.failed {
            let _ = writeln!(s, "failed: {} against {}", self.failed, once.failed);
        }
        if self.findings != once.findings {
            let _ = writeln!(s, "findings: {} against {}", self.findings, once.findings);
        }
        let (ab, ob) = (self.bytes.as_slice(), once.bytes.as_slice());
        if ab != ob {
            let at = first_apart(ab, ob);
            let near = |b: &[u8]| std::string::String::from_utf8_lossy(&b[at.saturating_sub(40).min(b.len())..(at + 80).min(b.len())]).into_owned();
            let _ = writeln!(s, "verdict bytes: {} against {} bytes, first apart at {at}: again `{}` once `{}`", ab.len(), ob.len(), near(ab), near(ob));
        }
        let missing: std::vec::Vec<&TableRead> = once.reads.as_slice().iter().filter(|r| self.reads.as_slice().binary_search(r).is_err()).collect();
        if !missing.is_empty() {
            let _ = writeln!(s, "reads: {} of the one ask's {} are not in the restart path's {} (the first: {:?})", missing.len(), once.reads.len(), self.reads.len(), missing.first());
        }
        if self.const_texts.as_slice() != once.const_texts.as_slice() {
            let _ = writeln!(s, "const texts: {} against {}", self.const_texts.len(), once.const_texts.len());
        }
        if self.locals.as_slice() != once.locals.as_slice() {
            let _ = writeln!(s, "locals: {} against {}", self.locals.len(), once.locals.len());
        }
        match (self.typed.as_ref().map(|b| b.as_slice()), once.typed.as_ref().map(|b| b.as_slice())) {
            (Some(a), Some(o)) if a != o => {
                let _ = writeln!(s, "typed record: {} against {} bytes, first apart at {}", a.len(), o.len(), first_apart(a, o));
            }
            (a @ Some(_), o @ None) | (a @ None, o @ Some(_)) => {
                let _ = writeln!(s, "typed record: kept {} against {}", a.is_some(), o.is_some());
            }
            (Some(_), Some(_)) | (None, None) => {}
        }
        s
    }
}

/// The planted bug of [`compare_repeats`]'s control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepeatsPlant {
    Clean,
    /// PLANTED BUG: the `Quiet` side drops every read of the first names cell the `Offer`
    /// side kept, as a memo that muted a first answer would. The oracle must see the lists
    /// differ.
    DropFirst,
}

/// Two read lists of one body, one per side of the recorder's repeats seam (recorder.rs
/// `Repeats`), that differ: the body, the first read apart, and both tallies (rule 19).
pub struct RepeatsDiffer<'w> {
    pub body: Name,
    pub offer: Result<BodyReads<'w>, TaskError>,
    pub quiet: Result<BodyReads<'w>, TaskError>,
}

impl core::fmt::Display for RepeatsDiffer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        writeln!(f, "repeats oracle: body {:?} reads differ between `Repeats::Offer` and `Repeats::Quiet` (front2 tables/recorder.rs)", self.body)?;
        match (&self.offer, &self.quiet) {
            (Ok(o), Ok(q)) => {
                writeln!(f, "offer: {} reads, out {:?}, tally {:?}", o.reads.len(), o.out, o.read_tally)?;
                writeln!(f, "quiet: {} reads, out {:?}, tally {:?}", q.reads.len(), q.out, q.read_tally)?;
                match o.reads.iter().zip(q.reads.iter()).enumerate().find(|(_, (a, b))| a != b) {
                    Some((at, (offer, quiet))) => writeln!(f, "first read apart at {at}: offer {offer:?}, quiet {quiet:?}"),
                    None => writeln!(f, "one list is a prefix of the other"),
                }
            }
            (o, q) => {
                for (side, r) in [("offer", o), ("quiet", q)] {
                    match r {
                        Ok(r) => writeln!(f, "{side}: {} reads, out {:?}", r.reads.len(), r.out)?,
                        Err(e) => writeln!(f, "{side} refused: {e}")?,
                    }
                }
                Ok(())
            }
        }
    }
}

impl core::fmt::Debug for RepeatsDiffer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self, f)
    }
}

/// THE ORACLE of the run memo (rule 78: each side of the seam tested equal): `task`'s body
/// checked with a recorder under `Repeats::Offer` (every repeated question's reads offered
/// again) and one under `Repeats::Quiet` (none), each fresh, with no keyer, no meter and no
/// shared goal table, its read list sorted: equal verdict digests, failure, findings, verdict
/// bytes and READ LISTS byte for byte, or both refused with one text. The `Quiet` side's
/// tally has `memo` > 0 where a run asked a question twice. `plant` is the control's
/// ([`RepeatsPlant::DropFirst`] must differ on any body that reads a names cell). Equal: the
/// two sides' tallies, `Offer`'s then `Quiet`'s (zero for two equal refusals).
pub fn compare_repeats<'n, 'w>(tables: Tables<'_, 'n>, task: &Task, frame: &BodyFrame<'n>, work: Alloc<'w>, plant: RepeatsPlant) -> Result<(super::recorder::ReadTally, super::recorder::ReadTally), RepeatsDiffer<'w>> {
    use super::recorder::Repeats;
    let shadow = BodyFrame { frame: frame.frame, alloc: frame.alloc, plant_drop: frame.plant_drop, cost: None, needs: frame.needs, heads: frame.heads, sources: frame.sources, goals: None, prepared: frame.prepared, front: frame.front, body_scopes: frame.body_scopes };
    let run = |repeats: Repeats, drop: Option<NameCell>| {
        let mut recorder = Recorder::new(RecorderOpts { alloc: work });
        recorder.set_repeats(repeats);
        if let Some(cell) = drop {
            recorder.plant_drop(cell);
        }
        record_body_as(tables, task, &shadow, work, &mut recorder, None, Coverage::WithLocals, ReadReport::Sorted, super::super::asks::AsksMet::Again, None)
    };
    let offer = run(Repeats::Offer, None);
    let drop = match (plant, &offer) {
        (RepeatsPlant::DropFirst, Ok(o)) => o.reads.iter().find_map(|r| match r {
            TableRead::Names(cell) => Some(*cell),
            TableRead::Signature { .. } | TableRead::Text { .. } | TableRead::File { .. }
            | TableRead::Head { .. } | TableRead::Impls { .. } => None,
        }),
        (RepeatsPlant::Clean, _) | (RepeatsPlant::DropFirst, Err(_)) => None,
    };
    let quiet = run(Repeats::Quiet, drop);
    match (&offer, &quiet) {
        (Ok(a), Ok(o)) => {
            if a.out == o.out && a.failed == o.failed && a.findings == o.findings && a.bytes.as_slice() == o.bytes.as_slice() && a.reads.as_slice() == o.reads.as_slice() {
                return Ok((a.read_tally, o.read_tally));
            }
        }
        (Err(a), Err(o)) => {
            let mut at = Covariant::new(CapString::new(), work);
            let mut ot = Covariant::new(CapString::new(), work);
            if write!(at, "{a}").is_ok() && write!(ot, "{o}").is_ok() && at.as_str() == ot.as_str() {
                return Ok(Default::default());
            }
        }
        (Ok(_), Err(_)) | (Err(_), Ok(_)) => {}
    }
    Err(RepeatsDiffer { body: task.planned.name, offer, quiet })
}

/// Borrows a body task's resettable scratch allocator (`work: Alloc<'w>`) as `Alloc<'static>`
/// for a [`ProjectWorld`] created inside [`record_body_as`] and dropped before it returns.
///
/// # Safety
///
/// Every value allocated through the returned handle (the `ProjectWorld`, its `Store`,
/// `Buckets`, `InferCtx`, `Checked`, and any temporary scratch passed to `HeadSeed::seed`)
/// MUST be dropped before `'w` ends (before [`record_body_as`] returns or finishes unwinding),
/// and no copy of the handle or allocation backed by it may escape into [`BodyReads`],
/// [`TaskError`], `frame`, `tables`, or any shared state.
#[inline]
unsafe fn body_world_alloc<'w>(work: Alloc<'w>) -> Alloc<'static> {
    // SAFETY: `Alloc<'w>` and `Alloc<'static>` are instantiations of the same struct differing
    // only in a phantom lifetime marker, so their layouts are identical; the caller enforces
    // that every allocation made through the returned handle is dropped before `'w` ends.
    unsafe { core::mem::transmute::<Alloc<'w>, Alloc<'static>>(work) }
}

/// Stack RAII guard owning the body's [`ProjectWorld`] and (when reusing a [`StretchStore`]) the
/// borrow of that stretch store.
///
/// Guarantees that on EVERY exit path (normal `Ok`, early `?` `Err`, or panic unwind), all
/// `work`-backed fields on `Store`, `Maps`, and `Keys` are detached via `end_body_reuse` BEFORE
/// `record_body_as` returns and BEFORE `BODY_SCRATCH` resets. Only [`Self::finish`] (invoked on
/// clean `Ok` completion) calls `StretchStore::put_back`; `Drop` always drops `Store` + `Keys`
/// and resets `heads_frame`.
struct ReuseHold<'n, 's> {
    ss: &'s mut StretchStore<'n>,
    heads_alloc: Alloc<'static>,
    snapshot: super::super::heads::ReuseSnapshot,
    facts_crate: Option<usize>,
    reuse_buckets: bool,
}

struct BodyWorldGuard<'v, 'n, 'w, 's> {
    world: Option<blaze_own::Box<ProjectWorld<'n, Tables<'v, 'n>>, Alloc<'w>>>,
    reuse: Option<ReuseHold<'n, 's>>,
}

impl<'v, 'n, 'w, 's> BodyWorldGuard<'v, 'n, 'w, 's> {
    #[inline(never)]
    fn finish(mut self, tables: Tables<'_, 'n>, recorder: &Recorder<'_>, keyer: Option<&dyn ReadKeyer>) -> Result<(), TaskError> {
        let Some(world) = self.world.take() else { return Ok(()) };
        if let Some(hold) = self.reuse.take() {
            let (mut store, mut keys, bucket_index) = blaze_own::Box::into_inner(world).into_store_and_keys();
            let mut flush_err = None;
            let bucket_index = if hold.reuse_buckets {
                bucket_index.map(|mut ix| {
                    let bulk = keyer.map(BulkKeyer);
                    let placement = bulk.as_ref().map(|policy| -> &dyn ReadKeyer { policy });
                    if let Err(err) = ix.flush_bulk_tables_cache_reads(tables, recorder, placement) {
                        flush_err = Some(err);
                    }
                    ix.end_body_reuse(hold.heads_alloc);
                    ix
                })
            } else {
                drop(bucket_index);
                None
            };
            let facts = store.stretch_facts.take().unwrap_or_else(|| blaze_typeck::infer::FactCache::new_in(hold.heads_alloc));
            store.stretch_facts_crate = None;
            let status = store.end_body_reuse(hold.snapshot, &mut keys);
            hold.ss.put_back(
                StretchStoreInner {
                    store,
                    keys,
                    facts,
                    facts_crate: hold.facts_crate,
                    bucket_index,
                    heads_alloc: hold.heads_alloc,
                },
                status,
            );
            if let Some(err) = flush_err {
                return Err(err);
            }
        }
        Ok(())
    }
}

#[inline(never)]
fn detach_and_reset_reuse<'v, 'n, 'w>(
    world: blaze_own::Box<ProjectWorld<'n, Tables<'v, 'n>>, Alloc<'w>>,
    hold: ReuseHold<'n, '_>,
) {
    let ReuseHold { ss, heads_alloc, snapshot, facts_crate: _, reuse_buckets } = hold;
    let (mut store, mut keys, mut bucket_index) = blaze_own::Box::into_inner(world).into_store_and_keys();
    if reuse_buckets {
        if let Some(ix) = bucket_index.as_mut() {
            ix.end_body_reuse(heads_alloc);
        }
    }
    drop(bucket_index);
    let _ = store.stretch_facts.take();
    store.stretch_facts_crate = None;
    let _ = store.end_body_reuse(snapshot, &mut keys);
    drop(store);
    drop(keys);
    ss.reset_frame();
}

impl Drop for BodyWorldGuard<'_, '_, '_, '_> {
    fn drop(&mut self) {
        if let Some(world) = self.world.take() {
            if let Some(hold) = self.reuse.take() {
                detach_and_reset_reuse(world, hold);
            }
        }
    }
}

/// The body's world over `view`: its lang index, its `Front2` and the world itself, made in
/// THIS frame and boxed in `alloc`. A debug build gives each local and temporary of a
/// function its own slot for the whole call, and [`record_body_as`]'s frame stays on the
/// stack under the whole type and borrow check (blaze-int notes t29 overflow-bt4.txt: 156,400
/// bytes, the deepest of front2's): made there, the index, `Front2` and the world's value
/// would ride under it; made here, only the box's pointer does.
///
/// When `stretch_store` is `Some` and `frame.heads` is `Some` (seeded body), reuses the stretch's
/// persistent `Store` + `Keys` + `FactCache` in `HEADS_STRETCH_FRAME` while binding all per-body
/// scratch tables to `world_alloc` (`BODY_SCRATCH`); otherwise allocates everything in
/// `world_alloc`.
#[inline(never)]
fn body_world<'v, 'n, 'w, 's>(
    view: Tables<'v, 'n>,
    sink: &dyn ReadSink,
    bulk_tables_cache: bool,
    name: Name,
    own: ItemKey,
    frame: &BodyFrame<'n>,
    asks: super::super::asks::AsksMet,
    alloc: Alloc<'w>,
    stretch_store: Option<&'s mut StretchStore<'n>>,
) -> Result<BodyWorldGuard<'v, 'n, 'w, 's>, TaskError> {
    // SAFETY: `guard` (and `world` inside it) is owned locally in `record_body_as` and either
    // finished via `BodyWorldGuard::finish` or dropped via `BodyWorldGuard::drop` strictly before
    // `record_body_as` returns while `alloc: Alloc<'w>` is live. Both `finish` and `drop` call
    // `Store::end_body_reuse`, detaching every `world_alloc`-backed field before `Store` is
    // returned to `StretchStore` or dropped.
    let world_alloc = unsafe { body_world_alloc(alloc) };
    let (index, pointers) = match frame.front {
        Some(sf) => {
            if !sink.front_seeded() {
                for &read in sf.reads.iter() {
                    sink.read(read);
                }
            }
            // Per-stretch incoherent-crate registration is idempotent (early-returns after first
            // body in the stretch) and must still run when `StretchFront` is shared across stretches.
            view.records().name_lang_crates(view.lang_crates());
            (sf.index.borrow(), Some(sf.pointers))
        }
        None => {
            let lang_crates = view.lang_crates();
            // In the world's allocator: the index lives in the body's front, dropped with the
            // world before `alloc` ends (the guard's contract above).
            let index = Index::from_source_in(view, lang_crates, world_alloc).map_err(TaskError::Lang)?;
            view.records().name_lang_crates(lang_crates);
            (index, None)
        }
    };
    let mut guard = match (stretch_store, frame.heads.is_some()) {
        (Some(ss), true) => {
            // Always resolve receiver pointers when `front` is `None` so read lists match a fresh
            // world even without a precomputed `StretchFront` (rule 21).
            let resolved_pointers = pointers.unwrap_or_else(|| super::super::receiver::Pointers::find(&index, crate::resolve::Paths { names: view }));
            let StretchStoreInner { mut store, mut keys, mut facts, mut facts_crate, bucket_index, heads_alloc } =
                ss.take_or_init(index.lang("sized"), resolved_pointers, frame.frame);
            // Impl visibility (`Seen::of_checked_body`) is a function of the body's crate:
            // never share cached `ImplsOf` answers across bodies from different crates.
            let body_crate = view.crate_of(own);
            if facts_crate != body_crate {
                facts = blaze_typeck::infer::FactCache::new_in(heads_alloc);
                facts_crate = body_crate;
            }
            // Persist `BucketIndex` + `TablesCache` in `heads_alloc` across bodies when impl
            // tables (`TableSet`) are present, while keeping per-body answer tables and replay
            // deduplication state strictly in `world_alloc` (`BODY_SCRATCH`).
            let (buckets, reuse_buckets) = if view.impl_tables().is_some() {
                let mut ix = bucket_index.unwrap_or_else(|| super::super::buckets::BucketIndex::lazy_in(view, heads_alloc));
                ix.begin_body_reuse(world_alloc);
                if bulk_tables_cache {
                    ix.enable_bulk_tables_cache_reads();
                } else {
                    ix.disable_bulk_tables_cache_reads();
                }
                (Some(super::super::buckets::Buckets::from_index_in(ix, world_alloc)), true)
            } else {
                drop(bucket_index);
                (None, false)
            };
            store.stretch_facts = Some(facts);
            store.stretch_facts_crate = facts_crate;
            let snapshot = store.begin_body_reuse(world_alloc, &mut keys);
            let front = Front2 { names: view, resolver: crate::resolve::Paths { names: view }, texts: Texts::empty(), keys, index, frame: frame.frame };
            let world = blaze_own::Box::new_in(ProjectWorld::over_with_store(front, store, buckets, frame.prepared, world_alloc), alloc);
            BodyWorldGuard {
                world: Some(world),
                reuse: Some(ReuseHold { ss, heads_alloc, snapshot, facts_crate, reuse_buckets }),
            }
        }
        (None, _) | (Some(_), false) => {
            let front = Front2 { names: view, resolver: crate::resolve::Paths { names: view }, texts: Texts::empty(), keys: Keys::new_in(world_alloc), index, frame: frame.frame };
            let world = blaze_own::Box::new_in(ProjectWorld::over_with_pointers(front, frame.prepared, pointers, world_alloc), alloc);
            BodyWorldGuard { world: Some(world), reuse: None }
        }
    };
    if let Some(world) = guard.world.as_mut() {
        world.record_const_texts();
        world.set_cost(frame.cost);
        world.set_needs(frame.needs);
        world.set_asks(asks).map_err(|why| TaskError::Asks { body: name, why })?;
        world.set_seeds(frame.heads);
        // GoalShare carries portable responses and read digests between bodies. Only
        // FactCache is moved into the next InferCtx, whose terms and bindings are local.
        world.set_goal_share(frame.goals);
        if let Some(sources) = frame.sources {
            world.set_body_sources(sources);
        }
        if let Some(body_scopes) = frame.body_scopes {
            world.set_body_scopes(body_scopes);
        }
    }
    Ok(guard)
}

const _: () = assert!(core::mem::size_of::<blaze_own::Box<ProjectWorld<'static, Tables<'static, 'static>>, Alloc<'static>>>() == 2 * core::mem::size_of::<usize>());

/// [`record_body_observed`] on one side of D161 step 3's seam (`asks`).
fn record_body_as<'n, 'w>(
    tables: Tables<'_, 'n>,
    task: &Task,
    frame: &BodyFrame<'n>,
    work: Alloc<'w>,
    recorder: &mut Recorder<'w>,
    keyer: Option<&dyn ReadKeyer>,
    coverage: Coverage,
    report: ReadReport<'_, 'w>,
    asks: super::super::asks::AsksMet,
    stretch_store: Option<&mut StretchStore<'n>>,
) -> Result<BodyReads<'w>, TaskError> {
    let name = task.planned.name;
    let setup = Cost::enter(frame.cost, Part::Setup);
    let alloc = work;
    if let Some(cell) = frame.plant_drop {
        recorder.plant_drop(cell);
    }
    let item_keyer = keyer.filter(|keyer| !keyer.keeps_item_keys());
    let observed = ObservedReads::new(recorder, tables, keyer, item_keyer, alloc);
    recorder.checking(Some("the body's lookup and lowering tables"));
    let view = tables.reading_into(&observed);
    let body = body_of(view, name)?;
    // The item whose head holds the body's signature: a member's is its container's.
    let own = match body {
        BodyRef::Member { container, .. } => container,
        BodyRef::Free(key) => key,
    };
    // In its own frame and behind a box: this frame rides under the whole check (the guard:
    // tests/front2_alias_opaques.rs `a_seeded_body_checks_on_a_small_stack`).
    let bulk_tables_cache = keyer.is_some() && !recorder.has_plant_drop();
    let mut guard = body_world(view, &observed, bulk_tables_cache, name, own, frame, asks, alloc, stretch_store)?;
    drop(setup);
    let root = Listed { body, at: None, entry: None };
    let mut goal_hits = Covariant::new(CapVec::new(), alloc);
    let mut seed_error = None;
    let check = |w: &mut ProjectWorld<'n, Tables<'_, 'n>>, b| {
        recorder.checking(Some("the body's type and borrow check"));
        let pair = w.check_borrows(b, alloc);
        if let Some(error) = w.take_seed_error() {
            seed_error.get_or_insert_with(|| {
                if let SeedError::Freeze(error) = error {
                    if let Some(FreezeFailure::Record { error: super::super::head_record::HeadRecordError::MissingOpaqueRow { key, origin }, .. }) = error.failure() {
                        let ask = CellAsk::during_seed(&pair.0, *key);
                        let shown = FactDefinition::of(view.records(), *key, Some((origin.owner, origin.index)), alloc);
                        return TaskError::Cell { key: *key, ask, holder: origin.owner, shown, error };
                    }
                    return TaskError::Seed { body: name, error: SeedError::Freeze(error) };
                }
                TaskError::Seed { body: name, error }
            });
        }
        recorder.checking(Some("the body's shared goal hit list"));
        with alloc = alloc { goal_hits.extend_from_slice(w.goal_hits()) };
        recorder.checking(Some("the body's reached verdict and local function lists"));
        pair
    };
    recorder.checking(Some("the body's reached verdict and local function lists"));
    let reached = {
        let Some(world) = guard.world.as_mut() else {
            return Err(TaskError::Write);
        };
        match coverage {
            Coverage::WithLocals => world.each_from(&[root], alloc, check),
            #[cfg(test)]
            Coverage::RootOnly => {
                let mut check = check;
                let mut one = Covariant::new(CapVec::new(), alloc);
                with alloc = alloc { one.push(Reached { listed: root, within: None, got: check(&mut *world, body) }) };
                one
            }
        }
    };
    if let Some(error) = seed_error {
        // This prefix cannot certify a refusal. The guard drops without flushing
        // bulk reads, and collect_body_reads has not translated the verdict's facts.
        return Err(error);
    }
    let sorted_report = matches!(report, ReadReport::Sorted);
    let done = collect_body_reads(name, own, frame, alloc, &observed, view, guard, reached, report)?;
    let recorder_bytes = recorder.table_bytes();
    let (mut reads, mut read_tally) = recorder.take_item().map_err(TaskError::Full)?;
    recorder.checking(None);
    if sorted_report {
        reads.sort_unstable_by(|a, b| {
            read_tally.sort_compares += 1;
            a.cmp(b)
        });
    }
    let work_bytes = WorkBytes {
        recorder: recorder_bytes,
        recorder_floor: byte_size(reads.len(), core::mem::size_of::<TableRead>()),
        cells: 0,
        held: done.held_bytes,
        said: done.said_bytes,
        verdict: byte_size(done.verdict_capacity, 1),
        goal_hits: byte_size(goal_hits.capacity(), core::mem::size_of::<blaze_solve::share::GoalHit>()),
    };
    Ok(BodyReads {
        out: done.digest,
        failed: done.failed,
        findings: done.findings,
        bytes: done.bytes,
        reads,
        const_texts: done.const_texts,
        locals: done.locals,
        typed: done.typed,
        typed_stalled: done.typed_stalled,
        held: done.held,
        said: done.said,
        goal_hits,
        read_tally,
        work: work_bytes,
        asked: done.asked,
    })
}

fn byte_size(n: usize, each: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX).saturating_mul(u64::try_from(each).unwrap_or(u64::MAX))
}

struct CollectedBody<'w> {
    digest: ContentId,
    failed: bool,
    findings: u32,
    bytes: Covariant<'w, CapVec<u8>>,
    const_texts: Covariant<'static, CapVec<TableRead>>,
    locals: Covariant<'w, CapVec<ItemKey>>,
    // Move the checked_record encoder's buffer through to the caller without copying.
    typed: Option<crate::front2::project::CheckedBytes<'w>>,
    typed_stalled: bool,
    held: Covariant<'w, CapVec<(TableRead, u128)>>,
    said: Covariant<'w, CapVec<Said<'w>>>,
    asked: blaze_ask::Counts,
    verdict_capacity: usize,
    held_bytes: u64,
    said_bytes: u64,
}

/// Outlined post-check summary for [`record_body_as`] so its locals and temporaries do not stay
/// on the stack under `world.each_from` (keeping small-stack body checks well under 512 KiB).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "outlined tail of record_body_as")]
fn collect_body_reads<'v, 'n, 'w>(
    name: Name,
    own: ItemKey,
    frame: &BodyFrame<'n>,
    alloc: Alloc<'w>,
    observed: &'v ObservedReads<'_, 'w, '_, 'n, '_>,
    view: Tables<'v, 'n>,
    mut guard: BodyWorldGuard<'v, 'n, 'w, '_>,
    mut reached: Covariant<'w, CapVec<Reached<'n, (BodyVerdict<'w>, BorrowVerdict<'w>)>>>,
    report: ReadReport<'_, 'w>,
) -> Result<CollectedBody<'w>, TaskError> {
    let recorder = observed.recorder;
    let Some(world) = guard.world.as_mut() else {
        return Err(TaskError::Write);
    };
    // Each fn declared in a reached body: checked here, so covered by this check. A local is
    // always written `Free` (every_body.rs `each_from`); the root is the one with no `within`.
    recorder.checking(Some("the body's local function key list"));
    let mut locals: Covariant<'w, CapVec<ItemKey>> = with alloc = alloc { Covariant::new(CapVec::with_capacity(reached.len().saturating_sub(1)), alloc) };
    for one in reached.iter().filter(|one| one.within.is_some()) {
        if let BodyRef::Free(key) = one.listed.body {
            with alloc = alloc { locals.push(key) };
        }
    }
    let reading = Cost::enter(frame.cost, Part::Reads);
    let mut owned_bytes = Covariant::new(CapString::new(), alloc);
    let sorted_report = matches!(report, ReadReport::Sorted);
    let bytes = match report {
        ReadReport::Entry(encoding) => encoding,
        ReadReport::Distinct | ReadReport::Sorted => &mut owned_bytes,
    };
    bytes.clear();
    let mut said = Covariant::new(CapVec::new(), alloc);
    let mut failed = false;
    let mut findings = 0u32;
    // Deduplicate `facts.rows` by `(row.fact.key, is_impl_or_opaque)` before `fact_read` /
    // `observed.read_once_hint`: `Head`, `Predicates`, `Adt`, `TraitDef`, `Attrs`, `BorrowAdt`,
    // and `BorrowHead` for one item all map to the same `TableRead::Head { item, part: 0 }`.
    let mut seen_fact_keys = Covariant::new(CapSet::new(), alloc);
    let mut local_owners = None;
    for one in reached.iter() {
        recorder.checking(Some("the verdict's dependency facts"));
        let (verdict, borrows) = &one.got;
        let facts = verdict.facts.as_ref().map_err(|e| TaskError::Facts(*e))?;
        // An internal-symbol or same-program exported-symbol declaration the body named was bound
        // by searching crates' items: record those covering cells in the body's read list.
        super::super::internal_symbol::record_search(view, &world.store, facts);
        super::super::export_shim::record_search(view, &world.store, facts);
        for row in facts.rows.iter() {
            if !fact_kind_has_read(row.fact.kind) || row.fact.key == 0 {
                continue;
            }
            let is_impl_or_opaque = matches!(row.fact.kind, FactKind::ImplHeader | FactKind::Opaque);
            if !(with alloc = alloc { seen_fact_keys.insert((row.fact.key, is_impl_or_opaque)) }) {
                continue;
            }
            // By the records, unrecorded: which cell holds a fact is the plan's, not the body's.
            // An opaque type's facts are its fn's head's (the fn's head files it); the default
            // of a provided trait fn's `impl Trait` is that fn's (front2 rpitit.rs `filed_as`).
            let asked = blaze_typeck::ItemKey(row.fact.key);
            let owner = world.store.opaques.get(&super::super::rpitit::filed_as(&world.store, asked)).copied();
            if let Some(read) = fact_read(view.records(), &world.front.keys, row.fact.kind, row.fact.key, owner, alloc)? {
                observed.read_once_hint(read);
            }
        }
        recorder.checking(Some("the body's diagnostic lines and their words"));
        append_said(&mut said, verdict, borrows, view.records(), &world.front.keys, || {
            with alloc = alloc { local_path(&reached, &mut local_owners, one.within) }
        })?;
        // The root has precisely its original bytes. Each local appends another complete verdict.
        recorder.checking(Some("the body's encoded verdict bytes"));
        write_verdict(bytes, verdict, borrows, Facts::Digest)?;
        failed |= verdict.refused.is_some() || !verdict.gaps.is_empty() || matches!(borrows.refused, Some(ref r) if !matches!(r, BorrowRefused::Untyped(_)));
        let count = verdict.diagnostics.len() + verdict.findings.len() + borrows.findings.len();
        findings = findings.saturating_add(u32::try_from(count).unwrap_or(u32::MAX));
    }
    // THE BODY'S OWN HEAD (rule 21): its signature (a member's: its container's cell) is an
    // input of every check of it, also one refused before any question (a trait member's
    // missing default body), so it is read whether or not the checker asked for it.
    recorder.checking(Some("the body's own head fact"));
    let own = super::super::keys::checker_of(own);
    if let Some(read) = fact_read(view.records(), &world.front.keys, FactKind::Head, own.0, None, alloc)? {
        observed.read_once_hint(read);
    }
    // THE CONTROL'S INSTRUMENT: the cell of each head the body's own store holds, beside the
    // read list (tests: every one must be in it; the store makes a head only when asked).
    recorder.checking(Some("the body's held head list"));
    let mut held_keys = Covariant::new(CapVec::new(), alloc);
    if sorted_report {
        world.each_held_head(&mut |k| with alloc = alloc { held_keys.push(k) });
    }
    let mut held: Covariant<'w, CapVec<(TableRead, u128)>> = with alloc = alloc { Covariant::new(CapVec::with_capacity(held_keys.len()), alloc) };
    for &k in held_keys.iter() {
        if let Some(read) = fact_read(view.records(), &world.front.keys, FactKind::Head, k, None, alloc)? {
            with alloc = alloc { held.push((read, k)) };
        }
    }
    held.sort_unstable();
    recorder.checking(Some("the body's constant definition reads"));
    let world_const_texts = world.take_const_texts().map_err(TaskError::Full)?;
    let const_texts = with alloc = frame.alloc {
        Covariant::new(CapVec::from_slice(world_const_texts.as_slice()), frame.alloc)
    };
    drop(world_const_texts);
    let asked = *world.store.asked.borrow();
    if let Some(error) = observed.error.borrow_mut().take() {
        return Err(error);
    }
    guard.finish(observed.tables, recorder, observed.keyer)?;
    let _ = view;
    // The root's verdict bytes, then each local fn's (a root with no local fn keeps its bytes).
    let digest = ContentId::of(OUT_DOMAIN, bytes.as_bytes());
    let verdict_capacity = bytes.capacity();
    let bytes = Covariant::new(replace_linear(&mut *owned_bytes, CapString::new()).into_bytes(), alloc);
    let held_bytes = byte_size(held_keys.capacity(), core::mem::size_of::<u128>()) + byte_size(held.capacity(), core::mem::size_of::<(TableRead, u128)>());
    let said_bytes = byte_size(said.capacity(), core::mem::size_of::<Said<'_>>())
        + said.iter().map(|s| byte_size(s.words.capacity(), 1) + s.within.as_ref().map_or(0, |w| byte_size(w.capacity(), 1)) + if let SaidWhat::NotChecked { cause } = &s.what { byte_size(cause.capacity(), 1) } else { 0 }).sum::<u64>();
    drop(held_keys);
    drop(reading);
    // The root's checked record (D163 R1), already allocated in `work` beside the rest of the
    // answer, of every root whose TYPES are clean ([`keeps_typed`]); a clean check the record
    // refused fails the task by name (rule 3).
    let root_reached = reached.iter_mut().find(|one| one.within.is_none());
    let clean = root_reached.filter(|one| keeps_typed(&one.got.0));
    let (typed, typed_stalled) = match clean.and_then(|one| one.got.0.typed.take()) {
        Some(Ok(record)) => (Some(record), false),
        // Its stalled goals were not all proved on their exact interiors (front2 stalled_goals.rs;
        // proved ones keep the record, borrows.rs `check_borrows_in`, F18): a `TypedGap` for
        // the run, counted (`typed_stalled`), never a failed task (D163).
        Some(Err(blaze_typeck::checked_record::CheckedRecordError::NotClean { what: "stalled", .. })) => (None, true),
        Some(Err(why)) => return Err(TaskError::Typed { body: name, why }),
        None => (None, false),
    };
    // `findings` summed over the root and its local fns (u32, saturating), as the row's.
    Ok(CollectedBody { digest, failed, findings, bytes, const_texts, locals, typed, typed_stalled, held, said, asked, verdict_capacity, held_bytes, said_bytes })
}

/// Whether a root's checked record is kept (D163 R1, D197 root 1): when its TYPES are clean (no
/// diagnostic, no gap, no refusal), whatever its borrows say. The record holds the type
/// checker's columns, which a borrow verdict never changes. A body whose borrows were refused
/// (D151 `Typed`: types whole, borrows not checked) runs (blaze-cli run_ids.rs
/// `Checked::runs`), so it needs its record; that kind was checked a second time by every run
/// before (the borrow filter here). A body with a borrow finding or a lint finding keeps its
/// record too: whether it runs is the run gate's question, asked by its class, not this one.
fn keeps_typed(types: &BodyVerdict<'_>) -> bool {
    types.is_clean()
}

/// A local fn's path below the task root. The work list puts every parent before its children.
fn local_path<'n, 'a, T>(
    reached: &[Reached<'n, T>],
    owners: &mut Option<Covariant<'a, CapMap<ItemKey, usize>>>,
    within: Option<(BodyRef<'n>, &'n str)>,
) -> Result<Option<Covariant<'a, CapString>>, TaskError> using alloc: Alloc<'a> {
    let Some((mut parent, leaf)) = within else { return Ok(None) };
    let root = reached.first().ok_or(TaskError::Write)?.listed.body;
    if parent == root {
        return Ok(Some(Covariant::new(CapString::from_str(leaf), alloc)));
    }
    // Only nested diagnostics need an index. Build it once so sibling paths never
    // rescan the reached list looking for the same parent.
    let owners = owners.get_or_insert_with(|| with alloc = alloc {
        let mut owners = Covariant::new(CapMap::with_capacity(reached.len() - 1), alloc);
        for (i, row) in reached.iter().enumerate().skip(1) {
            if let BodyRef::Free(key) = row.listed.body {
                owners.insert(key, i);
            }
        }
        owners
    });
    let mut names = crate::guarded::guard(CapVec::new(), alloc);
    let mut before = reached.len();
    while parent != root {
        let BodyRef::Free(key) = parent else { return Err(TaskError::Write) };
        let index = *owners.get().0.get(&key).ok_or(TaskError::Write)?;
        if index >= before {
            return Err(TaskError::Write);
        }
        before = index;
        let (outer, name) = reached.get(index).and_then(|row| row.within).ok_or(TaskError::Write)?;
        names.0.push(name);
        parent = outer;
    }
    let mut path = Covariant::new(CapString::new(), alloc);
    for name in names.0.iter().rev() {
        path.push_str(name);
        path.push_str("::");
    }
    path.push_str(leaf);
    Ok(Some(path))
}

/// Append one verdict's lines in print order without an intermediate list.
fn append_said<'n, 'a>(
    said: &mut Covariant<'a, CapVec<Said<'a>>>,
    verdict: &BodyVerdict<'_>,
    borrows: &BorrowVerdict<'_>,
    names: &'n Records<'n>,
    keys: &Keys,
    mut local_path: impl FnMut() -> Result<Option<Covariant<'a, CapString>>, TaskError>,
) -> Result<(), TaskError> {
    let alloc = said.get().1;
    let text = |s: &str| with alloc = alloc { Covariant::new(CapString::from_str(s), alloc) };
    let first = said.len();
    let mut push = |what, start, end, words| -> Result<(), TaskError> {
        let within = if said.len() == first {
            local_path()?
        } else {
            said.as_slice().get(first).ok_or(TaskError::Write)?.within.as_ref().map(|path| text(path.as_str()))
        };
        with alloc = alloc { said.push(Said { within, what, start, end, words }) };
        Ok(())
    };
    for d in verdict.diagnostics.iter() {
        push(SaidWhat::Type { code: d.code }, d.start, d.end, text(d.text.as_str()))?;
    }
    for d in verdict.findings.iter() {
        push(SaidWhat::Lint { lint: d.lint }, d.start, d.end, text(d.text.as_str()))?;
    }
    if let Some(refused) = &verdict.refused {
        let cause = super::super::said::refused_cause(names, keys, refused);
        let words = super::super::said::refused_words(names, refused);
        push(SaidWhat::NotChecked { cause: text(&cause) }, 0, 0, text(&words))?;
    } else if let Some(words) = super::super::said::gap_words(&verdict.gaps) {
        push(SaidWhat::NotChecked { cause: text(super::super::said::GAP_CAUSE) }, 0, 0, text(&words))?;
    }
    // The three parts of a borrow finding (rule 19): the conflicting action is the finding's
    // own range and words; the borrow and the later use follow, item-relative (rule 71) until
    // the printer places them (blaze-cli engine_bodies.rs `found_of`).
    for d in borrows.findings.iter() {
        let mut words = text(d.text);
        if let Some((start, end)) = d.borrowed {
            write!(words, "; the borrow is taken at {start}..{end}").map_err(|_| TaskError::Write)?;
        }
        match d.kept {
            Some(KeptAt::Use { start, end }) => write!(words, "; the borrow is later used at {start}..{end}"),
            Some(KeptAt::Signature) => write!(words, "; the borrow must outlive the call: a lifetime of the signature holds it"),
            Some(KeptAt::Unfound) => write!(words, "; the use that keeps the borrow live was not found (blaze-flow loans.rs `loan_parts`: an origin holding it is live, yet no use and no signature lifetime was reached)"),
            None => Ok(()),
        }
        .map_err(|_| TaskError::Write)?;
        if d.borrowed.is_some() {
            with alloc = alloc { words.push_str(" (byte ranges within the item)") };
        }
        push(SaidWhat::Borrow { code: d.code }, d.start, d.end, words)?;
    }
    if let Some(refused) = borrows.refused.as_ref().filter(|refused| !matches!(refused, BorrowRefused::Untyped(_))) {
        let (start, end) = refused.range().unwrap_or((0, 0));
        let mut words = Covariant::new(CapString::new(), alloc);
        match refused {
            BorrowRefused::Bound(bound @ blaze_flow::Bound::TierTwo { function, .. }) =>
                write!(words, "{}", bound.in_function(ItemShown::of(names, keys, *function))),
            // Rule 19: an unknown variance names its ADT by path; the `[Unified/VarianceUnknown]`
            // class prefix stays first, so refusals still split by it.
            BorrowRefused::Stricter(step) => {
                if let blaze_borrow::lower::Form::Unified { why: blaze_borrow::lower::Unified::VarianceUnknown { adt } } = step.form {
                    write!(words, "{refused} (variance of `{}` unknown)", ItemShown::of(names, keys, adt))
                } else {
                    write!(words, "{refused}")
                }
            },
            BorrowRefused::Bound(blaze_flow::Bound::InvalidFlow { .. } | blaze_flow::Bound::Passes { .. })
            | BorrowRefused::Untyped(_) | BorrowRefused::FactUnknown { .. } | BorrowRefused::FactUnread(_)
            | BorrowRefused::TypeTable(_) | BorrowRefused::Lower(_) | BorrowRefused::NestedOutlives { .. }
            | BorrowRefused::AdtNotMade { .. } | BorrowRefused::LinearUngathered { .. }
            | BorrowRefused::RegionsUnread { .. } | BorrowRefused::CallUnrelated { .. } => write!(words, "{refused}"),
        }.map_err(|_| TaskError::Write)?;
        push(SaidWhat::BorrowsNotChecked, start, end, words)?;
    }
    Ok(())
}

/// Whether [`verdict_bytes`] holds the digest of the body's facts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Facts {
    Digest,
    /// Left out: to compare two impl indexes whose lookups read other buckets for one answer.
    Left,
}

/// A body's verdict and borrow verdict as canonical bytes: what a body result's `out` digests.
pub fn verdict_bytes<'a>(verdict: &BodyVerdict<'_>, borrows: &BorrowVerdict<'_>, facts: Facts, alloc: Alloc<'a>) -> Result<Covariant<'a, CapVec<u8>>, TaskError> {
    let mut text = Covariant::new(CapString::new(), alloc);
    write_verdict(&mut text, verdict, borrows, facts)?;
    Ok(Covariant::new(replace_linear(&mut *text, CapString::new()).into_bytes(), alloc))
}

fn write_verdict(text: &mut Covariant<'_, CapString>, verdict: &BodyVerdict<'_>, borrows: &BorrowVerdict<'_>, facts: Facts) -> Result<(), TaskError> {
    write!(text, "diagnostics {:?}\nfindings {:?}\ngaps {:?}\nrefused {:?}\nborrows {:?}\n", verdict.diagnostics, verdict.findings, verdict.gaps, verdict.refused, borrows).map_err(|_| TaskError::Write)?;
    if facts == Facts::Digest {
        write!(text, "reads {:?}\n", verdict.reads).map_err(|_| TaskError::Write)?;
    }
    Ok(())
}

/// The body a `BodyCheck` name's subject (an item key) is, found by its item's cells.
fn body_of<'n>(view: Tables<'_, 'n>, name: Name) -> Result<BodyRef<'n>, TaskError> {
    if name.kind != Kind::BodyCheck {
        return Err(TaskError::NotABody { name });
    }
    let key = ItemKey(name.subject);
    // A member: its kind is its row in the owner's members cell (no items row of its own).
    if let Some((owner, member)) = view.member_owner(key) {
        let is_trait = view.kind_of_item(owner) == Some(ItemKind::Trait);
        let mut kind = None;
        view.each_member(owner, &mut |m| {
            if m.key == key {
                kind = Some(m.kind);
            }
        });
        let kind = match kind.and_then(member_kind) {
            Some(MemberKind::Fn) => MemberKind::Fn,
            Some(MemberKind::Const) => MemberKind::Const,
            Some(MemberKind::Type | MemberKind::Ctor | MemberKind::Anon) | None => return Err(TaskError::NotABody { name }),
        };
        return Ok(BodyRef::Member { container: owner, is_trait, kind, name: member });
    }
    match view.kind_of_item(key).ok_or(TaskError::NotABody { name })? {
        ItemKind::Function | ItemKind::Const | ItemKind::Static => Ok(BodyRef::Free(key)),
        ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait | ItemKind::Impl
        | ItemKind::TypeAlias | ItemKind::Module | ItemKind::MacroRules | ItemKind::Use
        | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::Macro2
        | ItemKind::TraitAlias | ItemKind::ExternBlock | ItemKind::MacroCall | ItemKind::Error
        | ItemKind::Unhandled => Err(TaskError::NotABody { name }),
    }
}

/// The read a body fact is beyond what the view recorded: a fact of an item's head (its
/// signature, predicates, ADT, impl header, constant, ..) by the item's checker key, and an
/// impl table bucket. Names facts (paths, traits in scope, lang paths) were recorded by the
/// view as asked; a fact of the body's own closures and async blocks is its own.
///
/// THE CELL is the one that holds the fact, by the key's class (by_origin.rs [`FactHolder`],
/// told once over every kind):
/// - a kind with a head: its head cell (head.rs [`fact_cell`], FI's one home): a
///   constructor's is its ADT's, a trait member's its trait's, an impl constant's its impl's.
///   ONE PART: a head cell is read whole (head.rs `cell_id`, part 0), whatever the fact's kind;
/// - a kind with no head (a module, a `use`, a macro, ..): its names cell `Item { key }`,
///   which holds all a check takes of it (that it is there, and of which kind). Before, such a
///   key was asked for a head cell no want makes (`NoHead(.., Module)`) and the body refused;
/// - an anonymous constant: no cell. Its fact is a function of its key and of reads the task
///   records anyway ([`FactHolder::OwnKey`]). Before, its fact was sent to its MODULE's head
///   cell (`KeyKind::Anon`'s `module`), which no want makes: every body whose store filed an
///   anonymous constant (an array length or a repeat count written as an expression, in its
///   own text or in a head or constant it lowered) was refused, 467 of them on the
///   1,100-crate workspace (g190500).
fn fact_kind_has_read(kind: FactKind) -> bool {
    use FactKind as K;
    matches!(
        kind,
        K::Head
            | K::Predicates
            | K::Adt
            | K::ImplHeader
            | K::AssocItem
            | K::Const
            | K::Opaque
            | K::Attrs
            | K::TraitDef
            | K::AssocParent
            | K::ConstHolds
            | K::ConstParams
            | K::AssocGenerics
            | K::BorrowAdt
            | K::BorrowHead
            | K::TypeAlias
            | K::FieldDefaults
            | K::MemberVisible
            | K::MemberUnstable
            | K::AdtHeader
            | K::SameCrate
    )
}

fn fact_read<'n>(names: &'n Records<'n>, keys: &Keys, kind: FactKind, key: u128, owner: Option<(blaze_typeck::ItemKey, u32)>, alloc: Alloc<'_>) -> Result<Option<TableRead>, TaskError> {
    if !fact_kind_has_read(kind) || key == 0 {
        return Ok(None);
    }
    let key = blaze_typeck::ItemKey(key);
    let fact = owner.map_or(key, |(holder, _)| holder);
    let refused = |error: FreezeError| TaskError::Cell { key, ask: CellAsk::Fact(kind), holder: fact, shown: FactDefinition::of(names, key, owner, alloc), error };
    let class = kind_of_key(names, keys, fact).map_err(|error| refused(FreezeError::failed(FreezeFailure::NoWant { key: fact, error })))?;
    match fact_holder(class) {
        // A block item's head comes from the enclosing body's text. No Signature task
        // publishes it; reads made while checking it go to this task's recorder.
        FactHolder::Head if keys.local_kind(fact).is_some() => Ok(None),
        FactHolder::Head => {
            let want = fact_cell(names, keys, fact).map_err(refused)?;
            let id = head_cell_id(want);
            let mut item = [0u8; 16];
            item.copy_from_slice(id.of.subject.0.get(..16).ok_or(TaskError::Write)?);
            Ok(Some(TableRead::Head { item, part: 0 }))
        }
        FactHolder::Names { lib, .. } => Ok(Some(TableRead::Names(NameCell::Item { key: lib }))),
        FactHolder::OwnKey => Ok(None),
    }
}

/// A read as the engine names it (recorder.rs [`ReadOf`]): a names read (the lang rows too) is a cell of
/// its crate's `CrateScope` record, a head read a cell of the item's `Signature`, an impl read
/// a cell of its crate's `ImplBucket` table (all zero: the fact of the whole graph).
pub fn cell_id(view: Tables<'_, '_>, read: TableRead) -> Result<Option<CellId>, TaskError> {
    let records = view.records();
    // RecordItems indexes crate keys by their first eight bytes. An impl table carries
    // sixteen, so also verify its full prefix against the indexed crate.
    let crate_by = |prefix: &[u8]| {
        let mut bytes = [0; 32];
        bytes.get_mut(..prefix.len())?.copy_from_slice(prefix);
        let at = records.crate_of(ItemKey(ContentId(bytes)))?;
        records.crate_key(at).filter(|key| key.0.0.starts_with(prefix))
    };
    let of = match read.of() {
        // A builtin type's cell (`u32`'s item) is the language's, in no crate's record: the
        // toolchain every key covers fixes it, so no edit moves it.
        ReadOf::Names { krate } if krate == blaze_scope::BUILTIN_PREFIX => return Ok(None),
        ReadOf::Names { krate } => {
            // The crate's names task by its one name (blaze-drive key.rs): before, the raw key
            // was the subject, a name no task defines, so a names edit dirtied no body.
            let key = crate_by(&krate).ok_or(TaskError::NoCrate { prefix: krate })?;
            blaze_drive::key::crate_scope_name(&key)
        }
        ReadOf::Source { key } if key.crate_prefix() == blaze_scope::BUILTIN_PREFIX => return Ok(None),
        ReadOf::Source { key } => blaze_drive::key::fact_of(&key.0.0),
        ReadOf::File { krate, .. } if krate == blaze_scope::BUILTIN_PREFIX => return Ok(None),
        ReadOf::File { krate, file } => {
            let mut bytes = [0; 32];
            bytes.get_mut(..8).ok_or(TaskError::Write)?.copy_from_slice(&krate);
            let at = records.crate_of(ItemKey(ContentId(bytes))).ok_or(TaskError::NoCrate { prefix: krate })?;
            let key = records
                .crate_key(at)
                .filter(|key| key.0.0.starts_with(&krate))
                .ok_or(TaskError::NoCrate { prefix: krate })?;
            let of = match records.file_paths(at, file) {
                Some(paths) => {
                    let path = paths.shown.strip_prefix("/0/").unwrap_or(paths.shown);
                    Name::file(path.as_bytes())
                }
                None => blaze_drive::key::crate_scope_name(&key),
            };
            return Ok(Some(CellId { of, cell: Cell([0; 16]) }));
        }
        ReadOf::Head { item } => super::head::signature_name(item),
        ReadOf::Impls { krate } if krate == [0; 16] => Name::new(Kind::ImplBucket, ABSENT),
        ReadOf::Impls { krate } => impls_name(view, krate)?,
    };
    Ok(Some(CellId { of, cell: Cell(read.cell()) }))
}

/// The impl-tables task's name of the crate whose key starts with `krate` (sixteen bytes; the
/// record index is by the first eight, so the full prefix is verified): [`impl_tables_name`],
/// one BLAKE3 of the crate key. [`ReadIds`] keeps it per crate, so a body's many impl reads of
/// one crate (one per cell) hash it once.
fn impls_name(view: Tables<'_, '_>, krate: [u8; 16]) -> Result<Name, TaskError> {
    let records = view.records();
    let mut bytes = [0; 32];
    bytes.get_mut(..16).ok_or(TaskError::Write)?.copy_from_slice(&krate);
    let mut prefix = [0u8; 8];
    prefix.copy_from_slice(krate.get(..8).ok_or(TaskError::Write)?);
    let key = records
        .crate_of(ItemKey(ContentId(bytes)))
        .and_then(|at| records.crate_key(at))
        .filter(|key| key.0.0.starts_with(&krate))
        .ok_or(TaskError::NoCrate { prefix })?;
    Ok(impl_tables_name(key))
}

/// One immutable scope's translation from recorder keys to engine IDs. The table keeps at
/// most 65,536 keys (including builtins with no cell). A miss at capacity clears it in place.
/// Clearing changes only the amount of work: every miss uses the same canonical `cell_id`.
pub struct ReadIds<'t, 'n, 'a> {
    tables: Tables<'t, 'n>,
    ids: Covariant<'a, CapMap<TableRead, Option<CellId>>>,
    /// Per crate (its key's first sixteen bytes), its impl-tables task's name ([`impls_name`]):
    /// one hash per crate, answered directly without populating or evicting `ids`.
    impl_names: Covariant<'a, CapMap<[u8; 16], Name>>,
    /// Per crate (its key's first eight bytes), its `CrateScope` task's name for `NameCell::Root`,
    /// answered directly without populating or evicting `ids`.
    scope_names: Covariant<'a, CapMap<[u8; 8], Name>>,
    made: u64,
    hits: u64,
}

impl<'t, 'n, 'a> ReadIds<'t, 'n, 'a> {
    const LIMIT: usize = 1 << 16;

    pub fn new(tables: Tables<'t, 'n>, alloc: Alloc<'a>) -> Self {
        Self {
            tables,
            ids: Covariant::new(CapMap::new(), alloc),
            impl_names: Covariant::new(CapMap::new(), alloc),
            scope_names: Covariant::new(CapMap::new(), alloc),
            made: 0,
            hits: 0,
        }
    }

    pub fn id(&mut self, read: TableRead) -> Result<Option<CellId>, TaskError> {
        match read {
            TableRead::Impls { krate, bucket } => {
                if krate == [0; 16] {
                    self.hits += 1;
                    return Ok(Some(CellId { of: Name::new(Kind::ImplBucket, ABSENT), cell: Cell(bucket) }));
                }
                let of = match self.impl_names.get().0.get(&krate) {
                    Some(&of) => {
                        self.hits += 1;
                        of
                    }
                    None => {
                        let of = impls_name(self.tables, krate)?;
                        if self.impl_names.len() == Self::LIMIT {
                            self.impl_names.clear();
                        }
                        with alloc = self.impl_names.get().1 { self.impl_names.insert(krate, of); }
                        self.made += 1;
                        of
                    }
                };
                return Ok(Some(CellId { of, cell: Cell(bucket) }));
            }
            TableRead::Names(NameCell::Root { krate }) => {
                if krate == blaze_scope::BUILTIN_PREFIX {
                    self.hits += 1;
                    return Ok(None);
                }
                let of = match self.scope_names.get().0.get(&krate) {
                    Some(&of) => {
                        self.hits += 1;
                        of
                    }
                    None => {
                        let records = self.tables.records();
                        let mut bytes = [0; 32];
                        bytes.get_mut(..8).ok_or(TaskError::Write)?.copy_from_slice(&krate);
                        let key = records
                            .crate_of(ItemKey(ContentId(bytes)))
                            .and_then(|at| records.crate_key(at))
                            .filter(|key| key.0.0.starts_with(&krate))
                            .ok_or(TaskError::NoCrate { prefix: krate })?;
                        let of = blaze_drive::key::crate_scope_name(&key);
                        if self.scope_names.len() == Self::LIMIT {
                            self.scope_names.clear();
                        }
                        with alloc = self.scope_names.get().1 { self.scope_names.insert(krate, of); }
                        self.made += 1;
                        of
                    }
                };
                return Ok(Some(CellId { of, cell: Cell(read.cell()) }));
            }
            TableRead::Signature { .. } | TableRead::Text { .. } | TableRead::Head { .. } | TableRead::File { .. }
            | TableRead::Names(
                NameCell::Binding { .. } | NameCell::Module { .. } | NameCell::Textual { .. }
                | NameCell::Item { .. } | NameCell::Members { .. } | NameCell::MemberOf { .. }
                | NameCell::Variants { .. } | NameCell::Expansion { .. } | NameCell::VariantOf { .. }
                | NameCell::Beginning { .. } | NameCell::Lang { .. } | NameCell::Incoherent { .. }
                | NameCell::InternalSymbols { .. } | NameCell::Links { .. } | NameCell::ImplRows { .. }
                | NameCell::Files { .. } | NameCell::Extensions { .. } | NameCell::CfgAtoms { .. }
                | NameCell::Exports { .. } | NameCell::Whole { .. }
            ) => {}
        }
        if let Some(id) = self.ids.get().0.get(&read) {
            self.hits += 1;
            return Ok(*id);
        }
        let id = cell_id(self.tables, read)?;
        if self.ids.len() == Self::LIMIT {
            self.ids.clear();
        }
        with alloc = self.ids.get().1 { self.ids.insert(read, id); }
        self.made += u64::from(id.is_some());
        Ok(id)
    }

    pub fn counts(&self) -> (u64, u64) {
        (self.made, self.hits)
    }
}

/// Keep the verified AIR of a checked function beside its body facts.
pub fn keep_checked<'a>(
    view: &blaze_typeck::BodyView<'_>,
    checked: &blaze_typeck::Checked<'_>,
    sig: &blaze_typeck::FnSig<'_>,
    subst: &mut blaze_build::Subst<'_, '_>,
    adts: &dyn blaze_build::Adts,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<u8>>, blaze_build::BuildError> {
    super::super::borrows::lower_and_encode_air(view, checked, sig, subst, adts, alloc)
}

/// Keep the verified AIR for the given frontend row.
pub fn keep_frontend_body<'a, P: crate::seam::FrontEnd>(
    program: &P,
    row: usize,
    checked: &blaze_typeck::Checked<'_>,
    subst: &mut blaze_build::Subst<'_, '_>,
    adts: &dyn blaze_build::Adts,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<u8>>, blaze_build::BuildError> {
    let function = program.function(row).ok_or(blaze_build::BuildError::Malformed {
        what: "missing checked function row for AIR",
    })?;
    let (body, _) = function.body.ok_or(blaze_build::BuildError::Malformed {
        what: "a checked function without a body to keep in AIR",
    })?;
    let view = body.view(program.body_types(row));
    let sig = program.sig(row).ok_or(blaze_build::BuildError::Malformed {
        what: "missing checked function signature for AIR",
    })?;
    keep_checked(&view, checked, &sig, subst, adts, alloc)
}

#[cfg(test)]
mod read_id_tests {
    use super::{
        ABSENT, Alloc, BodyFrame, BodyRef, BulkKeyer, CapString, CapVec, Cell, CellId, CoarseRead,
        ContentId, Cost, Covariant, FactKind, Front2, HeadSeed, Index, ItemKey, ItemKind, Keys,
        Kind, Made, Make, MakeRefused, Name, NameCell, NamesSource, NeedsMet, ObservedReads,
        PlacedCell, ProjectWorld, ReadIds, ReadKeyer, ReadSink, Recorder, RecorderOpts, Records,
        STRETCH_FRONT_MAGIC, SVec, SaidWhat, StretchFront, StretchFrontError, StretchStore,
        StretchStoreOpts, TableRead, Tables, Task, TaskError, Texts, UNKNOWN_POINTER_REASONS,
        cell_id, check_body_item, check_body_reads, check_body_split, encode_pointer,
        encode_table_read, oracle_heads, oracle_seed, record_body_met, release_oracle_seed,
    };
    use crate::guarded::OwnedVec;
    use super::super::head_tests::{CORE_AT, a, world_of};
    use super::super::view::TablesOpts;

    #[test]
    fn sibling_items_return_only_new_cells_and_keep_their_own_verdicts() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;

        let (records, _, frame) = world_of("#![no_std]\npub fn base() -> u8 { 1u8 }\npub fn left() -> u8 { base() }\npub fn right() -> u16 { base() }");
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let frame = BodyFrame { frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::All, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let heads = cells(records);
        let mut entry = Recorder::new(RecorderOpts { alloc: a() });
        let mut encoding = Covariant::new(CapString::new(), a());
        let mut union = std::collections::BTreeSet::new();
        for label in ["left", "right"] {
            let key = crate::must_some(heads.iter().map(|want| want.key()).find(|&key| records.name_of(key) == Some(label)), "fixture function");
            let task = Task { planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) }, key: Key(ABSENT) };
            let alone = crate::must_ok(check_body_reads(tables, &task, &frame, a()), "item checked alone");
            let together = crate::must_ok(check_body_item(tables, &task, &frame, a(), &mut entry, None, &mut encoding, None), "item checked in the entry");
            let fresh: std::collections::BTreeSet<_> = alone.reads.iter().copied().filter(|key| union.insert(*key)).collect();
            assert_eq!(together.reads.iter().copied().collect::<std::collections::BTreeSet<_>>(), fresh);
            assert_eq!(together.reads.len(), fresh.len());
            if label == "left" {
                assert_eq!(together.read_tally.offered, alone.read_tally.offered);
            } else {
                // Recorder-persistent `SeenFilter`s suppress re-offering cells already recorded
                // by earlier siblings in the same entry while keeping every fresh cell.
                assert!(
                    together.read_tally.offered < alone.read_tally.offered
                        && together.read_tally.offered >= blaze_own::Int::widen_to::<u64>(fresh.len()),
                    "recorder-persistent filters should cut redundant offers on sibling {label}: offered={}, alone={}, fresh={}",
                    together.read_tally.offered,
                    alone.read_tally.offered,
                    fresh.len()
                );
            }
            assert_eq!(together.read_tally.kept, blaze_own::Int::widen_to::<u64>(fresh.len()));
            assert_eq!(together.out, alone.out);
            assert_eq!(together.said.iter().filter(|line| matches!(line.what, SaidWhat::Type { code: "E0308" })).count(), usize::from(label == "right"));
            if label == "right" {
                assert!(fresh.len() < alone.reads.len(), "both siblings depend on base");
            }
        }
        std::println!("shared cells kept once; left checks, right reports E0308");
    }

    #[test]
    fn resetting_the_stretch_memo_preserves_cell_identity() {
        let (records, _, _) = world_of("#![no_std]\npub fn f() {}");
        let recorder = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &recorder });
        let read = TableRead::Names(NameCell::Lang { krate: crate::must_some(records.crate_key(CORE_AT), "fixture core").prefix() });
        let expected = crate::must_some(crate::must_ok(cell_id(tables, read), "core belongs to this scope"), "core's lang cell");
        let mut memo = ReadIds::new(tables, a());
        assert_eq!(crate::must_ok(memo.id(read), "place lang read"), Some(expected));
        assert_eq!(crate::must_ok(memo.id(read), "place lang read"), Some(expected));
        assert_eq!(memo.counts(), (1, 1));
        for at in 1..=ReadIds::LIMIT {
            let _ = crate::must_ok(memo.id(TableRead::Head { item: blaze_own::Int::widen_to::<u128>(at).to_be_bytes(), part: 0 }), "place read ID");
        }
        assert_eq!(memo.ids.len(), 1, "the first miss at capacity resets the table");
        assert_eq!(crate::must_ok(memo.id(read), "place lang read"), Some(expected));
        assert_eq!(memo.counts(), (blaze_own::Int::widen_to::<u64>(ReadIds::LIMIT) + 2, 1));
        std::println!("read ID unchanged after 65,536 entries and a reset");
    }

    #[test]
    fn impls_and_root_reads_bypass_and_do_not_evict_the_ids_table() {
        let (records, _, _) = world_of("#![no_std]\npub fn f() {}");
        let recorder = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &recorder });
        let Some(core_key) = records.crate_key(CORE_AT) else {
            assert!(false, "fixture core key");
            return;
        };
        let mut krate16 = [0u8; 16];
        krate16.copy_from_slice(&core_key.0.0[..16]);
        let lang_read = TableRead::Names(NameCell::Lang { krate: core_key.prefix() });
        let root_read = TableRead::Names(NameCell::Root { krate: core_key.prefix() });
        let mut memo = ReadIds::new(tables, a());
        assert_eq!(memo.id(lang_read).ok(), cell_id(tables, lang_read).ok());
        assert_eq!(memo.ids.len(), 1);
        assert_eq!(memo.id(root_read).ok(), cell_id(tables, root_read).ok());
        assert_eq!(memo.ids.len(), 1, "NameCell::Root must not populate `ids`");
        for i in 0u32..512 {
            let mut bucket = [0u8; 16];
            bucket[..4].copy_from_slice(&i.to_be_bytes());
            let impl_read = TableRead::Impls { krate: krate16, bucket };
            assert_eq!(memo.id(impl_read).ok(), cell_id(tables, impl_read).ok());
        }
        let absent_impl = TableRead::Impls { krate: [0; 16], bucket: [7; 16] };
        assert_eq!(memo.id(absent_impl).ok(), cell_id(tables, absent_impl).ok());
        assert_eq!(memo.ids.len(), 1, "TableRead::Impls must not populate or evict `ids`");
    }

    #[test]
    fn stretch_store_reused_matches_fresh_forward_and_reversed() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;

        let src = "\
#![no_std]
pub trait Score {
    type Out;
    fn score(&self) -> Self::Out;
}
pub struct Pair<T> {
    pub left: T,
    pub right: T,
}
impl Score for Pair<u8> {
    type Out = u8;
    fn score(&self) -> u8 {
        self.left
    }
}
pub fn use_score<T: Score>(x: &T) -> T::Out {
    x.score()
}
pub fn base(p: Pair<u8>) -> u8 {
    use_score(&p)
}
pub fn alpha() -> u8 {
    let p = Pair { left: 1u8, right: 2u8 };
    base(p)
}
pub fn beta_with_local() -> u8 {
    fn inner(x: u8) -> u8 {
        x
    }
    let p = Pair { left: inner(3u8), right: 4u8 };
    base(p)
}
pub fn gamma_err() -> u16 {
    let p = Pair { left: 5u8, right: 6u8 };
    base(p)
}";
        let (records, _, body_frame) = world_of(src);
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let base_tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let base_frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let seed: &'static _ = body_frame.alloc(super::super::seeds::Freezing::new(records, oracle_heads(base_tables, &base_frame)));
        let heads = cells(records);
        let names = ["base", "alpha", "beta_with_local", "gamma_err"];
        let mut tasks: OwnedVec<'static, (&str, Task)> = OwnedVec::new_in(a());
        for label in names {
            let Some(key) = heads.iter().map(|want| want.key()).find(|&key| records.name_of(key) == Some(label)) else {
                panic!("missing fixture function {label}");
            };
            tasks.push_in((
                label,
                Task { planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) }, key: Key(ABSENT) },
            ));
        }

        fn check_once<'n>(
            records: &'n super::super::super::source::Records<'n>,
            unused: &Recorder<'_>,
            frame: &BodyFrame<'n>,
            task: &Task,
            scratch: &mut blaze_mem::Frame,
            reuse: Option<&mut StretchStore<'n>>,
        ) -> (ContentId, bool, u32, OwnedVec<'static, TableRead>, OwnedVec<'static, ItemKey>, Option<OwnedVec<'static, u8>>) {
            let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: unused });
            scratch.reset();
            let erased = blaze_own::Erased::new(&*scratch);
            let w = erased.handle();
            let mut rec = Recorder::new(RecorderOpts { alloc: w });
            let mut enc = Covariant::new(CapString::new(), w);
            let got = match check_body_item(tables, task, frame, w, &mut rec, None, &mut enc, reuse) {
                Ok(got) => got,
                Err(error) => panic!("fixture body check failed: {error}"),
            };
            let mut reads = OwnedVec::from_slice_in(got.reads.as_slice(), a());
            reads.sort_unstable();
            let locals = OwnedVec::from_slice_in(got.locals.as_slice(), a());
            let typed = got.typed.as_ref().map(|b| OwnedVec::from_slice_in(b.as_slice(), a()));
            (got.out, got.failed, got.findings, reads, locals, typed)
        }
        let frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: Some(seed), sources: None, goals: None, prepared: None, front: None, body_scopes: None };

        let Ok(mut scratch) = blaze_mem::Frame::with_reserve(32 << 20, blaze_mem::Tag::Diagnostics) else {
            panic!("test scratch frame reservation failed");
        };
        let mut fresh_results = OwnedVec::new_in(a());
        for &(label, ref task) in tasks.iter() {
            fresh_results.push_in((label, check_once(records, &unused, &frame, task, &mut scratch, None)));
        }

        // Forward reuse across all 4 bodies (including one with a body-local fn).
        let Ok(mut forward_store) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
            panic!("forward StretchStore reservation failed");
        };
        for ((label, task), (_, expected)) in tasks.iter().zip(fresh_results.iter()) {
            let got = check_once(records, &unused, &frame, task, &mut scratch, Some(&mut forward_store));
            assert_eq!(got.0, expected.0, "forward out mismatch on {label}");
            assert_eq!(got.1, expected.1, "forward failed mismatch on {label}");
            assert_eq!(got.2, expected.2, "forward findings mismatch on {label}");
            assert_eq!(got.3, expected.3, "forward reads mismatch on {label}");
            assert_eq!(got.4, expected.4, "forward locals mismatch on {label}");
            assert_eq!(got.5, expected.5, "forward typed mismatch on {label}");
        }
        assert_eq!(forward_store.rollovers(), 0, "surgical body-local cleanup must not taint stretch store");
        assert!(forward_store.used() > 0, "reused store retains persistent heads");

        // Reversed reuse across all 4 bodies.
        let Ok(mut reverse_store) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
            panic!("reverse StretchStore reservation failed");
        };
        for ((label, task), (_, expected)) in tasks.iter().rev().zip(fresh_results.iter().rev()) {
            let got = check_once(records, &unused, &frame, task, &mut scratch, Some(&mut reverse_store));
            assert_eq!(got.0, expected.0, "reversed out mismatch on {label}");
            assert_eq!(got.1, expected.1, "reversed failed mismatch on {label}");
            assert_eq!(got.2, expected.2, "reversed findings mismatch on {label}");
            assert_eq!(got.3, expected.3, "reversed reads mismatch on {label}");
            assert_eq!(got.4, expected.4, "reversed locals mismatch on {label}");
            assert_eq!(got.5, expected.5, "reversed typed mismatch on {label}");
        }
        assert_eq!(reverse_store.rollovers(), 0, "reversed reuse must not taint stretch store");

        // Combined StretchStore + GoalTable(ReplayMode::SameScope) in forward and reversed order.
        let goals: &'static _ = body_frame.alloc(super::super::goals::GoalTable::new_in(
            super::super::goals::GoalTableOpts { share: super::super::goals::share_opts_same_scope(), most: super::super::goals::MOST_GOALS },
            blaze_own::testing::heap().shared(),
        ));
        let shared_frame = BodyFrame { goals: Some(goals), ..frame };
        let Ok(mut shared_fwd) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
            panic!("shared forward StretchStore reservation failed");
        };
        for ((label, task), (_, expected)) in tasks.iter().zip(fresh_results.iter()) {
            let got = check_once(records, &unused, &shared_frame, task, &mut scratch, Some(&mut shared_fwd));
            assert_eq!(got.0, expected.0, "shared forward out mismatch on {label}");
            assert_eq!(got.1, expected.1, "shared forward failed mismatch on {label}");
            assert_eq!(got.2, expected.2, "shared forward findings mismatch on {label}");
            assert_eq!(got.3, expected.3, "shared forward reads mismatch on {label}");
            assert_eq!(got.4, expected.4, "shared forward locals mismatch on {label}");
            assert_eq!(got.5, expected.5, "shared forward typed mismatch on {label}");
        }
        let Ok(mut shared_rev) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
            panic!("shared reverse StretchStore reservation failed");
        };
        for ((label, task), (_, expected)) in tasks.iter().rev().zip(fresh_results.iter().rev()) {
            let got = check_once(records, &unused, &shared_frame, task, &mut scratch, Some(&mut shared_rev));
            assert_eq!(got.0, expected.0, "shared reversed out mismatch on {label}");
            assert_eq!(got.1, expected.1, "shared reversed failed mismatch on {label}");
            assert_eq!(got.2, expected.2, "shared reversed findings mismatch on {label}");
            assert_eq!(got.3, expected.3, "shared reversed reads mismatch on {label}");
            assert_eq!(got.4, expected.4, "shared reversed locals mismatch on {label}");
            assert_eq!(got.5, expected.5, "shared reversed typed mismatch on {label}");
        }
    }

    #[test]
    fn stretch_store_cap_rollover_resets_heads_frame_and_preserves_outputs() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;

        let src = "#![no_std]\npub fn base() -> u8 { 1u8 }\npub fn one() -> u8 { base() }\npub fn two() -> u8 { one() }";
        let (records, _, body_frame) = world_of(src);
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let base_tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let base_frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let seed: &'static _ = body_frame.alloc(super::super::seeds::Freezing::new(records, oracle_heads(base_tables, &base_frame)));
        let heads = cells(records);
        fn run_item<'n>(
            records: &'n super::super::super::source::Records<'n>,
            unused: &Recorder<'_>,
            frame: &BodyFrame<'n>,
            task: &Task,
            scratch: &mut blaze_mem::Frame,
            reuse: Option<&mut StretchStore<'n>>,
        ) -> (ContentId, OwnedVec<'static, TableRead>) {
            let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: unused });
            scratch.reset();
            let erased = blaze_own::Erased::new(&*scratch);
            let w = erased.handle();
            let mut rec = Recorder::new(RecorderOpts { alloc: w });
            let mut enc = Covariant::new(CapString::new(), w);
            let got = match check_body_item(tables, task, frame, w, &mut rec, None, &mut enc, reuse) {
                Ok(got) => got,
                Err(error) => panic!("check failed: {error}"),
            };
            let mut reads = OwnedVec::from_slice_in(got.reads.as_slice(), a());
            reads.sort_unstable();
            (got.out, reads)
        }
        let frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: Some(seed), sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let Ok(mut scratch) = blaze_mem::Frame::with_reserve(32 << 20, blaze_mem::Tag::Diagnostics) else {
            panic!("test scratch frame reservation failed");
        };
        let Ok(mut capped) = StretchStore::new(StretchStoreOpts { reserve: 16 << 20, cap: 1, keep: 4 << 10, alloc: a() }) else {
            panic!("capped StretchStore reservation failed");
        };
        for label in ["base", "one", "two"] {
            let Some(key) = heads.iter().map(|want| want.key()).find(|&key| records.name_of(key) == Some(label)) else {
                panic!("missing fixture function {label}");
            };
            let task = Task { planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) }, key: Key(ABSENT) };
            let (fresh_out, fresh_reads) = run_item(records, &unused, &frame, &task, &mut scratch, None);
            let (reused_out, reused_reads) = run_item(records, &unused, &frame, &task, &mut scratch, Some(&mut capped));
            assert_eq!(reused_out, fresh_out, "capped rollover out mismatch on {label}");
            assert_eq!(reused_reads, fresh_reads, "capped rollover reads mismatch on {label}");
            assert_eq!(capped.used(), 0, "heads_frame must be reset after cap rollover on {label}");
        }
        assert_eq!(capped.rollovers(), 3, "each body past 1-byte cap must trigger rollover");
    }

    /// Determinism oracle for stretch-reused [`blaze_typeck::infer::FactCache`] inside
    /// [`StretchStore`] (rule 25, rule 78): exercises supertraits, associated types, concrete and
    /// blanket impls, ADTs, fn sigs, lang items, body-local (`INNER`) structs/impls, opaque return
    /// types, and diagnostics under BOTH `impls: None` AND a real `TableSet` (`impls: Some(...)`),
    /// proving 100% identical outputs, findings, locals, typed records, and sorted read lists in
    /// forward and reversed execution orders (also exercising `SharedBindingKeys`).
    #[test]
    fn stretch_store_fact_cache_reuse_determinism_oracle() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;
        use super::super::recorder::SharedBindingKeys;

        let src = "\
#![no_std]
pub trait Base {
    fn base_val(&self) -> u8;
}
pub trait Sub: Base {
    type Out;
    fn sub_val(&self) -> Self::Out;
}
pub struct Wrap<T> {
    pub inner: T,
}
pub enum Choice {
    Left(u8),
    Right(u8),
}
impl Base for u8 {
    fn base_val(&self) -> u8 {
        *self
    }
}
impl<T: Base> Base for Wrap<T> {
    fn base_val(&self) -> u8 {
        self.inner.base_val()
    }
}
impl<T: Base> Sub for Wrap<T> {
    type Out = u8;
    fn sub_val(&self) -> u8 {
        self.base_val()
    }
}
pub fn via_sub<T: Sub>(x: &T) -> T::Out {
    x.sub_val()
}
pub fn mk_opaque(v: u8) -> impl Base {
    Wrap { inner: v }
}
pub fn body_wrap() -> u8 {
    let w = Wrap { inner: 7u8 };
    via_sub(&w)
}
pub fn body_enum(c: Choice) -> u8 {
    let v = match c {
        Choice::Left(a) => a,
        Choice::Right(b) => b,
    };
    let w = Wrap { inner: v };
    via_sub(&w)
}
pub fn body_with_inner() -> u8 {
    struct Local(u8);
    impl Base for Local {
        fn base_val(&self) -> u8 {
            self.0
        }
    }
    let w = Wrap { inner: Local(9u8) };
    via_sub(&w)
}
pub fn body_opaque() -> u8 {
    let o = mk_opaque(4u8);
    o.base_val()
}
pub fn body_diag() -> u16 {
    let w = Wrap { inner: 1u8 };
    via_sub(&w)
}";
        let (records, _, body_frame) = world_of(src);
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let base_tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let base_frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let seed: &'static _ = body_frame.alloc(super::super::seeds::Freezing::new(records, oracle_heads(base_tables, &base_frame)));
        let table_set = fixture_impl_tables(records, body_frame);
        let heads = cells(records);
        let names = ["via_sub", "mk_opaque", "body_wrap", "body_enum", "body_with_inner", "body_opaque", "body_diag"];
        let mut tasks: OwnedVec<'static, (&str, Task)> = OwnedVec::new_in(a());
        for label in names {
            let Some(key) = heads.iter().map(|want| want.key()).find(|&key| records.name_of(key) == Some(label)) else {
                panic!("missing fixture function {label}");
            };
            tasks.push_in((
                label,
                Task { planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) }, key: Key(ABSENT) },
            ));
        }

        type RunOneOut = (
            ContentId,
            bool,
            u32,
            OwnedVec<'static, TableRead>,
            OwnedVec<'static, ItemKey>,
            Option<OwnedVec<'static, u8>>,
        );

        fn run_one<'n>(
            records: &'n super::super::super::source::Records<'n>,
            impls: Option<&'n crate::front2::buckets::TableSet<'n>>,
            unused: &Recorder<'_>,
            frame: &BodyFrame<'n>,
            task: &Task,
            scratch: &mut blaze_mem::Frame,
            reuse: Option<&mut StretchStore<'n>>,
            shared_bindings: Option<&SharedBindingKeys>,
        ) -> RunOneOut {
            let tables = Tables::new(TablesOpts { records, impls, lang_crates: &[CORE_AT], reads: unused });
            scratch.reset();
            let erased = blaze_own::Erased::new(&*scratch);
            let w = erased.handle();
            let mut rec = match shared_bindings {
                Some(shared) => Recorder::with_shared_bindings(RecorderOpts { alloc: w }, shared),
                None => Recorder::new(RecorderOpts { alloc: w }),
            };
            let mut enc = Covariant::new(CapString::new(), w);
            let got = match check_body_item(tables, task, frame, w, &mut rec, None, &mut enc, reuse) {
                Ok(got) => got,
                Err(error) => panic!("fixture body check failed: {error}"),
            };
            let mut reads = OwnedVec::from_slice_in(got.reads.as_slice(), a());
            reads.sort_unstable();
            let locals = OwnedVec::from_slice_in(got.locals.as_slice(), a());
            let typed = got.typed.as_ref().map(|b| OwnedVec::from_slice_in(b.as_slice(), a()));
            (got.out, got.failed, got.findings, reads, locals, typed)
        }

        let frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: Some(seed), sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let Ok(mut scratch) = blaze_mem::Frame::with_reserve(32 << 20, blaze_mem::Tag::Diagnostics) else {
            panic!("test scratch frame reservation failed");
        };

        fn assert_reads_sound_and_equal(
            got: &[TableRead],
            expected: &[TableRead],
            context: &str,
        ) {
            use blaze_scope::names_cells::NameCell;

            // Exact set equality for impl-table cells, crate-root probes, and incoherent-crate
            // reads (never covered by `Head` reads; rule 21).
            let mut got_impls: OwnedVec<'static, TableRead> = OwnedVec::new_in(a());
            let mut exp_impls: OwnedVec<'static, TableRead> = OwnedVec::new_in(a());
            let mut got_roots: OwnedVec<'static, TableRead> = OwnedVec::new_in(a());
            let mut exp_roots: OwnedVec<'static, TableRead> = OwnedVec::new_in(a());
            let mut got_incoherent: OwnedVec<'static, TableRead> = OwnedVec::new_in(a());
            let mut exp_incoherent: OwnedVec<'static, TableRead> = OwnedVec::new_in(a());
            for &r in got {
                if matches!(r, TableRead::Impls { .. }) {
                    got_impls.push_in(r);
                } else if matches!(r, TableRead::Names(NameCell::Root { .. })) {
                    got_roots.push_in(r);
                } else if matches!(r, TableRead::Names(NameCell::Incoherent { .. })) {
                    got_incoherent.push_in(r);
                }
            }
            for &r in expected {
                if matches!(r, TableRead::Impls { .. }) {
                    exp_impls.push_in(r);
                } else if matches!(r, TableRead::Names(NameCell::Root { .. })) {
                    exp_roots.push_in(r);
                } else if matches!(r, TableRead::Names(NameCell::Incoherent { .. })) {
                    exp_incoherent.push_in(r);
                }
            }
            assert_eq!(got_impls, exp_impls, "{context}: TableRead::Impls set mismatch under StretchStore reuse");
            assert_eq!(got_roots, exp_roots, "{context}: NameCell::Root set mismatch under StretchStore reuse");
            assert_eq!(got_incoherent, exp_incoherent, "{context}: NameCell::Incoherent set mismatch under StretchStore reuse");

            // Every read recorded under reuse must also be in the fresh oracle (no cross-body
            // read leakage).
            for r in got {
                assert!(
                    expected.binary_search(r).is_ok(),
                    "{context}: unexpected extra read under StretchStore+FactCache reuse: {r:?}"
                );
            }
            // Every read in the fresh oracle must be present under reuse, except a cold-miss
            // `Names(Item { key })` probe whose strictly stronger `Head { item: key, .. }` read
            // is already present (StretchStore holds the already-imported head so `detail(lib)`
            // does not need to probe `Names` before `want`).
            for r in expected {
                if got.binary_search(r).is_ok() {
                    continue;
                }
                let covered_by_head = if let TableRead::Names(NameCell::Item { key })
                    | TableRead::Names(NameCell::Members { owner: key })
                    | TableRead::Text { key } = r {
                    let bytes = crate::front2::keys::checker_of(*key).0.to_be_bytes();
                    got.binary_search(&TableRead::Head { item: bytes, part: 0 }).is_ok()
                } else {
                    false
                };
                assert!(
                    covered_by_head,
                    "{context}: missing read under StretchStore+FactCache reuse (not covered by Head): {r:?}"
                );
            }
        }

        for (mode, impls) in [("unindexed", None), ("table_set", Some(table_set))] {
            let mut fresh = OwnedVec::new_in(a());
            for &(label, ref task) in tasks.iter() {
                fresh.push_in((label, run_one(records, impls, &unused, &frame, task, &mut scratch, None, None)));
            }
            let shared_fwd_bindings = SharedBindingKeys::new(a());
            let Ok(mut fwd_store) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
                panic!("forward StretchStore reservation failed");
            };
            for ((label, task), (_, expected)) in tasks.iter().zip(fresh.iter()) {
                let got = run_one(records, impls, &unused, &frame, task, &mut scratch, Some(&mut fwd_store), Some(&shared_fwd_bindings));
                assert_eq!(got.0, expected.0, "{mode} forward out mismatch on {label}");
                assert_eq!(got.1, expected.1, "{mode} forward failed mismatch on {label}");
                assert_eq!(got.2, expected.2, "{mode} forward findings mismatch on {label}");
                assert_reads_sound_and_equal(&got.3, &expected.3, label);
                assert_eq!(got.4, expected.4, "{mode} forward locals mismatch on {label}");
                assert_eq!(got.5, expected.5, "{mode} forward typed mismatch on {label}");
            }
            assert_eq!(fwd_store.rollovers(), 0, "{mode} forward reuse must not rollover");

            let shared_rev_bindings = SharedBindingKeys::new(a());
            let Ok(mut rev_store) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
                panic!("reverse StretchStore reservation failed");
            };
            for ((label, task), (_, expected)) in tasks.iter().rev().zip(fresh.iter().rev()) {
                let got = run_one(records, impls, &unused, &frame, task, &mut scratch, Some(&mut rev_store), Some(&shared_rev_bindings));
                assert_eq!(got.0, expected.0, "{mode} reversed out mismatch on {label}");
                assert_eq!(got.1, expected.1, "{mode} reversed failed mismatch on {label}");
                assert_eq!(got.2, expected.2, "{mode} reversed findings mismatch on {label}");
                assert_reads_sound_and_equal(&got.3, &expected.3, label);
                assert_eq!(got.4, expected.4, "{mode} reversed locals mismatch on {label}");
                assert_eq!(got.5, expected.5, "{mode} reversed typed mismatch on {label}");
            }
            assert_eq!(rev_store.rollovers(), 0, "{mode} reversed reuse must not rollover");
        }
    }

    /// Differential & rollover oracle for stretch-reused [`crate::front2::buckets::BucketIndex`]
    /// and [`TablesCache`] inside [`StretchStore`] (rules 11, 21, 25): exercises narrow `Home::In`
    /// traits, wide `Home::Any` traits (`TablesCache` + `TraitAnyFilter`), `Home::Incoherent`
    /// primitive inherent lookups (`u8::wrapping_add`), nominal inherent lookups, and multi-width
    /// numeric `{integer}` surveys across bodies in both forward and reversed execution orders,
    /// asserting exact set equality of `TableRead::Impls`, `NameCell::Root`,
    /// `NameCell::Incoherent`, and `FactKind::CrateBucket`, plus clean `BucketIndex` drop before
    /// `heads_frame.reset()` on cap rollover.
    #[test]
    fn stretch_store_bucket_index_reuse_parity_and_rollover() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use blaze_scope::names_cells::NameCell;
        use super::super::head_tests::cells;

        let src = "\
#![no_std]
pub trait Narrow {
    fn narrow(&self) -> u8;
}
pub trait Combine<Rhs> {
    fn combine(&self, rhs: Rhs) -> u8;
}
pub struct Boxed {
    pub v: u8,
}
impl Boxed {
    pub fn own_val(&self) -> u8 {
        self.v
    }
}
impl Narrow for Boxed {
    fn narrow(&self) -> u8 {
        self.v
    }
}
impl Combine<u8> for Boxed {
    fn combine(&self, rhs: u8) -> u8 {
        self.v.wrapping_add(rhs)
    }
}
impl<T: Narrow> Combine<u16> for &T {
    fn combine(&self, rhs: u16) -> u8 {
        self.narrow().wrapping_add(rhs as u8)
    }
}
pub fn body_wide_any(b: Boxed) -> u8 {
    let r = &b;
    r.combine(2u16)
}
pub fn body_narrow_only(b: Boxed) -> u8 {
    b.narrow()
}
pub fn body_incoherent_prim(x: u8) -> u8 {
    let y = 1 + 2;
    x.wrapping_add(y)
}
pub fn body_inherent_and_all(b: Boxed) -> u8 {
    let a = b.own_val();
    let c = b.combine(a);
    let r = &b;
    r.combine(4u16).wrapping_add(c)
}";
        let (records, _, body_frame) = world_of(src);
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let base_tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let base_frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let seed: &'static _ = body_frame.alloc(super::super::seeds::Freezing::new(records, oracle_heads(base_tables, &base_frame)));
        let table_set = fixture_impl_tables(records, body_frame);
        let heads = cells(records);
        let names = ["body_wide_any", "body_narrow_only", "body_incoherent_prim", "body_inherent_and_all"];
        let mut tasks: OwnedVec<'static, (&str, ItemKey, Task)> = OwnedVec::new_in(a());
        for label in names {
            let Some(key) = heads.iter().map(|want| want.key()).find(|&key| records.name_of(key) == Some(label)) else {
                panic!("missing fixture function {label}");
            };
            tasks.push_in((
                label,
                key,
                Task { planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) }, key: Key(ABSENT) },
            ));
        }

        fn split_bucket_reads(reads: &[TableRead]) -> (
            OwnedVec<'static, TableRead>,
            OwnedVec<'static, TableRead>,
            OwnedVec<'static, TableRead>,
        ) {
            let mut impls = OwnedVec::new_in(a());
            let mut roots = OwnedVec::new_in(a());
            let mut incoherent = OwnedVec::new_in(a());
            for &r in reads {
                if matches!(r, TableRead::Impls { .. }) {
                    impls.push_in(r);
                } else if matches!(r, TableRead::Names(NameCell::Root { .. })) {
                    roots.push_in(r);
                } else if matches!(r, TableRead::Names(NameCell::Incoherent { .. })) {
                    incoherent.push_in(r);
                }
            }
            (impls, roots, incoherent)
        }

        type RunItemOut = (ContentId, bool, u32, OwnedVec<'static, TableRead>);

        fn run_item<'n>(
            records: &'n super::super::super::source::Records<'n>,
            table_set: &'n crate::front2::buckets::TableSet<'n>,
            unused: &Recorder<'_>,
            frame: &BodyFrame<'n>,
            task: &Task,
            scratch: &mut blaze_mem::Frame,
            reuse: Option<&mut StretchStore<'n>>,
        ) -> RunItemOut {
            let tables = Tables::new(TablesOpts { records, impls: Some(table_set), lang_crates: &[CORE_AT], reads: unused });
            scratch.reset();
            let erased = blaze_own::Erased::new(&*scratch);
            let w = erased.handle();
            let mut rec = Recorder::new(RecorderOpts { alloc: w });
            let mut enc = Covariant::new(CapString::new(), w);
            let got = match check_body_item(tables, task, frame, w, &mut rec, None, &mut enc, reuse) {
                Ok(got) => got,
                Err(error) => panic!("fixture body check failed: {error}"),
            };
            let mut reads = OwnedVec::from_slice_in(got.reads.as_slice(), a());
            reads.sort_unstable();
            (got.out, got.failed, got.findings, reads)
        }

        // Direct `FactKind::CrateBucket` collector comparing fresh `Buckets` vs stretch-reused
        // `BucketIndex` (with `begin_body_reuse` / `end_body_reuse` on a separate `heads_frame`).
        fn crate_bucket_facts<'n>(
            records: &'n super::super::super::source::Records<'n>,
            table_set: &'n crate::front2::buckets::TableSet<'n>,
            body_frame: &'n blaze_mem::Frame,
            seed: &'n dyn HeadSeed<'n>,
            key: ItemKey,
            scratch: &mut blaze_mem::Frame,
            reused_ix: Option<(&mut Option<crate::front2::buckets::BucketIndex>, Alloc<'static>)>,
        ) -> OwnedVec<'static, (u128, u64, Option<u64>)> {
            scratch.reset();
            let erased = blaze_own::Erased::new(&*scratch);
            let w = erased.handle();
            // SAFETY: every allocation using `world_alloc` is dropped before `scratch.reset()`
            // and before this function returns.
            let world_alloc = unsafe { body_world_alloc(w) };
            let rec = Recorder::new(RecorderOpts { alloc: w });
            let view = Tables::new(TablesOpts { records, impls: Some(table_set), lang_crates: &[CORE_AT], reads: &rec });
            let index = match Index::from_source(view, &[CORE_AT]) {
                Ok(index) => index,
                Err(error) => panic!("lang index failed: {error:?}"),
            };
            records.name_lang_crates(&[CORE_AT]);
            let pointers = crate::front2::receiver::Pointers::find(&index, crate::resolve::Paths { names: view });
            let mut store = crate::front2::heads::Store::new(index.lang("sized"), body_frame, world_alloc);
            store.pointers = pointers;
            let front = Front2 { names: view, resolver: crate::resolve::Paths { names: view }, texts: Texts::empty(), keys: Keys::new_in(world_alloc), index, frame: body_frame };
            let buckets = match reused_ix {
                Some((slot, heads_alloc)) => {
                    let mut ix = slot.take().unwrap_or_else(|| crate::front2::buckets::BucketIndex::lazy_in(view, heads_alloc));
                    ix.begin_body_reuse(world_alloc);
                    Some((slot, heads_alloc, crate::front2::buckets::Buckets::from_index_in(ix, world_alloc)))
                }
                None => None,
            };
            let (slot_out, buckets_arg) = match buckets {
                Some((slot, heads_alloc, b)) => (Some((slot, heads_alloc)), Some(b)),
                None => (None, None),
            };
            let mut world = ProjectWorld::over_with_store(front, store, buckets_arg, None, world_alloc);
            world.set_seeds(Some(seed));
            world.set_needs(NeedsMet::First);
            let verdict = world.check(BodyRef::Free(key), w);
            let facts = match verdict.facts {
                Ok(facts) => facts,
                Err(error) => panic!("body facts failed: {error:?}"),
            };
            let mut out: OwnedVec<'static, (u128, u64, Option<u64>)> = OwnedVec::new_in(a());
            for row in facts.rows.iter() {
                if row.fact.kind == FactKind::CrateBucket {
                    out.push_in((row.fact.key, row.fact.detail, row.answer));
                }
            }
            out.sort_unstable();
            let (_, _, returned_ix) = world.into_store_and_keys();
            if let Some((slot, heads_alloc)) = slot_out {
                if let Some(mut ix) = returned_ix {
                    ix.end_body_reuse(heads_alloc);
                    *slot = Some(ix);
                }
            }
            out
        }

        let frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: Some(seed), sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let Ok(mut scratch) = blaze_mem::Frame::with_reserve(32 << 20, blaze_mem::Tag::Diagnostics) else {
            panic!("test scratch frame reservation failed");
        };

        let mut fresh_items = OwnedVec::new_in(a());
        let mut fresh_bucket_facts = OwnedVec::new_in(a());
        for &(label, key, ref task) in tasks.iter() {
            let item = run_item(records, table_set, &unused, &frame, task, &mut scratch, None);
            let (impls, roots, incoherent) = split_bucket_reads(&item.3);
            assert!(!impls.is_empty(), "{label}: fixture must emit TableRead::Impls");
            assert!(!roots.is_empty(), "{label}: fixture must emit NameCell::Root");
            if label == "body_incoherent_prim" {
                assert!(!incoherent.is_empty(), "{label}: primitive inherent must emit NameCell::Incoherent");
            }
            let bf = crate_bucket_facts(records, table_set, body_frame, seed, key, &mut scratch, None);
            assert!(!bf.is_empty(), "{label}: fixture must emit FactKind::CrateBucket rows");
            fresh_items.push_in((label, item));
            fresh_bucket_facts.push_in((label, bf));
        }

        // Forward and reversed StretchStore runs: assert exact equality of verdict out,
        // `TableRead::Impls`, `NameCell::Root`, and `NameCell::Incoherent`.
        for reversed in [false, true] {
            let dir = if reversed { "reversed" } else { "forward" };
            let Ok(mut ss) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
                panic!("{dir} StretchStore reservation failed");
            };
            let order: [usize; 4] = if reversed { [3, 2, 1, 0] } else { [0, 1, 2, 3] };
            for idx in order {
                let (label, _, ref task) = tasks[idx];
                let (_, ref expected) = fresh_items[idx];
                let got = run_item(records, table_set, &unused, &frame, task, &mut scratch, Some(&mut ss));
                assert_eq!(got.0, expected.0, "{dir} out mismatch on {label}");
                assert_eq!(got.1, expected.1, "{dir} failed mismatch on {label}");
                assert_eq!(got.2, expected.2, "{dir} findings mismatch on {label}");
                let (gi, gr, ginc) = split_bucket_reads(&got.3);
                let (ei, er, einc) = split_bucket_reads(&expected.3);
                assert_eq!(gi, ei, "{dir} TableRead::Impls mismatch on {label}");
                assert_eq!(gr, er, "{dir} NameCell::Root mismatch on {label}");
                assert_eq!(ginc, einc, "{dir} NameCell::Incoherent mismatch on {label}");
            }
            assert_eq!(ss.rollovers(), 0, "{dir} StretchStore BucketIndex reuse must not rollover");
            assert!(ss.used() > 0, "{dir} StretchStore must retain persistent BucketIndex + heads");

            // Direct `FactKind::CrateBucket` parity over a persistent `BucketIndex` in a
            // separate heads frame (dropped before reset) in forward and reversed order.
            let Ok(mut heads_frame) = blaze_mem::Frame::with_reserve(16 << 20, blaze_mem::Tag::Infer) else {
                panic!("{dir} heads_frame reservation failed");
            };
            {
                let erased = blaze_own::Erased::new(&heads_frame);
                // SAFETY: `slot` is dropped strictly before `heads_frame.reset()` below.
                let heads_alloc = unsafe { body_world_alloc(erased.handle()) };
                let mut slot: Option<crate::front2::buckets::BucketIndex> = None;
                for idx in order {
                    let (label, key, _) = tasks[idx];
                    let got_bf = crate_bucket_facts(records, table_set, body_frame, seed, key, &mut scratch, Some((&mut slot, heads_alloc)));
                    assert_eq!(got_bf, fresh_bucket_facts[idx].1, "{dir} FactKind::CrateBucket mismatch on {label}");
                }
                drop(slot);
            }
            heads_frame.reset();
        }

        // Cap-exhaustion rollover with `TableSet` (`BucketIndex` + `TablesCache` allocated in
        // `heads_frame`): verify clean drop before `heads_frame.reset()` and exact read parity.
        let Ok(mut capped) = StretchStore::new(StretchStoreOpts { reserve: 16 << 20, cap: 1, keep: 4 << 10, alloc: a() }) else {
            panic!("capped TableSet StretchStore reservation failed");
        };
        for ((label, _, task), (_, expected)) in tasks.iter().zip(fresh_items.iter()) {
            let got = run_item(records, table_set, &unused, &frame, task, &mut scratch, Some(&mut capped));
            assert_eq!(got.0, expected.0, "rollover out mismatch on {label}");
            let (gi, gr, ginc) = split_bucket_reads(&got.3);
            let (ei, er, einc) = split_bucket_reads(&expected.3);
            assert_eq!(gi, ei, "rollover TableRead::Impls mismatch on {label}");
            assert_eq!(gr, er, "rollover NameCell::Root mismatch on {label}");
            assert_eq!(ginc, einc, "rollover NameCell::Incoherent mismatch on {label}");
            assert_eq!(capped.used(), 0, "heads_frame must be reset cleanly after BucketIndex rollover on {label}");
        }
        assert_eq!(capped.rollovers(), u64::try_from(tasks.len()).unwrap_or(u64::MAX), "each body past 1-byte cap must trigger rollover");
    }

    /// Rule 25 & Rule 26: `BSF1` round-trip of a real [`StretchFront`] equals fresh in `IndexIn`,
    /// `Pointers`, `TableRead`s, re-encoded bytes, and live body check verdict + read list.
    #[test]
    fn stretch_front_bsf1_round_trip_matches_fresh() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;

        let src = "\
#![no_std]
pub trait Show {
    fn val(&self) -> u8;
}
impl Show for u8 {
    fn val(&self) -> u8 { *self }
}
pub fn entry(x: u8) -> u8 {
    x.val()
}";
        let (records, _, body_frame) = world_of(src);
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[0, CORE_AT], reads: &unused });
        let shared = blaze_own::testing::heap().shared();

        let fresh = crate::must_ok(StretchFront::new(tables, a(), shared), "fresh StretchFront");
        let mut encoded = OwnedVec::new_in(a());
        crate::must_ok(fresh.encode_into(&mut encoded), "encode BSF1");
        assert!(encoded.starts_with(STRETCH_FRONT_MAGIC));

        let decoded = crate::must_ok(StretchFront::decode(&encoded, shared), "decode BSF1");
        assert_eq!(decoded.borrow_index().scope(), fresh.borrow_index().scope());
        assert_eq!(decoded.borrow_index().lang_count(), fresh.borrow_index().lang_count());
        assert_eq!(decoded.langs().len(), fresh.langs().len());
        for (name, key) in fresh.langs().iter() {
            assert_eq!(decoded.borrow_index().lang(name.as_str()), Some(*key), "lang mismatch for {}", name.as_str());
            assert_eq!(decoded.borrow_index().lang_name_of(*key), fresh.borrow_index().lang_name_of(*key), "reverse lang mismatch for {}", name.as_str());
        }
        assert_eq!(decoded.pointers(), fresh.pointers());
        assert_eq!(decoded.reads(), fresh.reads());

        let mut reencoded = OwnedVec::new_in(a());
        crate::must_ok(decoded.encode_into(&mut reencoded), "re-encode BSF1");
        assert_eq!(reencoded.as_slice(), encoded.as_slice(), "BSF1 encoding must be deterministic");

        // Verify live body checking produces identical verdict and reads across None / fresh / decoded.
        let heads = cells(records);
        let key = crate::must_some(heads.iter().map(|want| want.key()).find(|&k| records.name_of(k) == Some("entry")), "entry fn");
        let task = Task {
            planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) },
            key: Key(ABSENT),
        };
        let fresh_ref: &'static StretchFront = body_frame.alloc(fresh);
        let decoded_ref: &'static StretchFront = body_frame.alloc(decoded);
        let mut results = OwnedVec::with_capacity_in(3, a());
        for front in [None, Some(fresh_ref), Some(decoded_ref)] {
            let bf = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: None, sources: None, goals: None, prepared: None, front, body_scopes: None };
            let mut rec = Recorder::new(RecorderOpts { alloc: a() });
            let mut enc = Covariant::new(CapString::new(), a());
            let got = crate::must_ok(check_body_item(tables, &task, &bf, a(), &mut rec, None, &mut enc, None), "check entry");
            let mut reads = OwnedVec::from_slice_in(got.reads.as_slice(), a());
            reads.sort_unstable();
            results.push_in((got.out, got.failed, got.findings, reads));
        }
        assert_eq!(results[2], results[1], "decoded StretchFront must match fresh StretchFront");
        assert_eq!(results[2], results[0], "decoded StretchFront must match uncached check");
    }

    /// Rule 3 & Rule 26: previous layout magic `BSF0` is refused with a typed `Magic` error.
    #[test]
    fn previous_stretch_front_magic_bsf0_is_rejected() {
        let shared = blaze_own::testing::heap().shared();
        let mut bytes = OwnedVec::new_in(a());
        bytes.extend_from_slice_in(b"BSF0");
        // Minimal valid payload tail (empty scope, empty langs, 4 absent pointers, empty reads).
        bytes.extend_from_slice_in(&0u32.to_le_bytes());
        bytes.extend_from_slice_in(&0u32.to_le_bytes());
        bytes.extend_from_slice_in(&[0u8; 4]);
        bytes.extend_from_slice_in(&0u32.to_le_bytes());
        let err = crate::must_some(StretchFront::decode(&bytes, shared).err(), "BSF0 must be rejected");
        assert_eq!(err, StretchFrontError::Magic { found: *b"BSF0" });
    }

    /// Rule 3 & Rule 25: exhaustive coverage of all `Pointer` and `TableRead`/`NameCell` variants,
    /// plus rejection of truncated, trailing, unsorted, invalid UTF-8, and bad-tag payloads.
    #[test]
    fn stretch_front_bsf1_all_variants_and_malformed_rejection() {
        use blaze_scope::cell_key::CellKey;
        use blaze_scope::names_cells::Section;
        use super::super::super::receiver::{Pointer, Pointers};

        let shared = blaze_own::testing::heap().shared();
        let k = |b: u8| ItemKey(ContentId([b; 32]));
        let c8 = |b: u8| [b; 8];
        let c16 = |b: u8| [b; 16];

        let mut all_reads = OwnedVec::new_in(a());
        all_reads.extend_from_slice_in(&[
            TableRead::Names(NameCell::Binding { module: k(1), name: CellKey(c16(2)) }),
            TableRead::Names(NameCell::Module { module: k(3) }),
            TableRead::Names(NameCell::Root { krate: c8(4) }),
            TableRead::Names(NameCell::Variants { owner: k(5) }),
            TableRead::Names(NameCell::Item { key: k(6) }),
            TableRead::Names(NameCell::Members { owner: k(7) }),
            TableRead::Names(NameCell::Expansion { call: k(8) }),
            TableRead::Names(NameCell::MemberOf { member: k(9) }),
            TableRead::Names(NameCell::VariantOf { variant: k(10) }),
            TableRead::Names(NameCell::Beginning { first: c16(11) }),
            TableRead::Names(NameCell::Lang { krate: c8(12) }),
            TableRead::Names(NameCell::Incoherent { krate: c8(13) }),
            TableRead::Names(NameCell::InternalSymbols { krate: c8(14) }),
            TableRead::Names(NameCell::Links { krate: c8(15) }),
            TableRead::Names(NameCell::ImplRows { krate: c8(16) }),
            TableRead::Names(NameCell::Files { krate: c8(17) }),
            TableRead::Names(NameCell::Extensions { krate: c8(18) }),
            TableRead::Names(NameCell::CfgAtoms { krate: c8(19) }),
            TableRead::Names(NameCell::Exports { krate: c8(29) }),
            TableRead::Names(NameCell::Textual { module: k(20) }),
            TableRead::Names(NameCell::Whole { krate: c8(21), section: Section::Names }),
            TableRead::Names(NameCell::Whole { krate: c8(22), section: Section::Items }),
            TableRead::Names(NameCell::Whole { krate: c8(23), section: Section::Expansions }),
            TableRead::Signature { key: k(24) },
            TableRead::Text { key: k(25) },
            TableRead::File { krate: c8(29), file: 3 },
            TableRead::Head { item: c16(26), part: 7 },
            TableRead::Impls { krate: c16(27), bucket: c16(28) },
        ]);
        all_reads.sort_unstable();
        all_reads.dedup();

        // Build a synthetic BSF1 payload covering all Pointer::Unknown reasons & all TableRead tags.
        let mut raw = OwnedVec::new_in(a());
        raw.extend_from_slice_in(STRETCH_FRONT_MAGIC);
        raw.extend_from_slice_in(&2u32.to_le_bytes()); // scope = [0, 3]
        raw.extend_from_slice_in(&0u32.to_le_bytes());
        raw.extend_from_slice_in(&3u32.to_le_bytes());
        raw.extend_from_slice_in(&2u32.to_le_bytes()); // langs = [("owned_box", k(30)), ("sized", k(31))]
        for (name, key) in [("owned_box", k(30)), ("sized", k(31))] {
            let name_len = crate::must_ok(u32::try_from(name.len()), "lang name len fits u32");
            raw.extend_from_slice_in(&name_len.to_le_bytes());
            raw.extend_from_slice_in(name.as_bytes());
            raw.extend_from_slice_in(&key.0.0);
        }
        // Pointers: At, Absent, Unknown(0), Unknown(3)
        let pointers = Pointers {
            boxed: Pointer::At(k(30)),
            rc: Pointer::Absent,
            arc: Pointer::Unknown(UNKNOWN_POINTER_REASONS[1]),
            pin: Pointer::Unknown(UNKNOWN_POINTER_REASONS[3]),
        };
        crate::must_ok(encode_pointer(pointers.boxed, &mut raw), "encode boxed");
        crate::must_ok(encode_pointer(pointers.rc, &mut raw), "encode rc");
        crate::must_ok(encode_pointer(pointers.arc, &mut raw), "encode arc");
        crate::must_ok(encode_pointer(pointers.pin, &mut raw), "encode pin");
        let reads_len = crate::must_ok(u32::try_from(all_reads.len()), "reads len fits u32");
        raw.extend_from_slice_in(&reads_len.to_le_bytes());
        for &read in all_reads.iter() {
            encode_table_read(read, &mut raw);
        }

        let decoded = crate::must_ok(StretchFront::decode(&raw, shared), "decode synthetic BSF1");
        assert_eq!(decoded.borrow_index().scope(), &[0, 3]);
        assert_eq!(decoded.borrow_index().lang("owned_box"), Some(k(30)));
        assert_eq!(decoded.borrow_index().lang("sized"), Some(k(31)));
        assert_eq!(decoded.pointers(), pointers);
        assert_eq!(decoded.reads(), all_reads.as_slice());

        let mut reencoded = OwnedVec::new_in(a());
        crate::must_ok(decoded.encode_into(&mut reencoded), "re-encode synthetic BSF1");
        assert_eq!(reencoded.as_slice(), raw.as_slice());

        // Truncated input rejected.
        assert!(matches!(StretchFront::decode(&raw[..raw.len() - 1], shared), Err(StretchFrontError::Short { .. })));
        assert!(matches!(StretchFront::decode(&raw[..3], shared), Err(StretchFrontError::Short { .. })));

        // Trailing bytes rejected.
        let mut trailing = OwnedVec::new_in(a());
        trailing.extend_from_slice_in(&raw);
        trailing.push_in(0);
        assert_eq!(StretchFront::decode(&trailing, shared).err(), Some(StretchFrontError::Trailing { extra: 1 }));

        // Unsorted scope rejected.
        let mut bad_scope = OwnedVec::new_in(a());
        bad_scope.extend_from_slice_in(STRETCH_FRONT_MAGIC);
        bad_scope.extend_from_slice_in(&2u32.to_le_bytes());
        bad_scope.extend_from_slice_in(&3u32.to_le_bytes());
        bad_scope.extend_from_slice_in(&1u32.to_le_bytes());
        assert_eq!(StretchFront::decode(&bad_scope, shared).err(), Some(StretchFrontError::UnsortedScope { at: 1 }));

        // Non-empty langs with empty scope rejected.
        let mut empty_scope = OwnedVec::new_in(a());
        empty_scope.extend_from_slice_in(STRETCH_FRONT_MAGIC);
        empty_scope.extend_from_slice_in(&0u32.to_le_bytes());
        empty_scope.extend_from_slice_in(&1u32.to_le_bytes());
        assert_eq!(StretchFront::decode(&empty_scope, shared).err(), Some(StretchFrontError::ScopeEmptyWithLangs { langs: 1 }));

        // Unknown pointer tag rejected.
        let mut bad_ptr = OwnedVec::new_in(a());
        bad_ptr.extend_from_slice_in(STRETCH_FRONT_MAGIC);
        bad_ptr.extend_from_slice_in(&0u32.to_le_bytes());
        bad_ptr.extend_from_slice_in(&0u32.to_le_bytes());
        bad_ptr.extend_from_slice_in(&[99u8, 0, 0, 0]);
        bad_ptr.extend_from_slice_in(&0u32.to_le_bytes());
        assert_eq!(StretchFront::decode(&bad_ptr, shared).err(), Some(StretchFrontError::PointerTag { tag: 99 }));
    }

    #[test]
    fn standalone_file_read_places_on_file_items_whole_cell() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;

        struct StubMake;
        impl Make<'static> for StubMake {
            fn make(&self, id: &CellId, _made: &mut SVec<'static, Made<'static>>) -> Result<ContentId, MakeRefused> {
                Ok(ContentId::of("test stub cell", &id.of.subject.0))
            }
        }

        let (records, _, frame) = world_of("#![no_std]\n#[rustc_builtin_macro]\nmacro_rules! line { () => {} }\npub fn line_user() -> u32 { line!() }");
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let user_key = crate::must_some(records.crate_key(0), "user crate key");
        let user_prefix = user_key.prefix();
        let file_read = TableRead::File { krate: user_prefix, file: 0 };
        let placed = crate::must_some(crate::must_ok(cell_id(tables, file_read), "file read placed"), "user file cell");
        let expected_path = crate::must_some(records.file_paths(0, 0), "user file paths").shown;
        let expected_path = expected_path.strip_prefix("/0/").unwrap_or(expected_path);
        assert_eq!(placed.of, Name::file(expected_path.as_bytes()), "TableRead::File must place on the file's FileItems subject");
        assert_eq!(placed.of.kind, Kind::FileItems, "TableRead::File must not place on CrateScope");
        assert_eq!(placed.cell, Cell([0; 16]), "TableRead::File must use the WHOLE cell");

        let heads = cells(records);
        let key = crate::must_some(heads.iter().map(|want| want.key()).find(|&k| records.name_of(k) == Some("line_user")), "line_user");
        let task = Task {
            planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) },
            key: Key(ABSENT),
        };
        let body_frame = BodyFrame { frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::All, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let checked = crate::must_ok(check_body_split(tables, &task, &body_frame, &StubMake, a(), blaze_own::testing::heap().shared()), "check_body_split");
        assert!(
            checked.reads.iter().any(|r| matches!(r, TableRead::File { krate, file: 0 } if *krate == user_prefix)),
            "line_user must record TableRead::File: {:?}",
            checked.reads
        );
        assert!(
            checked.cells.iter().any(|&(id, _)| id == placed),
            "check_body_split must place TableRead::File on {placed:?}, got {:?}",
            checked.cells
        );
    }

    /// Rule 21 & Rule 23: `NameCell::Members` (`blaze-scope/src/names_cells.rs` `members_digest`)
    /// intentionally skips hashing `member.text` for `ItemKind::Function` (hashing only `span.at`)
    /// so body edits do not invalidate `Members`. Every head lowerer that parses a function
    /// member's text (`impl_`, `trait_head`, `trait_members`) MUST record
    /// `names.read_member_signature(m.lib, m.written_by)` -> `TableRead::Signature { key }` (or
    /// `NameCell::Expansion { call }` for macro-written methods) plus `NameCell::MemberOf`.
    ///
    /// Planted-bug control: proves `members_digest`'s hashed fields for `ItemKind::Function` are
    /// identical before and after editing `fn helper` -> `pub(super) fn helper` (same `span.at`),
    /// while `ImplHead.fn_vis` and frozen `Want::Impl` bytes change — so without
    /// `TableRead::Signature { key: helper }` the edit would leave `Want::Impl` stale.
    #[test]
    fn member_fn_signature_reads_recorded_for_impl_trait_head_and_trait_members() {
        use super::super::head::{Plant, export};
        use super::super::head_tests::cells;
        use super::super::super::heads::{Store, Want};
        use super::super::super::keys::checker_of;

        const SRC_PRIV: &str = "\
#![no_std]
macro_rules! gen_method {
    () => {
        fn from_macro(&self) -> u8 { 1u8 }
    };
}
pub mod inner {
    pub struct S(pub u8);
    impl S {
        gen_method!();
        /*          */ fn helper(&self) -> u8 { self.0 }
    }
    pub trait T {
        fn live_m(&self) -> u8;
        fn default_m(&self) -> u8 { 1u8 }
        #[cfg(any())]
        fn cfg_out_m(&self) -> u8;
    }
}";
        const SRC_PUB: &str = "\
#![no_std]
macro_rules! gen_method {
    () => {
        fn from_macro(&self) -> u8 { 1u8 }
    };
}
pub mod inner {
    pub struct S(pub u8);
    impl S {
        gen_method!();
        pub(super)     fn helper(&self) -> u8 { self.0 }
    }
    pub trait T {
        fn live_m(&self) -> u8;
        fn default_m(&self) -> u8 { 1u8 }
        #[cfg(any())]
        fn cfg_out_m(&self) -> u8;
    }
}";

        let (rec_priv, sized_priv, frame_priv) = world_of(SRC_PRIV);
        let (rec_pub, sized_pub, frame_pub) = world_of(SRC_PUB);

        let find_impl = |records: &'static Records<'static>| -> ItemKey {
            crate::must_some(cells(records)
                .iter()
                .find_map(|w| if let Want::Impl(k) = *w { Some(k) } else { None }),
                "fixture impl")
        };
        let find_trait = |records: &'static Records<'static>| -> ItemKey {
            crate::must_some(cells(records)
                .iter()
                .find_map(|w| {
                    if let Want::Members(k) | Want::Head(k) = *w {
                        (records.name_of(k) == Some("T")).then_some(k)
                    } else {
                        None
                    }
                }),
                "fixture trait T")
        };

        let impl_priv = find_impl(rec_priv);
        let impl_pub = find_impl(rec_pub);
        assert_eq!(impl_priv, impl_pub, "visibility edit must keep impl key stable");
        let trait_key = find_trait(rec_priv);

        let mut helper_priv = None;
        let mut macro_fn_priv = None;
        NamesSource::each_member(rec_priv, impl_priv, &mut |m| {
            if m.kind == ItemKind::Function && m.name == Some("helper") {
                helper_priv = Some((m.key, m.text, m.written_by));
            }
            if m.kind == ItemKind::Function && m.name == Some("from_macro") {
                macro_fn_priv = Some((m.key, m.written_by));
            }
        });
        let (helper_key_priv, helper_text_priv, helper_written_priv) = crate::must_some(helper_priv, "helper member");
        assert!(helper_written_priv.is_none(), "hand-written helper has no written_by");
        let (macro_fn_key, macro_call_key) = match crate::must_some(macro_fn_priv, "from_macro member") {
            (k, Some(call)) => (k, call),
            other => panic!("expected macro-written method with written_by = Some(call), got {other:?}"),
        };

        let mut helper_pub = None;
        NamesSource::each_member(rec_pub, impl_pub, &mut |m| {
            if m.kind == ItemKind::Function && m.name == Some("helper") {
                helper_pub = Some((m.key, m.text));
            }
        });
        let (helper_key_pub, helper_text_pub) = crate::must_some(helper_pub, "pub helper member");
        assert_eq!(helper_key_priv, helper_key_pub, "visibility edit keeps member key stable");
        assert_ne!(helper_text_priv, helper_text_pub, "member signature text changed");

        // Rule-23 planted-bug control: verify EVERY field hashed by `members_digest`
        // (`blaze-scope/src/names_cells.rs:409-423`) for `ItemKind::Function` is identical
        // between `SRC_PRIV` and `SRC_PUB` — proving `NameCell::Members` alone CANNOT catch the
        // `fn` -> `pub(super) fn` visibility edit.
        let fn_member_digest_inputs = |records: &'static Records<'static>, owner: ItemKey| {
            let items = crate::must_some(records.items_record(0), "app items record");
            let members = crate::must_some(crate::must_ok(items.members(owner), "members ok"), "impl has members");
            let mut out = OwnedVec::new_in(a());
            for row in members.iter() {
                let row = crate::must_ok(row, "member row");
                if row.kind == ItemKind::Function {
                    out.push_in((row.key, row.name, row.kind, row.body_holds_items, row.written_by, row.text.map(|s| s.at)));
                }
            }
            out
        };
        assert_eq!(
            fn_member_digest_inputs(rec_priv, impl_priv),
            fn_member_digest_inputs(rec_pub, impl_pub),
            "control: NameCell::Members hashed fields for fn members are unchanged by fn -> pub(super) fn"
        );

        let mut live_m_key = None;
        let mut default_m_key = None;
        let mut cfg_out_m_key = None;
        NamesSource::each_member(rec_priv, trait_key, &mut |m| {
            if m.kind == ItemKind::Function && m.name == Some("live_m") {
                live_m_key = Some(m.key);
            }
            if m.kind == ItemKind::Function && m.name == Some("default_m") {
                default_m_key = Some(m.key);
            }
            if m.kind == ItemKind::Function && m.name == Some("cfg_out_m") {
                cfg_out_m_key = Some(m.key);
            }
        });
        let live_m_key = crate::must_some(live_m_key, "trait live_m");
        let default_m_key = crate::must_some(default_m_key, "trait default_m");
        // `blaze-scope` strips `#[cfg(any())]` associated items during lowering, so `cfg_out_m`
        // is already omitted from `each_member` (and flipping its cfg invalidates `NameCell::Members`).
        assert!(cfg_out_m_key.is_none(), "cfg(any()) trait member is stripped by blaze-scope");

        let ensure_impl = |records: &'static Records<'static>, sized: Option<ItemKey>, frame: &'static blaze_mem::Frame, want: Want| {
            let rec = Recorder::new(RecorderOpts { alloc: a() });
            let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &rec });
            let mut store = Store::new(sized, frame, a());
            let mut keys = Keys::new_in(a());
            store.ensure(tables, &mut keys, want).unwrap_or_else(|e| panic!("ensure {want:?}: {e}"));
            let bytes = export(records, &keys, &mut store, want, Plant::None, a()).unwrap_or_else(|e| panic!("export {want:?}: {e}"));
            let frozen = OwnedVec::from_slice_in(bytes.as_slice(), a());
            let impl_vis = store.impls.get(&checker_of(want.key())).map(|h| {
                let vis = OwnedVec::from_slice_in(&h.fn_vis, a());
                vis
            });
            let reads = crate::must_ok(rec.finish(), "within cap");
            (reads, frozen, impl_vis)
        };

        let (impl_reads_priv, impl_bytes_priv, vis_priv) = ensure_impl(rec_priv, sized_priv, frame_priv, Want::Impl(impl_priv));
        let (impl_reads_pub, impl_bytes_pub, vis_pub) = ensure_impl(rec_pub, sized_pub, frame_pub, Want::Impl(impl_pub));

        assert_ne!(vis_priv, vis_pub, "ImplHead.fn_vis must change when fn becomes pub(super) fn");
        assert_ne!(impl_bytes_priv, impl_bytes_pub, "frozen Want::Impl bytes must change on visibility edit");
        assert!(
            impl_reads_priv.binary_search(&TableRead::Signature { key: helper_key_priv }).is_ok(),
            "impl_head must record TableRead::Signature for hand-written fn member: {:?}",
            impl_reads_priv
        );
        assert!(
            impl_reads_priv.binary_search(&TableRead::Names(NameCell::MemberOf { member: helper_key_priv })).is_ok(),
            "impl_head must record NameCell::MemberOf for hand-written fn member"
        );
        assert!(
            impl_reads_priv.binary_search(&TableRead::Names(NameCell::Expansion { call: macro_call_key })).is_ok(),
            "impl_head must record NameCell::Expansion for macro-written fn member: {:?}",
            impl_reads_priv
        );
        assert!(
            impl_reads_priv.binary_search(&TableRead::Names(NameCell::MemberOf { member: macro_fn_key })).is_ok(),
            "impl_head must record NameCell::MemberOf for macro-written fn member"
        );
        assert!(
            impl_reads_pub.binary_search(&TableRead::Signature { key: helper_key_pub }).is_ok(),
            "pub impl_head must also record TableRead::Signature"
        );

        // Verify `trait_head` (`Want::Head`) independently records `TableRead::Signature` for both
        // required and defaulted fn members.
        let trait_head_reads = {
            let rec = Recorder::new(RecorderOpts { alloc: a() });
            let tables = Tables::new(TablesOpts { records: rec_priv, impls: None, lang_crates: &[CORE_AT], reads: &rec });
            let mut store = Store::new(sized_priv, frame_priv, a());
            let mut keys = Keys::new_in(a());
            crate::must_ok(store.ensure(tables, &mut keys, Want::Head(trait_key)), "ensure trait_head");
            crate::must_ok(rec.finish(), "within cap")
        };
        assert!(
            trait_head_reads.binary_search(&TableRead::Signature { key: live_m_key }).is_ok(),
            "trait_head must record TableRead::Signature for required fn member"
        );
        assert!(
            trait_head_reads.binary_search(&TableRead::Signature { key: default_m_key }).is_ok(),
            "trait_head must record TableRead::Signature for defaulted fn member"
        );

        // Verify `trait_members` (`Want::Members`) independently records `TableRead::Signature`
        // for both required and defaulted fn members by pre-making `Want::Head` unrecorded first.
        let trait_members_reads = {
            let mut store = Store::new(sized_priv, frame_priv, a());
            let mut keys = Keys::new_in(a());
            crate::must_ok(store.ensure(rec_priv, &mut keys, Want::Head(trait_key)), "pre-make trait_head");
            let rec = Recorder::new(RecorderOpts { alloc: a() });
            let tables = Tables::new(TablesOpts { records: rec_priv, impls: None, lang_crates: &[CORE_AT], reads: &rec });
            crate::must_ok(store.ensure(tables, &mut keys, Want::Members(trait_key)), "ensure trait_members");
            crate::must_ok(rec.finish(), "within cap")
        };
        assert!(
            trait_members_reads.binary_search(&TableRead::Signature { key: live_m_key }).is_ok(),
            "trait_members must record TableRead::Signature for required fn member"
        );
        assert!(
            trait_members_reads.binary_search(&TableRead::Signature { key: default_m_key }).is_ok(),
            "trait_members must record TableRead::Signature for defaulted fn member"
        );
    }

    /// Per-body maps detach from `BODY_SCRATCH` on `end_body_reuse`. Copies that
    /// can escape a store borrow live in the command frame. These four bodies
    /// fit in one page and must match fresh uncached checks byte for byte.
    #[test]
    fn locals_keep_does_not_grow_stretch_frame_past_first_body() {
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};
        use super::super::head_tests::cells;

        let src = "\
#![no_std]
macro_rules! local_helper {
    ($name:ident, $v:expr) => {
        fn $name(_x: u8) -> u8 { $v }
    };
}
pub mod helpers {
    pub fn shared_pick(a: u8, _b: u8) -> u8 { a }
}
pub fn body_1(x: u8) -> u8 {
    use crate::helpers::shared_pick;
    const K: u8 = 1;
    static S: u8 = 2;
    fn inner(v: u8) -> u8 { shared_pick(v, K) }
    local_helper!(mac_fn, 3u8);
    shared_pick(inner(x), mac_fn(S))
}
pub fn body_2(x: u8) -> u8 {
    use crate::helpers::shared_pick;
    const K: u8 = 4;
    static S: u8 = 5;
    fn inner(v: u8) -> u8 { shared_pick(v, K) }
    local_helper!(mac_fn, 6u8);
    shared_pick(inner(x), mac_fn(S))
}
pub fn body_3(x: u8) -> u8 {
    use crate::helpers::shared_pick;
    const K: u8 = 7;
    static S: u8 = 8;
    fn inner(v: u8) -> u8 { shared_pick(v, K) }
    local_helper!(mac_fn, 9u8);
    shared_pick(inner(x), mac_fn(S))
}
pub fn body_4(x: u8) -> u8 {
    use crate::helpers::shared_pick;
    const K: u8 = 10;
    static S: u8 = 11;
    fn inner(v: u8) -> u8 { shared_pick(v, K) }
    local_helper!(mac_fn, 12u8);
    shared_pick(inner(x), mac_fn(S))
}";
        let (records, _, body_frame) = world_of(src);
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let base_tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let base_frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: None, sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let seed: &'static _ = body_frame.alloc(super::super::seeds::Freezing::new(records, oracle_heads(base_tables, &base_frame)));
        let heads = cells(records);
        let labels = ["body_1", "body_2", "body_3", "body_4"];
        let mut tasks: OwnedVec<'static, (&str, Task)> = OwnedVec::new_in(a());
        for label in labels {
            let key = crate::must_some(heads.iter().map(|w| w.key()).find(|&k| records.name_of(k) == Some(label)), "fixture body");
            tasks.push_in((
                label,
                Task { planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) }, key: Key(ABSENT) },
            ));
        }
        let frame = BodyFrame { frame: body_frame, alloc: a(), plant_drop: None, cost: None, needs: NeedsMet::First, heads: Some(seed), sources: None, goals: None, prepared: None, front: None, body_scopes: None };
        let Ok(mut scratch) = blaze_mem::Frame::with_reserve(32 << 20, blaze_mem::Tag::Diagnostics) else {
            panic!("test scratch frame reservation failed");
        };

        let run_one = |task: &Task, scratch: &mut blaze_mem::Frame, reuse: Option<&mut StretchStore<'static>>| {
            let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
            scratch.reset();
            let erased = blaze_own::Erased::new(&*scratch);
            let w = erased.handle();
            let mut rec = Recorder::new(RecorderOpts { alloc: w });
            let mut enc = Covariant::new(CapString::new(), w);
            let got = crate::must_ok(check_body_item(tables, task, &frame, w, &mut rec, None, &mut enc, reuse), "body check");
            let mut reads = OwnedVec::from_slice_in(got.reads.as_slice(), a());
            reads.sort_unstable();
            let locals = OwnedVec::from_slice_in(got.locals.as_slice(), a());
            (got.out, got.failed, got.findings, reads, locals)
        };

        // Pre-warm fresh uncached results (also warms `seed` for every body head).
        let mut fresh = OwnedVec::new_in(a());
        for &(label, ref task) in tasks.iter() {
            let res = run_one(task, &mut scratch, None);
            assert!(!res.1, "{label} must check cleanly");
            assert!(!res.4.is_empty(), "{label} must exercise local items in Locals::keep");
            fresh.push_in((label, res));
        }

        // Reuse across all 4 bodies with local items: verify 0-byte growth of `body_frame`
        // past body #1, 0 rollovers, and exact parity against fresh.
        let Ok(mut ss) = StretchStore::new(StretchStoreOpts { reserve: 64 << 20, cap: 16 << 20, keep: 1 << 20, alloc: a() }) else {
            panic!("StretchStore reservation failed");
        };
        let mut after_first = 0usize;
        for (idx, ((label, task), (_, expected))) in tasks.iter().zip(fresh.iter()).enumerate() {
            let got = run_one(task, &mut scratch, Some(&mut ss));
            assert_eq!(got, *expected, "reuse mismatch on {label}");
            if idx == 0 {
                after_first = body_frame.used();
            } else {
                assert_eq!(
                    body_frame.used(),
                    after_first,
                    "stretch body_frame must grow by 0 bytes past body #1 on {label} (local copies fit in one page)"
                );
            }
        }
        assert_eq!(ss.rollovers(), 0, "bodies with local items must not taint or rollover StretchStore");

        // Also exercise `BodyArena` deallocation on a real `Heap` allocator (non-bump).
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let mut rec = Recorder::new(RecorderOpts { alloc: a() });
        let mut enc = Covariant::new(CapString::new(), a());
        let heap_got = crate::must_ok(check_body_item(tables, &tasks[0].1, &frame, a(), &mut rec, None, &mut enc, None), "heap body check");
        assert_eq!(heap_got.out, fresh[0].1.0);
    }

    #[test]
    fn certified_callbacks_bypass_raw_filters_and_bulk_placement_ignores_entry_state() {
        use blaze_scope::names_cells::name_bloom_bits;
        use blaze_surface::Namespace;
        use super::super::recorder::Repeats;

        struct Certified(PlacedCell);
        impl ReadKeyer for Certified {
            fn key(&self, _: Tables<'_, '_>, _: TableRead) -> Result<Option<PlacedCell>, TaskError> {
                Err(TaskError::Write)
            }

            fn coarse_key(&self, _: TableRead) -> Option<CoarseRead> {
                Some(CoarseRead { slot: 0, placed: self.0 })
            }

            fn bulk_key(&self, _: Tables<'_, '_>, _: TableRead) -> Result<Option<PlacedCell>, TaskError> {
                Ok(Some(self.0))
            }
        }

        let (records, _, _) = world_of("#![no_std]\npub fn f() {}");
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });
        let keyer = Certified(PlacedCell { kind: 1, subject: [4; 32], cell: [0; 16] });
        let rec = Recorder::new(RecorderOpts { alloc: a() });
        rec.set_repeats(Repeats::Quiet);
        let obs = ObservedReads::new(&rec, tables, Some(&keyer), Some(&keyer), a());
        let module = ItemKey(ContentId([4; 32]));
        let ns = Namespace::Types;
        let head = TableRead::Head { item: [4; 16], part: 0 };
        let probe = TableRead::Impls { krate: [4; 16], bucket: [9; 16] };
        obs.asking(Some(blaze_typeck::Asking { kind: 0, repeat: true }));
        obs.read_once_hint(head);
        obs.binding(module, ns, "muted");
        assert!(rec.recorded_prefix().is_empty());
        assert!(rec.mod_blooms().is_empty());
        let mut deps = Covariant::new(CapVec::new(), a());
        rec.collect_semantic_deps([7; 8], &mut deps);
        assert!(deps.is_empty());
        obs.asking(None);
        obs.root(module.crate_prefix());
        obs.read_once_hint(head);
        obs.read(probe);
        obs.read(TableRead::Names(NameCell::Item { key: module }));
        obs.binding(module, ns, "kept");
        assert!(obs.error.borrow().is_none());
        assert!(rec.placed_keys().iter().eq([Some(keyer.0)]));
        assert_eq!(&*rec.mod_blooms(), &[(module, name_bloom_bits(ns, "kept"))]);
        rec.collect_semantic_deps([7; 8], &mut deps);
        assert_eq!(deps.as_slice(), &[module.crate_prefix()]);
        let filters = rec.filters();
        assert!(!filters.root.contains([4; 8], 4));
        assert!(!filters.head.contains(u128::from_be_bytes([4; 16]), 4));
        assert!(!filters.impls.contains(([4; 16], [9; 16]), 13));
        assert!(!filters.item.contains(module, 68));
        assert!(!filters.binding_contains(module, ns, "kept"));
        assert_eq!(crate::must_ok(BulkKeyer(&keyer).key(tables, probe), "immutable placement"), Some(keyer.0));
    }

    /// Rule 16 & Rule 21: `ObservedReads` per-body `SeenFilter` caches for `NameCell::Item`,
    /// `TableRead::Impls`, `NameCell::Root`, and `TableRead::Head { part: 0 }` preserve the exact
    /// sorted read set (including inline -> L0 direct-mapped + overflow transitions, all-zero keys,
    /// `in_repeat_ask`, `plant_drop`, and uncached placement errors) while cutting duplicate offers
    /// and `ReadKeyer::key` placements to 1 per distinct key.
    #[test]
    fn observed_reads_fast_cache_preserves_exact_read_set_and_cuts_offers() {
        use core::cell::Cell;
        use super::super::recorder::Repeats;

        let (records, _, _) = world_of("#![no_std]\npub fn f() {}");
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[CORE_AT], reads: &unused });

        let err_key = ItemKey(ContentId([0xee; 32]));
        struct CountingKeyer {
            err_key: ItemKey,
            placements: Cell<u64>,
        }
        impl ReadKeyer for CountingKeyer {
            fn key(&self, _tables: Tables<'_, '_>, read: TableRead) -> Result<Option<PlacedCell>, TaskError> {
                self.placements.set(self.placements.get().saturating_add(1));
                if matches!(read, TableRead::Names(NameCell::Item { key }) if key == self.err_key) {
                    return Err(TaskError::Write);
                }
                let (kind, subject, cell) = match read {
                    TableRead::Names(NameCell::Item { key }) => (1, key.0.0, [1; 16]),
                    TableRead::Names(NameCell::Root { krate }) => {
                        let mut s = [0u8; 32];
                        s[..8].copy_from_slice(&krate);
                        (2, s, [2; 16])
                    }
                    TableRead::Impls { krate, bucket } => {
                        let mut s = [0u8; 32];
                        s[..16].copy_from_slice(&krate);
                        (3, s, bucket)
                    }
                    TableRead::Head { item, part } => {
                        let mut s = [0u8; 32];
                        s[..16].copy_from_slice(&item);
                        (4, s, [part; 16])
                    }
                    TableRead::Names(NameCell::Module { module }) => (5, module.0.0, [5; 16]),
                    TableRead::Names(NameCell::Textual { module }) => (6, module.0.0, [6; 16]),
                    TableRead::Names(NameCell::Members { owner }) => (7, owner.0.0, [7; 16]),
                    TableRead::Names(NameCell::MemberOf { member }) => (8, member.0.0, [8; 16]),
                    TableRead::Names(NameCell::Variants { owner }) => (10, owner.0.0, [10; 16]),
                    TableRead::Names(NameCell::Binding { module, name }) => (11, module.0.0, name.0),
                    TableRead::Signature { .. } | TableRead::Text { .. } | TableRead::File { .. }
                    | TableRead::Names(
                        NameCell::Expansion { .. } | NameCell::VariantOf { .. } | NameCell::Beginning { .. }
                        | NameCell::Lang { .. } | NameCell::Incoherent { .. } | NameCell::InternalSymbols { .. }
                        | NameCell::Links { .. } | NameCell::ImplRows { .. } | NameCell::Files { .. }
                        | NameCell::Extensions { .. } | NameCell::CfgAtoms { .. } | NameCell::Exports { .. }
                        | NameCell::Whole { .. }
                    ) => (9, [9; 32], [9; 16]),
                };
                Ok(Some(PlacedCell { kind, subject, cell }))
            }
        }

        // 1. Exact read-set parity across inline (<= 16) AND overflow + L0 direct-mapped
        //    modes, including all-zero ItemKey and all-zero Impls keys.
        let keyer = CountingKeyer { err_key, placements: Cell::new(0) };
        let rec_cached = Recorder::new(RecorderOpts { alloc: a() });
        let rec_plain = Recorder::new(RecorderOpts { alloc: a() });
        let obs = ObservedReads::new(&rec_cached, tables, Some(&keyer), None, a());

        let mut item_keys = OwnedVec::new_in(a());
        item_keys.push_in(ItemKey(ContentId([0; 32])));
        for i in 1..20u8 {
            item_keys.push_in(ItemKey(ContentId([i; 32])));
        }
        let mut impl_pairs = OwnedVec::new_in(a());
        impl_pairs.push_in(([0u8; 16], [0u8; 16]));
        for i in 1..20u8 {
            impl_pairs.push_in(([i; 16], [i.wrapping_mul(3); 16]));
        }
        for round in 0..5u8 {
            for &k in item_keys.iter() {
                let r = TableRead::Names(NameCell::Item { key: k });
                if round % 2 == 0 {
                    obs.read(r);
                } else {
                    obs.read_once_hint(r);
                }
                rec_plain.read(r);
            }
            for &(krate, bucket) in impl_pairs.iter() {
                let r = TableRead::Impls { krate, bucket };
                if round % 2 == 0 {
                    obs.read_once_hint(r);
                } else {
                    obs.read(r);
                }
                rec_plain.read(r);
            }
            for i in 0..20u8 {
                let krate = [i; 8];
                obs.root(krate);
                rec_plain.read(TableRead::Names(NameCell::Root { krate }));
                let head = TableRead::Head { item: [i; 16], part: 0 };
                obs.read_once_hint(head);
                rec_plain.read(head);
            }
        }
        assert!(obs.error.borrow().is_none(), "no placement error expected");
        let (cached_reads, cached_tally) = crate::must_ok(rec_cached.finish_tallied(), "cached finish");
        let (plain_reads, plain_tally) = crate::must_ok(rec_plain.finish_tallied(), "plain finish");
        assert_eq!(cached_reads.as_slice(), plain_reads.as_slice(), "exact sorted read-set parity");
        assert_eq!(cached_reads.len(), 80);
        assert_eq!(keyer.placements.get(), 60, "one placement per distinct Item/Impls/Root");
        assert_eq!(cached_tally.offered, 80, "one recorder offer per distinct read");
        assert_eq!(plain_tally.offered, 400, "unfiltered baseline offered every read");

        // 2. `in_repeat_ask()` guard: a key first seen during a repeat ask MUST NOT be cached,
        //    so `Repeats::Offer` and `Repeats::Quiet` keep identical read sets and `quiet.offered
        //    + quiet.memo == offer.offered`.
        let run_repeat = |mode: Repeats| {
            let rec = Recorder::new(RecorderOpts { alloc: a() });
            rec.set_repeats(mode);
            let k = CountingKeyer { err_key, placements: Cell::new(0) };
            let o = ObservedReads::new(&rec, tables, Some(&k), None, a());
            let r_item = TableRead::Names(NameCell::Item { key: ItemKey(ContentId([0x42; 32])) });
            let r_impl = TableRead::Impls { krate: [0x11; 16], bucket: [0x22; 16] };
            o.asking(Some(blaze_typeck::Asking { kind: 0, repeat: true }));
            o.read(r_item);
            o.read_once_hint(r_impl);
            if rec.is_muted() {
                let mut deps = Covariant::new(CapVec::new(), a());
                rec.collect_semantic_deps([7; 8], &mut deps);
                assert!(deps.is_empty());
            }
            o.asking(None);
            // Outside the repeat ask: must record both even under `Repeats::Quiet`!
            o.read(r_item);
            o.read_once_hint(r_impl);
            // Second offer outside repeat ask: now cached on both sides!
            o.read(r_item);
            o.read_once_hint(r_impl);
            crate::must_ok(rec.finish_tallied(), "repeat finish")
        };
        let (offer_reads, offer_tally) = run_repeat(Repeats::Offer);
        let (quiet_reads, quiet_tally) = run_repeat(Repeats::Quiet);
        assert_eq!(offer_reads.as_slice(), quiet_reads.as_slice(), "Offer and Quiet must keep identical reads");
        assert_eq!(quiet_reads.len(), 2, "neither repeat-ask read may be lost under Quiet");
        assert_eq!(quiet_tally.offered + quiet_tally.memo, offer_tally.offered, "quiet.offered + quiet.memo == offer.offered");

        // 3. `plant_drop` bypasses the Item cache so the planted cell is dropped as expected.
        let rec_drop = Recorder::new(RecorderOpts { alloc: a() });
        let k_drop = ItemKey(ContentId([0x77; 32]));
        let k_keep = ItemKey(ContentId([0x88; 32]));
        rec_drop.plant_drop(NameCell::Item { key: k_drop });
        let obs_drop = ObservedReads::new(&rec_drop, tables, None, None, a());
        obs_drop.read(TableRead::Names(NameCell::Item { key: k_drop }));
        obs_drop.read(TableRead::Names(NameCell::Item { key: k_keep }));
        obs_drop.read(TableRead::Names(NameCell::Item { key: k_keep }));
        let dropped_reads = crate::must_ok(rec_drop.finish(), "drop finish");
        assert_eq!(dropped_reads.as_slice(), &[TableRead::Names(NameCell::Item { key: k_keep })]);

        // 4. Placement errors are never cached in `ObservedReads`.
        let err_keyer = CountingKeyer { err_key, placements: Cell::new(0) };
        let rec_err = Recorder::new(RecorderOpts { alloc: a() });
        let obs_err = ObservedReads::new(&rec_err, tables, Some(&err_keyer), None, a());
        obs_err.read(TableRead::Names(NameCell::Item { key: err_key }));
        obs_err.read(TableRead::Names(NameCell::Item { key: err_key }));
        assert!(obs_err.error.borrow().is_some(), "placement error must be recorded");
        assert_eq!(err_keyer.placements.get(), 2, "failed placement must not be cached");

        // 5. Extended recorder-persistent filters (`Module`, `Textual`, `Members`, `MemberOf`,
        //    `Variants`, and `(module, ns, name)` bindings) persist across consecutive
        //    `ObservedReads` sharing one `Recorder`, keep bit-identical reads & `ModBloom` masks,
        //    and re-populate `ModBloom` after `clear_mod_blooms`.
        let shared = super::super::recorder::SharedBindingKeys::new(a());
        let mut rec_ext = Recorder::with_shared_bindings(RecorderOpts { alloc: a() }, &shared);
        let rec_ref = Recorder::new(RecorderOpts { alloc: a() });
        let keyer_ext = CountingKeyer { err_key, placements: Cell::new(0) };
        let k1 = ItemKey(ContentId([0x31; 32]));
        let k2 = ItemKey(ContentId([0x32; 32]));
        let extra_cells = [
            TableRead::Names(NameCell::Module { module: k1 }),
            TableRead::Names(NameCell::Textual { module: k1 }),
            TableRead::Names(NameCell::Members { owner: k1 }),
            TableRead::Names(NameCell::MemberOf { member: k2 }),
            TableRead::Names(NameCell::Variants { owner: k2 }),
        ];
        // Two consecutive `ObservedReads` (simulating 2 items in one outline entry) on one Recorder.
        let mut total_ext_offers = 0u64;
        let mut all_ext_reads = Covariant::new(CapVec::new(), a());
        for item_idx in 0..2 {
            let obs_ext = ObservedReads::new(&rec_ext, tables, Some(&keyer_ext), None, a());
            for _ in 0..4 {
                for &rd in &extra_cells {
                    obs_ext.read(rd);
                    rec_ref.read(rd);
                }
                obs_ext.binding(k1, blaze_surface::Namespace::Types, "Vec");
                obs_ext.binding(k1, blaze_surface::Namespace::Values, "push");
                rec_ref.binding(k1, blaze_surface::Namespace::Types, "Vec");
                rec_ref.binding(k1, blaze_surface::Namespace::Values, "push");
            }
            assert!(obs_ext.error.borrow().is_none());
            let (batch, tally) = crate::must_ok(rec_ext.take_item(), "take_item");
            total_ext_offers += tally.offered;
            with alloc = all_ext_reads.get().1 { all_ext_reads.extend_from_slice(&batch) };
            if item_idx == 0 {
                assert_eq!(tally.offered, 7, "item 0 offers each of 5 cells + 2 bindings once");
            } else {
                assert_eq!(tally.offered, 0, "item 1 reuses recorder-persistent filters with 0 offers");
            }
        }
        assert_eq!(total_ext_offers, 7);
        assert_eq!(keyer_ext.placements.get(), 7, "each distinct cell/binding placed once across both items");
        all_ext_reads.sort_unstable();
        let ref_reads = crate::must_ok(rec_ref.finish(), "ref finish");
        assert_eq!(all_ext_reads.as_slice(), ref_reads.as_slice(), "bit-identical TableRead set");
        let want_bloom = blaze_scope::names_cells::name_bloom_bits(blaze_surface::Namespace::Types, "Vec")
            | blaze_scope::names_cells::name_bloom_bits(blaze_surface::Namespace::Values, "push");
        assert_eq!(rec_ext.mod_blooms_slice(), &[(k1, want_bloom)]);
        // `clear_mod_blooms` clears the binding filter so repeat lookups re-populate `mod_blooms`.
        rec_ext.clear_mod_blooms();
        assert!(rec_ext.mod_blooms_slice().is_empty());
        {
            let obs_after = ObservedReads::new(&rec_ext, tables, Some(&keyer_ext), None, a());
            obs_after.binding(k1, blaze_surface::Namespace::Types, "Vec");
        }
        assert_eq!(
            rec_ext.mod_blooms_slice(),
            &[(k1, blaze_scope::names_cells::name_bloom_bits(blaze_surface::Namespace::Types, "Vec"))]
        );
        rec_ext.clear_mod_blooms();
        let obs_after = ObservedReads::new(&rec_ext, tables, Some(&keyer_ext), None, a());
        obs_after.read(TableRead::Names(NameCell::Module { module: k1 }));
        assert_eq!(&*rec_ext.mod_blooms(), &[(k1, 0)]);
        obs_after.read(TableRead::Names(NameCell::Binding {
            module: k1,
            name: blaze_scope::cell_key::cell_key(blaze_surface::Namespace::Types, "Vec"),
        }));
        assert_eq!(&*rec_ext.mod_blooms(), &[(k1, u128::MAX)]);
    }

    fn fixture_impl_tables(records: &'static Records<'static>, frame: &'static blaze_mem::Frame) -> &'static crate::front2::buckets::TableSet<'static> {
        let mut table_set = crate::front2::buckets::TableSet::new(a());
        for krate in 0..records.crate_count() {
            let mut rows = OwnedVec::new_in(a());
            assert!(NamesSource::each_impl_row(records, krate, &mut |r| rows.push_in(r)));
            let Ok(written) = crate::front2::buckets::write_impl_tables(records, krate, &rows, a()) else {
                panic!("fixture impl tables failed for crate {krate}");
            };
            table_set.put(written);
        }
        frame.alloc(table_set)
    }

    #[test]
    fn sibling_bodies_replay_a_shared_sized_proof_with_identical_reads() {
        use super::super::goals::{GoalShare, GoalTable, GoalTableOpts, MOST_GOALS, share_opts_same_scope};
        use super::super::head_tests::cells;
        use crate::front2::asks::{AsksMet, AsksPlant};
        use blaze_drive::key::Key;
        use blaze_engine::{Phase, Planned, Stage};

        struct Still;
        impl super::super::cost::Gauge for Still {
            fn now_ns(&self) -> u64 { 0 }
            fn bytes(&self) -> u64 { 0 }
        }

        // The explicit argument makes the callee's sole implied T: Sized
        // obligation ground before inference. No caller has an environment.
        let (records, sized, frame) = world_of("#![no_std]
            pub fn require_sized<T>() {}
            pub fn first() { require_sized::<u8>(); }
            pub fn second() { require_sized::<u8>(); }");
        let unused = Recorder::new(RecorderOpts { alloc: a() });
        let impls = Some(fixture_impl_tables(records, frame));
        let tables = Tables::new(TablesOpts { records, impls, lang_crates: &[CORE_AT], reads: &unused });
        let front = || -> &'static StretchFront {
            frame.alloc(crate::must_ok(StretchFront::new(tables, a(), blaze_own::testing::heap().shared()), "group front"))
        };
        let group_goals = || -> &'static dyn GoalShare {
            frame.alloc(GoalTable::new_in(
                GoalTableOpts { share: share_opts_same_scope(), most: MOST_GOALS },
                blaze_own::testing::heap().shared(),
            ))
        };
        let heads = cells(records);
        let check = |label: &str, shared: &'static StretchFront, goals: &'static dyn GoalShare| {
            let key = crate::must_some(heads.iter().map(|want| want.key()).find(|&k| records.name_of(k) == Some(label)), "fixture function");
            let task = Task {
                planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) },
                key: Key(ABSENT),
            };
            let cost: &'static Cost<'static> = frame.alloc(Cost::new(&Still));
            let mut body = BodyFrame {
                frame, alloc: a(), plant_drop: None, cost: Some(cost), needs: NeedsMet::First, heads: None,
                sources: None, goals: Some(goals), prepared: None, front: Some(shared), body_scopes: None,
            };
            let seed = oracle_seed(tables, &body);
            body.heads = Some(seed);
            let got = crate::must_ok(record_body_met(tables, &task, &body, a(), AsksMet::Once(AsksPlant::Clean)), "check sibling");
            release_oracle_seed(tables, &body, seed);
            assert!(!got.failed && got.typed.is_some(), "{label} must check cleanly");
            let stats = cost.spent().solve.stats;
            assert_eq!(stats.shared_hits, 0, "GoalShare must not answer {label}");
            (got, stats.evaluations)
        };
        let shared = front();
        // Snapshot construction must not charge the body that wins the race.
        let index = shared.borrow_index();
        assert!(index.obligations(tables, 0).is_some());
        assert!(crate::must_ok(unused.keys(), "snapshot recorder").is_empty());
        assert!(crate::must_some(impls, "fixture tables").take_notes().is_empty());
        let goals = group_goals();
        let (_, first) = check("first", shared, goals);
        let (warm, second) = check("second", shared, goals);
        let disabled = front();
        disabled.index.disable_obligations();
        let (cold, baseline) = check("second", disabled, group_goals());
        // One root, fresh inference and facts, no GoalShare hits. Only an L2 hit
        // can remove the root evaluation while leaving its reads present.
        assert!(first > 0, "the first sibling must publish from a cold solve");
        assert_eq!(first, baseline, "both cold siblings must do identical solver work");
        let hits = crate::must_some(baseline.checked_sub(second), "warming added solver work");
        assert!(hits > 0, "the second sibling must reuse the first sibling's proof");
        assert_eq!(warm.out, cold.out);
        assert_eq!(warm.findings, cold.findings);
        assert_eq!(warm.verdict_bytes(), cold.verdict_bytes());
        assert_eq!(warm.typed.as_deref(), cold.typed.as_deref());
        let item = crate::front2::keys::checker_of(crate::must_some(sized, "fixture Sized")).0.to_be_bytes();
        assert!(warm.reads.contains(&TableRead::Head { item, part: 0 }), "the proof must read Sized");
        assert_eq!(warm.reads.as_slice(), cold.reads.as_slice());
        assert_eq!(warm.held_heads(), cold.held_heads());
        assert_eq!(warm.locals.as_slice(), cold.locals.as_slice());
        assert_eq!(warm.const_texts.as_slice(), cold.const_texts.as_slice());
    }
}

/// D197 root 1, the `Typed` kind: a body whose types are clean and whose borrows were refused
/// (D151 `Typed`, which runs) keeps its checked record, so a run reads it instead of checking
/// it again. The fixture is borrows.rs `region_record_tests`'s shape: `calls_soft_refused`
/// calls `m`, whose parameter is a type macro, so its borrows are refused `RegionsUnread`
/// while its types are whole.
#[cfg(test)]
mod keeps_typed_tests {
    use super::keeps_typed;
    use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
    use crate::front2::borrows::BorrowRefused;
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::refusal::SourceFile;

    const SOURCE: &str = r#"
fn stub<'a>(a: &'a u8, _b: &'a u8) -> &'a u8 {
    a
}

fn m(x: &u8, _y: fn(&u8, &u8) -> &u8) -> &u8 {
    x
}

fn calls_soft_refused() {
    let a = 1u8;
    let r = m(&a, stub);
    let _ = *r;
}

fn plain() -> u8 {
    let a = 1u8;
    a
}

fn mistyped() -> u8 {
    true
}

fn main() {}
"#;

    /// The cause (rule 23): the old filter, which kept a record only when the borrows were
    /// checked clean too. CONTROL: under it the `Typed` body keeps none, which is what sent
    /// every such body to the run's second check. TWIN: a body with a type error keeps none
    /// under either (its columns are not clean, so there is no record to keep).
    ///
    /// Prints: `keeps_typed: calls_soft_refused kept (borrows refused), plain kept, mistyped none`
    #[test]
    fn a_body_whose_borrows_were_refused_keeps_its_typed_record() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
        let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
        let files = [("/kt/src/main.rs".to_string(), SOURCE.to_string())];
        let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
        let user = UserCrate { name: "kt", dir: "/kt/", root: "/kt/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
        let erased = blaze_own::Erased::new(&frame);
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
        let crates = inputs.crates();
        let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
        let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
        let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
        let bodies = world.bodies(alloc);
        let body = |name: &str| {
            bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(key) = body else { return None };
                    (names.item_text(key).and_then(|item| item.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing fixture body {name}"))
        };
        let old = |types: &crate::front2::project::BodyVerdict<'_>, borrows: &crate::front2::borrows::BorrowVerdict<'_>| types.is_clean() && borrows.findings.is_empty() && borrows.refused.is_none();

        let (types, borrows) = world.check_borrows(body("calls_soft_refused"), alloc);
        assert!(types.is_clean(), "calls_soft_refused: types whole: {types:?}");
        assert!(matches!(borrows.refused, Some(ref r) if !matches!(r, BorrowRefused::Untyped(_))), "calls_soft_refused: borrows refused by name (D151 `Typed`): {borrows:?}");
        assert!(matches!(types.typed, Some(Ok(_))), "calls_soft_refused: the check encoded its record");
        assert!(keeps_typed(&types), "calls_soft_refused: a `Typed` body keeps its record");
        assert!(!old(&types, &borrows), "CONTROL: the old filter kept none for it");

        let (types, borrows) = world.check_borrows(body("plain"), alloc);
        assert!(matches!(types.typed, Some(Ok(_))) && keeps_typed(&types) && old(&types, &borrows), "plain: a clean body keeps its record under both: {types:?} {borrows:?}");

        let (types, borrows) = world.check_borrows(body("mistyped"), alloc);
        assert!(!keeps_typed(&types) && !old(&types, &borrows), "TWIN: a type error keeps no record: {types:?}");
        assert!(types.typed.is_none(), "TWIN: no record was encoded for a type error");
        std::println!("keeps_typed: calls_soft_refused kept (borrows refused), plain kept, mistyped none");
    }
}
