//! The key of one names CELL: a (namespace, name) of one module's table, the `part` a reader's
//! read names (drive.md "Part reads": "one CELL of the record (a 128-bit key)"). One home
//! (rule 30): every names kind (`ModuleScope`, `Imports`, `ExportedMacros`) writes its cells
//! under this key, and the drive's `part(record bytes, cell)` for those kinds searches by it, so
//! a reader's logged cell and the record's row meet without a second rule.
//!
//! Made as the first 16 bytes of BLAKE3 in derive-key mode under the domain
//! [`CELL_DOMAIN`], over the namespace byte ([`Namespace`]'s stable byte: types 0, values 1,
//! macros 2) and the name's UTF-8 bytes length-prefixed ([`Hasher::part`]). The module is NOT in
//! the key: a cell is searched within one module's record, whose own key names the module. The
//! layer (`Full` or `Globs`) is not either: a reader across tables reads `Full` answers only.
//! 128 bits: a collision among a module's cells is a refusal by the record's writer (two names
//! under one key, rule 21), never a quiet merge.

use core::hash::Hasher as _;

use blaze_hash::{FixedHasher, FixedState, Map, MapOpts};
use blaze_id::ItemKey;
use blaze_ids::{ContentId, Domain, Hasher};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Int};
use blaze_surface::Namespace;

use crate::guarded::GuardedVec;

/// The BLAKE3 domain of a cell key; its text names the schema, so a change of the recipe is a
/// new domain and old reads simply miss.
pub const CELL_DOMAIN: &str = "blaze v2 names cell 1";

/// [`CELL_DOMAIN`] with its BLAKE3 context key derived once, on first use: a key is made per
/// logged read, so re-deriving the context per key was a second compression each time.
static CELL: Domain = Domain::new(CELL_DOMAIN);

/// One names cell's key: see the module doc. Ordered by bytes, so a record's cell rows sort and
/// are found by binary search on this key.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct CellKey(pub [u8; 16]);

/// The common names-cell message fits one BLAKE3 block. Keep the tree hasher
/// out of its stack frame, preserving the exact tag, prefix and payload bytes.
#[inline]
pub(crate) fn tagged_digest(domain: &Domain, tag: u8, prefix: &[u8], payload: &[u8]) -> ContentId {
    #[inline(never)]
    fn stream(domain: &Domain, tag: u8, prefix: &[u8], payload: &[u8]) -> ContentId {
        Hasher::of(domain).update(&[tag]).update(prefix).update(payload).finish()
    }

    let mut block = [0u8; 64];
    if prefix.len() >= block.len() || payload.len() > block.len() - 1 - prefix.len() {
        return stream(domain, tag, prefix, payload);
    }
    let split = 1 + prefix.len();
    let end = split + payload.len();
    block[0] = tag;
    block[1..split].copy_from_slice(prefix);
    block[split..end].copy_from_slice(payload);
    ContentId::of_domain(domain, &block[..end])
}

/// The key of the cell `(ns, name)`: the one function every names kind and the drive's `part`
/// use.
pub fn cell_key(ns: Namespace, name: &str) -> CellKey {
    let id = tagged_digest(&CELL, ns.byte(), &name.len().widen_to::<u64>().to_le_bytes(), name.as_bytes());
    let mut out = [0u8; 16];
    out.copy_from_slice(&id.0[..16]);
    CellKey(out)
}

/// The most distinct `(module, namespace, name)` reads one [`BindingKeys`] keeps (rule 18): the
/// recorder's own cap on a task's reads (blaze-ladder front2 tables/recorder.rs `MOST_READS`),
/// so a task that reads more is refused there before the memo is full.
pub const MOST_BINDING_KEYS: usize = 1 << 20;

/// A binding read's cell key as [`BindingKeys::key`] answers it: the key, and whether this is
/// the first time the memo was asked it (`fresh`). A read that is not fresh was answered
/// before with the same key, so a sink that keeps each read once may drop it at once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BindingKey {
    pub key: CellKey,
    pub fresh: bool,
}

/// One distinct binding read: its module, namespace and name (bytes `at..at + len` of the
/// memo's name bytes), the key derived for it, and the next read of the same fingerprint.
#[derive(Clone, Copy, Debug)]
struct BindingRow {
    module: ItemKey,
    ns: Namespace,
    at: u32,
    len: u32,
    key: CellKey,
    next: Option<u32>,
}

/// The cell keys of a walk's binding reads, each DERIVED ONCE (rule 77): a names lookup logs
/// its read as the module, the namespace and the name itself ([`crate::names_cells::CellSink::put_binding`]),
/// and the BLAKE3 of [`cell_key`] is paid the first time that read is seen, never on a repeat.
/// Before (a stack sample of `engine-check` on a 700-crate workspace, 2026-11-18): every
/// lookup hashed its name to log it, 721 samples in `cell_key` of 4,337 in the path walks.
///
/// A repeat is found by a fast fingerprint (foldhash over the module, the namespace byte and
/// the name) and confirmed by comparing the three, so two reads that share a fingerprint stay
/// two (chained by `next`). The key handed out is [`cell_key`]'s own, so every key, record and
/// read list is byte-equal to what logging per lookup made (rule 25).
pub struct BindingKeys<'a> {
    /// Fingerprint -> the first row of that fingerprint.
    heads: Map<u64, u32, FixedState, Alloc<'a>>,
    rows: GuardedVec<'a, BindingRow>,
    /// Every distinct read's name, one after another.
    names: GuardedVec<'a, u8>,
    /// How many keys were derived ([`cell_key`] calls): one per distinct read.
    derived: u64,
    /// How many reads were asked, repeats too.
    asked: u64,
}

impl<'a> BindingKeys<'a> {
    /// An empty memo in `alloc`; it allocates nothing until its first read.
    pub fn new_in(alloc: Alloc<'a>) -> BindingKeys<'a> {
        BindingKeys {
            heads: Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None }),
            rows: GuardedVec::new_in(alloc),
            names: GuardedVec::new_in(alloc),
            derived: 0,
            asked: 0,
        }
    }

    /// The cell key of `module`'s binding of `(ns, name)`: derived now if this read was not
    /// seen before, else the key derived then. Past [`MOST_BINDING_KEYS`] distinct reads (or
    /// 4 GiB of names) a new read is keyed and handed out `fresh` but not kept: the answer is
    /// the same key, only a later repeat of it pays the hash again (the task is refused at its
    /// own cap first).
    pub fn key(&mut self, module: ItemKey, ns: Namespace, name: &str) -> BindingKey {
        self.asked += 1;
        let print = fingerprint(module, ns, name);
        let mut at = self.heads.get(&print).copied();
        let mut last: Option<u32> = None;
        while let Some(i) = at {
            let row = &self.rows[idx(i)];
            let (s, e) = (idx(row.at), idx(row.at) + idx(row.len));
            if row.module == module && row.ns == ns && &self.names[s..e] == name.as_bytes() {
                return BindingKey { key: row.key, fresh: false };
            }
            last = Some(i);
            at = row.next;
        }
        let key = cell_key(ns, name);
        self.derived += 1;
        let (Ok(slot), Ok(start), Ok(len)) = (u32::try_from(self.rows.len()), u32::try_from(self.names.len()), u32::try_from(name.len())) else {
            return BindingKey { key, fresh: true };
        };
        if self.rows.len() >= MOST_BINDING_KEYS || start.checked_add(len).is_none() {
            return BindingKey { key, fresh: true };
        }
        self.names.extend_from_slice(name.as_bytes());
        self.rows.push(BindingRow { module, ns, at: start, len, key, next: None });
        match last {
            Some(prev) => self.rows[idx(prev)].next = Some(slot),
            None => {
                self.heads.insert(print, slot);
            }
        }
        BindingKey { key, fresh: true }
    }

    /// How many keys were derived: one per distinct read (the floor's counter).
    pub fn derived(&self) -> u64 {
        self.derived
    }

    /// How many reads were asked, repeats too.
    pub fn asked(&self) -> u64 {
        self.asked
    }

    /// How many distinct reads are kept.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

/// A binding read's fingerprint for [`BindingKeys`]'s index: foldhash over the module's bytes,
/// the namespace byte and the name (the module is fixed-width, so the three cannot run
/// together). A lookup only; never persisted.
fn fingerprint(module: ItemKey, ns: Namespace, name: &str) -> u64 {
    let mut h = FixedHasher::default();
    h.write(&module.0.0);
    h.write_u8(ns.byte());
    h.write(name.as_bytes());
    h.finish()
}

/// The BLAKE3 domain of a `Textual` table's cut cell ([`textual_cut_key`]).
pub const TEXTUAL_CUT_DOMAIN: &str = "blaze v2 names textual cut cell 1";

static TEXTUAL_CUT: Domain = Domain::new(TEXTUAL_CUT_DOMAIN);

/// The cell of a `Textual` table's CUT row for the macro `name` at `child`'s `mod` line: the
/// last definition of `name` before that line, written only where the name's row (its last
/// definition) is after the line and its first before it, so a child's lookup reads one cell
/// more and never leaves the name undecided (links.rs `lookup_textual`). Keyed by the child's
/// whole key and the name, in its own domain: a collision with a name or mark cell is the
/// writer's `Twice` (rule 21).
pub fn textual_cut_key(child: ItemKey, name: &str) -> CellKey {
    let id: ContentId = Hasher::of(&TEXTUAL_CUT).id(&child.0).part(name.as_bytes()).finish();
    let mut out = [0u8; 16];
    out.copy_from_slice(&id.0[..16]);
    CellKey(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tagged_messages_match_streaming_across_the_block_boundary() {
        // Distinguish the two fields so exchanging them changes the digest.
        let prefix_bytes = [0x37; 64];
        let payload_bytes = [0xb5; 65];
        for prefix_len in [0, 1, 8, 32, 63, 64] {
            for len in [0, 1, 31, 32, 55, 56, 63, 64, 65] {
                let (prefix, payload) = (&prefix_bytes[..prefix_len], &payload_bytes[..len]);
                let expected = Hasher::of(&CELL).update(&[2]).update(prefix).update(payload).finish();
                assert_eq!(tagged_digest(&CELL, 2, prefix, payload), expected);
            }
        }
    }

    /// Expected line: `test cell_key::tests::a_cell_key_is_its_namespace_and_name ... ok`.
    /// The same (namespace, name) gives the same key; another namespace or name another key;
    /// the length prefix keeps names apart that one byte would join.
    #[test]
    fn a_cell_key_is_its_namespace_and_name() {
        let k = cell_key(Namespace::Types, "Vec");
        assert_eq!(k, cell_key(Namespace::Types, "Vec"));
        assert_ne!(k, cell_key(Namespace::Values, "Vec"));
        assert_ne!(k, cell_key(Namespace::Macros, "Vec"));
        assert_ne!(k, cell_key(Namespace::Types, "Ve"));
        assert_ne!(cell_key(Namespace::Types, ""), cell_key(Namespace::Values, ""));
    }

    /// Expected line: `test cell_key::tests::the_once_derived_domain_gives_the_same_key ... ok`.
    /// The domain derived once ([`CELL`]) makes byte-equal keys to the domain derived per call,
    /// so records written before the change are read the same (rule 25).
    #[test]
    fn the_once_derived_domain_gives_the_same_key() {
        for (ns, name) in [(Namespace::Types, "Vec"), (Namespace::Values, ""), (Namespace::Macros, "println"), (Namespace::Types, "a\u{e9}b")] {
            let fresh: ContentId = Hasher::new(CELL_DOMAIN).update(&[ns.byte()]).part(name.as_bytes()).finish();
            assert_eq!(&cell_key(ns, name).0[..], &fresh.0[..16], "the once-derived domain differs for {name:?}");
        }
    }
}

/// The domain of a cell's key: the schema's name, so a change of the recipe is a new domain
/// and old reads miss.
pub const KEY_DOMAIN: &str = "blaze v2 crate names cell key 1";
pub(crate) static KEYS: Domain = Domain::new(KEY_DOMAIN);

/// One cell of a crate's names: the kind and subject of a name-resolution read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum NameCell {
    Binding { module: ItemKey, name: CellKey },
    Module { module: ItemKey },
    /// The crate root of the crate whose keys begin with these 8 bytes.
    Root { krate: [u8; 8] },
    Variants { owner: ItemKey },
    /// THE ITEMS RECORD's rows of one key: its item row and its module row, each or both
    /// absent (`ItemsRecord::item`, `ItemsRecord::module`).
    Item { key: ItemKey },
    /// An owner's member rows, in order (`RecordItems::members`); absent for no owner.
    Members { owner: ItemKey },
    /// A macro call's expansion row (its text's content id and length) and, when the crate's
    /// expansions directory is given (`Whole { section: Expansions }`'s bytes), the key of the
    /// expansion record its directory row names (expansion_records.rs: the text AND its origin
    /// column), so a reader of the text or its origins moves when either does; absent for none.
    Expansion { call: ItemKey },
    /// Which trait or impl owns the named member `member`, and its name
    /// (`ItemsRecord::member_owner`); absent for no named member of that key: the "not
    /// found" a reader asking of a free item reads.
    MemberOf { member: ItemKey },
    /// Which enum `variant` is of, and its index (`ItemsRecord::variant_home`); absent for
    /// no variant of that key.
    VariantOf { variant: ItemKey },
    /// Every key of the crate's item, module and variant rows whose first 16 bytes are
    /// `first`, each list's in full: what `key_beginning(first)` answers (one key, none, or two
    /// refused), so the cell moves when a second key with the prefix is added. Absent: no key
    /// begins so.
    Beginning { first: [u8; 16] },
    /// The crate's lang rows, in (name, key) order (`ItemsRecord::lang_at`): what a reader
    /// walking every crate's `#[lang]` items reads of this one. Absent: the crate declares
    /// none (most crates), so a reader of a workspace crate moves only when one is added there.
    Lang { krate: [u8; 8] },
    /// Whether the crate may write an inherent impl of a type it does not define
    /// (`ItemsRecord::may_write_incoherent`, question 16): what a probe of a primitive's or
    /// a foreign type's inherent methods reads of each lang crate (blaze-ladder
    /// `incoherent_crates`). Absent: it may not (every crate but `core`, `alloc` and `std`), so
    /// an item added to a workspace crate never moves it.
    Incoherent { krate: [u8; 8] },
    /// The crate's `#![panic_runtime]` flag and any `#[rustc_std_internal_symbol]` function items
    /// (by key, name, and text): what `internal_symbol::record_search` reads of every crate in
    /// the scope. Absent when the crate has neither (every normal workspace and registry crate),
    /// so adding an ordinary private item to a dependency never wakes callers of internal symbols.
    InternalSymbols { krate: [u8; 8] },
    /// The crate's link facts: its `proc_macro` flag, its extern prelude crate roots, and every
    /// `Origin::ExternCrate` binding target across its modules. What `front2::linked` reads of
    /// each crate reached by the link closure, instead of recording both `Names` and `Items`
    /// whole for every crate in the scope.
    Links { krate: [u8; 8] },
    /// The crate's impl rows, in record order (`ItemsRecord::impl_at`): what an `ImplBucket`
    /// task and `NamesSource::each_impl_row` read of a crate's own items record. Absent when the
    /// crate declares no impls, so adding a private `fn` or other non-impl item never wakes the
    /// crate's `ImplBucket` task.
    ImplRows { krate: [u8; 8] },
    /// The crate's held file paths, in file-index order (`ItemsRecord::file_surface`'s `path`
    /// and `shown`, without each file's `surface` digest): what `NamesSource::file_paths`,
    /// `FileIs::NotHeld`, and `Heads` no-member / not-held checks read. Absent when the crate
    /// holds no files, so adding an item to an existing file never wakes readers of file paths.
    Files { krate: [u8; 8] },
    /// The crate's leading `#![blaze::...]` syntax extension flags
    /// (`blaze_zir::detect_blaze_extensions` over the crate root file): what
    /// `NamesSource::blaze_extensions` reads in body/head/symbol lowering. Absent when no
    /// extension is enabled (normal Rust crates), so adding or editing items in any file never
    /// wakes unrelated bodies or heads.
    Extensions { krate: [u8; 8] },
    /// The crate's cfg atoms, in record order (`ItemsRecord::cfg_atoms`): what `Decision::Absent`
    /// and `NamesSource::cfg_atoms` depend on besides the item's own cfg predicates. Absent when
    /// the crate has no cfg atoms, so adding or editing items in any file never moves it.
    CfgAtoms { krate: [u8; 8] },
    /// The crate's non-extern function items whose signature head mentions `no_mangle` or
    /// `export_name` (by key, name, text, `export_name` macro value, and crate cfg atoms): what
    /// `export_shim::record_search` reads of every crate in scope. Absent for proc-macro crates
    /// and every crate with no exported functions, so edits in unrelated crates wake no callers.
    Exports { krate: [u8; 8] },
    /// A module's `macro_rules!` sequence and its `mod` lines' marks in it: what a textual
    /// macro lookup reads of the module, and no other walk; absent for a module the record does
    /// not hold a scope of.
    Textual { module: ItemKey },
    /// A section of the crate's record read WHOLE, by a question no cell answers (every impl,
    /// every item, the lang rows, the files): its digest is the section's bytes'.
    Whole { krate: [u8; 8], section: Section },
}

/// A section of a crate's `CrateScope` record a [`NameCell::Whole`] stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Section {
    Names = 1,
    Items = 2,
    Expansions = 3,
}

impl Section {
    pub(crate) fn byte(self) -> u8 {
        match self {
            Section::Names => 1,
            Section::Items => 2,
            Section::Expansions => 3,
        }
    }
}

impl NameCell {
    /// The cell's key: the first 16 bytes of BLAKE3 in [`KEY_DOMAIN`] over a tag, the key it is
    /// about, and for a binding its name's [`cell_key`].
    pub fn key(self) -> [u8; 16] {
        let digest = match self {
            NameCell::Binding { module, name } => tagged_digest(&KEYS, 1, &module.0.0, &name.0),
            NameCell::Module { module } => tagged_digest(&KEYS, 2, &[], &module.0.0),
            NameCell::Root { krate } => tagged_digest(&KEYS, 3, &[], &krate),
            NameCell::Variants { owner } => tagged_digest(&KEYS, 4, &[], &owner.0.0),
            NameCell::Item { key } => tagged_digest(&KEYS, 5, &[], &key.0.0),
            NameCell::Members { owner } => tagged_digest(&KEYS, 6, &[], &owner.0.0),
            NameCell::Expansion { call } => tagged_digest(&KEYS, 7, &[], &call.0.0),
            NameCell::Whole { krate, section } => tagged_digest(&KEYS, 8, &[section.byte()], &krate),
            NameCell::MemberOf { member } => tagged_digest(&KEYS, 9, &[], &member.0.0),
            NameCell::VariantOf { variant } => tagged_digest(&KEYS, 10, &[], &variant.0.0),
            NameCell::Beginning { first } => tagged_digest(&KEYS, 11, &[], &first),
            NameCell::Lang { krate } => tagged_digest(&KEYS, 12, &[], &krate),
            NameCell::Incoherent { krate } => tagged_digest(&KEYS, 13, &[], &krate),
            NameCell::Textual { module } => tagged_digest(&KEYS, 14, &[], &module.0.0),
            NameCell::InternalSymbols { krate } => tagged_digest(&KEYS, 15, &[], &krate),
            NameCell::Links { krate } => tagged_digest(&KEYS, 16, &[], &krate),
            NameCell::ImplRows { krate } => tagged_digest(&KEYS, 17, &[], &krate),
            NameCell::Files { krate } => tagged_digest(&KEYS, 18, &[], &krate),
            NameCell::Extensions { krate } => tagged_digest(&KEYS, 19, &[], &krate),
            NameCell::CfgAtoms { krate } => tagged_digest(&KEYS, 20, &[], &krate),
            NameCell::Exports { krate } => tagged_digest(&KEYS, 21, &[], &krate),
        };
        let mut key = [0; 16];
        key.copy_from_slice(&digest.0[..16]);
        key
    }

    /// The first 8 bytes of every key of the crate the cell is of: whose `CrateScope` holds it.
    pub fn crate_prefix(self) -> [u8; 8] {
        match self {
            NameCell::Binding { module, .. } | NameCell::Module { module } | NameCell::Textual { module } => module.crate_prefix(),
            NameCell::Root { krate }
            | NameCell::Whole { krate, .. }
            | NameCell::Lang { krate }
            | NameCell::Incoherent { krate }
            | NameCell::InternalSymbols { krate }
            | NameCell::Links { krate }
            | NameCell::ImplRows { krate }
            | NameCell::Files { krate }
            | NameCell::Extensions { krate }
            | NameCell::CfgAtoms { krate }
            | NameCell::Exports { krate } => krate,
            NameCell::Variants { owner } | NameCell::Members { owner } => owner.crate_prefix(),
            NameCell::Item { key } => key.crate_prefix(),
            NameCell::Expansion { call } => call.crate_prefix(),
            NameCell::MemberOf { member } => member.crate_prefix(),
            NameCell::VariantOf { variant } => variant.crate_prefix(),
            NameCell::Beginning { first } => {
                let mut krate = [0u8; 8];
                krate.copy_from_slice(&first[..8]);
                krate
            }
        }
    }
}
