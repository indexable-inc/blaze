//! Every body has a key before any check (run.md, "The cut to the lazy parent (D124)", piece I;
//! stage 5 of "End state (D113)"): the command's [`BodyIds`] for the run path's record walk
//! (blaze-ladder body_ids.rs `Walk`), so a function instance's code record is found by the
//! instance's symbol, its fn's [`BodyId`] and the crate facts of the items its name holds, with
//! nothing checked, resolved or read of a body.
//!
//! THE GRAIN of a body is its crate's, told by the checker key's first 8 bytes (its crate's
//! prefix: blaze-id `ItemKey::crate_prefix`, front2 keys.rs `checker_of`; a member's, an opaque
//! type's and a body-local item's key keep their container's prefix) and the crate list the
//! `UnitGraph` record holds (blaze-world crate_list.rs: the TOOLCHAIN flag, the root's tree and
//! the tree table's origin). Three typed cases ([`Grain`], asked by [`RunIds::grain`]; a
//! workspace body's check as the gate left it by [`RunIds::checked`]):
//!
//! 1. TOOLCHAIN (core, alloc, std, proc_macro, bstd and the rest of the pinned shelf, either
//!    side): key = H(the check's producers, the toolchain's content id, the crate's key, the
//!    item); reads = ONE fact, the toolchain ([`toolchain_fact`]), whose digest today is the
//!    content id. A coarse proof (AGENTS.md: "a coarse proof covers all under it"): the manifest
//!    names every pack of the cut by digest, so no input of such a body's check is outside it,
//!    and no `BodyCheck` record is needed for it.
//! 2. LOCKED (a crate whose root is in a fetched pack, `PackOrigin::Source`): key = H(the
//!    check's producers, the crate's key, the item); reads = ONE fact, the crate's
//!    ([`locked_fact`]), whose digest is a Merkle digest over its dependency closure: per crate
//!    its key, its pack's store key and files' BLAKE3 (`TreeRow`), then each dependency's
//!    digest in the list's order, a toolchain crate's being the toolchain's id. The crate key
//!    (blaze-world list.rs `unit_crate_key`) already holds its dependencies' keys, features,
//!    cfg, edition, root and a correction's row, but NOT its package's content (the unit's
//!    list key is name, version and the lock's `source` line, blaze-scope units.rs `unit_key`;
//!    a registry checksum is in neither): the pack digests are what make the one read cover
//!    the closure's text (rule 21).
//! 3. WORKSPACE (a crate whose root is in the checkout, tree 0): key = the key the engine's
//!    `BodyCheck` task row holds; reads = ONE fact, the check's coarse proof ([`body_fact`] of
//!    its name), whose digest folds every (fact, digest the check saw) of the row's reads in the
//!    row's order, and whose digest TODAY folds the same facts' digests today ([`Proof`]). The
//!    two are equal exactly when every read of the check stands, so the walk's one comparison
//!    (body_ids.rs `Walk::one`) is the engine's standing decision, and the code key hashes one
//!    digest, not the list. The proof is read BY NEED, at the gate of the call that steps the
//!    body ([`RunIds::runnable`], from the stored answer in place: [`BodyReads`]), once a check
//!    ([`Slot`]); the table holds no read list (the 16 GiB `RunIds::new` request on tempo,
//!    2026-11-21, was every workspace body's read list copied three times). No record valid
//!    today: `reads: &[]` (the walk makes that instance unkeyed, body_ids.rs
//!    `Unkeyed::NoRecord`), and [`RunIds::missing`] says why nothing was found; a key is never
//!    invented. A proof that cannot be read (no row, a refused page, past [`Most::reads`]) is
//!    [`NotRunnable::Unread`] at that call: that call is refused by name, the rest run.
//!
//! A drive read `(Name, out)` is the 32-byte fact [`fact_of`] (the name hashed) with the out as
//! its digest. [`BodyIds::crate_fact`] of a workspace crate's item is its `CrateScope` read
//! today (the crate's exports); of a toolchain item the toolchain fact; of a locked item the
//! crate's fact.
//!
//! THE TABLE IS A RECORD (the FORM below): written once per walk at the command's certificate
//! ([`table_key`]: the certificate, the toolchain and every kind's tool) through the one store
//! put ([`RunIds::put`], engine_start.rs `body_ids`), and read in place when the certificate
//! stands ([`RunIds::from_record`]). A forward walk knows only what it reached; what it did not
//! reach is carried from the last answer's table ([`RunIds::new`], `previous`).
//!
//! COST: [`RunIds::new`] reads the crate list (one row a crate, O(crates + dependency edges)
//! hashes for the locked closure digests) and, per workspace body the walk reached, its row's
//! key and verdict (its facts record); one it did not reach is a copy of `previous`'s row. It
//! solves no names and reads no read list. A hit costs one get and one pass over the bytes
//! that checks them. Every answer after it is a binary search over the record's bytes:
//! O(log crates) for the grain, O(log bodies) for a workspace body, O(log facts) for `today`;
//! a workspace body's proof is O(its reads) point reads of the stored answer, once a check,
//! and only for a body a call steps.
//!
//! THE JOIN (checker key to the body's `BodyCheck` name, its entry's text digest and its file,
//! a [`WorkspaceBody`]) is the answer's own: the engine's `BodyCheck` task files the checker key
//! of every fn its check covered (covered.rs `each_covered`; engine_body_facts.rs), and
//! [`workspace_of`] reads them from the units down ([`Answer::body`]'s `covers`). No second join here (rule 30). A fn a macro wrote inside a body is keyed by the
//! covering body's check; one a macro wrote at module level by the check of the entry its call
//! stands at (`workspace_of`'s doc). A constructor is keyed by its ADT's head task
//! (`Signature`), whose record files the same facts after its runs (`workspace_of`'s doc).
//!
//! EACH UNIT'S ROWS (D191, test.md "The order as built"): a body in a file several units hold
//! (a library and its test build; a lib and a bin that both `mod` one file) is checked by every
//! holder, the first in rank under the plain name (the base row), each other under the name at
//! its view (blaze-drive view.rs `at_view`). The walk asks, for each body part of a file a
//! unit's module tree reaches, the row at that unit's view ([`UnitRoot`]). A row is taken under
//! the unit it was CHECKED under, which its covered keys state (their first 8 bytes are that
//! unit's crate prefix): a base row of another unit lands under that unit's prefix and no call
//! through this unit's keys finds it, so it is never used for this unit ([`NotRunnable::NoRow`]
//! says "no row at this unit's view"); a view row whose keys name another unit is refused
//! ([`RunIdsError::ViewOfAnotherUnit`]). No read-through to the base while keys differ.
//!
//! OPEN, said rather than guessed: (b)
//! A workspace crate's fact is its `CrateScope` out, which covers its exports and not its
//! dependencies' (body_ids.rs OPEN (a)). (c) A cell a shape reads that the request did not
//! look up this run is [`Missing::Cells`] (`Today::cell`). (d) A body under a cfg condition
//! (drive `at_condition`): the walk asks the base `BodyCheck` name a `FileItems` record lists;
//! a check the request settled only under a fork's name is not known by it, so it is carried
//! from the last table or refused [`RunIdsError::NotWalked`], never guessed.

use core::fmt;
use core::num::NonZeroU32;

use blaze_drive::key::ABSENT;
use blaze_drive::record::{Stored, open};
use blaze_drive::view::{UnitView, ViewKey, at_view};
use blaze_drive::{Cell, Key, Kind, Name, Tool, WireError};
use blaze_engine::last::LastError;
use blaze_hex::Hex;
use blaze_id::CrateItemKey;
use blaze_ids::{ContentId, Hasher};
use blaze_ladder::body_ids::{BodyId, BodyIds, Read};
use blaze_ladder::code_records::CodeClass;
use blaze_hash::BuildKeyHasher;
use blaze_hash::cap::{Map, Set};
use blaze_ladder::Covariant;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, Bump, LinearGuard, Vec};
use blaze_toolchain::ToolchainId;
use blaze_typeck::ItemKey;
use blaze_ladder::body_ids::is_synthetic_item_key;
use blaze_world::PackOrigin;
use blaze_world::crate_list::{CrateGraph, CrateList};
use bstd::cx::Cx;

use crate::CliError;
use bstd::int::{Int, idx};
use bstd::safety::IntNarrowExt;
use crate::guarded::{Guarded, Scratch, guard, dedup_sorted};
use crate::store::Store;

/// Why run_ids.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A snapshot read failure for a radix shard; returned as the `Copy` `TableError::ShardSnapshotRead`.
    ShardSnapshotRead,
    /// An optional lookup cannot supply a record when the backing shard is unreadable.
    UnavailableRow,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ShardSnapshotRead => "shard-snapshot-read: reading an external radix shard from the store snapshot failed; TableError::ShardSnapshotRead (Copy for PublishOnce) surfaces the refusal naming the bucket",
            Ignore::UnavailableRow => "run-ids-unavailable-row: an unreadable row cannot supply a lookup result",
        }
    }
}

/// The optional lookup interfaces have no error channel. Never supply a
/// fabricated key, edge, or verdict when a record cannot be read.
fn lookup_row<T>(result: Result<T, TableError>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(why) => {
            bstd::error::ignored(why, Ignore::UnavailableRow);
            None
        }
    }
}

#[cfg(test)]
#[path = "run_ids_tests.rs"]
mod tests;

const TOOLCHAIN_FACT_DOMAIN: &str = "blaze-cli run ids toolchain fact 1";
const TOOLCHAIN_BODY_DOMAIN: &str = "blaze-cli run ids toolchain body 1";
const SYNTHETIC_BODY_DOMAIN: &str = "blaze-cli run ids synthetic body 1";
const LOCKED_FACT_DOMAIN: &str = "blaze-cli run ids locked crate fact 1";
const LOCKED_DIGEST_DOMAIN: &str = "blaze-cli run ids locked crate digest 1";
pub(crate) const CHECKOUT_DEP_DIGEST_DOMAIN: &str = "blaze-cli run ids checkout dep digest 1";
const LOCKED_BODY_DOMAIN: &str = "blaze-cli run ids locked body 1";
const DRIVE_FACT_DOMAIN: &str = "blaze-cli run ids drive read 1";
const DRIVE_CELL_FACT_DOMAIN: &str = "blaze-cli run ids drive cell read 1";
const PRODUCERS_DOMAIN: &str = "blaze-cli run ids check producers 1";
const BODY_PROOF_FACT_DOMAIN: &str = "blaze-cli run ids body proof fact 1";
const BODY_PROOF_DIGEST_DOMAIN: &str = "blaze-cli run ids body proof digest 1";
const DEP_TYPED_DOMAIN: &str = "blaze-cli dep typed body key 1";
const DEP_BODY_IR_DOMAIN: &str = "blaze-cli dep body air key 1";

/// The kinds whose producers a body's check runs: the checker, the heads it reads, the names it
/// resolves through, the macros it expands and the proc-macro modules it calls. A toolchain or
/// locked body's key holds each one's tool, so a changed checker is another key (rule 21), as
/// it is for a workspace body through its `BodyCheck` task key.
const CHECK_KINDS: [Kind; 5] = [Kind::BodyCheck, Kind::Signature, Kind::CrateScope, Kind::Expansion, Kind::MacroModule];

/// The producer kinds that affect a `RunIds` table (`BZRM`/`BZRC`), its delta anchors, and
/// `closed_crates_digest`: `CHECK_KINDS` plus unit/outline/surface/impl-bucket producers,
/// excluding `Lint`, `Native`, `Code`, and `Test` so edits to those stages never invalidate
/// `RunIds` or delta anchors (Rule 21, Rule 30).
pub(crate) const TABLE_KINDS: [Kind; 10] = [
    Kind::Units,
    Kind::UnitGraph,
    Kind::FileItems,
    Kind::Surface,
    Kind::ImplBucket,
    Kind::BodyCheck,
    Kind::Signature,
    Kind::CrateScope,
    Kind::Expansion,
    Kind::MacroModule,
];

/// The check's producers digest (`CHECK_KINDS`' tools), shared by `RunIds::build_scoped` and
/// `RunIds::matches_build` (rule 30).
fn producers_of(tools: &[Tool; blaze_drive::key::KINDS]) -> ContentId {
    let mut h = Hasher::new(PRODUCERS_DOMAIN);
    for kind in CHECK_KINDS {
        h.update(&[kind.wire_byte()]).id(&tools[kind.index()].0);
    }
    h.finish()
}

/// The one fact a toolchain body reads: the toolchain. Its digest today is the toolchain's id.
pub(crate) fn toolchain_fact() -> [u8; 32] {
    ContentId::of(TOOLCHAIN_FACT_DOMAIN, b"the pinned toolchain").0
}

/// The fact of the locked crate `key`: its name; its digest is the closure digest.
pub(crate) fn locked_fact(key: CrateItemKey) -> [u8; 32] {
    ContentId::of(LOCKED_FACT_DOMAIN, &key.0.0).0
}

/// A drive read's fact: its name (kind and subject) as 32 bytes.
pub(crate) fn fact_of(name: Name) -> [u8; 32] {
    let mut h = Hasher::new(DRIVE_FACT_DOMAIN);
    h.update(&[name.kind.wire_byte()]).id(&name.subject);
    h.finish().0
}


/// The checker key's crate prefix: its first 8 bytes as front2 keys.rs `checker_of` made it.
fn prefix_of(item: ItemKey) -> [u8; 8] {
    let b = item.0.to_be_bytes();
    [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]
}

/// Where a crate's text is, as the crate list places it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    /// A toolchain crate, its root in a pack on the toolchain's shelf.
    Toolchain,
    /// A workspace member crate, its root in the checkout (tree 0).
    Checkout,
    /// A non-member dependency whose root is in the checkout (tree 0), such as a `[patch.crates-io]`
    /// vendor crate: no `BodyCheck` rows, keyed coarsely by its `CrateScope` and observed file digests.
    CheckoutDep,
    /// Its root is in a fetched package's pack: the sources store's key and its files' BLAKE3.
    Fetched { source: ContentId, files: [u8; 32] },
    /// None of those: `why`.
    Unplaced { why: &'static str },
}

/// What [`RunIds::new`] reads of the crates: the crate list, or a test's table.
pub(crate) trait CrateTable<'n> {
    fn len(&self) -> usize;
    fn key(&self, at: usize) -> CrateItemKey;
    fn name(&self, at: usize) -> &'n str;
    fn place(&self, at: usize) -> Place;
    /// Each dependency's row, in the crate's own order.
    fn each_dep(&self, at: usize, each: &mut dyn FnMut(usize));
}

/// The tree of a world path `/<k>/...`.
fn tree_of(root: &str) -> Option<usize> {
    root.strip_prefix('/')?.split('/').next()?.parse().ok()
}

impl<'n> CrateTable<'n> for CrateList<'n> {
    fn len(&self) -> usize {
        CrateGraph::len(self)
    }
    fn key(&self, at: usize) -> CrateItemKey {
        CrateList::key(self, at)
    }
    fn name(&self, at: usize) -> &'n str {
        CrateGraph::name(self, at)
    }
    fn place(&self, at: usize) -> Place {
        if self.member(at) {
            return Place::Checkout;
        }
        if self.root(at).starts_with("/0/") {
            return Place::CheckoutDep;
        }
        let Some(k) = tree_of(self.root(at)) else { return Place::Unplaced { why: "its root names no tree (`/<k>/...`)" } };
        let Some(tree) = self.tree(k) else { return Place::Unplaced { why: "its root's tree is not in the crate list's tree table" } };
        match (CrateGraph::toolchain(self, at), tree.origin) {
            (true, PackOrigin::Shelf { .. }) => Place::Toolchain,
            (false, PackOrigin::Source { key }) => Place::Fetched { source: key, files: tree.files },
            (true, PackOrigin::Source { .. }) => Place::Unplaced { why: "a toolchain crate whose pack is a fetched record, not the shelf's" },
            (false, PackOrigin::Shelf { .. }) => Place::Unplaced { why: "a crate not of the toolchain whose pack is on the toolchain's shelf" },
        }
    }
    fn each_dep(&self, at: usize, each: &mut dyn FnMut(usize)) {
        for dep in CrateGraph::deps(self, at) {
            each(dep);
        }
    }
}

/// One workspace body the walk may ask for, as the command names it: the checker key, its
/// `BodyCheck` task's name (work.rs `body_name`), its outline entry's text digest (`Item::hash`,
/// what body_types.rs `body_source` is made of) and its file's `FileItems` name (whose `Owners`
/// the body's key folds in: body_types.rs `body_check_key`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct WorkspaceBody {
    pub item: ItemKey,
    pub check: Name,
    pub text: ContentId,
    pub file: Name,
}

/// What a drive name's record is TODAY, as a reader of it sees it (its out): the one question
/// [`RunIds::new`] asks of the command's standing answer. Only a successful lookup can
/// establish absence. A refused lookup must stop reuse of a previous digest.
pub(crate) trait Today {
    fn out(&self, name: Name) -> Result<Option<ContentId>, LastError>;
    /// What cell `cell` of `name`'s record holds today ([`blaze_drive::Seen::digest`]), when the
    /// command looked it up in the record `name` stands at now. `None`: not known.
    fn cell(&self, name: Name, cell: Cell) -> Option<ContentId>;
}

/// Today's outs as a list sorted by name, one each, checked at [`SortedToday::new`]: a test's.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SortedToday<'t>(&'t [(Name, ContentId)]);

impl<'t> SortedToday<'t> {
    pub(crate) const EMPTY: SortedToday<'static> = SortedToday(&[]);

    pub(crate) fn new<'n>(outs: &'t [(Name, ContentId)]) -> Result<SortedToday<'t>, RunIdsError<'n>> {
        match outs.windows(2).position(|pair| pair[0].0 >= pair[1].0) {
            Some(at) => Err(RunIdsError::TodayUnsorted { at: at + 1 }),
            None => Ok(SortedToday(outs)),
        }
    }
}

impl Today for SortedToday<'_> {
    fn out(&self, name: Name) -> Result<Option<ContentId>, LastError> {
        match self.0.binary_search_by_key(&name, |(n, _)| *n) {
            Ok(at) => Ok(Some(self.0[at].1)),
            Err(_) => Ok(None),
        }
    }
    /// A test's list holds no cell.
    fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
        None
    }
}

/// What [`workspace_of`] is handed of one record of the answer.
pub(crate) enum Seen<'b> {
    /// One part the record lists.
    Part(blaze_drive::Part),
    /// Its payload (handed once, after its parts).
    Payload(&'b [u8]),
}

/// What [`Answer::body`] knows of one `BodyCheck` task, besides the list in [`BodyScratch`]. Its
/// reads are not here: they are read by need ([`BodyReads`]), never copied per body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct BodyFacts {
    /// What [`BodyId::key`] is made from (the engine: the task's row key).
    pub key: ContentId,
    /// The check's verdict today ([`Checked`]).
    pub checked: Checked,
    /// The body's entry text digest (what `WorkspaceBody::text` holds).
    pub text: ContentId,
    /// The body's file's `FileItems` name (what `WorkspaceBody::file` holds).
    pub file: Name,
}

/// The list [`Answer::body`] fills, owned by the caller so one serves every body (rule 11).
pub(crate) struct BodyScratch<'a> {
    /// The checker keys the check covered (the join, [`workspace_of`]); empty when the answer was
    /// asked with the body's text and file already known, or when the check filed a failure.
    pub(crate) covers: Covariant<'a, CapVec<ItemKey>>,
}

impl<'a> BodyScratch<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> BodyScratch<'a> {
        BodyScratch { covers: Covariant::new(CapVec::new(), alloc) }
    }

    pub(crate) fn extend_covers(&mut self, keys: impl IntoIterator<Item = ItemKey>) {
        let owner = self.covers.get().1;
        with alloc = owner { self.covers.extend_from_iter(keys); }
    }

    pub(crate) fn clear(&mut self) {
        self.covers.clear();
    }
}

// --- A workspace body's reads, BY NEED (the module doc, case 3) ---

/// The one fact a workspace body's code key reads: its check's coarse proof, named by the
/// check's `BodyCheck` name (a base row's or a unit's view's, D191). Its digest is [`Proof`]'s.
pub(crate) fn body_fact(check: Name) -> [u8; 32] {
    let mut h = Hasher::new(BODY_PROOF_FACT_DOMAIN);
    h.update(&[check.kind.wire_byte()]).id(&check.subject);
    h.finish().0
}

/// A workspace body's coarse proof: the ONE read its code key holds (`read`: [`body_fact`] of
/// its check, with the digest folded over what the check saw) and that fact's digest today
/// (`today`: the same fold over today's digests). Equal exactly when every read of the check
/// stands today (up to a hash collision): the engine's standing decision, as one comparison.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Proof {
    pub(crate) read: Read,
    pub(crate) today: [u8; 32],
    /// How many reads the row lists (folded into both digests; the profile's count).
    pub(crate) reads: u32,
}

/// The fold that makes a [`Proof`] from a row's reads, one at a time in the row's order (the
/// engine's stored order, deterministic for a row: rule 25), with nothing kept but two running
/// hashes: O(1) memory whatever the row's length.
pub(crate) struct ProofFold {
    check: Name,
    saw: Hasher,
    now: Hasher,
    reads: u32,
}

impl ProofFold {
    pub(crate) fn new(check: Name) -> ProofFold {
        let start = || {
            let mut h = Hasher::new(BODY_PROOF_DIGEST_DOMAIN);
            h.update(&[check.kind.wire_byte()]).id(&check.subject);
            h
        };
        ProofFold { check, saw: start(), now: start(), reads: 0 }
    }

    /// One read: its fact, the digest the check saw and the digest the fact has today.
    pub(crate) fn read(&mut self, fact: &[u8; 32], saw: &ContentId, now: &ContentId) {
        self.saw.update(fact).id(saw);
        self.now.update(fact).id(now);
        self.reads = self.reads.saturating_add(1);
    }

    /// The proof, the count folded last (a list and its prefix are two digests).
    pub(crate) fn finish(mut self) -> Proof {
        let count = u64::from(self.reads).to_le_bytes();
        self.saw.update(&count);
        self.now.update(&count);
        Proof { read: Read { fact: body_fact(self.check), digest: self.saw.finish().0 }, today: self.now.finish().0, reads: self.reads }
    }
}

/// Why a workspace body's proof could not be read (rule 19: each names the check): the call
/// that needed it is refused by name ([`NotRunnable::Unread`]); the other calls run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Unread {
    /// The stored answer has no row of `check` today (dropped, or never planned).
    NoRow { check: Name },
    /// The stored answer refused the page holding `check`'s row or one of its reads.
    Refused { check: Name },
    /// `check`'s row lists `count` reads, more than the `most` a proof folds ([`Most::reads`]).
    TooManyReads { check: Name, count: usize, most: u32 },
    /// The table was handed no source of reads ([`RunIds::reading`] not called): never a guess.
    NoSource { check: Name },
}

impl fmt::Display for Unread {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(blaze-cli run_ids.rs `BodyReads`, read by need at the call)";
        match self {
            Unread::NoRow { check } => write!(f, "the stored answer holds no row of {check} today, so its reads cannot be checked {rule}"),
            Unread::Refused { check } => write!(f, "the stored answer refused a page holding {check}'s row or reads {rule}"),
            Unread::TooManyReads { check, count, most } => write!(f, "{check}'s row lists {count} reads, more than the {most} a proof folds {rule}"),
            Unread::NoSource { check } => write!(f, "the body id table was handed no stored answer to read {check}'s reads from {rule}"),
        }
    }
}

impl core::error::Error for Unread {}

/// Where a workspace body's proof is read from, by its check's name (sans-IO, rule 14): the
/// engine's stored answer in place (engine_run_answer.rs, `blaze_engine::Answer`), or a test's.
/// `most`: the most reads one proof folds ([`Unread::TooManyReads`] past it).
pub(crate) trait BodyReads {
    fn proof(&self, check: Name, most: u32) -> Result<Proof, Unread>;
}

/// The caps of the body id table (rule 18), each a typed error naming what passed it: never an
/// allocator's panic.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Most {
    /// Workspace body rows one table holds ([`RunIdsError::TooManyBodies`]).
    pub(crate) bodies: u32,
    /// Reads one body's proof folds ([`Unread::TooManyReads`]).
    pub(crate) reads: u32,
}

impl Most {
    /// Far above any checkout (tempo: tens of thousands of bodies; a body reads hundreds to
    /// thousands of cells), at or below the FORM's own row cap.
    pub(crate) const USUAL: Most = Most { bodies: 1 << 22, reads: 1 << 20 };
}

/// What the table read by need, counted where it is read: kept by the command beside the table
/// (the table may be handed away to the parent), for the profile's line ([`IdsLine`]). The
/// command thread's alone (test_drive.rs: "The command thread owns the front end").
#[derive(Default, Debug)]
pub(crate) struct Asked {
    bodies: core::cell::Cell<u32>,
    reads: core::cell::Cell<u64>,
}

impl Asked {
    /// The checks whose proof was read (each once).
    pub(crate) fn bodies(&self) -> u32 {
        self.bodies.get()
    }

    /// The reads those proofs folded.
    pub(crate) fn reads(&self) -> u64 {
        self.reads.get()
    }
}

/// The source a table reads its workspace bodies' proofs from, by need ([`RunIds::reading`]).
#[derive(Clone, Copy)]
pub(crate) struct ReadsFrom<'a> {
    source: &'a dyn BodyReads,
    asked: &'a Asked,
    most: Most,
}

impl<'a> ReadsFrom<'a> {
    pub(crate) fn new(source: &'a dyn BodyReads, asked: &'a Asked, most: Most) -> ReadsFrom<'a> {
        ReadsFrom { source, asked, most }
    }
}

/// When the table reads its workspace bodies' proofs (rule 78: the strategy is a type at one
/// seam, [`RunIds::reading`]). [`Production`] is [`ByNeed`]; [`Eager`] (tests only) reads every
/// row's at once, the control the by-need tests are compared against (equal keys and reads).
pub(crate) trait Reading {
    /// What is read when the source is handed over.
    fn settle(ids: &RunIds<'_>) -> Result<(), Unread>;
}

/// Nothing up front: a body's proof is read at the first call that steps it.
pub(crate) struct ByNeed;

impl Reading for ByNeed {
    fn settle(_ids: &RunIds<'_>) -> Result<(), Unread> {
        Ok(())
    }
}

/// Every row's proof at once (each check once): the old eager table's reads, as a control.
#[cfg(test)]
pub(crate) struct Eager;

#[cfg(test)]
impl Reading for Eager {
    fn settle(ids: &RunIds<'_>) -> Result<(), Unread> {
        ids.settle_every()
    }
}

/// The strategy the command runs.
pub(crate) type Production = ByNeed;

/// The profile's line of the body ids (rule 16): `run ids: N workspace rows known, M body rows
/// read by need, 0 read rows held (0 by design), table B bytes; S ms`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct IdsLine {
    /// The table's workspace body rows.
    pub(crate) rows: u32,
    /// The checks whose proof a call read ([`Asked::bodies`]).
    pub(crate) read: u32,
    /// The reads those proofs folded ([`Asked::reads`]).
    pub(crate) folded: u64,
    /// The table record's bytes ([`RunIds::table_bytes`]).
    pub(crate) bytes: u64,
    /// The time the table took to read or build, in ns.
    pub(crate) ns: u64,
}

impl fmt::Display for IdsLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "run ids: {} workspace rows known, {} body rows read by need ({} reads folded), 0 read rows held (0 by design), table {} bytes; {} ms",
            self.rows,
            self.read,
            self.folded,
            self.bytes,
            self.ns / 1_000_000
        )
    }
}

/// One check's proof, read at most once (a memo of the command's one thread; an error is kept
/// too: a refused read is said again, never retried, rule 3).
pub(crate) struct Slot {
    fact: [u8; 32],
    check: Name,
    proof: core::cell::OnceCell<Result<Proof, Unread>>,
}

/// On-demand proof cache allocated in `bump`: avoids eagerly BLAKE3-hashing `body_fact(check)`
/// and sorting every workspace body row during `RunIds::read` and `RunIds::build_scoped`.
///
/// - Normal run/test execution (`proof_of` -> `today`): allocates one `Slot` per stepped body
///   (O(1) per stepped body, 0 work on cache hits and on `prev_ids` delta reads).
/// - Cold `today(fact)` lookup for a check never settled via `proof_of`: lazily materializes
///   `all` once via [`slots_of_reusing`], sharing already-settled slots so `Asked` never
///   double-counts a check.
struct ProofSlots<'a> {
    bump: Bump<'a>,
    // Keys and references are drop-free and both maps live entirely in the same bump.
    by_check: core::cell::RefCell<Guarded<'a, Map<Name, &'a Slot, BuildKeyHasher>>>,
    by_fact: core::cell::RefCell<Guarded<'a, Map<[u8; 32], &'a Slot>>>,
    all: core::cell::OnceCell<&'a [&'a Slot]>,
}

impl<'a> ProofSlots<'a> {
    fn new(bump: Bump<'a>) -> &'a ProofSlots<'a> {
        bump.alloc_val(ProofSlots {
            bump,
            by_check: core::cell::RefCell::new(guard(Map::with_hasher(BuildKeyHasher::default()), bump.alloc())),
            by_fact: core::cell::RefCell::new(guard(Map::new(), bump.alloc())),
            all: core::cell::OnceCell::new(),
        })
    }

    fn slot_for_check(&self, check: Name) -> &'a Slot {
        if let Some(&slot) = self.by_check.borrow().0.get(&check) {
            return slot;
        }
        let fact = body_fact(check);
        if let Some(all) = self.all.get() {
            if let Ok(at) = all.binary_search_by_key(&fact, |slot| slot.fact) {
                if let Some(&slot) = all.get(at) {
                    return slot;
                }
            }
        }
        let slot: &'a Slot = self.bump.alloc_val(Slot { fact, check, proof: core::cell::OnceCell::new() });
        with alloc = self.bump.alloc() {
            self.by_check.borrow_mut().0.insert(check, slot);
            self.by_fact.borrow_mut().0.insert(fact, slot);
        }
        slot
    }

    fn slot_for_fact(&self, shards: &dyn ShardLookup, fact: &[u8; 32]) -> Option<&'a Slot> {
        if let Some(&slot) = self.by_fact.borrow().0.get(fact) {
            return Some(slot);
        }
        let all = self.all.get_or_init(|| {
            let existing = self.by_check.borrow();
            slots_of_reusing(shards, &existing.0, self.bump)
        });
        let at = all.binary_search_by_key(fact, |slot| slot.fact).ok()?;
        all.get(at).copied()
    }
}

/// Covariant lookup interface for [`ProofSlots`] so [`RunIds<'a>`] stays covariant in `'a`.
trait ProofSlotLookup {
    fn slot_for_check(&self, check: Name) -> &Slot;
    fn slot_for_fact(&self, shards: &dyn ShardLookup, fact: &[u8; 32]) -> Option<&Slot>;
    #[cfg(test)]
    fn checked_count(&self) -> usize;
    #[cfg(test)]
    fn all_materialized(&self) -> bool;
}

impl<'a> ProofSlotLookup for ProofSlots<'a> {
    fn slot_for_check(&self, check: Name) -> &Slot {
        ProofSlots::slot_for_check(self, check)
    }

    fn slot_for_fact(&self, shards: &dyn ShardLookup, fact: &[u8; 32]) -> Option<&Slot> {
        ProofSlots::slot_for_fact(self, shards, fact)
    }

    #[cfg(test)]
    fn checked_count(&self) -> usize {
        self.by_check.borrow().0.len()
    }

    #[cfg(test)]
    fn all_materialized(&self) -> bool {
        self.all.get().is_some()
    }
}

/// Materializes all distinct check slots across `shards`, reusing any already-settled slots in
/// `existing`, sorted by `fact`. Called only on a cold `BodyIds::today`
/// lookup for a check that `proof_of` has not touched yet.
fn slots_of_reusing<'a>(shards: &dyn ShardLookup, existing: &Map<Name, &'a Slot, BuildKeyHasher>, bump: Bump<'a>) -> &'a [&'a Slot] {
    let mut checks: Scratch<'a, Name> = with alloc = bump.alloc() { Scratch::new() };
    shards.for_each_body_bytes(&mut |b| {
        if let Some(check) = lookup_row(row_check(b, 0)) {
            with alloc = bump.alloc() { checks.push(check); }
        }
    });
    checks.sort_unstable();
    dedup_sorted(&mut checks);
    let mut slots: Vec<&'a Slot, Bump<'a>> = Vec::with_capacity_in(checks.len(), bump);
    for check in checks.iter().copied() {
        if let Some(&slot) = existing.get(&check) {
            slots.push(slot);
        } else {
            let slot: &'a Slot = bump.alloc_val(Slot { fact: body_fact(check), check, proof: core::cell::OnceCell::new() });
            slots.push(slot);
        }
    }
    slots.sort_unstable_by_key(|slot| slot.fact);
    slots.dedup_by_key(|slot| slot.fact);
    slots.into_bump_slice()
}

/// The answer's records as the walk reads them, sans-IO (rule 14): the engine's stored answer
/// (engine_run_answer.rs `EngineAnswer`), or a test's. It is also [`Today`]: the outs and cells
/// the keys are checked against are the answer's own.
pub(crate) trait Answer: Today {
    /// Hands `seen` each part, then the payload, of the record `name` stands at today;
    /// `Ok(false)`: the command does not know `name`'s record today (a forward walk did not
    /// reach it).
    fn open(&mut self, cx: &Cx, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>>;

    /// Whether the check planned NO body task of the file `file` (a `FileItems` name), by the
    /// answer's own word: the file is reached only from a target its features skip (a bin whose
    /// `required-features` are off: engine_check.rs `PLACE_SKIPPED`). Its outline lists body
    /// parts, and no row of the answer is any of them, so [`workspace_of`] does not walk it: no
    /// unit of the crate list holds its bodies, and no program calls them. `false` when the
    /// answer does not say so: the walk then opens the file, and a body part of it with no row
    /// is refused by name ([`RunIdsError::NotWalked`]), never skipped (rule 3).
    fn skipped(&self, file: Name) -> bool;

    /// The facts of the workspace body whose `BodyCheck` task is `check`, hiding how its record
    /// is found: its key, its verdict and the checker keys it covers (into `out.covers`); its
    /// reads are not asked here ([`BodyReads`], by need at the call). `tool` is the `BodyCheck` kind's tool. `known` is the
    /// body's text digest and file when the caller already has them (a row of the walk or of the
    /// last table); with `None` the answer finds them itself. `Ok(None)`: the command does not
    /// know `check` today. `out` is cleared first.
    fn body(
        &mut self,
        cx: &Cx,
        check: Name,
        tool: Tool,
        known: Option<(ContentId, Name)>,
        out: &mut BodyScratch<'_>,
    ) -> Result<Option<BodyFacts>, RunIdsError<'static>>;

    /// The content digest of a non-member checkout crate's inputs (`CrateScope` out plus the
    /// `WHOLE`/`DATA` digests of every file and observation its `CrateScope` row recorded), for
    /// [`Place::CheckoutDep`]. `Ok(None)`: the command does not know `scope` today.
    fn checkout_dep_digest(&self, _scope: Name, _alloc: Alloc<'_>) -> Result<Option<[u8; 32]>, RunIdsError<'static>> {
        Ok(None)
    }
}

/// `Send` error produced by lock-free parallel [`SyncAnswer`] cold walks and `bstd::par` workers,
/// converted losslessly into [`RunIdsError<'static>`] on the calling thread (`CliError` holds
/// `!Send` `Alloc<'static>` boxes and cannot cross worker boundaries directly).
#[derive(Debug)]
pub(crate) enum SyncWalkError {
    EngineAnswer { name: Name, why: blaze_engine::last::LastError },
    EngineBody { check: Name, what: &'static str },
    SnapshotStore { name: Name, key: Key, why: blaze_cas::plain::SnapshotError },
    AnswerGone { name: Name },
    AnswerRecord { name: Name, why: WireError },
    AnswerShape { name: Name },
    NotWalked { name: Name },
    ViewOfAnotherUnit { check: Name, unit: [u8; 8], covered: [u8; 8] },
    Task(bstd::task::TaskError),
    Table(TableError),
}

impl From<bstd::task::TaskError> for SyncWalkError {
    fn from(why: bstd::task::TaskError) -> Self {
        SyncWalkError::Task(why)
    }
}

impl SyncWalkError {
    pub(crate) fn into_run_ids(self) -> RunIdsError<'static> {
        match self {
            SyncWalkError::EngineAnswer { name, why } => RunIdsError::EngineAnswer { name, why },
            SyncWalkError::EngineBody { check, what } => RunIdsError::EngineBody { check, what },
            SyncWalkError::SnapshotStore { name, key, why } => RunIdsError::AnswerStore {
                name,
                why: CliError::Store(crate::store::StoreFailure::SnapshotRead {
                    reading: "answer record",
                    of: "run ids",
                    key,
                    why,
                }),
            },
            SyncWalkError::AnswerGone { name } => RunIdsError::AnswerGone { name },
            SyncWalkError::AnswerRecord { name, why } => RunIdsError::AnswerRecord { name, why },
            SyncWalkError::AnswerShape { name } => RunIdsError::AnswerShape { name },
            SyncWalkError::NotWalked { name } => RunIdsError::NotWalked { name },
            SyncWalkError::ViewOfAnotherUnit { check, unit, covered } => {
                RunIdsError::ViewOfAnotherUnit { check, unit, covered }
            }
            SyncWalkError::Table(why) => RunIdsError::Table(why),
            SyncWalkError::Task(why) => RunIdsError::AnswerStore { name: Name::units(), why: CliError::Pool(why) },
        }
    }
}

/// Lock-free `Sync` answer read path for parallel cold [`workspace_of_scoped_sync`] walks,
/// backed by `(&Stored, &StoreSnapshot)` (engine_run_answer.rs `SyncEngineAnswer`) or a test
/// double. Every method takes `&self` and must be safe to call concurrently from worker threads.
pub(crate) trait SyncAnswer: Sync {
    /// Hands `seen` each part, then the payload, of `name`'s record today; `Ok(false)` when absent.
    fn open(
        &self,
        name: Name,
        seen: &mut dyn FnMut(Seen<'_>) -> Result<(), SyncWalkError>,
    ) -> Result<bool, SyncWalkError>;

    /// Whether the check planned no body task of `file` (`PLACE_SKIPPED`).
    fn skipped(&self, file: Name) -> bool;

    /// Fetches `check`'s [`BodyFacts`] and streams every covered [`ItemKey`] into `on_cover`
    /// in a single page lookup + committed snapshot read with zero locks.
    fn body(
        &self,
        check: Name,
        tool: Tool,
        on_cover: &mut dyn FnMut(ItemKey),
    ) -> Result<Option<BodyFacts>, SyncWalkError>;
}

/// The record of `name` at store key `at`, opened whole and handed to `seen` part by part, then
/// its payload ([`Answer::open`] of every answer whose rows name a record key). A key the store
/// does not hold: never a guess ([`RunIdsError::AnswerGone`]).
pub(crate) fn open_record(
    cx: &Cx,
    store: &mut dyn Store<'_>,
    name: Name,
    at: Key,
    seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>,
) -> Result<bool, RunIdsError<'static>> {
    let held = store.get(cx, at).map_err(|why| RunIdsError::AnswerStore { name, why })?;
    // A row the answer stands at whose record the store does not hold: never a guess.
    let Some(held) = held else { return Err(RunIdsError::AnswerGone { name }) };
    match open(held.bytes).map_err(|why| RunIdsError::AnswerRecord { name, why })? {
        Stored::Whole(whole) => {
            for part in whole.parts() {
                seen(Seen::Part(part))?;
            }
            seen(Seen::Payload(whole.payload))?;
            Ok(true)
        }
        Stored::Shape(_) => Err(RunIdsError::AnswerShape { name }),
    }
}

/// Tells the incremental `RunIds` walk which names' rows and records are proven bit-for-bit
/// identical to `previous` (e.g., their engine answer page key in `prev_root` equals `curr_root`,
/// and for a `FileItems` name its `Answer::skipped` flag is unchanged too).
///
/// Returning `false` is always sound (causes `name` to be queried fresh from `answer`).
/// Returning `true` when any input of `name` moved is a soundness bug (rule 21).
pub(crate) trait ReuseOracle {
    fn unchanged(&self, name: Name) -> bool;

    /// Optional `(page_bits, changed_mask)` 512-bit Bloom of `content_page_of(name, page_bits) % 512`
    /// for all changed pages (and `skipped_changed` files), letting [`RunIds::build_sharded_delta`]
    /// skip untouched `BZRC` radix buckets in O(1) with ZERO CAS reads and ZERO shard mounts.
    fn changed_page_mask(&self) -> Option<(u8, [u64; 8])> {
        None
    }

    /// Whether `UnitGraph` itself is proven unchanged from `previous` (so `Place::Fetched` locked
    /// crate closure digests can be copied verbatim from `previous`). Returning `false` decouples
    /// the `UnitGraph` cliff: crate rows are recomputed while unchanged workspace body shards are
    /// still reused in O(1).
    fn unit_graph_unchanged(&self) -> bool {
        true
    }
}

/// The workspace bodies of the answer, each a [`WorkspaceBody`], and the tree walked to find
/// them (the edges [`RunIds`] keeps, so the next forward walk crosses what it did not reach).
pub(crate) struct Walked<'a> {
    pub(crate) bodies: Scratch<'a, WorkspaceBody>,
    /// Sorted, one each ([`Edge`]'s order is the FORM's row order).
    pub(crate) edges: Scratch<'a, Edge>,
    /// Parallel to `bodies`: the `(key, checked)` already fetched from `Answer::body` (or copied
    /// from `previous`) during the walk, so [`RunIds::from_walked`] avoids opening every
    /// `BodyCheck`/`Signature` record a second time.
    pub(crate) facts: Scratch<'a, (ContentId, Checked)>,
}

/// One edge of the walked tree (finding 12): a record the walk crossed, or a part its record
/// lists. The FORM writes [`Edge::Walked`] as the row `(name, name)` and a part as `(parent,
/// child)`; read decodes each row into one of these once ([`RunIds::read`]), so no reader tells
/// the mark from a part by comparing names again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Edge {
    /// `name`'s record was walked: its parts are the [`Edge::Part`] rows under it.
    Walked(Name),
    /// `parent`'s record lists `child` as a part (`parent != child`: [`Edge::of_pair`]).
    Part { parent: Name, child: Name },
}

impl Edge {
    /// The edge as the FORM's row pair: `(name, name)` for the mark.
    pub(crate) fn pair(self) -> (Name, Name) {
        match self {
            Edge::Walked(name) => (name, name),
            Edge::Part { parent, child } => (parent, child),
        }
    }

    /// The edge a row pair is: equal names are the mark.
    fn of_pair((parent, child): (Name, Name)) -> Edge {
        match parent == child {
            true => Edge::Walked(parent),
            false => Edge::Part { parent, child },
        }
    }

    /// The record the row is under: the walked name, or the part's parent.
    fn parent(self) -> Name {
        self.pair().0
    }
}

/// By the row pair: the order of the FORM's edge rows, so a sorted `[Edge]` lays sorted bytes.
impl Ord for Edge {
    fn cmp(&self, other: &Edge) -> core::cmp::Ordering {
        self.pair().cmp(&other.pair())
    }
}

impl PartialOrd for Edge {
    fn partial_cmp(&self, other: &Edge) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// The most records the walk crosses (rule 18): far above any checkout's units and files.
const MOST_WALKED: usize = 1 << 22;

/// One unit of the checkout as the walk asks its rows (D191): its crate root's `FileItems`
/// name, its view (engine_body_plan.rs `unit_view`: the one spelling), its crate key's prefix,
/// which every key its checks cover begins with, and what plan time knows of its `test` cfg atom
/// (engine_plan_cfg.rs `test_atom`). Ordered by root, so the units of one root (a library and its
/// test build) are one run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct UnitRoot {
    pub(crate) root: Name,
    pub(crate) view: ViewKey,
    pub(crate) prefix: [u8; 8],
    pub(crate) test_atom: blaze_expand::Tri,
}

impl UnitRoot {
    fn sort_key(&self) -> (Name, ViewKey, [u8; 8], u8) {
        let atom = match self.test_atom {
            blaze_expand::Tri::No => 0,
            blaze_expand::Tri::Yes => 1,
            blaze_expand::Tri::Unknown => 2,
        };
        (self.root, self.view, self.prefix, atom)
    }
}

impl Ord for UnitRoot {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.sort_key().cmp(&other.sort_key())
    }
}

impl PartialOrd for UnitRoot {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Every member unit of `list` (its root in the checkout, tree 0) as a [`UnitRoot`], in the
/// list's order, in `alloc`. When `scoped` is `Some`, only active member units in that closure
/// are returned. A member whose root is not a checkout path (`/0/...`) is refused by name
/// ([`RunIdsError::UnitRootOutside`]), never given another file.
pub(crate) fn unit_roots_scoped<'n, 'a>(list: &CrateList<'n>, scoped: Option<&crate::engine_check::ScopedUnits>, alloc: Alloc<'a>) -> Result<Scratch<'a, UnitRoot>, RunIdsError<'n>> {
    let mut units: Scratch<'a, UnitRoot> = with alloc = alloc { Scratch::new() };
    for at in 0..CrateGraph::len(list) {
        if !list.member(at) || scoped.map_or(false, |s| !s.allows(at)) {
            continue;
        }
        let root = list.root(at);
        let Some(path) = root.strip_prefix("/0/") else { return Err(RunIdsError::UnitRootOutside { krate: CrateGraph::name(list, at), root }) };
        let key = list.key(at);
        with alloc = alloc {
            units.push(UnitRoot {
                root: Name::file(path.as_bytes()),
                view: crate::engine_body_plan::unit_view(list, at),
                prefix: key.prefix(),
                test_atom: crate::engine_plan_cfg::test_atom(list, at),
            });
        }
    }
    Ok(units)
}

/// Every member unit of `list` (whole workspace).
pub(crate) fn unit_roots<'n, 'a>(list: &CrateList<'n>, alloc: Alloc<'a>) -> Result<Scratch<'a, UnitRoot>, RunIdsError<'n>> {
    unit_roots_scoped(list, None, alloc)
}

/// Index the active units once instead of scanning all units per covered item.
/// The workspace walk accepts every prefix and needs no allocation.
fn scoped_prefixes<'a>(from: WalkFrom, units: &[UnitRoot], alloc: Alloc<'a>) -> Guarded<'a, Set<[u8; 8]>> {
    if from == WalkFrom::Workspace {
        return guard(Set::new(), alloc);
    }
    with alloc = alloc {
        let mut prefixes = guard(Set::with_capacity(units.len()), alloc);
        for unit in units {
            prefixes.0.insert(unit.prefix);
        }
        prefixes
    }
}

/// Keep deterministic BFS order without re-sorting the entire visited set at each depth.
/// A skipped file keeps its incoming edge, but contributes no body parts or walked mark.
fn prepare_frontier(
    frontier: &mut CapVec<Name>,
    visited: &mut Set<Name, BuildKeyHasher>,
    skipped: impl Fn(Name) -> bool,
) using alloc: Alloc<'_> {
    frontier.sort_unstable();
    dedup_sorted(frontier);
    let mut kept = 0;
    for at in 0..frontier.len() {
        let name = frontier[at];
        if !visited.contains(&name) && !(name.kind == Kind::FileItems && skipped(name)) {
            visited.insert(name);
            frontier[kept] = name;
            kept += 1;
        }
    }
    frontier.truncate(kept);
}

/// The parts `edges` (sorted) list under the walked record `parent`.
fn parts_of(edges: &[Edge], parent: Name) -> impl Iterator<Item = Name> + '_ {
    let from = edges.partition_point(|edge| edge.parent() < parent);
    let to = edges.partition_point(|edge| edge.parent() <= parent);
    edges.iter().take(to).skip(from).filter_map(|edge| match *edge {
        Edge::Part { child, .. } => Some(child),
        Edge::Walked(_) => None,
    })
}

/// Each name a unit's row of a body is at, with that unit's prefix (D191): for every unit, every
/// `BodyCheck` part of every file its module tree reaches in the walked tree `edges` (sorted),
/// cfg-blind (a unit whose cfg cuts a `mod` reaches its file and holds none of its bodies: its
/// asks find no row), the name at the unit's view.
///
/// When `from == WalkFrom::Workspace` (`units` holds every workspace member unit in `CrateList`
/// order, matching `engine_body_plan::Reach::ranked`'s `(list.test(at), at)` rank order):
/// - A file reached by only 1 unit across the workspace never has a `UnitView::At` row (its sole
///   holder is always rank 0 / `UnitView::Base`), so it is skipped.
/// - For a file reached by >= 2 units, the minimum-rank unit `(test_atom == Tri::Yes, idx)` is
///   always rank 0 (`UnitView::Base`) whenever it holds any body in that file; its `UnitView::At`
///   ask is skipped unless another reaching unit shares the exact same `ViewKey` (preserving
///   colliding-view `ViewOfAnotherUnit` detection).
///
/// Under `from == WalkFrom::UnitRoots` (`units` is a scoped subset), no pruning is done because an
/// out-of-scope unit in the standing answer may hold rank 0 for a shared file.
///
/// Sorted, one each, in `alloc`.
fn views_of_for<'a>(edges: &[Edge], units: &[UnitRoot], from: WalkFrom, alloc: Alloc<'a>) -> Scratch<'a, (Name, [u8; 8])> {
    with alloc = alloc {
        let mut asks = Scratch::new();
        if units.is_empty() {
            return asks;
        }
        let mut by_root = Scratch::with_capacity(units.len());
        for (idx, unit) in units.iter().enumerate() {
            by_root.push((unit.root, unit.test_atom == blaze_expand::Tri::Yes, idx, unit.view, unit.prefix));
        }
        by_root.sort_unstable();

        let mut file_holders = Scratch::new();
        // Tag each file with the last root that reached it. Clearing a large hash
        // table for every subsequent small root would rescan its entire capacity.
        let mut reached = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
        let mut stack = Scratch::new();
        for (at, holders) in crate::adjacent_runs(by_root.as_slice(), |a, b| a.0 == b.0).enumerate() {
            let Some(&(root, ..)) = holders.first() else { break };
            stack.clear();
            stack.push(root);
            while let Some(file) = stack.pop() {
                if reached.0.insert(file, at) == Some(at) { continue; }
                for &(_, is_test, idx, view, prefix) in holders {
                    file_holders.push((file, is_test, idx, view, prefix));
                }
                for child in parts_of(edges, file) {
                    if child.kind == Kind::FileItems {
                        stack.push(child);
                    }
                }
            }
        }
        file_holders.sort_unstable();
        dedup_sorted(&mut file_holders);

        for holders in crate::adjacent_runs(file_holders.as_slice(), |a, b| a.0 == b.0) {
            let Some((base, others)) = holders.split_first() else { break };
            let file = base.0;
            let active = match from {
                WalkFrom::Workspace if !others.iter().any(|h| h.3 == base.3) => others,
                WalkFrom::Workspace | WalkFrom::UnitRoots => holders,
            };
            if !active.is_empty() {
                for child in parts_of(edges, file) {
                    if child.kind == Kind::BodyCheck {
                        asks.extend_from_iter(active.iter().map(|&(_, _, _, view, prefix)| (at_view(child, UnitView::At(view)), prefix)));
                    }
                }
            }
        }
        asks.sort_unstable();
        dedup_sorted(&mut asks);
        asks
    }
}

/// Lazily-populated plan-time cfg cut verifier, instantiated ONLY on the rare path where a
/// `BodyCheck` part has no row in `answer` (zero cost for all normal bodies). Verifies via the
/// exact same rules as `engine_bodies::plan_views` and `engine_body_plan::reached_under` (using
/// the one `engine_plan_cfg::cuts_of_view`, rule 30) whether every active unit reaching the body's
/// file cuts the body at plan time (e.g. `#[cfg(test)]` inside an example target or `#[cfg(any())]`
/// inside any reached file). Fails closed (`Ok(false)` -> `RunIdsError::NotWalked`) if no unit
/// reaches the file, any reaching unit does not cut the body, or any outline payload is missing.
struct CutCache<'a> {
    alloc: Alloc<'a>,
    /// Sorted `(child, parent)` for `Edge::Part` where `parent` is `FileItems` and `child` is
    /// `BodyCheck` or `FileItems`.
    parents: Scratch<'a, (Name, Name)>,
    /// Decoded cut tables keyed by file, populated only on a cache miss.
    files: Guarded<'a, Map<Name, FileCutInfo<'a>, BuildKeyHasher>>,
}

struct FileCutInfo<'a> {
    cuts: Option<crate::engine_plan_cfg::FileCuts<'a>>,
    /// `(BodyCheck name, place)` sorted by `(name, place)`.
    body_places: Scratch<'a, (Name, u32)>,
    /// `(child FileItems name, place)` sorted by `(name, place)`.
    file_parts: Scratch<'a, (Name, u32)>,
}

impl<'a> CutCache<'a> {
    fn new(edges: &[Edge], alloc: Alloc<'a>) -> Self {
        let mut parents: Scratch<'a, (Name, Name)> = with alloc = alloc { Scratch::new() };
        for edge in edges.iter().copied() {
            if let Edge::Part { parent, child } = edge {
                if parent.kind == Kind::FileItems && matches!(child.kind, Kind::BodyCheck | Kind::FileItems) {
                    with alloc = alloc { parents.push((child, parent)); }
                }
            }
        }
        parents.sort_unstable();
        dedup_sorted(&mut parents);
        CutCache { alloc, parents, files: guard(Map::with_hasher(BuildKeyHasher::default()), alloc) }
    }

    fn parents_of(&self, child: Name) -> impl Iterator<Item = Name> + '_ {
        let from = self.parents.partition_point(|&(c, _)| c < child);
        let to = self.parents.partition_point(|&(c, _)| c <= child);
        self.parents.get(from..to).unwrap_or(&[]).iter().map(|&(_, parent)| parent)
    }

    fn load_with<O: CutFileOpener>(
        &mut self,
        file: Name,
        opener: &mut O,
    ) -> Result<(), O::Error> {
        if self.files.0.contains_key(&file) {
            return Ok(());
        }
        let alloc = self.alloc;
        let mut body_places: Scratch<'a, (Name, u32)> = with alloc = alloc { Scratch::new() };
        let mut file_parts: Scratch<'a, (Name, u32)> = with alloc = alloc { Scratch::new() };
        let mut cuts: Option<crate::engine_plan_cfg::FileCuts<'a>> = None;
        let known = opener.open_file(file, &mut |seen| {
            match seen {
                Seen::Part(part) => match part.name.kind {
                    Kind::BodyCheck => with alloc = alloc { body_places.push((part.name, part.place)); },
                    Kind::FileItems if !matches!(part.locate, blaze_drive::Locate::File { edition: blaze_drive::record::DATA_FILE }) => {
                        with alloc = alloc { file_parts.push((part.name, part.place)); }
                    }
                    Kind::Units | Kind::FileItems | Kind::Signature
                    | Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group | Kind::Expansion
                    | Kind::ImplBucket | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
                    | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => {}
                },
                Seen::Payload(bytes) => {
                    if let Ok(view) = blaze_surface::FileItemsView::read(bytes) {
                        cuts = Some(crate::engine_plan_cfg::cuts_of_view(&view, blaze_expand::Edition::E2024, alloc));
                    }
                }
            }
            Ok(())
        })?;
        if !known {
            cuts = None;
        }
        body_places.sort_unstable();
        dedup_sorted(&mut body_places);
        file_parts.sort_unstable();
        dedup_sorted(&mut file_parts);
        with alloc = alloc { self.files.0.insert(file, FileCutInfo { cuts, body_places, file_parts }); }
        Ok(())
    }

    fn unit_reaches_with<O: CutFileOpener>(
        &mut self,
        opener: &mut O,
        root: Name,
        test_atom: blaze_expand::Tri,
        target: Name,
        ancestors: &Set<Name, BuildKeyHasher>,
    ) -> Result<bool, O::Error> {
        let mut seen = guard(Set::with_hasher(BuildKeyHasher::default()), self.alloc);
        let mut stack: Scratch<'a, Name> = with alloc = self.alloc { Scratch::new() };
        with alloc = self.alloc { stack.push(root); }
        while let Some(cur) = stack.pop() {
            let fresh = with alloc = self.alloc { seen.0.insert(cur) };
            if !fresh { continue; }
            self.load_with(cur, opener)?;
            let Some(info) = self.files.0.get(&cur) else { continue };
            if info.cuts.as_ref().map_or(false, |c| c.own.cuts(test_atom)) {
                continue;
            }
            if cur == target {
                return Ok(true);
            }
            for &(child, place) in info.file_parts.iter() {
                if ancestors.contains(&child)
                    && !info.cuts.as_ref().map_or(false, |c| c.of(place).cuts(test_atom))
                {
                    with alloc = self.alloc { stack.push(child); }
                }
            }
        }
        Ok(false)
    }

    fn is_body_cut_by_all_reachers_with<O: CutFileOpener>(
        &mut self,
        opener: &mut O,
        units: &[UnitRoot],
        check: Name,
    ) -> Result<bool, O::Error> {
        if units.is_empty() || check.kind != Kind::BodyCheck {
            return Ok(false);
        }
        let mut check_parents: Scratch<'a, Name> = with alloc = self.alloc { Scratch::new() };
        with alloc = self.alloc { check_parents.extend_from_iter(self.parents_of(check)); }
        if check_parents.is_empty() {
            return Ok(false);
        }
        let mut body_cuts: Scratch<'a, crate::engine_plan_cfg::Cut> = with alloc = self.alloc { Scratch::new() };
        let mut ancestors = guard(Set::with_hasher(BuildKeyHasher::default()), self.alloc);
        let mut queue: Scratch<'a, Name> = with alloc = self.alloc { Scratch::new() };
        for file in check_parents.iter().copied() {
            self.load_with(file, opener)?;
            body_cuts.clear();
            {
                let Some(info) = self.files.0.get(&file) else { return Ok(false) };
                let Some(cuts) = info.cuts.as_ref() else { return Ok(false) };
                let from = info.body_places.partition_point(|&(n, _)| n < check);
                let to = info.body_places.partition_point(|&(n, _)| n <= check);
                for &(_, place) in info.body_places.get(from..to).unwrap_or(&[]) {
                    with alloc = self.alloc { body_cuts.push(cuts.of(place)); }
                }
            }
            if body_cuts.is_empty() {
                return Ok(false);
            }
            // Fast reject: an entry whose cut holds under all `Tri` values is never plan-time cut.
            if body_cuts.iter().any(|c| !c.cuts(blaze_expand::Tri::No) && !c.cuts(blaze_expand::Tri::Yes) && !c.cuts(blaze_expand::Tri::Unknown)) {
                return Ok(false);
            }
            ancestors.0.clear();
            queue.clear();
            with alloc = self.alloc { queue.push(file); }
            while let Some(cur) = queue.pop() {
                let fresh = with alloc = self.alloc { ancestors.0.insert(cur) };
                if !fresh { continue; }
                for parent in self.parents_of(cur) {
                    if parent.kind == Kind::FileItems {
                        with alloc = self.alloc { queue.push(parent); }
                    }
                }
            }
            let mut any_reached = false;
            for unit in units.iter().copied() {
                if !ancestors.0.contains(&unit.root) {
                    continue;
                }
                if !self.unit_reaches_with(opener, unit.root, unit.test_atom, file, &ancestors.0)? {
                    continue;
                }
                any_reached = true;
                if body_cuts.iter().any(|c| !c.cuts(unit.test_atom)) {
                    return Ok(false);
                }
            }
            if !any_reached {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_body_cut_by_all_reachers(
        &mut self,
        cx: &Cx,
        answer: &mut dyn Answer,
        units: &[UnitRoot],
        check: Name,
    ) -> Result<bool, RunIdsError<'static>> {
        let mut opener = AnswerCutOpener { cx, answer };
        self.is_body_cut_by_all_reachers_with(&mut opener, units, check)
    }

    fn is_body_cut_by_all_reachers_sync(
        &mut self,
        answer: &dyn SyncAnswer,
        units: &[UnitRoot],
        check: Name,
    ) -> Result<bool, RunIdsError<'static>> {
        let mut opener = SyncAnswerCutOpener { answer };
        self.is_body_cut_by_all_reachers_with(&mut opener, units, check)
            .map_err(SyncWalkError::into_run_ids)
    }
}

trait CutFileOpener {
    type Error;
    fn open_file(
        &mut self,
        file: Name,
        seen: &mut dyn FnMut(Seen<'_>) -> Result<(), Self::Error>,
    ) -> Result<bool, Self::Error>;
}

struct AnswerCutOpener<'a> {
    cx: &'a Cx,
    answer: &'a mut dyn Answer,
}

impl CutFileOpener for AnswerCutOpener<'_> {
    type Error = RunIdsError<'static>;
    fn open_file(
        &mut self,
        file: Name,
        seen: &mut dyn FnMut(Seen<'_>) -> Result<(), Self::Error>,
    ) -> Result<bool, Self::Error> {
        self.answer.open(self.cx, file, seen)
    }
}

struct SyncAnswerCutOpener<'a> {
    answer: &'a dyn SyncAnswer,
}

impl CutFileOpener for SyncAnswerCutOpener<'_> {
    type Error = SyncWalkError;
    fn open_file(
        &mut self,
        file: Name,
        seen: &mut dyn FnMut(Seen<'_>) -> Result<(), Self::Error>,
    ) -> Result<bool, Self::Error> {
        self.answer.open(file, seen)
    }
}

/// THE JOIN (the coordinator's decision, 2026-11-17: "the BodyCheck record lists the checker
/// keys it covered"): each workspace body from the answer alone. From the root `Units` down:
/// each member's `Units`, its crate root's `FileItems`, each `mod x;`'s `FileItems` (a data
/// file's part is not followed), and each `FileItems` record's `BodyCheck` parts. A `BodyCheck`
/// task names its file, its entry's text and every checker key its check covered
/// ([`Answer::body`]: engine_body_facts.rs): one row per key, all under that one check's name.
///
/// So a fn a macro wrote INSIDE a body (the launcher's `main` and the written `main` in it, a fn
/// a macro call in a body declares) is keyed by the covering body's `BodyCheck`. A fn a macro
/// wrote at MODULE level (tempo-hardfork's tests, which `tempo_hardfork!` writes in a
/// `#[cfg(test)] mod tests`) is in no outline entry of its own: the task of the entry its call
/// stands at checks it (engine_bodies.rs, from body_types/covered.rs `written_by`, D122), so it
/// is in that task's covers and keyed by that `BodyCheck`. Only the unit whose cfg writes it
/// has it: a test fn such an expansion writes is covered by the test build's row of the call's
/// entry, at its view (D191). One whose call's walk ends at no file entry is checked by no task
/// (engine_bodies.rs `uncovered`, in the profile): it gets no row, [`RunIds::checked`] and
/// `body_check` say `None` for it, and the parent refuses it by name (never keyed by a guess).
///
/// A CONSTRUCTOR (a tuple struct's or a tuple variant's, called or passed as a fn: `Wrap(1)`,
/// `.map(E::V)`) has no body and no `BodyCheck`: it runs under its ADT's HEAD TASK, the
/// `FileItems` record's `Signature` part of the ADT's entry, whose record ends in run facts of
/// the body form (engine_heads.rs `ctor_facts`: covers are each holding unit's constructor
/// keys, the class `Untyped` when an ADT's head did not freeze), read by [`Answer::body`] as a
/// body's are. Its row is keyed and proved as a body's: the head row's key, its proof the head
/// row's reads folded by need ([`BodyReads`]). A head task refused whole keeps no record, so its
/// constructors get no row and a call is `NoRow` by name; a body-local ADT has no head task and
/// its constructor no row either (OPEN). A head task of a fn or a trait covers nothing. Views
/// are not asked for head tasks: one head row holds every unit's cells and constructors, each
/// key under its own unit's prefix.
///
/// A record the command does not know today (a forward walk did not reach it): a `Units` or
/// `FileItems` record's parts are `previous`'s edges (it stands as the last answer has it,
/// `RunIds::new`'s INVARIANT); a `BodyCheck`'s rows are `previous`'s rows of that check. Not in
/// `previous` either: [`RunIdsError::NotWalked`] names it. A check that filed a failure covers
/// nothing. A file the answer says the check planned no body task of ([`Answer::skipped`]: a
/// features-skipped target's, tempo's `localnet` bin, seen 2026-11-21 as `NotWalked` of one of
/// its `BodyCheck` parts) is not walked.
///
/// THEN EACH UNIT'S VIEW (D191): for each of `units` (the checkout's member units, by root:
/// [`unit_roots`]) and each body part of a file its tree reaches, the row at its view
/// ([`views_of`]). Found: its covers are rows under that view's name, each key checked to be of
/// that unit (else [`RunIdsError::ViewOfAnotherUnit`]). Not known today: `previous`'s rows of
/// that name, if it walked one. Neither: the unit has no row of its own there (it is the base
/// holder, whose plain row is read above, or it does not hold the body, or its row was not
/// made): nothing is taken, and a call through its keys is refused by name at the call
/// ([`NotRunnable::NoRow`]). Never the base row in its place: that row's keys are another
/// unit's. With `units` empty only plain rows are read (the rule before D191: the planted
/// control of the tests).
///
/// COST: one store get per record the walk knows today, breadth first, each level sorted once
/// (O(names log names)); a record it does not know is a binary search of `previous`'s edges.
/// The views: one point read of the answer per (body, unit reaching its file) ([`views_of`]),
/// a store get for each that has a row.
/// Which roots [`workspace_of_scoped`] starts its walk from: whole-workspace starts at
/// `Name::units()`, scoped starts directly at the active member units' crate roots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum WalkFrom {
    Workspace,
    UnitRoots,
}

pub(crate) fn workspace_of<'a>(cx: &Cx, answer: &mut dyn Answer, tool: Tool, units: &[UnitRoot], previous: Option<&RunIds<'_>>, alloc: Alloc<'a>) -> Result<Walked<'a>, RunIdsError<'static>> {
    workspace_of_scoped(cx, answer, tool, units, WalkFrom::Workspace, previous, alloc)
}

pub(crate) fn workspace_of_scoped<'a>(cx: &Cx, answer: &mut dyn Answer, tool: Tool, units: &[UnitRoot], from: WalkFrom, previous: Option<&RunIds<'_>>, alloc: Alloc<'a>) -> Result<Walked<'a>, RunIdsError<'static>> {
    let _cx = cx.span("run ids: the workspace bodies of the answer");
    let mut edges: Scratch<'a, Edge> = with alloc = alloc { Scratch::new() };
    let mut visited = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
    let mut frontier: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    let mut next: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    let mut checks: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    with alloc = alloc {
        match from {
            WalkFrom::Workspace => frontier.push(Name::units()),
            WalkFrom::UnitRoots => frontier.extend_from_iter(units.iter().map(|unit| unit.root)),
        }
    }
    while !frontier.is_empty() {
        with alloc = alloc {
            prepare_frontier(&mut frontier, &mut visited.0, |name| answer.skipped(name));
        }
        if visited.0.len() > MOST_WALKED {
            return Err(RunIdsError::TooManyWalked { most: MOST_WALKED });
        }
        for parent in frontier.iter().copied() {
            with alloc = alloc { edges.push(Edge::Walked(parent)); }
            // A record that lists itself as a part is the walked mark again (one row), never a
            // part: a `Units` that named itself would loop, and `visited` already holds it.
            let mut child = |name: Name, edges: &mut Scratch<'a, Edge>| match name.kind {
                Kind::Units | Kind::FileItems => {
                    with alloc = alloc {
                        edges.push(Edge::of_pair((parent, name)));
                        next.push(name);
                    }
                }
                // A head task is a check too: its covers are its ADTs' constructors (the doc).
                Kind::BodyCheck | Kind::Signature => {
                    with alloc = alloc {
                        edges.push(Edge::of_pair((parent, name)));
                        checks.push(name);
                    }
                }
                Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group | Kind::Expansion
                | Kind::ImplBucket | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
                | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => {}
            };
            let known = answer.open(cx, parent, &mut |seen| {
                if let Seen::Part(part) = seen {
                    // A data file (`include_str!`) is bytes, not Rust: no body is in it.
                    if !matches!(part.locate, blaze_drive::Locate::File { edition: blaze_drive::record::DATA_FILE }) {
                        child(part.name, &mut edges);
                    }
                }
                Ok(())
            })?;
            if !known {
                let Some(children) = previous.and_then(|p| p.children(parent)) else { return Err(RunIdsError::NotWalked { name: parent }) };
                for name in children {
                    child(name, &mut edges);
                }
            }
        }
        core::mem::swap(&mut frontier, &mut next);
        next.clear();
    }
    edges.sort_unstable();
    dedup_sorted(&mut edges);
    checks.sort_unstable();
    dedup_sorted(&mut checks);

    // Each check's rows: its payload's keys, or `previous`'s rows of it.
    let prefixes = scoped_prefixes(from, units, alloc);
    let mut bodies: Scratch<'a, WorkspaceBody> = with alloc = alloc { Scratch::new() };
    let mut facts: Scratch<'a, (ContentId, Checked)> = with alloc = alloc { Scratch::new() };
    let mut carried: Option<Scratch<'a, BodyRow>> = None;
    let mut cut_cache: Option<CutCache<'a>> = None;
    let mut scratch = BodyScratch::new(alloc);
    for check in checks.iter().copied() {
        if let Some(held) = answer.body(cx, check, tool, None, &mut scratch)? {
            for item in scratch.covers.iter().copied() {
                if from == WalkFrom::UnitRoots && !prefixes.0.contains(&prefix_of(item)) {
                    // Under a scoped walk, a plain row reused from a whole-workspace answer may
                    // cover an out-of-scope holder of the same file (e.g. a non-test bin unit when
                    // running `blaze test --bin`); skip keys outside the active member units.
                    continue;
                }
                with alloc = alloc {
                    bodies.push(WorkspaceBody { item, check, text: held.text, file: held.file });
                    facts.push((held.key, held.checked));
                }
            }
            continue;
        }
        if from == WalkFrom::UnitRoots && check.kind == Kind::BodyCheck && previous.is_none() {
            // Under a scoped check, cfg-aware planning (D191 `plan_views`) plans zero rows for a
            // body cut by every active unit reaching its file (e.g. an inline `#[cfg(test)]` fn in
            // a library dependency whose test harness is out of scope). Omitting it here is
            // fail-closed: any call to an unlisted body is refused at runtime (`NotRunnable::NoRow`).
            continue;
        }
        if check.kind == Kind::BodyCheck
            && cut_cache.get_or_insert_with(|| CutCache::new(&edges, alloc)).is_body_cut_by_all_reachers(cx, answer, units, check)?
        {
            // Whole-workspace cfg-aware planning (D191 `plan_views`) also plans zero rows for a
            // body cut at plan time by every unit reaching its file (e.g. `#[cfg(test)]` inside an
            // example target or `#[cfg(any())]` inside any reached file). Checked before carrying
            // from `previous` so a newly cfg-cut body drops stale rows; an unwalked file (`!known`)
            // fails closed (`Ok(false)`) and carries from `previous` as before.
            continue;
        }
        let Some(previous) = previous else { return Err(RunIdsError::NotWalked { name: check }) };
        // `previous`'s rows by check, made once, on the first check this walk did not reach.
        let by_check = carried.get_or_insert_with(|| {
            let mut rows = previous.body_rows(alloc);
            rows.sort_unstable_by_key(|row| (row.check, row.item));
            rows
        });
        let lo = by_check.partition_point(|row| row.check < check);
        let hi = by_check.partition_point(|row| row.check <= check);
        if let Some(slice) = by_check.get(lo..hi) {
            for row in slice {
                with alloc = alloc {
                    bodies.push(WorkspaceBody { item: row.item, check: row.check, text: row.text, file: row.file });
                    facts.push((row.key, row.checked));
                }
            }
        }
    }

    // Each unit's rows at its view (D191; the doc's second half).
    for (view, prefix) in views_of_for(&edges, units, from, alloc).iter().copied() {
        if let Some(held) = answer.body(cx, view, tool, None, &mut scratch)? {
            for item in scratch.covers.iter().copied() {
                let covered = prefix_of(item);
                if covered != prefix {
                    return Err(RunIdsError::ViewOfAnotherUnit { check: view, unit: prefix, covered });
                }
                with alloc = alloc {
                    bodies.push(WorkspaceBody { item, check: view, text: held.text, file: held.file });
                    facts.push((held.key, held.checked));
                }
            }
            continue;
        }
        // Not known today: the last table's rows under this view's name stand, if it has any.
        let Some(previous) = previous else { continue };
        let by_check = carried.get_or_insert_with(|| {
            let mut rows = previous.body_rows(alloc);
            rows.sort_unstable_by_key(|row| (row.check, row.item));
            rows
        });
        let lo = by_check.partition_point(|row| row.check < view);
        let hi = by_check.partition_point(|row| row.check <= view);
        if let Some(slice) = by_check.get(lo..hi) {
            for row in slice {
                with alloc = alloc {
                    bodies.push(WorkspaceBody { item: row.item, check: row.check, text: row.text, file: row.file });
                    facts.push((row.key, row.checked));
                }
            }
        }
    }
    Ok(Walked { bodies, edges, facts })
}

/// Parallel lock-free cold walk over a [`SyncAnswer`] (`(&Stored, &StoreSnapshot)`), scaling BFS
/// frontier opens, plain `BodyCheck`/`Signature` lookups, and `views_of_for` lookups across
/// `cx.workers()` via `bstd::par` with deterministic chunk-order merging (Rule 25).
pub(crate) fn workspace_of_scoped_sync<'a>(
    cx: &Cx,
    answer: &dyn SyncAnswer,
    tool: Tool,
    units: &[UnitRoot],
    from: WalkFrom,
    alloc: Alloc<'a>,
) -> Result<Walked<'a>, RunIdsError<'static>> {
    const PAR_ALLOC: blaze_mem::Kept = blaze_mem::Kept(blaze_mem::Tag::Store);
    const FRONTIER_PAR_MIN: usize = 16;
    const BODY_PAR_MIN: usize = 32;

    let _cx = cx.span("run ids: parallel workspace bodies of the answer");
    let workers = NonZeroU32::new(cx.workers()).unwrap_or(NonZeroU32::MIN);
    let mut edges: Scratch<'a, Edge> = with alloc = alloc { Scratch::new() };
    let mut visited = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
    let mut frontier: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    let mut next: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    let mut checks: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    with alloc = alloc {
        match from {
            WalkFrom::Workspace => frontier.push(Name::units()),
            WalkFrom::UnitRoots => frontier.extend_from_iter(units.iter().map(|unit| unit.root)),
        }
    }

    struct FrontierChunk {
        start: usize,
        end: usize,
        edges: Vec<Edge, blaze_mem::Kept>,
        next: Vec<Name, blaze_mem::Kept>,
        checks: Vec<Name, blaze_mem::Kept>,
    }

    while !frontier.is_empty() {
        with alloc = alloc {
            prepare_frontier(&mut frontier, &mut visited.0, |name| answer.skipped(name));
        }
        if visited.0.len() > MOST_WALKED {
            return Err(RunIdsError::TooManyWalked { most: MOST_WALKED });
        }
        if workers.get() > 1 && frontier.len() >= FRONTIER_PAR_MIN {
            let grain = bstd::par::balanced_grain(frontier.len(), workers, FRONTIER_PAR_MIN);
            let n_chunks = frontier.chunks(grain).len();
            let mut chunks: Vec<FrontierChunk, blaze_mem::Kept> = Vec::with_capacity_in(n_chunks, PAR_ALLOC);
            let mut off = 0;
            while off < frontier.len() {
                let end = (off + grain).min(frontier.len());
                chunks.push(FrontierChunk {
                    start: off,
                    end,
                    edges: Vec::new_in(PAR_ALLOC),
                    next: Vec::new_in(PAR_ALLOC),
                    checks: Vec::new_in(PAR_ALLOC),
                });
                off = end;
            }
            let frontier_slice = frontier.as_slice();
            bstd::par::try_for_each_mut_with(
                cx,
                workers,
                chunks.as_mut_slice(),
                1,
                "run ids: parallel frontier",
                bstd::mem::TASK_FRAME,
                || Ok::<(), SyncWalkError>(()),
                |_wcx, _base, slots, ()| {
                    for slot in slots.iter_mut() {
                        for &parent in frontier_slice.get(slot.start..slot.end).ok_or(SyncWalkError::Table(TableError::Size { expected: slot.end.widen_to::<u64>(), found: frontier_slice.len() }))? {
                            slot.edges.push(Edge::Walked(parent));
                            let known = answer.open(parent, &mut |seen| {
                                if let Seen::Part(part) = seen {
                                    if !matches!(part.locate, blaze_drive::Locate::File { edition: blaze_drive::record::DATA_FILE }) {
                                        match part.name.kind {
                                            Kind::Units | Kind::FileItems => {
                                                slot.edges.push(Edge::of_pair((parent, part.name)));
                                                slot.next.push(part.name);
                                            }
                                            Kind::BodyCheck | Kind::Signature => {
                                                slot.edges.push(Edge::of_pair((parent, part.name)));
                                                slot.checks.push(part.name);
                                            }
                                            Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group | Kind::Expansion
                                            | Kind::ImplBucket | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
                                            | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => {}
                                        }
                                    }
                                }
                                Ok(())
                            })?;
                            if !known {
                                return Err(SyncWalkError::NotWalked { name: parent });
                            }
                        }
                    }
                    Ok(())
                },
            )
            .map_err(SyncWalkError::into_run_ids)?;
            for chunk in chunks.iter() {
                with alloc = alloc {
                    edges.extend_from_slice(chunk.edges.as_slice());
                    next.extend_from_slice(chunk.next.as_slice());
                    checks.extend_from_slice(chunk.checks.as_slice());
                }
            }
        } else {
            for parent in frontier.iter().copied() {
                with alloc = alloc { edges.push(Edge::Walked(parent)); }
                let known = answer
                    .open(parent, &mut |seen| {
                        if let Seen::Part(part) = seen {
                            if !matches!(part.locate, blaze_drive::Locate::File { edition: blaze_drive::record::DATA_FILE }) {
                                match part.name.kind {
                                    Kind::Units | Kind::FileItems => {
                                        with alloc = alloc {
                                            edges.push(Edge::of_pair((parent, part.name)));
                                            next.push(part.name);
                                        }
                                    }
                                    Kind::BodyCheck | Kind::Signature => {
                                        with alloc = alloc {
                                            edges.push(Edge::of_pair((parent, part.name)));
                                            checks.push(part.name);
                                        }
                                    }
                                    Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group | Kind::Expansion
                                    | Kind::ImplBucket | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
                                    | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => {}
                                }
                            }
                        }
                        Ok(())
                    })
                    .map_err(SyncWalkError::into_run_ids)?;
                if !known {
                    return Err(RunIdsError::NotWalked { name: parent });
                }
            }
        }
        core::mem::swap(&mut frontier, &mut next);
        next.clear();
    }
    edges.sort_unstable();
    dedup_sorted(&mut edges);
    checks.sort_unstable();
    dedup_sorted(&mut checks);

    struct CheckChunk {
        start: usize,
        end: usize,
        rows: Vec<(WorkspaceBody, ContentId, Checked), blaze_mem::Kept>,
        missing_bodies: Vec<Name, blaze_mem::Kept>,
    }

    let prefixes = scoped_prefixes(from, units, alloc);
    // Only the immutable table crosses worker boundaries, never its allocator.
    let active = &prefixes.0;
    let mut bodies: Scratch<'a, WorkspaceBody> = with alloc = alloc { Scratch::with_capacity(checks.len()) };
    let mut facts: Scratch<'a, (ContentId, Checked)> = with alloc = alloc { Scratch::with_capacity(checks.len()) };
    let mut cut_cache: Option<CutCache<'a>> = None;

    if workers.get() > 1 && checks.len() >= BODY_PAR_MIN {
        let grain = bstd::par::balanced_grain(checks.len(), workers, BODY_PAR_MIN);
        let n_chunks = checks.chunks(grain).len();
        let mut chunks: Vec<CheckChunk, blaze_mem::Kept> = Vec::with_capacity_in(n_chunks, PAR_ALLOC);
        let mut off = 0;
        while off < checks.len() {
            let end = (off + grain).min(checks.len());
            chunks.push(CheckChunk {
                start: off,
                end,
                rows: Vec::with_capacity_in(end - off, PAR_ALLOC),
                missing_bodies: Vec::new_in(PAR_ALLOC),
            });
            off = end;
        }
        let checks_slice = checks.as_slice();
        bstd::par::try_for_each_mut_with(
            cx,
            workers,
            chunks.as_mut_slice(),
            1,
            "run ids: parallel checks",
            bstd::mem::TASK_FRAME,
            || Ok::<Vec<ItemKey, blaze_mem::Kept>, SyncWalkError>(Vec::new_in(PAR_ALLOC)),
            |_wcx, _base, slots, covers| {
                for slot in slots.iter_mut() {
                    for &check in checks_slice.get(slot.start..slot.end).ok_or(SyncWalkError::Table(TableError::Size { expected: slot.end.widen_to::<u64>(), found: checks_slice.len() }))? {
                        covers.clear();
                        if let Some(held) = answer.body(check, tool, &mut |item| covers.push(item))? {
                            for &item in covers.iter() {
                                if from == WalkFrom::UnitRoots && !active.contains(&prefix_of(item)) {
                                    continue;
                                }
                                slot.rows.push((
                                    WorkspaceBody { item, check, text: held.text, file: held.file },
                                    held.key,
                                    held.checked,
                                ));
                            }
                            continue;
                        }
                        if from == WalkFrom::UnitRoots && check.kind == Kind::BodyCheck {
                            continue;
                        }
                        if check.kind == Kind::BodyCheck {
                            slot.missing_bodies.push(check);
                            continue;
                        }
                        return Err(SyncWalkError::NotWalked { name: check });
                    }
                }
                Ok(())
            },
        )
        .map_err(SyncWalkError::into_run_ids)?;

        for chunk in chunks.iter() {
            for &check in chunk.missing_bodies.iter() {
                if !cut_cache
                    .get_or_insert_with(|| CutCache::new(&edges, alloc))
                    .is_body_cut_by_all_reachers_sync(answer, units, check)?
                {
                    return Err(RunIdsError::NotWalked { name: check });
                }
            }
            for &(body, key, checked) in chunk.rows.iter() {
                with alloc = alloc {
                    bodies.push(body);
                    facts.push((key, checked));
                }
            }
        }
    } else {
        let mut covers: Scratch<'a, ItemKey> = with alloc = alloc { Scratch::new() };
        for check in checks.iter().copied() {
            covers.clear();
            if let Some(held) = answer
                .body(check, tool, &mut |item| with alloc = alloc { covers.push(item) })
                .map_err(SyncWalkError::into_run_ids)?
            {
                for item in covers.iter().copied() {
                    if from == WalkFrom::UnitRoots && !active.contains(&prefix_of(item)) {
                        continue;
                    }
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item, check, text: held.text, file: held.file });
                        facts.push((held.key, held.checked));
                    }
                }
                continue;
            }
            if from == WalkFrom::UnitRoots && check.kind == Kind::BodyCheck {
                continue;
            }
            if check.kind == Kind::BodyCheck
                && cut_cache
                    .get_or_insert_with(|| CutCache::new(&edges, alloc))
                    .is_body_cut_by_all_reachers_sync(answer, units, check)?
            {
                continue;
            }
            return Err(RunIdsError::NotWalked { name: check });
        }
    }

    struct ViewChunk {
        start: usize,
        end: usize,
        rows: Vec<(WorkspaceBody, ContentId, Checked), blaze_mem::Kept>,
    }

    let views = views_of_for(&edges, units, from, alloc);
    if workers.get() > 1 && views.len() >= BODY_PAR_MIN {
        let grain = bstd::par::balanced_grain(views.len(), workers, BODY_PAR_MIN);
        let n_chunks = views.chunks(grain).len();
        let mut chunks: Vec<ViewChunk, blaze_mem::Kept> = Vec::with_capacity_in(n_chunks, PAR_ALLOC);
        let mut off = 0;
        while off < views.len() {
            let end = (off + grain).min(views.len());
            chunks.push(ViewChunk { start: off, end, rows: Vec::new_in(PAR_ALLOC) });
            off = end;
        }
        let views_slice = views.as_slice();
        bstd::par::try_for_each_mut_with(
            cx,
            workers,
            chunks.as_mut_slice(),
            1,
            "run ids: parallel views",
            bstd::mem::TASK_FRAME,
            || Ok::<Vec<ItemKey, blaze_mem::Kept>, SyncWalkError>(Vec::new_in(PAR_ALLOC)),
            |_wcx, _base, slots, covers| {
                for slot in slots.iter_mut() {
                    for &(view, prefix) in views_slice.get(slot.start..slot.end).ok_or(SyncWalkError::Table(TableError::Size { expected: slot.end.widen_to::<u64>(), found: views_slice.len() }))? {
                        covers.clear();
                        if let Some(held) = answer.body(view, tool, &mut |item| covers.push(item))? {
                            for &item in covers.iter() {
                                let covered = prefix_of(item);
                                if covered != prefix {
                                    return Err(SyncWalkError::ViewOfAnotherUnit {
                                        check: view,
                                        unit: prefix,
                                        covered,
                                    });
                                }
                                slot.rows.push((
                                    WorkspaceBody { item, check: view, text: held.text, file: held.file },
                                    held.key,
                                    held.checked,
                                ));
                            }
                        }
                    }
                }
                Ok(())
            },
        )
        .map_err(SyncWalkError::into_run_ids)?;

        for chunk in chunks.iter() {
            for &(body, key, checked) in chunk.rows.iter() {
                with alloc = alloc {
                    bodies.push(body);
                    facts.push((key, checked));
                }
            }
        }
    } else {
        let mut covers: Scratch<'a, ItemKey> = with alloc = alloc { Scratch::new() };
        for (view, prefix) in views.iter().copied() {
            covers.clear();
            if let Some(held) = answer
                .body(view, tool, &mut |item| with alloc = alloc { covers.push(item) })
                .map_err(SyncWalkError::into_run_ids)?
            {
                for item in covers.iter().copied() {
                    let covered = prefix_of(item);
                    if covered != prefix {
                        return Err(RunIdsError::ViewOfAnotherUnit { check: view, unit: prefix, covered });
                    }
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item, check: view, text: held.text, file: held.file });
                        facts.push((held.key, held.checked));
                    }
                }
            }
        }
    }

    Ok(Walked { bodies, edges, facts })
}

/// Incremental delta walk over a complete standing `answer` when a prior `RunIds` (`previous`,
/// built for the exact same `from`, `units`, `toolchain`, and `tools`) and a [`ReuseOracle`] are
/// available:
/// - Any `Units` / `FileItems` record proven unchanged by `reuse` AND walked in `previous` reuses
///   `previous.children(parent)` directly without opening its CAS record.
/// - Any plain `BodyCheck` / `Signature` check or unit view proven unchanged by `reuse` AND
///   present in `previous`'s walked edges/views reuses its `BodyRow`s verbatim from
///   `previous.bodies` (including 0-row checks such as `fn`/`trait` signatures or failed checks)
///   without calling `Answer::body` or opening its CAS record.
/// - Every changed or newly-reached record/check is queried fresh from `answer` with the exact
///   same rules as [`workspace_of_scoped`] with `previous = None`, guaranteeing byte-identical
///   `RunIds` output (rules 21, 25, 26).
#[expect(clippy::too_many_arguments, reason = "incremental delta walk takes the standing answer, prior table, and reuse oracle")]
pub(crate) fn workspace_of_delta<'a>(
    cx: &Cx,
    answer: &mut dyn Answer,
    tool: Tool,
    units: &[UnitRoot],
    from: WalkFrom,
    previous: &RunIds<'_>,
    reuse: &dyn ReuseOracle,
    alloc: Alloc<'a>,
) -> Result<Walked<'a>, RunIdsError<'static>> {
    let _cx = cx.span("run ids: incremental workspace bodies delta");
    let mut edges: Scratch<'a, Edge> = with alloc = alloc { Scratch::new() };
    let mut visited = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
    let mut frontier: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    let mut next: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    let mut checks: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
    with alloc = alloc {
        match from {
            WalkFrom::Workspace => frontier.push(Name::units()),
            WalkFrom::UnitRoots => frontier.extend_from_iter(units.iter().map(|unit| unit.root)),
        }
    }
    while !frontier.is_empty() {
        with alloc = alloc {
            prepare_frontier(&mut frontier, &mut visited.0, |name| answer.skipped(name));
        }
        if visited.0.len() > MOST_WALKED {
            return Err(RunIdsError::TooManyWalked { most: MOST_WALKED });
        }
        for parent in frontier.iter().copied() {
            with alloc = alloc { edges.push(Edge::Walked(parent)); }
            let mut child = |name: Name, edges: &mut Scratch<'a, Edge>| match name.kind {
                Kind::Units | Kind::FileItems => {
                    with alloc = alloc {
                        edges.push(Edge::of_pair((parent, name)));
                        next.push(name);
                    }
                }
                Kind::BodyCheck | Kind::Signature => {
                    with alloc = alloc {
                        edges.push(Edge::of_pair((parent, name)));
                        checks.push(name);
                    }
                }
                Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group | Kind::Expansion
                | Kind::ImplBucket | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
                | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => {}
            };
            if reuse.unchanged(parent) {
                if let Some(children) = previous.children(parent) {
                    for name in children {
                        child(name, &mut edges);
                    }
                    continue;
                }
            }
            let known = answer.open(cx, parent, &mut |seen| {
                if let Seen::Part(part) = seen {
                    if !matches!(part.locate, blaze_drive::Locate::File { edition: blaze_drive::record::DATA_FILE }) {
                        child(part.name, &mut edges);
                    }
                }
                Ok(())
            })?;
            if !known {
                return Err(RunIdsError::NotWalked { name: parent });
            }
        }
        core::mem::swap(&mut frontier, &mut next);
        next.clear();
    }
    edges.sort_unstable();
    dedup_sorted(&mut edges);
    checks.sort_unstable();
    dedup_sorted(&mut checks);

    let views = views_of_for(&edges, units, from, alloc);
    let same_edges = previous.edges_equal(edges.as_slice());
    let prefixes = scoped_prefixes(from, units, alloc);
    let mut bodies: Scratch<'a, WorkspaceBody> = with alloc = alloc { Scratch::with_capacity(idx(previous.rows()).min(4096)) };
    let mut facts: Scratch<'a, (ContentId, Checked)> = with alloc = alloc { Scratch::with_capacity(idx(previous.rows()).min(4096)) };
    let mut cut_cache: Option<CutCache<'a>> = None;
    let mut scratch = BodyScratch::new(alloc);

    if same_edges {
        // Common 1-line body edit: module/item tree is identical to `previous`, so every plain
        // check and every unit view was already walked by `previous`. Copy every standing row
        // directly from `previous`'s shards and query `answer.body` ONLY for changed checks.
        for check in checks.iter().copied() {
            if reuse.unchanged(check) {
                continue;
            }
            if let Some(held) = answer.body(cx, check, tool, None, &mut scratch)? {
                for item in scratch.covers.iter().copied() {
                    if from == WalkFrom::UnitRoots && !prefixes.0.contains(&prefix_of(item)) {
                        continue;
                    }
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item, check, text: held.text, file: held.file });
                        facts.push((held.key, held.checked));
                    }
                }
                continue;
            }
            if from == WalkFrom::UnitRoots && check.kind == Kind::BodyCheck {
                continue;
            }
            if check.kind == Kind::BodyCheck
                && cut_cache.get_or_insert_with(|| CutCache::new(&edges, alloc)).is_body_cut_by_all_reachers(cx, answer, units, check)?
            {
                continue;
            }
            return Err(RunIdsError::NotWalked { name: check });
        }
        for (view, prefix) in views.iter().copied() {
            if reuse.unchanged(view) {
                continue;
            }
            if let Some(held) = answer.body(cx, view, tool, None, &mut scratch)? {
                for item in scratch.covers.iter().copied() {
                    let covered = prefix_of(item);
                    if covered != prefix {
                        return Err(RunIdsError::ViewOfAnotherUnit { check: view, unit: prefix, covered });
                    }
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item, check: view, text: held.text, file: held.file });
                        facts.push((held.key, held.checked));
                    }
                }
            }
        }
        previous.for_each_body_row(|row| {
            if reuse.unchanged(row.check)
                && (from != WalkFrom::UnitRoots || prefixes.0.contains(&prefix_of(row.item)))
            {
                with alloc = alloc {
                    bodies.push(WorkspaceBody { item: row.item, check: row.check, text: row.text, file: row.file });
                    facts.push((row.key, row.checked));
                }
            }
        });
    } else {
        // Tree changed (item or module added/removed, or `PLACE_SKIPPED` toggled): reuse a check
        // only when BOTH `reuse.unchanged(check)` AND `previous` actually walked that exact check
        // or `(view, prefix)`.
        let prev_edges = previous.all_edges(alloc);
        let mut prev_plain_checks: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
        for edge in prev_edges.iter().copied() {
            if let Edge::Part { child, .. } = edge {
                if matches!(child.kind, Kind::BodyCheck | Kind::Signature) {
                    with alloc = alloc { prev_plain_checks.push(child); }
                }
            }
        }
        prev_plain_checks.sort_unstable();
        dedup_sorted(&mut prev_plain_checks);
        let prev_views = views_of_for(prev_edges.as_slice(), units, from, alloc);
        let mut reused_checks: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };

        for check in checks.iter().copied() {
            if reuse.unchanged(check) && prev_plain_checks.binary_search(&check).is_ok() {
                with alloc = alloc { reused_checks.push(check); }
                continue;
            }
            if let Some(held) = answer.body(cx, check, tool, None, &mut scratch)? {
                for item in scratch.covers.iter().copied() {
                    if from == WalkFrom::UnitRoots && !prefixes.0.contains(&prefix_of(item)) {
                        continue;
                    }
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item, check, text: held.text, file: held.file });
                        facts.push((held.key, held.checked));
                    }
                }
                continue;
            }
            if from == WalkFrom::UnitRoots && check.kind == Kind::BodyCheck {
                continue;
            }
            if check.kind == Kind::BodyCheck
                && cut_cache.get_or_insert_with(|| CutCache::new(&edges, alloc)).is_body_cut_by_all_reachers(cx, answer, units, check)?
            {
                continue;
            }
            return Err(RunIdsError::NotWalked { name: check });
        }
        for (view, prefix) in views.iter().copied() {
            if reuse.unchanged(view) && prev_views.binary_search(&(view, prefix)).is_ok() {
                with alloc = alloc { reused_checks.push(view); }
                continue;
            }
            if let Some(held) = answer.body(cx, view, tool, None, &mut scratch)? {
                for item in scratch.covers.iter().copied() {
                    let covered = prefix_of(item);
                    if covered != prefix {
                        return Err(RunIdsError::ViewOfAnotherUnit { check: view, unit: prefix, covered });
                    }
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item, check: view, text: held.text, file: held.file });
                        facts.push((held.key, held.checked));
                    }
                }
            }
        }
        reused_checks.sort_unstable();
        dedup_sorted(&mut reused_checks);
        if !reused_checks.is_empty() {
            previous.for_each_body_row(|row| {
                if reused_checks.binary_search(&row.check).is_ok()
                    && (from != WalkFrom::UnitRoots || prefixes.0.contains(&prefix_of(row.item)))
                {
                    with alloc = alloc {
                        bodies.push(WorkspaceBody { item: row.item, check: row.check, text: row.text, file: row.file });
                        facts.push((row.key, row.checked));
                    }
                }
            });
        }
    }
    Ok(Walked { bodies, edges, facts })
}

/// Why a workspace body has no record valid today (its `BodyId` has no reads).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Missing {
    /// The store holds nothing at its task key: never checked under this text and checker.
    NoRecord,
    /// Its shape reads `name`, which the command has no digest for today.
    NotToday { name: Name },
    /// Its shape's reads with today's digests name no record: checked, never against these facts.
    NoValue,
    /// Its shape reads a cell (cells.rs) the command did not look up today (`Today::cell`), or a
    /// record at its bare task key holds cell reads (no writer stores one so).
    Cells,
}

/// Which grain an item's body is keyed at (the module doc's three cases), for the parent's loop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Grain {
    /// A crate of the pinned toolchain: keyed by the toolchain's id.
    Toolchain,
    /// A locked dependency (a fetched package): keyed by its crate's closure digest.
    Dependency,
    /// A crate of the checkout: keyed by its `BodyCheck` task and record.
    Workspace,
}

/// What the store holds of a workspace body's check, today (asked at the call). THE GATE'S
/// RULE (D151), its one home [`Checked::runs`]: a body runs when its types were checked whole
/// and it has no error (`Clean`, or `Typed`: its borrow check refused or not run, which never
/// changes what a body does and whose findings are notes until `BORROWS_ARE_ERRORS`). Anything
/// else is a typed stop of the parent naming the class, never a second check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Checked {
    /// Its record valid today holds no finding that is an error (main.rs `every_rule`) and none
    /// saying the check did not finish.
    Clean,
    /// Its record valid today says its types were checked whole with no error, and its borrow
    /// check was refused or not run: `rule` is the note's (`body_types::BORROWS_NOT_CHECKED`).
    /// Run, as `check` answers "0 errors, incomplete" for it (D151).
    Typed { rule: u16 },
    /// No record valid today: [`Missing`] says which step found nothing.
    Absent(Missing),
    /// Its record valid today holds `errors` findings that are errors of the program; `first`
    /// is the first one's rule. At least one (finding 13): a count of none is no error verdict,
    /// and the table's read refuses that row ([`TableError::NoErrors`]).
    ///
    /// ```compile_fail
    /// // No `Errors` verdict without an error: the count is a `NonZeroU32`.
    /// let none = crate::run_ids::Checked::Errors { errors: 0, first: 0 };
    /// ```
    Errors { errors: NonZeroU32, first: u16 },
    /// Its record valid today says its types were not checked whole: `rule` is
    /// `body_types::TYPES_NOT_CHECKED` (or `BORROWS_NOT_CHECKED` once borrows are errors), or
    /// work.rs `NOT_RUN` (refused, panicked, or an input it reads could not be made). There is
    /// no typed body to lower.
    Incomplete { rule: u16 },
}

impl Checked {
    /// THE GATE (D151, the type's doc), for the workspace body `body` this verdict is of: a
    /// [`Runnable`] naming it when its types were checked whole and it has no error, else the
    /// verdict as [`NotRunnable::Checked`]. A `Typed` body's borrow findings are notes until
    /// `BORROWS_ARE_ERRORS`; from then its unread borrows are an error's place, and it is not
    /// run. The one maker of a workspace body's proof (states.md item 13).
    pub(crate) fn runs(self, body: ItemKey) -> Result<Runnable, NotRunnable> {
        let basis = match self {
            Checked::Clean => Basis::Clean,
            Checked::Typed { rule } if !crate::body_types::BORROWS_ARE_ERRORS => Basis::Typed { rule },
            Checked::Typed { .. } | Checked::Absent(_) | Checked::Errors { .. } | Checked::Incomplete { .. } => return Err(NotRunnable::Checked(self)),
        };
        Ok(Runnable { body: RunsFor::Fn(body), basis })
    }
}

/// THE PROOF THAT A BODY MAY RUN (states.md item 13, rules 74 and 76): what the parent's step
/// takes (run_parent.rs), so no body is lowered and placed without the gate having let it.
/// Made only here, by name, each maker saying why its grain may run:
/// - [`Checked::runs`]: a workspace body whose check today is `Clean` or `Typed` (D151);
/// - [`Runnable::toolchain`] and [`Runnable::locked`]: a body of the pinned toolchain or of a
///   locked dependency, whose coarse fact covers it ([`RunIds::runnable`]);
/// - [`Runnable::listed`]: a row a start list written under TODAY's certificate holds (the run
///   that wrote it gated it, under that same certificate).
///
/// It names its body; the step takes it paired with its own row by construction (run_parent.rs
/// `Cleared`), so a proof of one fn does not step another.
///
/// ```compile_fail
/// // Outside run_ids.rs no proof is made by hand: its fields are private.
/// let forged = crate::run_ids::Runnable { body: todo!(), basis: todo!() };
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Runnable {
    #[cfg_attr(not(test), expect(dead_code, reason = "a proof is held, not read: its body says what it is of, in Debug and the tests' `covers`"))]
    body: RunsFor,
    #[expect(dead_code, reason = "a proof is held, not read: which maker made it, in Debug")]
    basis: Basis,
}

/// The make path's gate proof: sealed exclusively inside `crate::code_pool::PoolGrant<Runnable>`
/// (Rules 30, 73, 74) so every production `Maker` in `blaze-cli` is constructed through
/// `crate::code_pool::CodePool`.

/// Which body a [`Runnable`] is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RunsFor {
    /// A fn by its checker key (the gate's, asked at the call).
    Fn(ItemKey),
    /// A start list's row by its symbol (placed before any call, so by no key yet).
    Listed(blaze_launch::wire::run::Symbol),
}

/// Why a [`Runnable`] may run: which maker made it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Basis {
    Clean,
    Typed { rule: u16 },
    Toolchain,
    Synthetic,
    Locked,
    Listed,
}

impl Runnable {
    /// A body of the pinned toolchain's crates. It needs no check of its own: its key and its
    /// one read are the toolchain's id (the module doc, case 1), which names the cut the
    /// toolchain was built and checked at as a whole when it was made; no `BodyCheck` task is
    /// made for its bodies, and D151's verdict is a workspace check's, not a toolchain's.
    fn toolchain(body: ItemKey) -> Runnable {
        Runnable { body: RunsFor::Fn(body), basis: Basis::Toolchain }
    }

    /// A compiler-synthesized crate-less item (`blaze_build::synthetic_item::is_synthetic_item_key`,
    /// such as `VWT_ENUM_TAG_ITEM` / shims). It has no defining crate or `BodyCheck` row of its
    /// own; every crate-backed type argument in its instance name is still hashed into the code
    /// record key by `body_ids::each_item`.
    fn synthetic(body: ItemKey) -> Runnable {
        Runnable { body: RunsFor::Fn(body), basis: Basis::Synthetic }
    }

    /// A body of a locked dependency (a fetched package or non-member checkout dep). It needs no
    /// check of its own: its key and its one read are its crate's closure digest (the module doc,
    /// case 2), covering its pack/files and all transitive dependencies (including any workspace
    /// crate reached via `[patch.crates-io]`, hashed coarsely by its `CrateScope` inputs); no
    /// `BodyCheck` task is made for its bodies, and D151's verdict is a workspace check's.
    fn locked(body: ItemKey) -> Runnable {
        Runnable { body: RunsFor::Fn(body), basis: Basis::Locked }
    }

    /// A row of a start list under TODAY's certificate: a [`TodayGroup`] is made only by a list
    /// whose certificate is the command's own checked answer's, and the run that wrote the row
    /// answered it under that same certificate, so through its gate; every input of that
    /// verdict is under the certificate. The list's proof, taken as it is (rule 74). A list of
    /// another certificate gives no group, and its rows resolve like any first call.
    pub(crate) fn listed(group: &crate::start_list::TodayGroup<'_>) -> Runnable {
        Runnable { body: RunsFor::Listed(group.code().symbol), basis: Basis::Listed }
    }

    /// Whether this proof is of the fn `item` whose symbol is `symbol`: a gated proof by its
    /// key, a listed one by its row's symbol. A test's view: the step never compares, since its
    /// proof is made from its own row (run_parent.rs `Cleared`).
    #[cfg(test)]
    pub(crate) fn covers(&self, item: ItemKey, symbol: blaze_launch::wire::run::Symbol) -> bool {
        match self.body {
            RunsFor::Fn(body) => body == item,
            RunsFor::Listed(listed) => listed == symbol,
        }
    }
}

/// Why a body may not run ([`RunIds::runnable`]): each names what refused it (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NotRunnable {
    /// A workspace body whose check today is not one D151 runs: the verdict.
    Checked(Checked),
    /// A workspace fn the table has no body row for: what it holds beside it.
    NoRow(NoRow),
    /// `function`'s key is of no crate of the list: no grain says how its body is keyed.
    NoGrain { function: ItemKey },
    /// A workspace body whose check runs, but whose reads could not be read to key it today:
    /// why ([`Unread`], naming the check).
    Unread(Unread),
}

impl fmt::Display for NotRunnable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotRunnable::Checked(Checked::Clean) => f.write_str("its check is clean"),
            NotRunnable::Checked(Checked::Typed { rule }) => write!(f, "its borrows were not checked (rule {rule}), and borrows are errors"),
            NotRunnable::Checked(Checked::Absent(missing)) => write!(f, "no check of it is valid today: {missing:?}"),
            NotRunnable::Checked(Checked::Errors { errors, first }) => write!(f, "its check found {errors} error(s), the first of rule {first}"),
            NotRunnable::Checked(Checked::Incomplete { rule }) => write!(f, "its types were not checked whole (rule {rule})"),
            NotRunnable::NoRow(held) => write!(f, "no body row of it: {held}"),
            NotRunnable::NoGrain { function } => write!(f, "the fn {:#034x} is of no crate of the program's list (blaze-cli run_ids.rs `RunIds::runnable`)", function.0),
            NotRunnable::Unread(why) => write!(f, "its check runs, and its reads could not be read: {why}"),
        }
    }
}

impl core::error::Error for NotRunnable {}

/// The grain of a crate (the module doc), with the fact its items' bodies read.
#[derive(Clone, Copy, Debug)]
enum CrateGrain {
    Toolchain,
    Locked(Read),
    /// Its `CrateScope` read today, when the command has one.
    Workspace(Option<Read>),
}

#[derive(Clone, Copy, Debug)]
struct CrateRow {
    prefix: [u8; 8],
    key: CrateItemKey,
    grain: CrateGrain,
}

#[derive(Clone, Copy, Debug)]
struct BodyRow {
    item: ItemKey,
    key: ContentId,
    checked: Checked,
    /// The [`WorkspaceBody`] it was made from: its check's name, text and file, so a later walk
    /// that does not reach the check names the body again from this row.
    check: Name,
    text: ContentId,
    file: Name,
}

/// The most workspace crate rows a [`NoRow`] names by prefix (the rest are counted).
pub(crate) const NO_ROW_CRATES: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NoRowReason {
    CrateAbsent,
    CrateEmpty,
    BodyAbsentInHeldCrate,
}

/// What the table holds beside a workspace fn it has no body row for ([`RunIds::no_row`]): the
/// words of the parent's refusal (rule 19), so a missing row tells its causes apart. The called
/// crate's rows: if it has none, the program called a unit no check covered. If it has rows but
/// none for this item, the item is a body no check of that unit lists in its covers: NO ROW AT
/// THIS UNIT'S VIEW (D191: every unit that holds a body checks it under its own view, and a row
/// checked under another unit is never taken for this one, [`workspace_of`]).
///
/// NOT SAID: which body (path, file) the fn is, nor which unit it WAS checked under. An item's
/// key hashes its parent's whole key, crate prefix included (blaze-scope task/lower.rs
/// `key_of`), so one fn's key differs in every byte between two units, and naming "checked under
/// that unit, called under this one" needs the item's place (its file and chain), which the
/// table does not hold. D152 point 1 removes the gap (a package's test unit is its library under
/// one more fact, one key).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct NoRow {
    /// The called item's crate prefix.
    pub(crate) called: [u8; 8],
    /// The workspace crate rows' prefixes, the first [`NO_ROW_CRATES`] in prefix order.
    pub(crate) crates: [[u8; 8]; NO_ROW_CRATES],
    /// How many of `crates` are filled.
    pub(crate) named: u8,
    /// How many workspace crate rows the table holds.
    pub(crate) workspace: u32,
    /// Whether `called` is one of them.
    pub(crate) called_held: bool,
    /// How many body rows the table holds under `called`.
    pub(crate) under_called: u32,
}

impl NoRow {
    /// Derive the reason from the manifest so it cannot contradict the counts.
    pub(crate) fn reason(&self) -> NoRowReason {
        match (self.called_held, self.under_called) {
            (false, ..) => NoRowReason::CrateAbsent,
            (true, 0) => NoRowReason::CrateEmpty,
            (true, 1..) => NoRowReason::BodyAbsentInHeldCrate,
        }
    }
}

impl fmt::Display for NoRow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the table holds {} workspace crate row(s) (", self.workspace)?;
        for (i, prefix) in self.crates.iter().take(usize::from(self.named)).enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}", Hex(prefix))?;
        }
        if self.workspace > u32::from(self.named) {
            write!(f, ", and {} more", self.workspace - u32::from(self.named))?;
        }
        write!(f, "); the called prefix {}", Hex(&self.called))?;
        match self.reason() {
            NoRowReason::CrateAbsent => f.write_str(" is none of them (crate absent from the workspace table)"),
            NoRowReason::CrateEmpty => f.write_str(" belongs to a crate with no body rows (no row at this unit's view)"),
            NoRowReason::BodyAbsentInHeldCrate => write!(
                f,
                " belongs to a held crate with {} body row(s), none this fn's (no row at this unit's view)",
                self.under_called
            ),
        }
    }
}

/// Why [`RunIds::new`] stopped: each names its crate or its body (rule 19).
#[derive(Debug)]
pub(crate) enum RunIdsError<'n> {
    /// Two crates of the list begin with one prefix, so a checker key cannot say which (rule 21;
    /// blaze-items refuses it as `CrateKeyClash` when it keys items).
    PrefixClash { first: &'n str, second: &'n str, prefix: [u8; 8] },
    /// The list places crate `krate` nowhere this file knows.
    Unplaced { krate: &'n str, why: &'static str },
    /// The locked crate `krate` depends on the checkout's crate `dep`, whose coarse `CrateScope`
    /// inputs are not available today.
    LockedReadsWorkspace { krate: &'n str, dep: &'n str },
    /// The locked crates' dependencies loop through `krate`.
    Cycle { krate: &'n str },
    /// A dependency names no row of the list.
    NoRow { krate: &'n str, dep: usize },
    /// The caller's workspace row `item` is of no crate of the list, or of a crate that is not
    /// the checkout's.
    NotWorkspace { item: ItemKey },
    /// Two workspace rows for one checker key.
    TwoRows { item: ItemKey },
    /// The caller's name of `item`'s check is neither a `BodyCheck` nor a head task's
    /// (`Signature`, a constructor's: [`workspace_of`]'s doc).
    NotABodyCheck { item: ItemKey, name: Name },
    /// The facts today are not sorted by name, one each.
    TodayUnsorted { at: usize },
    /// The engine's answer holds no row, or an unreadable one, for the `BodyCheck` `check`:
    /// `what` says which.
    EngineBody { check: Name, what: &'static str },
    /// The engine's stored answer could not be read for `name`: `why`, its own refusal (a page
    /// that did not read or verify, a row that does not decode; engine_run_answer.rs).
    EngineAnswer { name: Name, why: blaze_engine::last::LastError },
    /// The table record's bytes are not a table of this form.
    Table(TableError),
    /// Two digests of one fact today: a row carried from the last answer's table read a fact
    /// this walk moved (`RunIds::new`'s INVARIANT broken).
    TwoDigests { fact: [u8; 32] },
    /// The store could not read or write the table record of certificate `cert`.
    TableStore { cert: Key, why: CliError },
    /// The store could not read the record the answer's row of `name` stands at.
    AnswerStore { name: Name, why: CliError },
    /// The answer has a row for `name` whose record the store does not hold.
    AnswerGone { name: Name },
    /// The record the answer's row of `name` stands at does not read as the drive's.
    AnswerRecord { name: Name, why: WireError },
    /// The answer's row of `name` stands at a shape, not a record.
    AnswerShape { name: Name },
    /// The walk ([`workspace_of`]) reached `name`, which the command does not know today and the
    /// last answer's table did not walk.
    NotWalked { name: Name },
    /// The walk crossed more than `most` records.
    TooManyWalked { most: usize },
    /// The row at the view `check` (a unit's name of a body, D191) covers a key of the crate
    /// whose prefix is `covered`, not of the unit `unit` whose view it is: its check ran under
    /// another unit, so its keys are not this unit's (the planner's fault, named; never taken).
    ViewOfAnotherUnit { check: Name, unit: [u8; 8], covered: [u8; 8] },
    /// The member unit `krate`'s root `root` is not a checkout path (`/0/...`): the walk cannot
    /// name the file its module tree starts at.
    UnitRootOutside { krate: &'n str, root: &'n str },
    /// The walk handed `count` workspace body rows, more than the `most` a table holds
    /// ([`Most::bodies`]); `krate` has the most of them (`rows`). Refused before any row is made.
    TooManyBodies { krate: &'n str, rows: usize, count: usize, most: u32 },
    /// A source of reads handed to the table refused while settling ([`RunIds::reading`]).
    Unread(Unread),
}

impl fmt::Display for RunIdsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(blaze-cli run_ids.rs `RunIds::new`)";
        match self {
            RunIdsError::PrefixClash { first, second, prefix } => {
                write!(f, "crates `{first}` and `{second}` begin with one key prefix {}", Hex(prefix))?;
                write!(f, ", so a checker key cannot say which crate it is of (rule 21) {rule}")
            }
            RunIdsError::Unplaced { krate, why } => write!(f, "crate `{krate}` has no grain for `blaze run`'s keys: {why} {rule}"),
            RunIdsError::LockedReadsWorkspace { krate, dep } => {
                write!(f, "the locked crate `{krate}` depends on `{dep}`, a crate of the checkout: no coarse fact covers its bodies' checks {rule}")
            }
            RunIdsError::Cycle { krate } => write!(f, "the locked crates' dependencies loop through `{krate}` {rule}"),
            RunIdsError::NoRow { krate, dep } => write!(f, "crate `{krate}` depends on row {dep}, which the crate list does not have {rule}"),
            RunIdsError::NotWorkspace { item } => write!(f, "the workspace body {:#034x} is of no crate of the checkout {rule}", item.0),
            RunIdsError::TwoRows { item } => write!(f, "two workspace rows for the body {:#034x} {rule}", item.0),
            RunIdsError::NotABodyCheck { item, name } => write!(f, "the body {:#034x} is named by {name}, which is no `BodyCheck` and no head task's `Signature` {rule}", item.0),
            RunIdsError::TodayUnsorted { at } => write!(f, "today's facts are not sorted by name, one each, at row {at} {rule}"),
            RunIdsError::EngineBody { check, what } => write!(f, "the engine's answer, for the body check {check}: {what} (blaze-cli engine_run_answer.rs `EngineAnswer::body`)"),
            RunIdsError::EngineAnswer { name, why } => write!(f, "the engine's stored answer, reading {name}: {why} (blaze-cli engine_run_answer.rs)"),
            RunIdsError::Table(error) => write!(f, "the body id table: {error}"),
            RunIdsError::TwoDigests { fact } => write!(
                f,
                "two digests of the fact {:?} today: a body carried from the last answer's table read a fact this walk moved {rule}",
                ContentId(*fact)
            ),
            RunIdsError::TableStore { cert, why } => write!(f, "the store, at the body id table of certificate {:?}: {why} {rule}", cert.0),
            RunIdsError::AnswerStore { name, why } => write!(f, "the store, reading the answer's record of {name}: {why} (blaze-cli run_ids.rs `workspace_of`)"),
            RunIdsError::AnswerGone { name } => write!(
                f,
                "the answer has a row for {name} whose record the store does not hold (blaze-cli run_ids.rs `workspace_of`); run `blaze clean` to discard and rebuild this checkout's cached answer"
            ),
            RunIdsError::AnswerRecord { name, why } => write!(f, "the answer's record of {name}: {why} (blaze-cli run_ids.rs `workspace_of`)"),
            RunIdsError::AnswerShape { name } => write!(f, "the answer's row of {name} stands at a shape, not a record (blaze-cli run_ids.rs `workspace_of`)"),
            RunIdsError::NotWalked { name } => write!(
                f,
                "the walk reached {name}, which this request did not settle and the last answer's body id table did not walk (blaze-cli run_ids.rs `workspace_of`)"
            ),
            RunIdsError::TooManyWalked { most } => write!(f, "the walk crossed more than {most} records (blaze-cli run_ids.rs `workspace_of`)"),
            RunIdsError::ViewOfAnotherUnit { check, unit, covered } => {
                write!(f, "the row of {check}, a body at the view of the unit {}, covers a key of the crate {}", Hex(unit), Hex(covered))?;
                f.write_str(": it was checked under another unit, whose keys this unit's calls never name (D191; blaze-cli run_ids.rs `workspace_of`)")
            }
            RunIdsError::UnitRootOutside { krate, root } => {
                write!(f, "the member unit `{krate}` has its root at `{root}`, not a checkout path (`/0/...`): no file starts its module tree (blaze-cli run_ids.rs `unit_roots`)")
            }
            RunIdsError::TooManyBodies { krate, rows, count, most } => {
                write!(f, "{count} workspace body rows, more than the {most} a body id table holds; crate `{krate}` has the most ({rows}) {rule}")
            }
            RunIdsError::Unread(why) => write!(f, "the body id table's reads: {why}"),
        }
    }
}

impl core::error::Error for RunIdsError<'_> {}

// --- Sharded table records: `BZRM` v6 manifest + `BZRC` v1 bounded ItemKey-radix shards ---
//
// NO CRATE-GRANULARITY SHARDING (Rule 60): a single 500k-LOC crate splits evenly across up to
// `SHARD_COUNT = 256` radix buckets (`body_bucket(item)` mixes hi + lo of ItemKey;
// `edge_bucket(parent)` mixes parent Name), while 500 tiny crates pack into the same bounded
// buckets (empty buckets omitted from the manifest). Editing 1 body rewrites AT MOST 1 shard!
//
// `BZRM` v6 manifest (little-endian, deterministic, Rule 25):
//   header (HEADER = 112 bytes):
//     [0..4]    magic `BZRM`
//     [4..8]    version u32 = 6
//     [8..12]   n_crates u32
//     [12..16]  total_bodies u32 (sum of body_count across all shards)
//     [16..20]  n_today u32
//     [20..24]  total_edges u32 (sum of edge_count across all shards)
//     [24..28]  n_shards u32 (<= 256, non-empty buckets only, strictly ascending by bucket)
//     [28..32]  n_crate_digests u32 (<= n_crates, workspace crates sorted by prefix)
//     [32..40]  reserved [u8; 8] = 0
//     [40..72]  toolchain [u8; 32]
//     [72..104] producers [u8; 32]
//     [104]     page_bits u8 (0 when built without page_bits context)
//     [105]     flags u8 (0 = external CAS BZRC shards; 1 = bundled trailing BZRC shards)
//     [106..112] reserved2 [u8; 6] = 0
//   crate rows (CRATE_ROW = 112 each), sorted by prefix:
//     prefix 8, crate key 32, grain tag 1, 7 zero, read (fact 32, digest 32)
//   crate bodies digest rows (CRATE_DIGEST_ROW = 48 each), sorted by prefix:
//     prefix 8, body_count u32, reserved u32 = 0, additive 256-bit multiset acc [u64; 4] (32)
//   shard directory rows (SHARD_DIR_ROW = 112 each), sorted by bucket (0..256):
//     bucket u8, 3 zero, body_count u32, edge_count u32, byte_len u32,
//     key [u8; 32] (ContentId::of(SHARD_KEY_DOMAIN, shard_bytes)), page_mask [u64; 8] (64)
//   today rows (READ = 64 each), sorted by fact: fact 32, digest 32.
//   (when flags == 1, the n_shards `BZRC` v1 shard payloads follow immediately in dir order.)
//
// `BZRC` v1 radix shard (verified ONCE on lazy mount via `bstd::sync::PublishOnce`, Rule 74):
//   shard header (SHARD_HEADER = 24 bytes):
//     [0..4]  magic `BZRC`
//     [4..8]  version u32 = 1
//     [8]     bucket u8
//     [9..12] reserved [u8; 3] = 0
//     [12..16] body_count u32
//     [16..20] edge_count u32
//     [20..24] reserved2 u32 = 0
//   body rows (BODY_ROW = 192 each), strictly ascending by ItemKey (every item in `bucket`)
//   edge rows (EDGE = 72 each), strictly ascending by (parent, child) (every parent in `bucket`)

pub(crate) const SHARD_COUNT: usize = 256;
const TABLE_MAGIC: [u8; 4] = *b"BZRM";
const TABLE_VERSION: u32 = 6;
const TABLE_KEY_DOMAIN: &str = "blaze-cli run ids table key 6";
const SHARD_MAGIC: [u8; 4] = *b"BZRC";
const SHARD_VERSION: u32 = 1;
const SHARD_KEY_DOMAIN: &str = "blaze-cli run ids shard key 1";
const BODY_ROW_ACC_DOMAIN: &str = "blaze-cli run ids body row multiset 1";
const CRATE_BODIES_DIGEST_DOMAIN: &str = "blaze-cli run ids crate bodies digest 1";
const MANIFEST_FLAG_EXTERNAL: u8 = 0;
const MANIFEST_FLAG_BUNDLED: u8 = 1;
const MANIFEST_FLAG_LOCKED_READS_CHECKOUT: u8 = 2;
const MANIFEST_FLAGS_KNOWN: u8 = MANIFEST_FLAG_BUNDLED | MANIFEST_FLAG_LOCKED_READS_CHECKOUT;

const HEADER: usize = 112;
const CRATE_ROW: usize = 112;
const CRATE_DIGEST_ROW: usize = 48;
const SHARD_DIR_ROW: usize = 112;
const SHARD_HEADER: usize = 24;
const BODY_ROW: usize = 192;
const EDGE: usize = 72;
const READ: usize = 64;
/// The most rows of each table a record may say it has (rule 18).
const MOST_ROWS: u32 = 1 << 24;

/// Deterministic 256-way radix bucket for a workspace body's [`ItemKey`].
/// Mixes both the 8-byte crate prefix (`hi`) and the 8-byte item hash (`lo`) so:
/// - a single 500k-LOC crate splits evenly across all 256 shards (~32-64 KiB each);
/// - 500 tiny crates pack into the same bounded 256 shards with zero tiny-file explosion.
#[inline]
pub(crate) fn body_bucket(item: ItemKey) -> u8 {
    let hi = (item.0 >> 64).truncate_to::<u64>();
    let lo = item.0.truncate_to::<u64>();
    let mut x = lo ^ hi.rotate_left(17);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    (x >> 56).truncate_to::<u8>()
}

/// Deterministic 256-way radix bucket for a walked-tree edge's parent [`Name`].
/// All edges sharing one `parent` land in one shard, so [`RunIds::children`] mounts at most 1 shard.
#[inline]
pub(crate) fn edge_bucket(parent: Name) -> u8 {
    let lo = u64::from_le_bytes([
        parent.subject.0[0], parent.subject.0[1], parent.subject.0[2], parent.subject.0[3],
        parent.subject.0[4], parent.subject.0[5], parent.subject.0[6], parent.subject.0[7],
    ]);
    let mut x = lo ^ (u64::from(parent.kind.wire_byte()).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    (x >> 56).truncate_to::<u8>()
}

#[inline]
fn mark_page_bit(mask: &mut [u64; 8], name: Name, page_bits: u8) {
    if page_bits == 0 {
        *mask = [u64::MAX; 8];
        return;
    }
    let bit = idx(blaze_engine::pages::content_page_of(name, page_bits)) % 512;
    mask[bit / 64] |= 1u64 << (bit % 64);
}

#[inline]
fn page_masks_intersect(a: [u64; 8], b: [u64; 8]) -> bool {
    let mut i = 0;
    while i < 8 {
        if (a[i] & b[i]) != 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// 256-bit additive multiset hash contribution of one canonical 192-byte `BODY_ROW`
/// (order-independent, O(1) incremental add/subtract across dirty shards, Rule 25).
fn body_row_acc_term(row_bytes: &[u8]) -> [u64; 4] {
    let h = ContentId::of(BODY_ROW_ACC_DOMAIN, row_bytes).0;
    [
        u64::from_le_bytes([h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]]),
        u64::from_le_bytes([h[8], h[9], h[10], h[11], h[12], h[13], h[14], h[15]]),
        u64::from_le_bytes([h[16], h[17], h[18], h[19], h[20], h[21], h[22], h[23]]),
        u64::from_le_bytes([h[24], h[25], h[26], h[27], h[28], h[29], h[30], h[31]]),
    ]
}

/// Per-workspace-crate summary row stored in the `BZRM` v6 manifest for O(log C)
/// `crate_bodies_digest(prefix)` lookup with ZERO shard mounts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct CrateDigestRow {
    prefix: [u8; 8],
    body_count: u32,
    acc: [u64; 4],
}

impl CrateDigestRow {
    fn add_row(&mut self, row_bytes: &[u8]) {
        let term = body_row_acc_term(row_bytes);
        for k in 0..4 {
            self.acc[k] = self.acc[k].wrapping_add(term[k]);
        }
        self.body_count = self.body_count.wrapping_add(1);
    }

    fn sub_row(&mut self, row_bytes: &[u8]) {
        let term = body_row_acc_term(row_bytes);
        for k in 0..4 {
            self.acc[k] = self.acc[k].wrapping_sub(term[k]);
        }
        self.body_count = self.body_count.wrapping_sub(1);
    }

    fn digest(&self) -> ContentId {
        let mut h = Hasher::new(CRATE_BODIES_DIGEST_DOMAIN);
        h.update(&self.prefix).update(&self.body_count.to_le_bytes());
        for lane in self.acc {
            h.update(&lane.to_le_bytes());
        }
        h.finish()
    }

    fn put_into(&self, mut append: impl FnMut(&[u8])) {
        append(&self.prefix);
        append(&self.body_count.to_le_bytes());
        append(&0u32.to_le_bytes());
        for lane in self.acc {
            append(&lane.to_le_bytes());
        }
    }

    fn decode(b: &[u8]) -> Result<CrateDigestRow, TableError> {
        if u32::from_le_bytes(field(b, 12)?) != 0 {
            return Err(TableError::Padding);
        }
        let prefix = field(b, 0)?;
        let body_count = u32::from_le_bytes(field(b, 8)?);
        let acc = [u64::from_le_bytes(field(b, 16)?), u64::from_le_bytes(field(b, 24)?), u64::from_le_bytes(field(b, 32)?), u64::from_le_bytes(field(b, 40)?)];
        Ok(CrateDigestRow { prefix, body_count, acc })
    }
}

/// One non-empty radix bucket entry in the `BZRM` v6 manifest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ShardDirRow {
    pub(crate) bucket: u8,
    pub(crate) body_count: u32,
    pub(crate) edge_count: u32,
    pub(crate) byte_len: u32,
    pub(crate) key: Key,
    pub(crate) page_mask: [u64; 8],
}

impl ShardDirRow {
    fn put_into(&self, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
        out.push(self.bucket);
        out.extend_from_slice(&[0u8; 3]);
        out.extend_from_slice(&self.body_count.to_le_bytes());
        out.extend_from_slice(&self.edge_count.to_le_bytes());
        out.extend_from_slice(&self.byte_len.to_le_bytes());
        out.extend_from_slice(&self.key.0.0);
        for word in self.page_mask {
            out.extend_from_slice(&word.to_le_bytes());
        }
    }

    fn decode(b: &[u8]) -> Result<ShardDirRow, TableError> {
        if field::<3>(b, 1)? != [0u8; 3] {
            return Err(TableError::Padding);
        }
        let [bucket] = field::<1>(b, 0)?;
        let body_count = u32::from_le_bytes(field(b, 4)?);
        let edge_count = u32::from_le_bytes(field(b, 8)?);
        let byte_len = u32::from_le_bytes(field(b, 12)?);
        let key = Key(ContentId(field(b, 16)?));
        let page_mask = [
            u64::from_le_bytes(field(b, 48)?), u64::from_le_bytes(field(b, 56)?), u64::from_le_bytes(field(b, 64)?), u64::from_le_bytes(field(b, 72)?),
            u64::from_le_bytes(field(b, 80)?), u64::from_le_bytes(field(b, 88)?), u64::from_le_bytes(field(b, 96)?), u64::from_le_bytes(field(b, 104)?),
        ];
        Ok(ShardDirRow { bucket, body_count, edge_count, byte_len, key, page_mask })
    }
}

/// A crate row's grain tag (the FORM), decoded once at [`RunIds::read`] (finding 12): a byte no
/// tag is is [`TableError::Tag`], never read as another grain.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GrainTag {
    Toolchain = 0,
    Locked = 1,
    /// A workspace crate with no `CrateScope` read.
    WorkspaceNone = 2,
    Workspace = 3,
}

impl TryFrom<u8> for GrainTag {
    type Error = u8;

    fn try_from(byte: u8) -> Result<GrainTag, u8> {
        Ok(match byte {
            0 => GrainTag::Toolchain,
            1 => GrainTag::Locked,
            2 => GrainTag::WorkspaceNone,
            3 => GrainTag::Workspace,
            found => return Err(found),
        })
    }
}

impl GrainTag {
    fn of(grain: CrateGrain) -> GrainTag {
        match grain {
            CrateGrain::Toolchain => GrainTag::Toolchain,
            CrateGrain::Locked(_) => GrainTag::Locked,
            CrateGrain::Workspace(None) => GrainTag::WorkspaceNone,
            CrateGrain::Workspace(Some(_)) => GrainTag::Workspace,
        }
    }
}

/// A body row's verdict tag (the FORM), decoded once on shard mount with the fields it takes
/// into a [`Checked`] (finding 12).
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VerdictTag {
    Clean = 0,
    Errors = 1,
    Incomplete = 2,
    NoRecord = 3,
    NotToday = 4,
    NoValue = 5,
    Cells = 6,
    /// Version 3+: types whole, borrows not checked (D151).
    Typed = 7,
}

impl VerdictTag {
    fn wire_byte(self) -> u8 {
        match self {
            Self::Clean => 0,
            Self::Errors => 1,
            Self::Incomplete => 2,
            Self::NoRecord => 3,
            Self::NotToday => 4,
            Self::NoValue => 5,
            Self::Cells => 6,
            Self::Typed => 7,
        }
    }
}

impl TryFrom<u8> for VerdictTag {
    type Error = u8;

    fn try_from(byte: u8) -> Result<VerdictTag, u8> {
        Ok(match byte {
            0 => VerdictTag::Clean,
            1 => VerdictTag::Errors,
            2 => VerdictTag::Incomplete,
            3 => VerdictTag::NoRecord,
            4 => VerdictTag::NotToday,
            5 => VerdictTag::NoValue,
            6 => VerdictTag::Cells,
            7 => VerdictTag::Typed,
            found => return Err(found),
        })
    }
}

/// Why bytes are not a body id table or radix shard of this form (rule 19: each says where).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TableError {
    /// Fewer bytes than the header.
    Short { len: usize },
    /// Not `BZRM` (manifest) or `BZRC` (shard).
    Magic,
    /// Another form's table or shard: made again by the next walk, never read.
    Version { found: u32 },
    /// A count above [`MOST_ROWS`] or [`SHARD_COUNT`].
    TooMany { what: &'static str, count: u64 },
    /// The bytes are not exactly the header and the rows its counts say (truncated or padded).
    Size { expected: u64, found: usize },
    /// Header or directory bytes that must be zero are not.
    Padding,
    /// Rows of `what` not sorted and unique at row `at`.
    Unsorted { what: &'static str, at: usize },
    /// A crate row's grain tag or a body row's verdict tag no form writes.
    Tag { what: &'static str, at: usize, tag: u8 },
    /// A body row's `NotToday` name has a kind byte no kind is.
    NameKind { at: usize, byte: u8 },
    /// A body row's zero bytes (49..56) are not zero.
    BodyPadding { at: usize },
    /// A body row's check kind byte (48) is neither `BodyCheck` nor `Signature`.
    CheckKind { at: usize, byte: u8 },
    /// A body row's verdict is `Errors` with a count of none (finding 13: no form writes it).
    NoErrors { at: usize },
    /// An edge row's kind bytes name no kind, or its zero bytes are not zero.
    EdgeKind { at: usize },
    /// The table found under a toolchain's key was made under another toolchain.
    OtherToolchain,
    /// A `BZRM` manifest with external `BZRC` shards was passed to `RunIds::read` without a snapshot.
    ExternalShardsNeedSnapshot,
    /// A `BZRC` shard named by the manifest is absent from the store/snapshot.
    MissingShard { bucket: u8, key: Key },
    /// A `BZRC` shard's bytes failed BLAKE3 digest verification against its manifest `ShardDirRow::key`.
    ShardDigest { bucket: u8 },
    /// A `BZRC` shard's header does not match its manifest `ShardDirRow` (magic, version, bucket, counts).
    ShardHeader { bucket: u8, what: &'static str },
    /// A body or edge row inside shard `bucket` does not hash to `bucket`.
    ShardBucketMismatch { bucket: u8, at: usize },
    /// Reading a `BZRC` shard from the snapshot returned a store error.
    ShardSnapshotRead { bucket: u8 },
    ShardAlreadyPublished { bucket: u8 },
}

impl fmt::Display for TableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(blaze-cli run_ids.rs, BZRM v6 / BZRC v1)";
        match self {
            TableError::Short { len } => write!(f, "{len} bytes, fewer than the {HEADER}-byte header {rule}"),
            TableError::Magic => write!(f, "the bytes do not begin with `BZRM` {rule}"),
            TableError::Version { found } => write!(f, "a table of form {found}, not {TABLE_VERSION} {rule}"),
            TableError::TooMany { what, count } => write!(f, "{count} {what}, more than the limit a table may hold {rule}"),
            TableError::Size { expected, found } => write!(f, "{found} bytes where the header's counts say {expected} {rule}"),
            TableError::Padding => write!(f, "the header or directory zero bytes are not zero {rule}"),
            TableError::Unsorted { what, at } => write!(f, "the {what} are not sorted and unique at row {at} {rule}"),
            TableError::Tag { what, at, tag } => write!(f, "{what} {at} holds tag {tag}, which no form writes {rule}"),
            TableError::NameKind { at, byte } => write!(f, "body row {at} names a kind {byte}, which no kind is {rule}"),
            TableError::BodyPadding { at } => write!(f, "body row {at}'s zero bytes are not zero {rule}"),
            TableError::CheckKind { at, byte } => write!(f, "body row {at}'s check is of kind {byte}, neither a `BodyCheck` nor a head task's `Signature` {rule}"),
            TableError::NoErrors { at } => write!(f, "body row {at} is an errors verdict with no error {rule}"),
            TableError::EdgeKind { at } => write!(f, "edge {at} names a kind no kind is, or its zero bytes are not zero {rule}"),
            TableError::OtherToolchain => write!(f, "the table under this toolchain's key was made under another toolchain {rule}"),
            TableError::ExternalShardsNeedSnapshot => write!(f, "external BZRM manifest has shards that require a StoreSnapshot (`read_with_snapshot`) {rule}"),
            TableError::MissingShard { bucket, key } => write!(f, "radix shard {bucket} (key {key}) is missing from the store {rule}"),
            TableError::ShardDigest { bucket } => write!(f, "radix shard {bucket} failed BLAKE3 digest verification {rule}"),
            TableError::ShardHeader { bucket, what } => write!(f, "radix shard {bucket} header mismatch: {what} {rule}"),
            TableError::ShardBucketMismatch { bucket, at } => write!(f, "radix shard {bucket} row {at} does not hash to bucket {bucket} {rule}"),
            TableError::ShardSnapshotRead { bucket } => write!(f, "radix shard {bucket} could not be read from the store snapshot {rule}"),
            TableError::ShardAlreadyPublished { bucket } => write!(f, "fresh slot for radix shard {bucket} was already occupied {rule}"),
        }
    }
}

/// The store key of the `BZRM` v6 manifest of the request whose certificate is `cert`: the
/// certificate covers the tool, the command and every input's digest, and the toolchain and
/// [`TABLE_KINDS`]' tools are folded in (excluding `Lint`/`Native`/`Code`/`Test`; rule 21).
pub(crate) fn table_key(cert: Key, toolchain: ToolchainId, tools: &[Tool; blaze_drive::key::KINDS]) -> Key {
    let mut h = Hasher::new(TABLE_KEY_DOMAIN);
    h.id(&cert.0).update(&toolchain.0);
    for kind in TABLE_KINDS {
        h.id(&tools[kind.index()].0);
    }
    Key(h.finish())
}

fn field<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], TableError> {
    let short = TableError::Short { len: bytes.len() };
    let end = at.checked_add(N).ok_or(short)?;
    bytes.get(at..end).ok_or(short)?.try_into().map_err(|_| short)
}

fn put_crate_row<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, row: &CrateRow) {
    out.extend_from_slice(&row.prefix);
    out.extend_from_slice(&row.key.0.0);
    let read = match row.grain {
        CrateGrain::Toolchain | CrateGrain::Workspace(None) => None,
        CrateGrain::Locked(read) | CrateGrain::Workspace(Some(read)) => Some(read),
    };
    out.push(match GrainTag::of(row.grain) {
        GrainTag::Toolchain => 0,
        GrainTag::Locked => 1,
        GrainTag::WorkspaceNone => 2,
        GrainTag::Workspace => 3,
    });
    out.extend_from_slice(&[0; 7]);
    let read = read.unwrap_or(Read { fact: [0; 32], digest: [0; 32] });
    out.extend_from_slice(&read.fact);
    out.extend_from_slice(&read.digest);
}

fn crate_row(b: &[u8], tag: GrainTag) -> Result<CrateRow, TableError> {
    let prefix = field(b, 0)?;
    let key = CrateItemKey(ContentId(field(b, 8)?));
    let read = Read { fact: field(b, 48)?, digest: field(b, 80)? };
    let grain = match tag {
        GrainTag::Toolchain => CrateGrain::Toolchain,
        GrainTag::Locked => CrateGrain::Locked(read),
        GrainTag::Workspace => CrateGrain::Workspace(Some(read)),
        GrainTag::WorkspaceNone => CrateGrain::Workspace(None),
    };
    Ok(CrateRow { prefix, key, grain })
}

fn put_body_row<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, row: &BodyRow) {
    out.extend_from_slice(&row.item.0.to_be_bytes());
    out.extend_from_slice(&row.key.0);
    out.push(row.check.kind.wire_byte());
    out.extend_from_slice(&[0; 7]);
    let (tag, name, rule, errors) = match row.checked {
        Checked::Clean => (VerdictTag::Clean, None, 0, 0),
        Checked::Errors { errors, first } => (VerdictTag::Errors, None, first, errors.get()),
        Checked::Incomplete { rule } => (VerdictTag::Incomplete, None, rule, 0),
        Checked::Typed { rule } => (VerdictTag::Typed, None, rule, 0),
        Checked::Absent(Missing::NoRecord) => (VerdictTag::NoRecord, None, 0, 0),
        Checked::Absent(Missing::NotToday { name }) => (VerdictTag::NotToday, Some(name), 0, 0),
        Checked::Absent(Missing::NoValue) => (VerdictTag::NoValue, None, 0, 0),
        Checked::Absent(Missing::Cells) => (VerdictTag::Cells, None, 0, 0),
    };
    out.push(tag.wire_byte());
    out.push(name.map_or(0, |name| name.kind.wire_byte()));
    out.extend_from_slice(&rule.to_le_bytes());
    out.extend_from_slice(&errors.to_le_bytes());
    out.extend_from_slice(&name.map_or([0; 32], |name| name.subject.0));
    out.extend_from_slice(&row.check.subject.0);
    out.extend_from_slice(&row.text.0);
    out.extend_from_slice(&row.file.subject.0);
}

fn put_edge<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, edge: Edge) {
    let (parent, child) = edge.pair();
    out.push(parent.kind.wire_byte());
    out.push(child.kind.wire_byte());
    out.extend_from_slice(&[0; 6]);
    out.extend_from_slice(&parent.subject.0);
    out.extend_from_slice(&child.subject.0);
}

fn edge(b: &[u8], at: usize) -> Result<Edge, TableError> {
    if field::<6>(b, 2)? != [0; 6] {
        return Err(TableError::EdgeKind { at });
    }
    let [parent, child] = field::<2>(b, 0)?;
    let parent = Kind::from_u8(parent).ok_or(TableError::EdgeKind { at })?;
    let child = Kind::from_u8(child).ok_or(TableError::EdgeKind { at })?;
    Ok(Edge::of_pair((Name::new(parent, ContentId(field(b, 8)?)), Name::new(child, ContentId(field(b, 40)?)))))
}

fn body_item(b: &[u8]) -> Result<ItemKey, TableError> {
    Ok(ItemKey(u128::from_be_bytes(field(b, 0)?)))
}

fn verdict(b: &[u8], at: usize) -> Result<Checked, TableError> {
    let [tag, kind] = field::<2>(b, 56)?;
    let rule = u16::from_le_bytes(field(b, 58)?);
    let errors = u32::from_le_bytes(field(b, 60)?);
    let tag = VerdictTag::try_from(tag).map_err(|tag| TableError::Tag { what: "body row", at, tag })?;
    Ok(match tag {
        VerdictTag::Clean => Checked::Clean,
        VerdictTag::Errors => Checked::Errors { errors: NonZeroU32::new(errors).ok_or(TableError::NoErrors { at })?, first: rule },
        VerdictTag::Incomplete => Checked::Incomplete { rule },
        VerdictTag::Typed => Checked::Typed { rule },
        VerdictTag::NoRecord => Checked::Absent(Missing::NoRecord),
        VerdictTag::NotToday => {
            let kind = Kind::from_u8(kind).ok_or(TableError::NameKind { at, byte: kind })?;
            Checked::Absent(Missing::NotToday { name: Name::new(kind, ContentId(field(b, 64)?)) })
        }
        VerdictTag::NoValue => Checked::Absent(Missing::NoValue),
        VerdictTag::Cells => Checked::Absent(Missing::Cells),
    })
}

fn decode_body(b: &[u8], at: usize) -> Result<BodyRow, TableError> {
    Ok(BodyRow {
        item: body_item(b)?,
        key: ContentId(field(b, 16)?),
        checked: verdict(b, at)?,
        check: row_check(b, at)?,
        text: ContentId(field(b, 128)?),
        file: Name::new(Kind::FileItems, ContentId(field(b, 160)?)),
    })
}

#[cfg(test)]
fn body_row_verified(b: &[u8]) -> BodyRow {
    decode_body(b, 0).expect("verified body row")
}

fn check_kind(byte: u8) -> Option<Kind> {
    Kind::from_u8(byte).filter(|kind| matches!(kind, Kind::BodyCheck | Kind::Signature))
}

fn row_check(b: &[u8], at: usize) -> Result<Name, TableError> {
    let [byte] = field::<1>(b, 48)?;
    let kind = check_kind(byte).ok_or(TableError::CheckKind { at, byte })?;
    Ok(Name::new(kind, ContentId(field(b, 96)?)))
}

/// Zero-copy, proof-carrying handle to a verified `BZRC` v1 radix shard (Rule 74).
/// Verified ONCE on lazy mount via [`verify_shard`] and published lock-free into
/// [`bstd::sync::PublishOnce`]; holds zero heap allocations (`Copy + Send + Sync`).
#[derive(Clone, Copy)]
struct VerifiedShard<'a> {
    bucket: u8,
    raw: &'a [u8],
    bodies: &'a [u8],
    edges: &'a [u8],
}

/// Verifies `raw` as a canonical `BZRC` v1 radix shard matching `dir` ONCE (Rule 74):
/// exact byte length, BLAKE3 digest against `dir.key`, magic `BZRC`, version `1`, `bucket`,
/// `body_count`, `edge_count`, zero reserved bytes, strictly ascending `BODY_ROW`s (every item
/// hashing to `bucket`, valid verdicts/check-kinds/padding), and strictly ascending `EDGE`s
/// (every parent hashing to `bucket`, valid kinds/padding). Allocates ZERO bytes!
fn verify_shard<'a>(raw: &'a [u8], dir: &ShardDirRow) -> Result<VerifiedShard<'a>, TableError> {
    let bucket = dir.bucket;
    if raw.len() != idx(dir.byte_len) {
        return Err(TableError::Size { expected: u64::from(dir.byte_len), found: raw.len() });
    }
    if raw.len() < SHARD_HEADER {
        return Err(TableError::Short { len: raw.len() });
    }
    if ContentId::of(SHARD_KEY_DOMAIN, raw) != dir.key.0 {
        return Err(TableError::ShardDigest { bucket });
    }
    if raw[0..4] != SHARD_MAGIC {
        return Err(TableError::ShardHeader { bucket, what: "magic is not BZRC" });
    }
    let version = u32::from_le_bytes(field(raw, 4)?);
    if version != SHARD_VERSION {
        return Err(TableError::Version { found: version });
    }
    if raw[8] != bucket {
        return Err(TableError::ShardHeader { bucket, what: "bucket byte does not match directory" });
    }
    if raw[9..12] != [0u8; 3] || u32::from_le_bytes(field(raw, 20)?) != 0 {
        return Err(TableError::Padding);
    }
    let body_count = u32::from_le_bytes(field(raw, 12)?);
    let edge_count = u32::from_le_bytes(field(raw, 16)?);
    if body_count != dir.body_count || edge_count != dir.edge_count {
        return Err(TableError::ShardHeader { bucket, what: "counts do not match directory" });
    }
    let bodies_len = u64::from(body_count) * BODY_ROW.widen_to::<u64>();
    let expected = SHARD_HEADER.widen_to::<u64>() + bodies_len + u64::from(edge_count) * EDGE.widen_to::<u64>();
    if expected != raw.len().widen_to::<u64>() {
        return Err(TableError::Size { expected, found: raw.len() });
    }
    let bodies_end = usize::try_from(SHARD_HEADER.widen_to::<u64>() + bodies_len)
        .map_err(|_| TableError::Size { expected, found: raw.len() })?;
    let bodies = &raw[SHARD_HEADER..bodies_end];
    let edges = &raw[bodies_end..];

    let mut prev_item: Option<ItemKey> = None;
    for (i, row) in bodies.chunks_exact(BODY_ROW).enumerate() {
        let _ = verdict(row, i)?;
        let item = body_item(row)?;
        if body_bucket(item) != bucket {
            return Err(TableError::ShardBucketMismatch { bucket, at: i });
        }
        if let Some(prev) = prev_item {
            if prev >= item {
                return Err(TableError::Unsorted { what: "body rows", at: i });
            }
        }
        prev_item = Some(item);
        if check_kind(row[48]).is_none() {
            return Err(TableError::CheckKind { at: i, byte: row[48] });
        }
        if row[49..56] != [0; 7] {
            return Err(TableError::BodyPadding { at: i });
        }
    }
    let mut prev_edge: Option<Edge> = None;
    for (i, row) in edges.chunks_exact(EDGE).enumerate() {
        let e = edge(row, i)?;
        if edge_bucket(e.parent()) != bucket {
            return Err(TableError::ShardBucketMismatch { bucket, at: i });
        }
        if let Some(prev) = prev_edge {
            if prev >= e {
                return Err(TableError::Unsorted { what: "edges", at: i });
            }
        }
        prev_edge = Some(e);
    }

    Ok(VerifiedShard { bucket, raw, bodies, edges })
}

/// Use the manifest reader's count bound for new tables and incremental merges.
fn table_count(count: u64, what: &'static str) -> Result<u32, TableError> {
    if count > u64::from(MOST_ROWS) {
        return Err(TableError::TooMany { what, count });
    }
    u32::try_from(count).map_err(|_| TableError::TooMany { what, count })
}

/// Encodes one canonical `BZRC` v1 shard into `alloc` and returns `(ShardDirRow, raw_bytes)`.
fn encode_shard_bytes<A: core::alloc::Allocator>(
    bucket: u8,
    bodies: &[BodyRow],
    edges: &[Edge],
    page_mask: [u64; 8],
    alloc: A,
) -> Result<(ShardDirRow, Vec<u8, A>), TableError> {
    let body_count = table_count(bodies.len().widen_to::<u64>(), "body rows")?;
    let edge_count = table_count(edges.len().widen_to::<u64>(), "edges")?;
    let total = SHARD_HEADER.widen_to::<u64>() + u64::from(body_count) * BODY_ROW.widen_to::<u64>() + u64::from(edge_count) * EDGE.widen_to::<u64>();
    let byte_len = u32::try_from(total).map_err(|_| TableError::ShardHeader { bucket, what: "byte length exceeds u32" })?;
    let total = usize::try_from(byte_len).map_err(|_| TableError::ShardHeader { bucket, what: "byte length exceeds usize" })?;
    if isize::try_from(total).is_err() {
        return Err(TableError::ShardHeader { bucket, what: "byte length exceeds allocation limit" });
    }
    let mut buf: Vec<u8, A> = Vec::with_capacity_in(total, alloc);
    buf.extend_from_slice(&SHARD_MAGIC);
    buf.extend_from_slice(&SHARD_VERSION.to_le_bytes());
    buf.push(bucket);
    buf.extend_from_slice(&[0u8; 3]);
    buf.extend_from_slice(&body_count.to_le_bytes());
    buf.extend_from_slice(&edge_count.to_le_bytes());
    buf.extend_from_slice(&0u32.to_le_bytes());
    for row in bodies {
        put_body_row(&mut buf, row);
    }
    for &e in edges {
        put_edge(&mut buf, e);
    }
    let key = Key(ContentId::of(SHARD_KEY_DOMAIN, buf.as_slice()));
    let dir = ShardDirRow {
        bucket,
        body_count,
        edge_count,
        byte_len,
        key,
        page_mask,
    };
    Ok((dir, buf))
}

/// Encodes one canonical `BZRC` v1 shard into `bump` and returns `(ShardDirRow, VerifiedShard)`.
fn encode_shard_in<'a>(
    bucket: u8,
    bodies: &[BodyRow],
    edges: &[Edge],
    page_mask: [u64; 8],
    bump: Bump<'a>,
) -> Result<(ShardDirRow, VerifiedShard<'a>), TableError> {
    let (dir, buf) = encode_shard_bytes(bucket, bodies, edges, page_mask, bump)?;
    let raw: &'a [u8] = buf.into_bump_slice();
    let bodies_end = SHARD_HEADER + bodies.len() * BODY_ROW;
    let verified = VerifiedShard {
        bucket,
        raw,
        bodies: raw.get(SHARD_HEADER..bodies_end).ok_or(TableError::Short { len: raw.len() })?,
        edges: raw.get(bodies_end..).ok_or(TableError::Short { len: raw.len() })?,
    };
    Ok((dir, verified))
}

/// Backing store for lazily mounting `BZRC` v1 radix shards.
#[derive(Clone, Copy)]
enum ShardSource<'a> {
    /// Pre-supplied raw shard slices indexed by directory slot (`0..dir.len()`).
    InMemory(&'a [&'a [u8]]),
    /// Lazy zero-copy mount directly from a committed [`crate::store::StoreSnapshot`].
    Snapshot(&'a crate::store::StoreSnapshot),
    /// Empty / manifest-only (0 shards).
    Empty,
}

/// Lock-free lazy shard table shared by [`RunIds<'a>`] and [`IdsLookup<'a>`] (`Send + Sync`).
/// Every non-empty radix bucket mounts ONCE via [`bstd::sync::PublishOnce`] on first access.
struct ShardTable<'a> {
    dir: &'a [ShardDirRow],
    bucket_to_slot: [u16; SHARD_COUNT],
    slots: &'a [bstd::sync::PublishOnce<Result<VerifiedShard<'a>, TableError>>],
    source: ShardSource<'a>,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<ShardTable<'static>>();
};

static EMPTY_SHARD_TABLE: ShardTable<'static> = ShardTable {
    dir: &[],
    bucket_to_slot: [u16::MAX; SHARD_COUNT],
    slots: &[],
    source: ShardSource::Empty,
};

impl<'a> ShardTable<'a> {
    const fn empty() -> Self {
        Self {
            dir: &[],
            bucket_to_slot: [u16::MAX; SHARD_COUNT],
            slots: &[],
            source: ShardSource::Empty,
        }
    }

    fn slot_index(&self, bucket: u8) -> Option<usize> {
        let idx = self.bucket_to_slot[usize::from(bucket)];
        (idx != u16::MAX).then_some(usize::from(idx))
    }

    fn dir_row(&self, bucket: u8) -> Option<&ShardDirRow> {
        self.dir.get(self.slot_index(bucket)?)
    }

    /// Lazily mounts and verifies radix bucket `bucket` ONCE via `PublishOnce` (lock-free).
    /// Returns `Ok(None)` when `bucket` is empty (omitted from manifest).
    fn mount_bucket(&self, bucket: u8) -> Result<Option<VerifiedShard<'a>>, TableError> {
        let Some(slot_idx) = self.slot_index(bucket) else {
            return Ok(None);
        };
        let slot = self.slots.get(slot_idx).ok_or(TableError::Size { expected: slot_idx.widen_to::<u64>() + 1, found: self.slots.len() })?;
        if let Some(&res) = slot.get() {
            return res.map(Some);
        }
        let dir = self.dir.get(slot_idx).ok_or(TableError::Size { expected: slot_idx.widen_to::<u64>() + 1, found: self.dir.len() })?;
        let mounted: Result<VerifiedShard<'a>, TableError> = match self.source {
            ShardSource::InMemory(slices) => match slices.get(slot_idx).copied() {
                Some(raw) => verify_shard(raw, dir),
                None => Err(TableError::MissingShard { bucket: dir.bucket, key: dir.key }),
            },
            ShardSource::Snapshot(snap) => match snap.get(dir.key) {
                Ok(Some(raw)) => verify_shard(raw, dir),
                Ok(None) => Err(TableError::MissingShard { bucket: dir.bucket, key: dir.key }),
                Err(why) => {
                    bstd::error::ignored(why, Ignore::ShardSnapshotRead);
                    Err(TableError::ShardSnapshotRead { bucket: dir.bucket })
                }
            },
            ShardSource::Empty => Err(TableError::ExternalShardsNeedSnapshot),
        };
        // Race-safe lock-free publish: if another thread won, read its published result.
        match slot.set(mounted) {
            Ok(()) => mounted.map(Some),
            // A writer may still be publishing. Our verified result remains valid then.
            Err(local) => slot.get().copied().unwrap_or(local).map(Some),
        }
    }

    fn mount_slot(&self, slot_idx: usize) -> Result<VerifiedShard<'a>, TableError> {
        let dir = self.dir.get(slot_idx).ok_or(TableError::Size { expected: slot_idx.widen_to::<u64>() + 1, found: self.dir.len() })?;
        match self.mount_bucket(dir.bucket)? {
            Some(v) => Ok(v),
            None => Err(TableError::MissingShard { bucket: dir.bucket, key: dir.key }),
        }
    }

    fn mounted_count(&self) -> usize {
        self.slots.iter().filter(|s| s.get().is_some()).count()
    }

    fn body_bytes_of(&self, item: ItemKey) -> Option<&'a [u8]> {
        let shard = lookup_row(self.mount_bucket(body_bucket(item)))??;
        let n = shard.bodies.len() / BODY_ROW;
        let at = search(n, |i| {
            let row = shard.bodies.get(i * BODY_ROW..(i + 1) * BODY_ROW)?;
            Some(lookup_row(body_item(row))?.cmp(&item))
        })?;
        shard.bodies.get(at * BODY_ROW..(at + 1) * BODY_ROW)
    }

    fn for_each_body_bytes(&self, mut f: impl FnMut(&'a [u8])) {
        for slot_idx in 0..self.dir.len() {
            if self.dir[slot_idx].body_count == 0 {
                continue;
            }
            if let Ok(shard) = self.mount_slot(slot_idx) {
                for row in shard.bodies.chunks_exact(BODY_ROW) {
                    f(row);
                }
            }
        }
    }

    fn for_each_edge(&self, mut f: impl FnMut(Edge)) {
        for slot_idx in 0..self.dir.len() {
            if self.dir[slot_idx].edge_count == 0 {
                continue;
            }
            if let Ok(shard) = self.mount_slot(slot_idx) {
                for (at, row) in shard.edges.chunks_exact(EDGE).enumerate() {
                    if let Some(entry) = lookup_row(edge(row, at)) {
                        f(entry);
                    }
                }
            }
        }
    }
}

/// Covariant `Send + Sync` lookup interface for [`ShardTable`] so [`RunIds<'a>`] and
/// [`IdsLookup<'a>`] stay covariant in `'a` despite `PublishOnce` interior mutability.
trait ShardLookup: Send + Sync {
    fn dir(&self) -> &[ShardDirRow];
    fn slot_index(&self, bucket: u8) -> Option<usize>;
    fn dir_row(&self, bucket: u8) -> Option<&ShardDirRow>;
    fn mount_bucket(&self, bucket: u8) -> Result<Option<VerifiedShard<'_>>, TableError>;
    fn mount_slot(&self, slot_idx: usize) -> Result<VerifiedShard<'_>, TableError>;
    fn mounted_count(&self) -> usize;
    fn body_bytes_of(&self, item: ItemKey) -> Option<&[u8]>;
    fn for_each_body_bytes(&self, f: &mut dyn FnMut(&[u8]));
    fn for_each_edge(&self, f: &mut dyn FnMut(Edge));
}

impl ShardLookup for ShardTable<'_> {
    fn dir(&self) -> &[ShardDirRow] {
        self.dir
    }

    fn slot_index(&self, bucket: u8) -> Option<usize> {
        ShardTable::slot_index(self, bucket)
    }

    fn dir_row(&self, bucket: u8) -> Option<&ShardDirRow> {
        ShardTable::dir_row(self, bucket)
    }

    fn mount_bucket(&self, bucket: u8) -> Result<Option<VerifiedShard<'_>>, TableError> {
        ShardTable::mount_bucket(self, bucket)
    }

    fn mount_slot(&self, slot_idx: usize) -> Result<VerifiedShard<'_>, TableError> {
        ShardTable::mount_slot(self, slot_idx)
    }

    fn mounted_count(&self) -> usize {
        ShardTable::mounted_count(self)
    }

    fn body_bytes_of(&self, item: ItemKey) -> Option<&[u8]> {
        ShardTable::body_bytes_of(self, item)
    }

    fn for_each_body_bytes(&self, f: &mut dyn FnMut(&[u8])) {
        ShardTable::for_each_body_bytes(self, |row| f(row));
    }

    fn for_each_edge(&self, f: &mut dyn FnMut(Edge)) {
        ShardTable::for_each_edge(self, |edge| f(edge));
    }
}

/// Read-only `Send + Sync` projection of [`RunIds`] holding only the immutable manifest tables
/// and lazy lock-free [`ShardTable`] needed by off-thread code workers (`engine_body_record.rs`
/// `SnapshotTyped`) without touching single-threaded `OnceCell` proof slots.
#[derive(Clone, Copy)]
pub(crate) struct IdsLookup<'a> {
    toolchain: ToolchainId,
    toolchain_read: Read,
    producers: ContentId,
    crates: &'a [u8],
    grains: &'a [GrainTag],
    crate_digests: &'a [CrateDigestRow],
    shards: &'a (dyn ShardLookup + 'a),
    today: &'a [Read],
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    fn assert_covariant<'long: 'short, 'short>(
        r: RunIds<'long>,
        rr: ReadableRunIds<'long>,
        l: IdsLookup<'long>,
    ) -> (RunIds<'short>, ReadableRunIds<'short>, IdsLookup<'short>) {
        (r, rr, l)
    }
    assert_send_sync::<IdsLookup<'static>>();
    let _ = assert_covariant;
};

impl IdsLookup<'_> {
    fn crate_of(&self, item: ItemKey) -> Option<CrateRow> {
        if is_synthetic_item_key(item) {
            return None;
        }
        let prefix = prefix_of(item);
        let n = self.crates.len() / CRATE_ROW;
        let at = search(n, |i| Some(self.crates.get(i * CRATE_ROW..i * CRATE_ROW + 8)?.cmp(&prefix[..])))?;
        let slice = self.crates.get(at * CRATE_ROW..(at + 1) * CRATE_ROW)?;
        lookup_row(crate_row(slice, *self.grains.get(at)?))
    }

    fn today_row(&self, fact: &[u8; 32]) -> Option<&Read> {
        self.today.binary_search_by_key(fact, |read| read.fact).ok().map(|at| &self.today[at])
    }

    /// O(log C) workspace crate bodies digest straight from the `BZRM` manifest (ZERO shard mount!).
    pub(crate) fn crate_bodies_digest(&self, prefix: [u8; 8]) -> Option<ContentId> {
        let at = self.crate_digests.binary_search_by_key(&prefix, |r| r.prefix).ok()?;
        Some(self.crate_digests[at].digest())
    }

    /// The grain `item`'s body is keyed at; `None`: its key's prefix is of no crate of the list.
    pub(crate) fn grain(&self, item: ItemKey) -> Option<Grain> {
        Some(match self.crate_of(item)?.grain {
            CrateGrain::Toolchain => Grain::Toolchain,
            CrateGrain::Locked(_) => Grain::Dependency,
            CrateGrain::Workspace(_) => Grain::Workspace,
        })
    }

    /// Deterministic, input-complete CAS key (rule 21) and root [`CodeClass`] for a non-local
    /// `Toolchain` or `Dependency` (`Locked`) body's persisted `Checked` record.
    pub(crate) fn dep_typed_key(&self, item: ItemKey) -> Option<(Key, CodeClass)> {
        if blaze_ladder::front2::program::lazy::typed::is_local(item) {
            return None;
        }
        let row = self.crate_of(item)?;
        let (grain_tag, digest, class) = match row.grain {
            CrateGrain::Toolchain => (0u8, self.toolchain_read.digest, CodeClass::Toolchain),
            CrateGrain::Locked(read) => {
                let today = self.today_row(&read.fact)?;
                (1u8, today.digest, CodeClass::Program)
            }
            CrateGrain::Workspace(_) => return None,
        };
        let mut h = Hasher::new(DEP_TYPED_DOMAIN);
        h.update(&blaze_typeck::checked_record::CHECKED_RECORD_MAGIC)
            .id(&self.producers)
            .update(&self.toolchain.0)
            .id(&row.key.0)
            .update(&[grain_tag])
            .update(&digest)
            .update(&item.0.to_be_bytes());
        Some((Key(h.finish()), class))
    }

    /// Deterministic, input-complete CAS key (rule 21) and root [`CodeClass`] for a non-local
    /// Producer-keyed Stage A BZAIR01 record for a dependency or toolchain body.
    pub(crate) fn dep_body_ir_key(&self, item: ItemKey) -> Option<(blaze_cas::Key, CodeClass)> {
        if blaze_ladder::front2::program::lazy::typed::is_local(item) {
            return None;
        }
        let row = self.crate_of(item)?;
        let (grain_tag, digest, class) = match row.grain {
            CrateGrain::Toolchain => (0u8, self.toolchain_read.digest, CodeClass::Toolchain),
            CrateGrain::Locked(read) => {
                let today = self.today_row(&read.fact)?;
                (1u8, today.digest, CodeClass::Program)
            }
            CrateGrain::Workspace(_) => return None,
        };
        let mut h = Hasher::new(DEP_BODY_IR_DOMAIN);
        h.update(&blaze_typeck::typed_body::BZAIR_MAGIC)
            .update(&blaze_typeck::typed_body::BZAIR_VERSION.to_le_bytes())
            .id(&self.producers)
            .update(&self.toolchain.0)
            .id(&row.key.0)
            .update(&[grain_tag])
            .update(&digest)
            .update(&item.0.to_be_bytes());
        Some((blaze_cas::Key(h.finish()), class))
    }

    /// The `BodyCheck` (or `Signature`) task of the workspace body `item`'s row; `None`: no row.
    /// Lazily mounts ONLY bucket `body_bucket(item)` via `PublishOnce`.
    pub(crate) fn check_of(&self, item: ItemKey) -> Option<Name> {
        let row = self.shards.body_bytes_of(item)?;
        lookup_row(row_check(row, 0))
    }
}

/// The command's body ids for `blaze run` (the module doc).
///
/// Sharded `BZRM` v6 manifest + `BZRC` v1 bounded 256-way `ItemKey`-radix shards:
/// - Manifest holds crate rows, per-workspace-crate additive multiset digest rows (`CrateDigestRow`,
///   for O(log C) zero-shard-mount `crate_bodies_digest`), the non-empty shard directory
///   (`ShardDirRow` with 512-bit `page_mask` Bloom), and today's crate-fact table.
/// - Workspace body rows (`BODY_ROW`) and walked-tree edges (`EDGE`) live in external `BZRC` v1
///   shards partitioned by `body_bucket(item)` / `edge_bucket(parent)` (NEVER 1 shard per crate:
///   a 500k-LOC crate splits evenly across all 256 shards while 500 tiny crates pack into the same
///   bounded buckets).
/// - Each shard mounts lazily and lock-free via [`bstd::sync::PublishOnce`], verified ONCE on
///   mount (Rule 74).
///
/// `Copy`: every field is a borrow of the manifest/shard-table (or fixed words), so a copy is a
/// second view of the same table, never a copy of a row (Rule 11).
#[derive(Clone, Copy)]
pub(crate) struct RunIds<'a> {
    toolchain: ToolchainId,
    /// The toolchain fact with today's digest, the toolchain's id.
    toolchain_read: Read,
    /// The check's producers (`CHECK_KINDS`' tools), in every toolchain and locked body key.
    producers: ContentId,
    /// `page_bits` used to build `ShardDirRow::page_mask` (0 when built without page_bits).
    page_bits: u8,
    /// True when any in-scope locked/`CheckoutDep` crate depends directly or transitively on a
    /// checkout crate (`Place::Checkout` or `Place::CheckoutDep`), disabling `reuse_locked` on
    /// subsequent delta builds even when `UnitGraph` is unchanged (O(1) sound invalidation with
    /// zero `each_dep` walks on the normal reuse fast path).
    locked_reads_checkout: bool,
    /// Sum of `body_count` across all shards in `self.shards.dir`.
    total_bodies: u32,
    /// Sum of `edge_count` across all shards in `self.shards.dir`.
    total_edges: u32,
    /// CRATE_ROW-wide rows, sorted by prefix, one each.
    crates: &'a [u8],
    /// Each crate row's grain, decoded once ([`RunIds::read`], finding 12): row `i`'s is `grains[i]`.
    grains: &'a [GrainTag],
    /// Per-workspace-crate additive multiset digest rows, sorted by prefix (O(log C) zero-mount).
    crate_digests: &'a [CrateDigestRow],
    /// Canonical encoded bytes of `crate_digests` (48 bytes per row, sorted by prefix).
    crate_digest_bytes: &'a [u8],
    /// Lazy lock-free 256-way radix shard table (`PublishOnce` over `StoreSnapshot` or in-memory).
    shards: &'a (dyn ShardLookup + 'a),
    /// 256-bit mask of radix buckets dirty relative to `previous`: `put` writes ONLY dirty shards.
    dirty_mask: [u64; 4],
    /// Every crate fact's digest today, sorted by fact, one each.
    today: &'a [Read],
    /// On-demand proof cache per distinct check, allocated lazily in `bump` (0 hashes at build/read).
    slots: &'a (dyn ProofSlotLookup + 'a),
    /// Where the proofs are read from; `None` until [`RunIds::reading`] (then a proof is
    /// [`Unread::NoSource`], never a guess).
    from: Option<ReadsFrom<'a>>,
}

/// Zero-cost proof that a [`RunIds`] table has been attached to a [`ReadsFrom`] proof source and
/// settled via [`RunIds::reading`] (Rules 73, 74): workspace proof lookups are guaranteed to have
/// a proof source attached.
#[derive(Clone, Copy)]
pub(crate) struct ReadableRunIds<'a>(RunIds<'a>);

impl<'a> ReadableRunIds<'a> {
    /// Unwraps the inner [`RunIds`] view.
    pub(crate) fn as_run_ids(self) -> RunIds<'a> {
        self.0
    }
}

impl<'a> core::ops::Deref for ReadableRunIds<'a> {
    type Target = RunIds<'a>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl BodyIds for ReadableRunIds<'_> {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        self.0.body_check(item)
    }

    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        self.0.today(fact)
    }

    fn crate_fact(&self, item: ItemKey) -> Option<Read> {
        self.0.crate_fact(item)
    }

    fn class(&self, item: ItemKey) -> CodeClass {
        self.0.class(item)
    }
}

#[inline]
fn set_bucket_bit(mask: &mut [u64; 4], bucket: u8) {
    let idx = usize::from(bucket);
    mask[idx / 64] |= 1u64 << (idx % 64);
}

#[inline]
fn bucket_bit_set(mask: [u64; 4], bucket: u8) -> bool {
    let idx = usize::from(bucket);
    (mask[idx / 64] & (1u64 << (idx % 64))) != 0
}

fn all_present_mask(dir: &[ShardDirRow]) -> [u64; 4] {
    let mut mask = [0u64; 4];
    for row in dir {
        set_bucket_bit(&mut mask, row.bucket);
    }
    mask
}

/// Allocates a [`ShardTable<'a>`] in `bump` with pre-verified shards already published into their
/// [`bstd::sync::PublishOnce`] slots.
fn build_in_memory_shard_table<'a>(
    dir: &'a [ShardDirRow],
    verified: &[VerifiedShard<'a>],
    bump: Bump<'a>,
) -> Result<&'a ShardTable<'a>, TableError> {
    if dir.is_empty() {
        return Ok(bump.alloc_val(ShardTable::empty()));
    }
    let mut bucket_to_slot = [u16::MAX; SHARD_COUNT];
    let mut raw_slices: Vec<&'a [u8], Bump<'a>> = Vec::with_capacity_in(dir.len(), bump);
    let mut slots: Vec<bstd::sync::PublishOnce<Result<VerifiedShard<'a>, TableError>>, Bump<'a>> =
        Vec::with_capacity_in(dir.len(), bump);
    for (slot_idx, (d, &v)) in (0u16..).zip(dir.iter().zip(verified.iter())) {
        bucket_to_slot[usize::from(d.bucket)] = slot_idx;
        raw_slices.push(v.raw);
        let cell = bstd::sync::PublishOnce::new();
        if cell.set(Ok(v)).is_err() {
            return Err(TableError::ShardAlreadyPublished { bucket: d.bucket });
        }
        slots.push(cell);
    }
    Ok(bump.alloc_val(ShardTable {
        dir,
        bucket_to_slot,
        slots: slots.into_bump_slice(),
        source: ShardSource::InMemory(raw_slices.into_bump_slice()),
    }))
}

/// Computes the deterministic 512-bit Bloom `page_mask` for a shard's bodies and edges.
fn compute_shard_page_mask(bodies: &[BodyRow], edges: &[Edge], page_bits: u8) -> [u64; 8] {
    if page_bits == 0 {
        return [u64::MAX; 8];
    }
    let mut mask = [0u64; 8];
    for row in bodies {
        mark_page_bit(&mut mask, row.check, page_bits);
        mark_page_bit(&mut mask, row.file, page_bits);
    }
    for &e in edges {
        mark_page_bit(&mut mask, e.parent(), page_bits);
        if let Edge::Part { child, .. } = e {
            mark_page_bit(&mut mask, child, page_bits);
        }
    }
    mask
}

/// Encodes `CrateDigestRow`s into their canonical 48-byte-per-row byte slice in `bump`.
fn encode_crate_digests_in<'a>(rows: &[CrateDigestRow], bump: Bump<'a>) -> &'a [u8] {
    let mut out: Vec<u8, Bump<'a>> = Vec::with_capacity_in(rows.len() * CRATE_DIGEST_ROW, bump);
    for row in rows {
        row.put_into(|bytes| out.extend_from_slice(bytes));
    }
    out.into_bump_slice()
}

/// Partition sorted `bodies` and sorted `edges` into non-empty `BZRC` v1 radix buckets, compute
/// `CrateDigestRow`s and `dirty_mask` relative to `previous`, and allocate the `ShardTable` in `bump`.
///
/// When `cx.workers() > 1` and multiple non-empty buckets exist, sorts, page-mask hashes, encodes,
/// BLAKE3-keys, and folds per-crate additive multiset digest terms across buckets in parallel via
/// `bstd::par`, then merges deterministically in bucket order `0..SHARD_COUNT` (Rule 25).
fn partition_into_shards<'a>(
    cx: &Cx,
    crate_rows: &[CrateRow],
    bodies: &[BodyRow],
    edges: &[Edge],
    page_bits: u8,
    previous: Option<&RunIds<'_>>,
    bump: Bump<'a>,
) -> Result<(&'a [CrateDigestRow], &'a [u8], &'a ShardTable<'a>, [u64; 4]), SyncWalkError> {
    const PAR_ALLOC: blaze_mem::Kept = blaze_mem::Kept(blaze_mem::Tag::Store);
    let alloc = bump.alloc();
    // Initialize one CrateDigestRow per workspace crate, sorted by prefix (same order as `crate_rows`).
    let mut crate_digests: Vec<CrateDigestRow, Bump<'a>> = Vec::new_in(bump);
    for row in crate_rows {
        if matches!(row.grain, CrateGrain::Workspace(_)) {
            crate_digests.push(CrateDigestRow { prefix: row.prefix, body_count: 0, acc: [0; 4] });
        }
    }

    // Count items per bucket in a single pass so each bucket vector allocates exact capacity.
    let mut body_counts = [0usize; SHARD_COUNT];
    for row in bodies {
        body_counts[usize::from(body_bucket(row.item))] += 1;
    }
    let mut edge_counts = [0usize; SHARD_COUNT];
    for &e in edges {
        edge_counts[usize::from(edge_bucket(e.parent()))] += 1;
    }
    let non_empty = (0..SHARD_COUNT).filter(|&b| body_counts[b] > 0 || edge_counts[b] > 0).count();
    let workers = NonZeroU32::new(cx.workers()).unwrap_or(NonZeroU32::MIN);

    let mut dir: Vec<ShardDirRow, Bump<'a>> = Vec::with_capacity_in(non_empty, bump);
    let mut verified: Scratch<'a, VerifiedShard<'a>> = with alloc = alloc { Scratch::with_capacity(non_empty) };
    let mut dirty_mask = [0u64; 4];

    if workers.get() > 1 && non_empty > 1 {
        struct BucketWork {
            bucket: u8,
            bodies: Vec<BodyRow, blaze_mem::Kept>,
            edges: Vec<Edge, blaze_mem::Kept>,
            dir: ShardDirRow,
            raw: Vec<u8, blaze_mem::Kept>,
            digest_terms: Vec<(usize, u32, [u64; 4]), blaze_mem::Kept>,
        }

        let mut bucket_to_work = [u16::MAX; SHARD_COUNT];
        let mut work_items: Vec<BucketWork, blaze_mem::Kept> = Vec::with_capacity_in(non_empty, PAR_ALLOC);
        for (b, bucket) in (0..=u8::MAX).enumerate() {
            if body_counts[b] == 0 && edge_counts[b] == 0 {
                continue;
            }
            bucket_to_work[b] = u16::try_from(work_items.len()).map_err(|_| SyncWalkError::Table(TableError::TooMany {
                what: "shard work items", count: work_items.len().widen_to::<u64>(),
            }))?;
            work_items.push(BucketWork {
                bucket,
                bodies: Vec::with_capacity_in(body_counts[b], PAR_ALLOC),
                edges: Vec::with_capacity_in(edge_counts[b], PAR_ALLOC),
                dir: ShardDirRow {
                    bucket,
                    body_count: 0,
                    edge_count: 0,
                    byte_len: 0,
                    key: Key(ABSENT),
                    page_mask: [0; 8],
                },
                raw: Vec::new_in(PAR_ALLOC),
                digest_terms: Vec::new_in(PAR_ALLOC),
            });
        }
        for &row in bodies {
            let slot = usize::from(bucket_to_work[usize::from(body_bucket(row.item))]);
            work_items.as_mut_slice().get_mut(slot).ok_or(SyncWalkError::Table(TableError::Size {
                expected: slot.widen_to::<u64>() + 1, found: non_empty,
            }))?.bodies.push(row);
        }
        for &e in edges {
            let slot = usize::from(bucket_to_work[usize::from(edge_bucket(e.parent()))]);
            work_items.as_mut_slice().get_mut(slot).ok_or(SyncWalkError::Table(TableError::Size {
                expected: slot.widen_to::<u64>() + 1, found: non_empty,
            }))?.edges.push(e);
        }

        let mut crate_prefixes: Vec<[u8; 8], blaze_mem::Kept> = Vec::with_capacity_in(crate_digests.len(), PAR_ALLOC);
        for d in crate_digests.iter() {
            crate_prefixes.push(d.prefix);
        }
        let prefixes_slice = crate_prefixes.as_slice();
        let grain = bstd::par::balanced_grain(work_items.len(), workers, 1);

        bstd::par::try_for_each_mut_with(
            cx,
            workers,
            work_items.as_mut_slice(),
            grain,
            "run ids: parallel shard encode",
            bstd::mem::TASK_FRAME,
            || Ok::<(), SyncWalkError>(()),
            |_wcx, _base, slots, ()| {
                for slot in slots.iter_mut() {
                    slot.bodies.sort_unstable_by_key(|r| r.item);
                    slot.edges.sort_unstable();
                    slot.edges.dedup();
                    let mask = compute_shard_page_mask(slot.bodies.as_slice(), slot.edges.as_slice(), page_bits);
                    let (d, raw) = encode_shard_bytes(slot.bucket, slot.bodies.as_slice(), slot.edges.as_slice(), mask, PAR_ALLOC)
                        .map_err(SyncWalkError::Table)?;
                    let bodies_end = SHARD_HEADER + slot.bodies.len() * BODY_ROW;
                    // Bodies are sorted by `item` (whose high 8 bytes are crate prefix), so rows
                    // of one crate prefix are contiguous: one binary search per distinct crate.
                    let mut cur: Option<(usize, [u8; 8], u32, [u64; 4])> = None;
                    let encoded = raw.get(SHARD_HEADER..bodies_end)
                        .ok_or(SyncWalkError::Table(TableError::Short { len: raw.len() }))?;
                    for row_bytes in encoded.chunks_exact(BODY_ROW) {
                        let mut prefix = [0u8; 8];
                        prefix.copy_from_slice(&row_bytes[..8]);
                        let term = body_row_acc_term(row_bytes);
                        if let Some((_, cur_pref, ref mut count, ref mut acc)) = cur {
                            if cur_pref == prefix {
                                *count = count.wrapping_add(1);
                                for k in 0..4 {
                                    acc[k] = acc[k].wrapping_add(term[k]);
                                }
                                continue;
                            }
                        }
                        if let Some((at, _, count, acc)) = cur.take() {
                            slot.digest_terms.push((at, count, acc));
                        }
                        if let Ok(at) = prefixes_slice.binary_search(&prefix) {
                            cur = Some((at, prefix, 1, term));
                        }
                    }
                    if let Some((at, _, count, acc)) = cur {
                        slot.digest_terms.push((at, count, acc));
                    }
                    slot.dir = d;
                    slot.raw = raw;
                    slot.bodies = Vec::new_in(PAR_ALLOC);
                    slot.edges = Vec::new_in(PAR_ALLOC);
                }
                Ok(())
            },
        )?;

        for w in work_items.iter() {
            for &(at, count, acc) in w.digest_terms.iter() {
                let found = crate_digests.len();
                let digest = crate_digests.as_mut_slice().get_mut(at)
                    .ok_or(SyncWalkError::Table(TableError::Size { expected: at.widen_to::<u64>() + 1, found }))?;
                digest.body_count = digest.body_count.wrapping_add(count);
                for (lane, term) in digest.acc.iter_mut().zip(acc) {
                    *lane = lane.wrapping_add(term);
                }
            }
            let raw: &'a [u8] = bump.alloc_slice_copy(w.raw.as_slice());
            let bodies_end = SHARD_HEADER + idx(w.dir.body_count) * BODY_ROW;
            let v = VerifiedShard {
                bucket: w.bucket,
                raw,
                bodies: raw.get(SHARD_HEADER..bodies_end).ok_or(SyncWalkError::Table(TableError::Short { len: raw.len() }))?,
                edges: raw.get(bodies_end..).ok_or(SyncWalkError::Table(TableError::Short { len: raw.len() }))?,
            };
            let unchanged_in_prev = previous
                .and_then(|prev| prev.shards.dir_row(w.bucket))
                .map_or(false, |prev_dir| prev_dir.key == w.dir.key);
            if !unchanged_in_prev {
                set_bucket_bit(&mut dirty_mask, w.bucket);
            }
            dir.push(w.dir);
            with alloc = alloc { verified.push(v); }
        }
    } else {
        // Bucketize bodies and edges inline (single worker or <= 1 non-empty shard).
        let mut body_buckets = LinearGuard::new(
            with alloc = alloc { CapVec::<CapVec<BodyRow>>::with_capacity(SHARD_COUNT) },
            move |buckets| buckets.drop_with_alloc_elems(alloc),
        );
        let mut edge_buckets = LinearGuard::new(
            with alloc = alloc { CapVec::<CapVec<Edge>>::with_capacity(SHARD_COUNT) },
            move |buckets| buckets.drop_with_alloc_elems(alloc),
        );
        with alloc = alloc {
            for b in 0..SHARD_COUNT {
                body_buckets.push(CapVec::with_capacity(body_counts[b]));
                edge_buckets.push(CapVec::with_capacity(edge_counts[b]));
            }
            for &row in bodies {
                body_buckets[usize::from(body_bucket(row.item))].push(row);
            }
            for &e in edges {
                edge_buckets[usize::from(edge_bucket(e.parent()))].push(e);
            }
        }

        for (b, bucket) in (0..=u8::MAX).enumerate() {
            let bs = &mut body_buckets[b];
            let es = &mut edge_buckets[b];
            if bs.is_empty() && es.is_empty() {
                continue;
            }
            bs.sort_unstable_by_key(|r| r.item);
            es.sort_unstable();
            dedup_sorted(es);
            let mask = compute_shard_page_mask(bs.as_slice(), es.as_slice(), page_bits);
            let (d, v) = encode_shard_in(bucket, bs.as_slice(), es.as_slice(), mask, bump).map_err(SyncWalkError::Table)?;
            // Fold canonical BODY_ROW bytes into per-crate additive multiset digest.
            for row_bytes in v.bodies.chunks_exact(BODY_ROW) {
                let mut prefix = [0u8; 8];
                prefix.copy_from_slice(&row_bytes[..8]);
                if let Ok(at) = crate_digests.binary_search_by_key(&prefix, |r| r.prefix) {
                    crate_digests[at].add_row(row_bytes);
                }
            }
            let unchanged_in_prev = previous
                .and_then(|prev| prev.shards.dir_row(bucket))
                .map_or(false, |prev_dir| prev_dir.key == d.key);
            if !unchanged_in_prev {
                set_bucket_bit(&mut dirty_mask, bucket);
            }
            dir.push(d);
            with alloc = alloc { verified.push(v); }
        }
    }

    let dir_slice = dir.into_bump_slice();
    let table = build_in_memory_shard_table(dir_slice, verified.as_slice(), bump).map_err(SyncWalkError::Table)?;
    let digest_slice = crate_digests.into_bump_slice();
    let digest_bytes = encode_crate_digests_in(digest_slice, bump);
    Ok((digest_slice, digest_bytes, table, dirty_mask))
}

/// Parses the `BZRM` v6 manifest header and tables (WITHOUT mounting external shards).
struct ParsedManifest<'a> {
    toolchain: ToolchainId,
    producers: ContentId,
    page_bits: u8,
    flags: u8,
    total_bodies: u32,
    total_edges: u32,
    crates: &'a [u8],
    grains: &'a [GrainTag],
    crate_digests: &'a [CrateDigestRow],
    crate_digest_bytes: &'a [u8],
    dir: &'a [ShardDirRow],
    today: &'a [Read],
    trailing: &'a [u8],
}

fn parse_manifest<'a>(bytes: &'a [u8], bump: Bump<'a>) -> Result<ParsedManifest<'a>, TableError> {
    if bytes.len() < HEADER {
        return Err(TableError::Short { len: bytes.len() });
    }
    if bytes[..4] != TABLE_MAGIC {
        return Err(TableError::Magic);
    }
    let version = u32::from_le_bytes(field(bytes, 4)?);
    if version != TABLE_VERSION {
        return Err(TableError::Version { found: version });
    }
    let n_crates = u32::from_le_bytes(field(bytes, 8)?);
    let total_bodies = u32::from_le_bytes(field(bytes, 12)?);
    let n_today = u32::from_le_bytes(field(bytes, 16)?);
    let total_edges = u32::from_le_bytes(field(bytes, 20)?);
    let n_shards = u32::from_le_bytes(field(bytes, 24)?);
    let n_crate_digests = u32::from_le_bytes(field(bytes, 28)?);
    for (count, what) in [
        (n_crates, "crate rows"),
        (total_bodies, "body rows"),
        (n_today, "today rows"),
        (total_edges, "edges"),
        (n_crate_digests, "crate digest rows"),
    ] {
        table_count(u64::from(count), what)?;
    }
    if idx(n_shards) > SHARD_COUNT {
        return Err(TableError::TooMany { what: "radix shards", count: u64::from(n_shards) });
    }
    if bytes[32..40] != [0; 8] || bytes[106..112] != [0; 6] {
        return Err(TableError::Padding);
    }
    let toolchain = ToolchainId(field(bytes, 40)?);
    let producers = ContentId(field(bytes, 72)?);
    let page_bits = bytes[104];
    let flags = bytes[105];
    if (flags & !MANIFEST_FLAGS_KNOWN) != 0 {
        return Err(TableError::Padding);
    }

    let crates_len = idx(n_crates).saturating_mul(CRATE_ROW);
    let digests_len = idx(n_crate_digests).saturating_mul(CRATE_DIGEST_ROW);
    let dir_len = idx(n_shards).saturating_mul(SHARD_DIR_ROW);
    let today_len = idx(n_today).saturating_mul(READ);
    let manifest_len = HEADER.widen_to::<u64>() + crates_len.widen_to::<u64>() + digests_len.widen_to::<u64>() + dir_len.widen_to::<u64>() + today_len.widen_to::<u64>();
    if bytes.len().widen_to::<u64>() < manifest_len {
        return Err(TableError::Size { expected: manifest_len, found: bytes.len() });
    }

    let mut at = HEADER;
    let crates = &bytes[at..at + crates_len];
    at += crates_len;
    let crate_digest_bytes = &bytes[at..at + digests_len];
    at += digests_len;
    let dir_bytes = &bytes[at..at + dir_len];
    at += dir_len;
    let today_bytes = &bytes[at..at + today_len];
    at += today_len;
    let trailing = &bytes[at..];

    let mut grains: Vec<GrainTag, Bump<'a>> = Vec::with_capacity_in(idx(n_crates), bump);
    for (i, row) in crates.chunks_exact(CRATE_ROW).enumerate() {
        let grain = GrainTag::try_from(row[40]).map_err(|tag| TableError::Tag { what: "crate row", at: i, tag })?;
        if row[41..48] != [0; 7] {
            return Err(TableError::Tag { what: "crate row", at: i, tag: row[40] });
        }
        if i > 0 && crates[(i - 1) * CRATE_ROW..(i - 1) * CRATE_ROW + 8] >= row[..8] {
            return Err(TableError::Unsorted { what: "crate rows", at: i });
        }
        grains.push(grain);
    }

    let mut crate_digests: Vec<CrateDigestRow, Bump<'a>> = Vec::with_capacity_in(idx(n_crate_digests), bump);
    for (i, row) in crate_digest_bytes.chunks_exact(CRATE_DIGEST_ROW).enumerate() {
        let decoded = CrateDigestRow::decode(row)?;
        if crate_digests.last().map_or(false, |prev| prev.prefix >= decoded.prefix) {
            return Err(TableError::Unsorted { what: "crate digest rows", at: i });
        }
        crate_digests.push(decoded);
    }

    let mut dir: Vec<ShardDirRow, Bump<'a>> = Vec::with_capacity_in(idx(n_shards), bump);
    let mut sum_bodies: u64 = 0;
    let mut sum_edges: u64 = 0;
    let mut sum_shard_bytes: u64 = 0;
    for (i, row) in dir_bytes.chunks_exact(SHARD_DIR_ROW).enumerate() {
        let decoded = ShardDirRow::decode(row)?;
        if dir.last().map_or(false, |prev| prev.bucket >= decoded.bucket) {
            return Err(TableError::Unsorted { what: "shard directory", at: i });
        }
        if decoded.body_count == 0 && decoded.edge_count == 0 {
            return Err(TableError::ShardHeader { bucket: decoded.bucket, what: "empty shard listed in directory" });
        }
        let expected_shard_len = SHARD_HEADER.widen_to::<u64>()
            .saturating_add(u64::from(decoded.body_count).saturating_mul(BODY_ROW.widen_to::<u64>()))
            .saturating_add(u64::from(decoded.edge_count).saturating_mul(EDGE.widen_to::<u64>()));
        if u64::from(decoded.byte_len) != expected_shard_len {
            return Err(TableError::ShardHeader { bucket: decoded.bucket, what: "directory byte_len disagrees with counts" });
        }
        sum_bodies = sum_bodies.saturating_add(u64::from(decoded.body_count));
        sum_edges = sum_edges.saturating_add(u64::from(decoded.edge_count));
        sum_shard_bytes = sum_shard_bytes.saturating_add(u64::from(decoded.byte_len));
        dir.push(decoded);
    }
    if sum_bodies != u64::from(total_bodies) || sum_edges != u64::from(total_edges) {
        return Err(TableError::Padding);
    }

    let expected_total = if (flags & MANIFEST_FLAG_BUNDLED) != 0 {
        manifest_len.saturating_add(sum_shard_bytes)
    } else {
        manifest_len
    };
    if expected_total != bytes.len().widen_to::<u64>() {
        return Err(TableError::Size { expected: expected_total, found: bytes.len() });
    }

    let mut today: Vec<Read, Bump<'a>> = Vec::with_capacity_in(idx(n_today), bump);
    for row in today_bytes.chunks_exact(READ) {
        today.push(Read { fact: field(row, 0)?, digest: field(row, 32)? });
    }
    if let Some(k) = today.windows(2).position(|pair| pair[0].fact >= pair[1].fact) {
        return Err(TableError::Unsorted { what: "today rows", at: k + 1 });
    }

    Ok(ParsedManifest {
        toolchain,
        producers,
        page_bits,
        flags,
        total_bodies,
        total_edges,
        crates,
        grains: grains.into_bump_slice(),
        crate_digests: crate_digests.into_bump_slice(),
        crate_digest_bytes,
        dir: dir.into_bump_slice(),
        today: today.into_bump_slice(),
        trailing,
    })
}

impl<'a> RunIds<'a> {
    #[cfg(test)]
    pub(crate) fn empty_for_tests() -> RunIds<'static> {
        struct EmptySlots;
        static EMPTY_SLOTS: EmptySlots = EmptySlots;
        impl ProofSlotLookup for EmptySlots {
            fn slot_for_check(&self, _check: Name) -> &Slot { unreachable!("empty_for_tests has no checks") }
            fn slot_for_fact(&self, _shards: &dyn ShardLookup, _fact: &[u8; 32]) -> Option<&Slot> { None }
            fn checked_count(&self) -> usize { 0 }
            fn all_materialized(&self) -> bool { true }
        }
        RunIds {
            toolchain: blaze_toolchain::PINNED,
            toolchain_read: Read { fact: [0; 32], digest: [0; 32] },
            producers: ContentId([0; 32]),
            page_bits: 0,
            locked_reads_checkout: false,
            total_bodies: 0,
            total_edges: 0,
            crates: &[],
            grains: &[],
            crate_digests: &[],
            crate_digest_bytes: &[],
            shards: &EMPTY_SHARD_TABLE,
            dirty_mask: [0; 4],
            today: &[],
            slots: &EMPTY_SLOTS,
            from: None,
        }
    }

    /// The body ids of a command (see module doc).
    #[expect(clippy::too_many_arguments, reason = "the seam's edge: each argument one input the command already holds")]
    pub(crate) fn new<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        tools: &[Tool; blaze_drive::key::KINDS],
        workspace: &[WorkspaceBody],
        edges: &[Edge],
        answer: &mut dyn Answer,
        previous: Option<&RunIds<'_>>,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        RunIds::new_scoped(cx, toolchain, crates, None, tools, workspace, edges, answer, previous, most, bump)
    }

    /// [`RunIds::new`], optionally restricted to the transitive unit closure `scoped`.
    #[expect(clippy::too_many_arguments, reason = "the seam's edge: each argument one input the command already holds")]
    pub(crate) fn new_scoped<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tools: &[Tool; blaze_drive::key::KINDS],
        workspace: &[WorkspaceBody],
        edges: &[Edge],
        answer: &mut dyn Answer,
        previous: Option<&RunIds<'_>>,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        RunIds::build_scoped(cx, toolchain, crates, scoped, tools, workspace, edges, None, answer, previous, None, 0, most, bump)
    }

    /// [`RunIds::new_scoped`] with explicit `page_bits` so each `ShardDirRow::page_mask` records
    /// the 512-bit Bloom of `content_page_of(name, page_bits) % 512` for subsequent O(1) shard skips.
    #[expect(clippy::too_many_arguments, reason = "the seam's edge: each argument one input the command already holds")]
    pub(crate) fn new_with_page_bits<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tools: &[Tool; blaze_drive::key::KINDS],
        workspace: &[WorkspaceBody],
        edges: &[Edge],
        answer: &mut dyn Answer,
        previous: Option<&RunIds<'_>>,
        page_bits: u8,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        RunIds::build_scoped(cx, toolchain, crates, scoped, tools, workspace, edges, None, answer, previous, None, page_bits, most, bump)
    }

    /// Builds [`RunIds`] directly from a [`Walked`] result whose `facts` already hold each
    /// workspace body's `(key, checked)`, eliminating duplicate `Answer::body` store reads.
    #[expect(clippy::too_many_arguments, reason = "the seam's edge: each argument one input the command already holds")]
    pub(crate) fn from_walked<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tools: &[Tool; blaze_drive::key::KINDS],
        walk: &Walked<'_>,
        answer: &mut dyn Answer,
        delta: Option<(&RunIds<'_>, &dyn ReuseOracle)>,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        let page_bits = delta.and_then(|(_, o)| o.changed_page_mask()).map_or(0, |(bits, _)| bits);
        RunIds::from_walked_with_page_bits(cx, toolchain, crates, scoped, tools, walk, answer, delta, page_bits, most, bump)
    }

    /// [`RunIds::from_walked`] with explicit `page_bits` for `ShardDirRow::page_mask`.
    #[expect(clippy::too_many_arguments, reason = "the seam's edge: each argument one input the command already holds")]
    pub(crate) fn from_walked_with_page_bits<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tools: &[Tool; blaze_drive::key::KINDS],
        walk: &Walked<'_>,
        answer: &mut dyn Answer,
        delta: Option<(&RunIds<'_>, &dyn ReuseOracle)>,
        page_bits: u8,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        let (previous, reuse) = match delta {
            Some((prev, oracle)) => (Some(prev), Some(oracle)),
            None => (None, None),
        };
        let resolved = (walk.facts.len() == walk.bodies.len()).then_some(walk.facts.as_slice());
        RunIds::build_scoped(cx, toolchain, crates, scoped, tools, &walk.bodies, &walk.edges, resolved, answer, previous, reuse, page_bits, most, bump)
    }

    /// Whether this table was built under the exact same `toolchain` and `CHECK_KINDS` producers
    /// as `tools` (the precondition for reusing its rows in an incremental delta build).
    pub(crate) fn matches_build(&self, toolchain: ToolchainId, tools: &[Tool; blaze_drive::key::KINDS]) -> bool {
        self.toolchain == toolchain && self.producers == producers_of(tools)
    }

    /// Sharded O(dirty shards) incremental delta builder.
    ///
    /// Works even when `UnitGraph` changed (`!reuse.unit_graph_unchanged()`): locked crate closure
    /// digests are recomputed while unchanged workspace `BZRC` radix buckets are STILL skipped in
    /// O(1) via `ShardDirRow::page_mask` (ZERO CAS reads, ZERO shard mounts, ZERO shard writes).
    ///
    /// When `snapshot` is `Some`, unchanged buckets stay unmounted over `ShardSource::Snapshot`
    /// with zero bytes copied; only dirty buckets are built into `bump` and marked in `dirty_mask`
    /// so [`RunIds::put`] writes ONLY the dirty `BZRC` shards + thin `BZRM` manifest.
    #[expect(clippy::too_many_arguments, reason = "sharded incremental delta builder over previous manifest + oracle")]
    pub(crate) fn build_sharded_delta<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tools: &[Tool; blaze_drive::key::KINDS],
        units: &[UnitRoot],
        from: WalkFrom,
        answer: &mut dyn Answer,
        previous: &RunIds<'_>,
        reuse: &dyn ReuseOracle,
        snapshot: Option<&'a crate::store::StoreSnapshot>,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        let _cx = cx.span("run ids: sharded delta build");
        let alloc = bump.alloc();
        let mask_info = reuse.changed_page_mask();
        let target_page_bits = mask_info.map_or(previous.page_bits, |(bits, _)| bits);

        // Build crate rows + today's crate facts (handles both UnitGraph-unchanged and UnitGraph-changed).
        let (rows, facts, producers, toolchain_read, locked_reads_checkout) =
            build_crate_rows(crates, toolchain, scoped, tools, answer, Some(previous), Some(reuse), bump)?;

        // Check whether the set of workspace crate prefixes matches `previous`.
        let same_workspace_crates = {
            let mut ws_count = 0usize;
            let mut all_match = true;
            for row in rows.iter() {
                if matches!(row.grain, CrateGrain::Workspace(_)) {
                    if previous.crate_digests.binary_search_by_key(&row.prefix, |d| d.prefix).is_err() {
                        all_match = false;
                        break;
                    }
                    ws_count += 1;
                }
            }
            all_match && ws_count == previous.crate_digests.len()
        };

        // Bloom-pruned O(dirty shards) fast path: requires matching non-zero `page_bits` and
        // unchanged workspace crate set.
        if let Some((page_bits, changed_mask)) = mask_info.filter(|&(bits, _)| {
            same_workspace_crates && bits > 0 && previous.page_bits == bits
        })
        {
            let roots_unchanged = match from {
                WalkFrom::Workspace => reuse.unchanged(Name::units()),
                WalkFrom::UnitRoots => units.iter().all(|u| reuse.unchanged(u.root)),
            };
            if roots_unchanged {
                let mut intersecting = [false; SHARD_COUNT];
                let mut tree_changed = false;
                let mut changed_plain: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
                let mut changed_views: Scratch<'a, (Name, [u8; 8])> = with alloc = alloc { Scratch::new() };
                let mut views_by_prefix = None;
                let index_views = || with alloc = alloc {
                    let mut index = Scratch::with_capacity(units.len());
                    index.extend_from_iter(units.iter().map(|unit| (unit.prefix, unit.view)));
                    index.sort_unstable();
                    dedup_sorted(&mut index);
                    index
                };

                // Inspect ONLY shards whose 512-bit `page_mask` intersects `changed_mask`.
                // Non-intersecting shards are NEVER mounted!
                for (slot_idx, dir) in previous.shards.dir().iter().enumerate() {
                    if !page_masks_intersect(dir.page_mask, changed_mask) {
                        continue;
                    }
                    let shard = previous.shards.mount_slot(slot_idx).map_err(RunIdsError::Table)?;
                    intersecting[usize::from(dir.bucket)] = true;
                    for (at, e_bytes) in shard.edges.chunks_exact(EDGE).enumerate() {
                        let e = edge(e_bytes, at).map_err(RunIdsError::Table)?;
                        match e {
                            Edge::Walked(parent) => {
                                if !reuse.unchanged(parent) || (parent.kind == Kind::FileItems && answer.skipped(parent)) {
                                    tree_changed = true;
                                    break;
                                }
                            }
                            Edge::Part { child, .. } => {
                                if matches!(child.kind, Kind::BodyCheck | Kind::Signature) && !reuse.unchanged(child) {
                                    with alloc = alloc { changed_plain.push(child); }
                                }
                                // A formerly empty view has no body row in the old shard.
                                // Probe its derived name too, even when the base is unchanged.
                                if child.kind == Kind::BodyCheck && units.len() > 1 {
                                    for u in units {
                                        let v = at_view(child, UnitView::At(u.view));
                                        if !reuse.unchanged(v) {
                                            with alloc = alloc { changed_views.push((v, u.prefix)); }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if tree_changed {
                        break;
                    }
                    for (at, b_bytes) in shard.bodies.chunks_exact(BODY_ROW).enumerate() {
                        let chk = row_check(b_bytes, at).map_err(RunIdsError::Table)?;
                        if !reuse.unchanged(chk) {
                            // Distinguish plain checks vs view checks: a plain check appears in
                            // `Edge::Part`, while a view check carries `u.prefix` via `prefix_of(item)`.
                            let item = body_item(b_bytes).map_err(RunIdsError::Table)?;
                            let pref = prefix_of(item);
                            let index = views_by_prefix.get_or_insert_with(index_views);
                            let start = index.partition_point(|&(prefix, _)| prefix < pref);
                            let end = index.partition_point(|&(prefix, _)| prefix <= pref);
                            if index[start..end].iter().any(|&(_, view)| at_view(chk, UnitView::At(view)) != chk) {
                                // `chk` may be a plain check or view check; deduplicate cleanly below.
                                with alloc = alloc { changed_views.push((chk, pref)); }
                            }
                            with alloc = alloc { changed_plain.push(chk); }
                        }
                    }
                }

                if !tree_changed {
                    // Identify true view checks vs plain checks: any check appearing in `changed_plain`
                    // that matches an `Edge::Part { child }` is plain; any check from `shard.bodies`
                    // not matching a plain check in `changed_plain` (or explicitly synthesized via `at_view`)
                    // is queried with view prefix enforcement.
                    changed_plain.sort_unstable();
                    dedup_sorted(&mut changed_plain);
                    changed_views.sort_unstable();
                    dedup_sorted(&mut changed_views);

                    // Remove any view entries that are actually plain checks (not view-qualified),
                    // and avoid querying the same check twice: check whether each `chk` is a plain
                    // edge child in the intersecting buckets.
                    let mut plain_edge_checks: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
                    for (slot_idx, dir) in previous.shards.dir().iter().enumerate() {
                        if !intersecting[usize::from(dir.bucket)] {
                            continue;
                        }
                        let shard = previous.shards.mount_slot(slot_idx).map_err(RunIdsError::Table)?;
                        for (at, e_bytes) in shard.edges.chunks_exact(EDGE).enumerate() {
                            if let Edge::Part { child, .. } = edge(e_bytes, at).map_err(RunIdsError::Table)? {
                                if matches!(child.kind, Kind::BodyCheck | Kind::Signature) {
                                    with alloc = alloc { plain_edge_checks.push(child); }
                                }
                            }
                        }
                    }
                    plain_edge_checks.sort_unstable();
                    dedup_sorted(&mut plain_edge_checks);

                    let mut pure_plain: Scratch<'a, Name> = with alloc = alloc { Scratch::new() };
                    let mut pure_views: Scratch<'a, (Name, [u8; 8])> = with alloc = alloc { Scratch::new() };
                    for &chk in changed_plain.iter() {
                        if plain_edge_checks.binary_search(&chk).is_ok() {
                            with alloc = alloc { pure_plain.push(chk); }
                        }
                    }
                    for &(chk, pref) in changed_views.iter() {
                        if plain_edge_checks.binary_search(&chk).is_err() {
                            with alloc = alloc { pure_views.push((chk, pref)); }
                        }
                    }
                    pure_views.sort_unstable();
                    dedup_sorted(&mut pure_views);

                    let body_tool = tools[Kind::BodyCheck.index()];
                    let mut scratch = BodyScratch::new(alloc);
                    let mut cut_cache: Option<CutCache<'a>> = None;
                    let mut new_rows_by_bucket = LinearGuard::new(
                        with alloc = alloc { CapVec::<CapVec<BodyRow>>::with_capacity(SHARD_COUNT) },
                        move |buckets| buckets.drop_with_alloc_elems(alloc),
                    );
                    for _ in 0..SHARD_COUNT {
                        with alloc = alloc { new_rows_by_bucket.push(CapVec::new()); }
                    }
                    let mut affected_buckets = [false; SHARD_COUNT];

                    // Query ONLY the changed plain checks.
                    for &chk in pure_plain.iter() {
                        if let Some(held) = answer.body(cx, chk, body_tool, None, &mut scratch)? {
                            for &item in scratch.covers.iter() {
                                if from == WalkFrom::UnitRoots
                                    && views_by_prefix.get_or_insert_with(index_views)
                                        .binary_search_by_key(&prefix_of(item), |&(prefix, _)| prefix).is_err()
                                {
                                    continue;
                                }
                                let crate_row = rows.binary_search_by_key(&prefix_of(item), |r| r.prefix).ok().and_then(|at| rows.get(at).copied());
                                if !matches!(crate_row, Some(CrateRow { grain: CrateGrain::Workspace(_), .. })) {
                                    return Err(RunIdsError::NotWorkspace { item });
                                }
                                let b = usize::from(body_bucket(item));
                                affected_buckets[b] = true;
                                with alloc = alloc { new_rows_by_bucket[b].push(BodyRow { item, key: held.key, checked: held.checked, check: chk, text: held.text, file: held.file }); }
                            }
                            continue;
                        }
                        if from == WalkFrom::UnitRoots && chk.kind == Kind::BodyCheck {
                            continue;
                        }
                        if chk.kind == Kind::BodyCheck {
                            let cache = cut_cache.get_or_insert_with(|| {
                                let all_e = previous.all_edges(alloc);
                                CutCache::new(all_e.as_slice(), alloc)
                            });
                            if cache.is_body_cut_by_all_reachers(cx, answer, units, chk)? {
                                continue;
                            }
                        }
                        return Err(RunIdsError::NotWalked { name: chk });
                    }
                    // Query ONLY the changed view checks.
                    for &(view, pref) in pure_views.iter() {
                        if let Some(held) = answer.body(cx, view, body_tool, None, &mut scratch)? {
                            for &item in scratch.covers.iter() {
                                let covered = prefix_of(item);
                                if covered != pref {
                                    return Err(RunIdsError::ViewOfAnotherUnit { check: view, unit: pref, covered });
                                }
                                let crate_row = rows.binary_search_by_key(&covered, |r| r.prefix).ok().and_then(|at| rows.get(at).copied());
                                if !matches!(crate_row, Some(CrateRow { grain: CrateGrain::Workspace(_), .. })) {
                                    return Err(RunIdsError::NotWorkspace { item });
                                }
                                let b = usize::from(body_bucket(item));
                                affected_buckets[b] = true;
                                with alloc = alloc { new_rows_by_bucket[b].push(BodyRow { item, key: held.key, checked: held.checked, check: view, text: held.text, file: held.file }); }
                            }
                        }
                    }

                    // Mark any intersecting bucket whose existing body rows actually contain a changed check.
                    for (slot_idx, dir) in previous.shards.dir().iter().enumerate() {
                        let b = usize::from(dir.bucket);
                        if !intersecting[b] || affected_buckets[b] {
                            continue;
                        }
                        let shard = previous.shards.mount_slot(slot_idx).map_err(RunIdsError::Table)?;
                        for (at, row) in shard.bodies.chunks_exact(BODY_ROW).enumerate() {
                            if !reuse.unchanged(row_check(row, at).map_err(RunIdsError::Table)?) {
                                affected_buckets[b] = true;
                                break;
                            }
                        }
                    }

                    // Incrementally update `crate_digests` ONLY across affected buckets (0 mounts on clean buckets!).
                    let mut crate_digests: Vec<CrateDigestRow, Bump<'a>> = Vec::with_capacity_in(previous.crate_digests.len(), bump);
                    crate_digests.extend_from_slice(previous.crate_digests);

                    let mut new_dir: Vec<ShardDirRow, Bump<'a>> = Vec::new_in(bump);
                    let mut pre_verified: Scratch<'a, Option<VerifiedShard<'a>>> = with alloc = alloc { Scratch::new() };
                    let mut mem_slices: Scratch<'a, &'a [u8]> = with alloc = alloc { Scratch::new() };
                    let mut dirty_mask = [0u64; 4];
                    let mut total_bodies: u64 = 0;
                    let mut total_edges: u64 = 0;

                    for (b, bucket) in (0..=u8::MAX).enumerate() {
                        let prev_dir = previous.shards.dir_row(bucket).copied();
                        if !affected_buckets[b] {
                            // CLEAN BUCKET: O(1) skip! Zero CAS read, zero shard mount, zero shard write!
                            if let Some(d) = prev_dir {
                                total_bodies = total_bodies.saturating_add(u64::from(d.body_count));
                                total_edges = total_edges.saturating_add(u64::from(d.edge_count));
                                new_dir.push(d);
                                if snapshot.is_some() {
                                    with alloc = alloc { pre_verified.push(None); }
                                } else {
                                    // No external snapshot provided: copy raw shard bytes into `bump` (no re-encoding).
                                    let prev_slot = previous.shards.slot_index(d.bucket)
                                        .ok_or(RunIdsError::Table(TableError::MissingShard { bucket: d.bucket, key: d.key }))?;
                                    let shard = previous.shards.mount_slot(prev_slot).map_err(RunIdsError::Table)?;
                                    let copied: &'a [u8] = bump.alloc_slice_copy(shard.raw);
                                    let v = verify_shard(copied, &d).map_err(RunIdsError::Table)?;
                                    with alloc = alloc {
                                        pre_verified.push(Some(v));
                                        mem_slices.push(copied);
                                    }
                                }
                            }
                            continue;
                        }

                        // DIRTY BUCKET: merge standing rows of `previous` with newly queried rows.
                        let mut merged_bodies: Scratch<'a, BodyRow> = with alloc = alloc { Scratch::new() };
                        let mut kept_edges: Scratch<'a, Edge> = with alloc = alloc { Scratch::new() };
                        if let Some(prev_slot) = previous.shards.slot_index(bucket) {
                            let shard = previous.shards.mount_slot(prev_slot).map_err(RunIdsError::Table)?;
                            for (at, row_bytes) in shard.bodies.chunks_exact(BODY_ROW).enumerate() {
                                let row = decode_body(row_bytes, at).map_err(RunIdsError::Table)?;
                                if reuse.unchanged(row.check) {
                                    with alloc = alloc { merged_bodies.push(row); }
                                } else {
                                    let pref = prefix_of(row.item);
                                    if let Ok(at) = crate_digests.binary_search_by_key(&pref, |r| r.prefix) {
                                        crate_digests[at].sub_row(row_bytes);
                                    }
                                }
                            }
                            for (at, e_bytes) in shard.edges.chunks_exact(EDGE).enumerate() {
                                with alloc = alloc { kept_edges.push(edge(e_bytes, at).map_err(RunIdsError::Table)?); }
                            }
                        }
                        for &row in new_rows_by_bucket[b].iter() {
                            with alloc = alloc { merged_bodies.push(row); }
                        }
                        merged_bodies.sort_unstable_by_key(|r| r.item);
                        if let Some(pair) = merged_bodies.windows(2).find(|p| p[0].item == p[1].item) {
                            return Err(RunIdsError::TwoRows { item: pair[0].item });
                        }
                        if merged_bodies.is_empty() && kept_edges.is_empty() {
                            continue;
                        }
                        let mask = compute_shard_page_mask(merged_bodies.as_slice(), kept_edges.as_slice(), page_bits);
                        let (d, v) = encode_shard_in(bucket, merged_bodies.as_slice(), kept_edges.as_slice(), mask, bump).map_err(RunIdsError::Table)?;
                        // Add newly inserted rows to `crate_digests`.
                        for (at, row_bytes) in v.bodies.chunks_exact(BODY_ROW).enumerate() {
                            if !reuse.unchanged(row_check(row_bytes, at).map_err(RunIdsError::Table)?) {
                                let mut pref = [0u8; 8];
                                pref.copy_from_slice(&row_bytes[..8]);
                                if let Ok(at) = crate_digests.binary_search_by_key(&pref, |r| r.prefix) {
                                    crate_digests[at].add_row(row_bytes);
                                }
                            }
                        }
                        if prev_dir.map_or(true, |pd| pd.key != d.key) {
                            set_bucket_bit(&mut dirty_mask, bucket);
                        }
                        total_bodies = total_bodies.saturating_add(u64::from(d.body_count));
                        total_edges = total_edges.saturating_add(u64::from(d.edge_count));
                        new_dir.push(d);
                        with alloc = alloc { pre_verified.push(Some(v)); }
                        if snapshot.is_none() {
                            with alloc = alloc { mem_slices.push(v.raw); }
                        }
                    }

                    let total_bodies = table_count(total_bodies, "body rows").map_err(RunIdsError::Table)?;
                    let total_edges = table_count(total_edges, "edges").map_err(RunIdsError::Table)?;
                    table_count(rows.len().widen_to::<u64>(), "crate rows").map_err(RunIdsError::Table)?;
                    table_count(facts.len().widen_to::<u64>(), "today rows").map_err(RunIdsError::Table)?;
                    if total_bodies > most.bodies {
                        return Err(RunIdsError::TooManyBodies {
                            krate: "<delta>",
                            rows: idx(total_bodies),
                            count: idx(total_bodies),
                            most: most.bodies,
                        });
                    }

                    let mut crate_bytes: Vec<u8, Bump<'a>> = Vec::with_capacity_in(rows.len() * CRATE_ROW, bump);
                    let mut grains: Vec<GrainTag, Bump<'a>> = Vec::with_capacity_in(rows.len(), bump);
                    for row in rows.iter() {
                        put_crate_row(&mut crate_bytes, row);
                        grains.push(GrainTag::of(row.grain));
                    }

                    let dir_slice = new_dir.into_bump_slice();
                    let shard_table: &'a ShardTable<'a> = if dir_slice.is_empty() {
                        bump.alloc_val(ShardTable::empty())
                    } else {
                        let mut bucket_to_slot = [u16::MAX; SHARD_COUNT];
                        let mut slots: Vec<bstd::sync::PublishOnce<Result<VerifiedShard<'a>, TableError>>, Bump<'a>> =
                            Vec::with_capacity_in(dir_slice.len(), bump);
                        for (slot_idx, (d, pre)) in (0u16..).zip(dir_slice.iter().zip(pre_verified.iter())) {
                            bucket_to_slot[usize::from(d.bucket)] = slot_idx;
                            let cell = bstd::sync::PublishOnce::new();
                            if let Some(v) = *pre {
                                if cell.set(Ok(v)).is_err() {
                                    return Err(RunIdsError::Table(TableError::ShardAlreadyPublished { bucket: d.bucket }));
                                }
                            }
                            slots.push(cell);
                        }
                        let source = match snapshot {
                            Some(snap) => ShardSource::Snapshot(snap),
                            None => {
                                let mut s: Vec<&'a [u8], Bump<'a>> = Vec::with_capacity_in(mem_slices.len(), bump);
                                s.extend_from_slice(mem_slices.as_slice());
                                ShardSource::InMemory(s.into_bump_slice())
                            }
                        };
                        bump.alloc_val(ShardTable {
                            dir: dir_slice,
                            bucket_to_slot,
                            slots: slots.into_bump_slice(),
                            source,
                        })
                    };
                    let digest_slice = crate_digests.into_bump_slice();
                    let digest_bytes = encode_crate_digests_in(digest_slice, bump);
                    return Ok(RunIds {
                        toolchain,
                        toolchain_read,
                        producers,
                        page_bits,
                        locked_reads_checkout,
                        total_bodies,
                        total_edges,
                        crates: crate_bytes.into_bump_slice(),
                        grains: grains.into_bump_slice(),
                        crate_digests: digest_slice,
                        crate_digest_bytes: digest_bytes,
                        shards: shard_table,
                        dirty_mask,
                        today: facts.into_bump_slice(),
                        slots: ProofSlots::new(bump),
                        from: None,
                    });
                }
            }
        }

        // Structural edit / changed workspace crate set / no page_bits: walk changed edges via
        // `workspace_of_delta` and still diff shard keys so ONLY changed shards are marked dirty!
        let body_tool = tools[Kind::BodyCheck.index()];
        let walk = workspace_of_delta(cx, answer, body_tool, units, from, previous, reuse, alloc)?;
        RunIds::from_walked_with_page_bits(cx, toolchain, crates, scoped, tools, &walk, answer, Some((previous, reuse)), target_page_bits, most, bump)
    }

    #[expect(clippy::too_many_arguments, reason = "shared builder for fresh and incremental RunIds construction")]
    fn build_scoped<'n, C: CrateTable<'n> + ?Sized>(
        cx: &Cx,
        toolchain: ToolchainId,
        crates: &C,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tools: &[Tool; blaze_drive::key::KINDS],
        workspace: &[WorkspaceBody],
        edges: &[Edge],
        resolved: Option<&[(ContentId, Checked)]>,
        answer: &mut dyn Answer,
        previous: Option<&RunIds<'_>>,
        reuse: Option<&dyn ReuseOracle>,
        page_bits: u8,
        most: Most,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, RunIdsError<'n>> {
        let _cx = cx.span("run ids: the body ids of the program's crates");
        let alloc = bump.alloc();
        let (rows, facts, producers, toolchain_read, locked_reads_checkout) =
            build_crate_rows(crates, toolchain, scoped, tools, answer, previous, reuse, bump)?;

        let n = crates.len();
        // The cap, before any row is made (rule 18): the crate with the most rows is named.
        let max_bodies = usize::try_from(most.bodies).unwrap_or(usize::MAX);
        if workspace.len() > max_bodies {
            let mut per: Scratch<'a, usize> = with alloc = alloc { Scratch::with_capacity(rows.len()) };
            with alloc = alloc { per.resize(rows.len(), 0); }
            for body in workspace {
                if let Ok(at) = rows.binary_search_by_key(&prefix_of(body.item), |row| row.prefix) {
                    if let Some(slot) = per.get_mut(at) {
                        *slot += 1;
                    }
                }
            }
            let (at, most_rows) = per.iter().copied().enumerate().max_by_key(|(_, count)| *count).unwrap_or((0, 0));
            let krate = rows.get(at).and_then(|row| (0..n).find(|k| crates.key(*k) == row.key)).map_or("<no crate>", |k| crates.name(k));
            return Err(RunIdsError::TooManyBodies { krate, rows: most_rows, count: workspace.len(), most: most.bodies });
        }

        let tool = tools[Kind::BodyCheck.index()];
        let mut bodies: Scratch<'a, BodyRow> = with alloc = alloc { Scratch::with_capacity(workspace.len()) };
        if let Some(pre) = resolved {
            for (body, &(key, checked)) in workspace.iter().zip(pre.iter()) {
                let item = body.item;
                let crate_row = rows.binary_search_by_key(&prefix_of(item), |row| row.prefix).ok().and_then(|at| rows.get(at).copied());
                if !matches!(crate_row, Some(CrateRow { grain: CrateGrain::Workspace(_), .. })) {
                    return Err(RunIdsError::NotWorkspace { item });
                }
                if !matches!(body.check.kind, Kind::BodyCheck | Kind::Signature) {
                    return Err(RunIdsError::NotABodyCheck { item, name: body.check });
                }
                with alloc = alloc { bodies.push(BodyRow { item, key, checked, check: body.check, text: body.text, file: body.file }); }
            }
        } else {
            let mut scratch = BodyScratch::new(alloc);
            for body in workspace {
                let item = body.item;
                let crate_row = rows.binary_search_by_key(&prefix_of(item), |row| row.prefix).ok().and_then(|at| rows.get(at).copied());
                if !matches!(crate_row, Some(CrateRow { grain: CrateGrain::Workspace(_), .. })) {
                    return Err(RunIdsError::NotWorkspace { item });
                }
                if !matches!(body.check.kind, Kind::BodyCheck | Kind::Signature) {
                    return Err(RunIdsError::NotABodyCheck { item, name: body.check });
                }
                let held = answer.body(cx, body.check, tool, Some((body.text, body.file)), &mut scratch)?;
                let (key, checked) = match held {
                    Some(held) => (held.key, held.checked),
                    None => match previous.and_then(|previous| previous.body(item)) {
                        Some(_) => (ABSENT, Checked::Absent(Missing::NotToday { name: body.check })),
                        None => return Err(RunIdsError::NotWalked { name: body.check }),
                    },
                };
                if let (Checked::Absent(Missing::NotToday { .. }), Some(previous)) = (checked, previous) {
                    if let Some(row) = previous.body(item) {
                        with alloc = alloc { bodies.push(BodyRow { item, key: row.key, checked: row.checked, check: body.check, text: body.text, file: body.file }); }
                        continue;
                    }
                }
                with alloc = alloc { bodies.push(BodyRow { item, key, checked, check: body.check, text: body.text, file: body.file }); }
            }
        }
        bodies.sort_unstable_by_key(|row| row.item);
        if let Some(pair) = bodies.windows(2).find(|pair| pair[0].item == pair[1].item) {
            return Err(RunIdsError::TwoRows { item: pair[0].item });
        }

        let mut tree: Scratch<'a, Edge> = with alloc = alloc { Scratch::with_capacity(edges.len()) };
        with alloc = alloc { tree.extend_from_slice(edges); }
        tree.sort_unstable();
        dedup_sorted(&mut tree);

        let total_bodies = table_count(bodies.len().widen_to::<u64>(), "body rows").map_err(RunIdsError::Table)?;
        let total_edges = table_count(tree.len().widen_to::<u64>(), "edges").map_err(RunIdsError::Table)?;
        table_count(rows.len().widen_to::<u64>(), "crate rows").map_err(RunIdsError::Table)?;
        table_count(facts.len().widen_to::<u64>(), "today rows").map_err(RunIdsError::Table)?;
        let mut crate_bytes: Vec<u8, Bump<'a>> = Vec::with_capacity_in(rows.len() * CRATE_ROW, bump);
        let mut grains: Vec<GrainTag, Bump<'a>> = Vec::with_capacity_in(rows.len(), bump);
        for row in rows.iter() {
            put_crate_row(&mut crate_bytes, row);
            grains.push(GrainTag::of(row.grain));
        }

        let (crate_digests, crate_digest_bytes, shards, dirty_mask) =
            partition_into_shards(cx, rows.as_slice(), bodies.as_slice(), tree.as_slice(), page_bits, previous, bump)
                .map_err(SyncWalkError::into_run_ids)?;

        Ok(RunIds {
            toolchain,
            toolchain_read,
            producers,
            page_bits,
            locked_reads_checkout,
            total_bodies,
            total_edges,
            crates: crate_bytes.into_bump_slice(),
            grains: grains.into_bump_slice(),
            crate_digests,
            crate_digest_bytes,
            shards,
            dirty_mask,
            today: facts.into_bump_slice(),
            slots: ProofSlots::new(bump),
            from: None,
        })
    }

    /// The table with its source of proofs: `from` is where each workspace body's [`Proof`] is
    /// read, by its check, and `R` when ([`Reading`]).
    pub(crate) fn reading<R: Reading>(self, from: ReadsFrom<'a>) -> Result<ReadableRunIds<'a>, Unread> {
        let ids = RunIds { from: Some(from), ..self };
        R::settle(&ids)?;
        Ok(ReadableRunIds(ids))
    }

    /// The table's workspace body rows.
    pub(crate) fn rows(&self) -> u32 {
        self.total_bodies
    }

    /// The pinned toolchain this table was built under.
    pub(crate) fn toolchain(&self) -> ToolchainId {
        self.toolchain
    }

    /// The check producers digest (`CHECK_KINDS`' tools) this table was built under.
    pub(crate) fn producers(&self) -> ContentId {
        self.producers
    }

    /// The `page_bits` used for `ShardDirRow::page_mask` (0 if none).
    pub(crate) fn page_bits(&self) -> u8 {
        self.page_bits
    }

    /// The manifest's sorted non-empty radix shard directory.
    pub(crate) fn shard_dir(&self) -> &[ShardDirRow] {
        self.shards.dir()
    }

    /// Number of dirty radix shards that [`RunIds::put`] will write to the store.
    pub(crate) fn dirty_shard_count(&self) -> u32 {
        self.dirty_mask.iter().map(|w| w.count_ones()).sum()
    }

    /// Number of radix shards mounted so far via `PublishOnce` (for tests and diagnostics).
    pub(crate) fn mounted_shard_count(&self) -> usize {
        self.shards.mounted_count()
    }

    /// O(log C) workspace crate bodies digest straight from the `BZRM` manifest (ZERO shard mount!).
    pub(crate) fn crate_bodies_digest(&self, prefix: [u8; 8]) -> Option<ContentId> {
        let at = self.crate_digests.binary_search_by_key(&prefix, |r| r.prefix).ok()?;
        Some(self.crate_digests[at].digest())
    }

    /// Raw `CRATE_ROW` slice for the crate whose 8-byte prefix is `prefix`, or `None`.
    pub(crate) fn crate_row_bytes(&self, prefix: [u8; 8]) -> Option<&'a [u8]> {
        let n = self.crates.len() / CRATE_ROW;
        let at = search(n, |i| Some(self.crates.get(i * CRATE_ROW..i * CRATE_ROW + 8)?.cmp(&prefix[..])))?;
        self.crates.get(at * CRATE_ROW..(at + 1) * CRATE_ROW)
    }

    /// O(log C) canonical 48-byte `CRATE_DIGEST_ROW` slice for `prefix` straight from the `BZRM`
    /// manifest (ZERO shard mounts, ZERO allocations). Callers hashing suite certificates should
    /// prefer [`RunIds::crate_bodies_digest`].
    pub(crate) fn crate_bodies_bytes(&self, prefix: [u8; 8]) -> &'a [u8] {
        let Ok(at) = self.crate_digests.binary_search_by_key(&prefix, |r| r.prefix) else {
            return &[];
        };
        self.crate_digest_bytes.get(at * CRATE_DIGEST_ROW..(at + 1) * CRATE_DIGEST_ROW).unwrap_or(&[])
    }

    /// Exact byte length of the thin `BZRM` v6 manifest (`flags = 0`, external `BZRC` shards).
    pub(crate) fn manifest_bytes(&self) -> u64 {
        HEADER.widen_to::<u64>()
            + self.crates.len().widen_to::<u64>()
            + self.crate_digests.len().widen_to::<u64>() * CRATE_DIGEST_ROW.widen_to::<u64>()
            + self.shards.dir().len().widen_to::<u64>() * SHARD_DIR_ROW.widen_to::<u64>()
            + self.today.len().widen_to::<u64>() * READ.widen_to::<u64>()
    }

    /// Total bytes across the `BZRM` manifest plus all `BZRC` shards (the bundled record's length).
    pub(crate) fn table_bytes(&self) -> u64 {
        let shard_bytes: u64 = self.shards.dir().iter().map(|d| u64::from(d.byte_len)).sum();
        self.manifest_bytes().saturating_add(shard_bytes)
    }

    /// The profile's line ([`IdsLine`]) of this table, what `asked` counted, and `ns` to make it.
    pub(crate) fn line(&self, asked: &Asked, ns: u64) -> IdsLine {
        IdsLine { rows: self.rows(), read: asked.bodies(), folded: asked.reads(), bytes: self.table_bytes(), ns }
    }

    /// The proof of the check `check`, read at its first ask and kept ([`Slot`]).
    fn proof_of(&self, check: Name) -> Result<&Proof, Unread> {
        let slot = self.slots.slot_for_check(check);
        self.settled(slot)
    }

    /// `slot`'s proof, read now if it was not (counted in the source's [`Asked`]).
    fn settled<'s>(&'s self, slot: &'s Slot) -> Result<&'s Proof, Unread> {
        let held = slot.proof.get_or_init(|| {
            let Some(from) = self.from else { return Err(Unread::NoSource { check: slot.check }) };
            from.asked.bodies.set(from.asked.bodies.get().saturating_add(1));
            let proof = from.source.proof(slot.check, from.most.reads)?;
            from.asked.reads.set(from.asked.reads.get().saturating_add(u64::from(proof.reads)));
            Ok(proof)
        });
        held.as_ref().map_err(|why| *why)
    }

    /// Every proof a row whose check runs needs, read now (the [`Eager`] control).
    #[cfg(test)]
    fn settle_every(&self) -> Result<(), Unread> {
        let dir = self.shards.dir();
        for (slot_idx, entry) in dir.iter().enumerate() {
            if entry.body_count == 0 {
                continue;
            }
            let Ok(shard) = self.shards.mount_slot(slot_idx) else {
                continue;
            };
            for b in shard.bodies.chunks_exact(BODY_ROW) {
                let row = body_row_verified(b);
                if row.checked.runs(row.item).is_ok() {
                    self.proof_of(row.check)?;
                }
            }
        }
        Ok(())
    }

    /// Verifies and mounts every shard in `self.shards.dir()` (for tests and explicit checks).
    pub(crate) fn verify_all_shards(&self) -> Result<(), TableError> {
        for slot_idx in 0..self.shards.dir().len() {
            let _ = self.shards.mount_slot(slot_idx)?;
        }
        Ok(())
    }

    /// Writes the thin `BZRM` v6 manifest (`flags = 0`, referencing external CAS `BZRC` shards).
    pub(crate) fn write_manifest<'b>(&self, alloc: Alloc<'b>) -> Scratch<'b, u8> {
        self.encode_manifest_with_flags(MANIFEST_FLAG_EXTERNAL, alloc)
    }

    fn encode_manifest_with_flags<'b>(&self, flags: u8, alloc: Alloc<'b>) -> Scratch<'b, u8> {
        let cap = if (flags & MANIFEST_FLAG_BUNDLED) != 0 {
            self.table_bytes()
        } else {
            self.manifest_bytes()
        };
        let mut out: Scratch<'b, u8> = with alloc = alloc { Scratch::with_capacity(usize::try_from(cap.min(1 << 20)).unwrap_or(0)) };
        with alloc = alloc {
            out.extend_from_slice(&TABLE_MAGIC);
            out.extend_from_slice(&TABLE_VERSION.to_le_bytes());
            // Constructors and the manifest reader bound each count by MOST_ROWS.
            let counts = [
                self.crates.len() / CRATE_ROW,
                idx(self.total_bodies),
                self.today.len(),
                idx(self.total_edges),
                self.shards.dir().len(),
                self.crate_digests.len(),
            ];
            for count in counts {
                out.extend_from_slice(&count.trunc_u32().to_le_bytes());
            }
            out.extend_from_slice(&[0u8; 8]);
            out.extend_from_slice(&self.toolchain.0);
            out.extend_from_slice(&self.producers.0);
            out.push(self.page_bits);
            let encoded_flags = flags
                | if self.locked_reads_checkout { MANIFEST_FLAG_LOCKED_READS_CHECKOUT } else { 0 };
            out.push(encoded_flags);
            out.extend_from_slice(&[0u8; 6]);
            out.extend_from_slice(self.crates);
            for d in self.crate_digests {
                d.put_into(|bytes| out.extend_from_slice(bytes));
            }
            for d in self.shards.dir() {
                d.put_into(&mut out);
            }
            for read in self.today {
                out.extend_from_slice(&read.fact);
                out.extend_from_slice(&read.digest);
            }
        }
        out
    }

    /// Writes the self-contained bundled `BZRM` v6 manifest + trailing `BZRC` v1 shards
    /// (`flags = 1`) in `alloc`. Equal tables write byte-identical output (Rule 25).
    /// Note: [`RunIds::put`] writes the thin external manifest (`flags = 0`) + ONLY dirty `BZRC`
    /// shards to CAS!
    #[cfg(test)]
    pub(crate) fn write<'b>(&self, alloc: Alloc<'b>) -> Scratch<'b, u8> {
        let mut out = self.encode_manifest_with_flags(MANIFEST_FLAG_BUNDLED, alloc);
        for slot_idx in 0..self.shards.dir().len() {
            let shard = self
                .shards
                .mount_slot(slot_idx)
                .unwrap_or_else(|e| panic!("RunIds::write could not mount shard {slot_idx}: {e}"));
            with alloc = alloc { out.extend_from_slice(shard.raw); }
        }
        out
    }

    /// Reads a self-contained bundled `BZRM` v6 table (`flags = 1`), verifying the manifest AND
    /// every trailing `BZRC` v1 shard ONCE (Rule 74).
    ///
    /// External manifests (`flags = 0` with `n_shards > 0`) are refused with
    /// [`TableError::ExternalShardsNeedSnapshot`] (use [`RunIds::read_with_snapshot`]).
    pub(crate) fn read(bytes: &'a [u8], bump: Bump<'a>) -> Result<RunIds<'a>, TableError> {
        let parsed = parse_manifest(bytes, bump)?;
        if (parsed.flags & MANIFEST_FLAG_BUNDLED) == 0 && !parsed.dir.is_empty() {
            return Err(TableError::ExternalShardsNeedSnapshot);
        }
        let alloc = bump.alloc();
        let mut verified: Scratch<'a, VerifiedShard<'a>> = with alloc = alloc { Scratch::with_capacity(parsed.dir.len()) };
        let mut offset = 0usize;
        for dir in parsed.dir {
            let end = offset.saturating_add(idx(dir.byte_len));
            let raw = parsed.trailing.get(offset..end).ok_or(TableError::Size { expected: end.widen_to::<u64>(), found: parsed.trailing.len() })?;
            with alloc = alloc { verified.push(verify_shard(raw, dir)?); }
            offset = end;
        }
        let shards = build_in_memory_shard_table(parsed.dir, verified.as_slice(), bump)?;
        let dirty_mask = all_present_mask(parsed.dir);
        let toolchain_read = Read { fact: toolchain_fact(), digest: parsed.toolchain.0 };
        Ok(RunIds {
            toolchain: parsed.toolchain,
            toolchain_read,
            producers: parsed.producers,
            page_bits: parsed.page_bits,
            locked_reads_checkout: (parsed.flags & MANIFEST_FLAG_LOCKED_READS_CHECKOUT) != 0,
            total_bodies: parsed.total_bodies,
            total_edges: parsed.total_edges,
            crates: parsed.crates,
            grains: parsed.grains,
            crate_digests: parsed.crate_digests,
            crate_digest_bytes: parsed.crate_digest_bytes,
            shards,
            dirty_mask,
            today: parsed.today,
            slots: ProofSlots::new(bump),
            from: None,
        })
    }

    /// Reads an external (or bundled) `BZRM` v6 manifest over a committed [`StoreSnapshot`],
    /// leaving all `BZRC` v1 radix shards UNMOUNTED until first access via lock-free
    /// [`bstd::sync::PublishOnce`] (ZERO shard reads, ZERO verification up front).
    pub(crate) fn read_with_snapshot(
        bytes: &'a [u8],
        snapshot: &'a crate::store::StoreSnapshot,
        bump: Bump<'a>,
    ) -> Result<RunIds<'a>, TableError> {
        let parsed = parse_manifest(bytes, bump)?;
        if (parsed.flags & MANIFEST_FLAG_BUNDLED) != 0 {
            return RunIds::read(bytes, bump);
        }
        let shards: &'a ShardTable<'a> = if parsed.dir.is_empty() {
            bump.alloc_val(ShardTable::empty())
        } else {
            let mut bucket_to_slot = [u16::MAX; SHARD_COUNT];
            let mut slots: Vec<bstd::sync::PublishOnce<Result<VerifiedShard<'a>, TableError>>, Bump<'a>> =
                Vec::with_capacity_in(parsed.dir.len(), bump);
            for (slot_idx, d) in (0u16..).zip(parsed.dir.iter()) {
                bucket_to_slot[usize::from(d.bucket)] = slot_idx;
                slots.push(bstd::sync::PublishOnce::new());
            }
            bump.alloc_val(ShardTable {
                dir: parsed.dir,
                bucket_to_slot,
                slots: slots.into_bump_slice(),
                source: ShardSource::Snapshot(snapshot),
            })
        };
        let toolchain_read = Read { fact: toolchain_fact(), digest: parsed.toolchain.0 };
        Ok(RunIds {
            toolchain: parsed.toolchain,
            toolchain_read,
            producers: parsed.producers,
            page_bits: parsed.page_bits,
            locked_reads_checkout: (parsed.flags & MANIFEST_FLAG_LOCKED_READS_CHECKOUT) != 0,
            total_bodies: parsed.total_bodies,
            total_edges: parsed.total_edges,
            crates: parsed.crates,
            grains: parsed.grains,
            crate_digests: parsed.crate_digests,
            crate_digest_bytes: parsed.crate_digest_bytes,
            shards,
            dirty_mask: [0; 4],
            today: parsed.today,
            slots: ProofSlots::new(bump),
            from: None,
        })
    }

    /// The parts the walk followed from `parent`'s record ([`workspace_of`]), mounting ONLY bucket
    /// `edge_bucket(parent)`.
    pub(crate) fn children(&self, parent: Name) -> Option<impl Iterator<Item = Name> + '_> {
        let shard = lookup_row(self.shards.mount_bucket(edge_bucket(parent)))??;
        let n = shard.edges.len() / EDGE;
        let parent_at = |i: usize| {
            let row = shard.edges.get(i * EDGE..(i + 1) * EDGE)?;
            Some(Name::new(Kind::from_u8(*row.first()?)?, ContentId(lookup_row(field(row, 8))?)))
        };
        let from = partition(n, |i| Some(parent_at(i)? < parent))?;
        let to = partition(n, |i| Some(parent_at(i)? <= parent))?;
        let under = shard.edges.get(from * EDGE..to * EDGE)?;
        let walked = under.chunks_exact(EDGE).any(|row| edge(row, 0) == Ok(Edge::Walked(parent)));
        walked.then(|| {
            under.chunks_exact(EDGE).filter_map(|row| match lookup_row(edge(row, 0))? {
                Edge::Part { child, .. } => Some(child),
                Edge::Walked(_) => None,
            })
        })
    }

    /// Whether `edges` (sorted, deduped) equals all edges stored across this table's shards.
    fn edges_equal(&self, edges: &[Edge]) -> bool {
        if edges.len() != idx(self.total_edges) {
            return false;
        }
        // Check per-bucket edge equality in bucket order.
        let mut counts = [0usize; SHARD_COUNT];
        for &e in edges {
            counts[usize::from(edge_bucket(e.parent()))] += 1;
        }
        for (b, bucket) in (0..=u8::MAX).enumerate() {
            let dir_edges = self.shards.dir_row(bucket).map_or(0, |d| idx(d.edge_count));
            if dir_edges != counts[b] {
                return false;
            }
        }
        // Verify exact sorted sequence within each non-empty edge bucket.
        for (slot_idx, dir) in self.shards.dir().iter().enumerate() {
            if dir.edge_count == 0 {
                continue;
            }
            let Ok(shard) = self.shards.mount_slot(slot_idx) else {
                return false;
            };
            let mut cursor = shard.edges.chunks_exact(EDGE).map(|row| edge(row, 0));
            for &e in edges {
                if edge_bucket(e.parent()) == dir.bucket && cursor.next() != Some(Ok(e)) {
                    return false;
                }
            }
            if cursor.next().is_some() {
                return false;
            }
        }
        true
    }

    /// Materializes every walked-tree edge across all shards, sorted ascending.
    fn all_edges<'b>(&self, alloc: Alloc<'b>) -> Scratch<'b, Edge> {
        let mut out: Scratch<'b, Edge> = with alloc = alloc { Scratch::with_capacity(idx(self.total_edges).min(4096)) };
        self.shards.for_each_edge(&mut |e| with alloc = alloc { out.push(e) });
        out.sort_unstable();
        out
    }

    /// Visits every workspace [`BodyRow`] across all shards.
    fn for_each_body_row(&self, mut f: impl FnMut(BodyRow)) {
        self.shards.for_each_body_bytes(&mut |row| {
            if let Some(body) = lookup_row(decode_body(row, 0)) {
                f(body);
            }
        });
    }

    /// Every workspace body row as the [`WorkspaceBody`] it was made from, sorted by `item`, in `alloc`.
    #[cfg(test)]
    pub(crate) fn workspace_rows<'b>(&self, alloc: Alloc<'b>) -> Scratch<'b, WorkspaceBody> {
        let mut rows: Scratch<'b, WorkspaceBody> = with alloc = alloc { Scratch::with_capacity(idx(self.total_bodies)) };
        self.for_each_body_row(|row| {
            with alloc = alloc { rows.push(WorkspaceBody { item: row.item, check: row.check, text: row.text, file: row.file }); }
        });
        rows.sort_unstable_by_key(|r| r.item);
        rows
    }

    /// Only mount shards whose rows or check proofs may differ from the other table.
    pub(crate) fn workspace_delta_rows<'b>(
        &self,
        other: &RunIds<'_>,
        oracle: &dyn ReuseOracle,
        alloc: Alloc<'b>,
    ) -> Result<Scratch<'b, WorkspaceBody>, TableError> {
        let changed = oracle.changed_page_mask().filter(|(bits, _)| self.page_bits == *bits && other.page_bits == *bits);
        let mut rows = with alloc = alloc { Scratch::new() };
        for (slot, dir) in self.shards.dir().iter().enumerate() {
            if let Some((_, changed)) = changed {
                if other.shards.dir_row(dir.bucket).map_or(false, |prior| prior.key == dir.key) && dir.page_mask.iter().zip(changed).all(|(&pages, edited)| pages & edited == 0) {
                    continue;
                }
            }
            let shard = self.shards.mount_slot(slot)?;
            for (at, bytes) in shard.bodies.chunks_exact(BODY_ROW).enumerate() {
                let row = decode_body(bytes, at)?;
                with alloc = alloc { rows.push(WorkspaceBody { item: row.item, check: row.check, text: row.text, file: row.file }); }
            }
        }
        rows.sort_unstable_by_key(|row| row.item.0);
        Ok(rows)
    }

    pub(crate) fn workspace_body_key(&self, item: ItemKey) -> Option<ContentId> {
        self.body(item).map(|row| row.key)
    }

    /// Every workspace body row with its key and verdict, sorted by `item`, in `alloc`.
    fn body_rows<'b>(&self, alloc: Alloc<'b>) -> Scratch<'b, BodyRow> {
        let mut rows: Scratch<'b, BodyRow> = with alloc = alloc { Scratch::with_capacity(idx(self.total_bodies).min(4096)) };
        self.for_each_body_row(|row| with alloc = alloc { rows.push(row) });
        rows.sort_unstable_by_key(|r| r.item);
        rows
    }

    /// Writes ONLY dirty `BZRC` v1 radix shards, then the thin external `BZRM` v6 manifest at
    /// `table_key(cert, self.toolchain, tools)`, then `store.index_beside(cx, manifest_key, &all_shard_keys)`
    /// so every shard (both freshly written and reused!) survives `Liveness::Reached` GC.
    pub(crate) fn put(&self, cx: &Cx, store: &mut dyn Store<'_>, cert: Key, tools: &[Tool; blaze_drive::key::KINDS], scratch: Alloc<'_>) -> Result<(), RunIdsError<'static>> {
        let _cx = cx.span("run ids: write sharded body id table");
        let dir_rows = self.shards.dir();
        let mut shard_keys: Scratch<'_, Key> = with alloc = scratch { Scratch::with_capacity(dir_rows.len()) };
        for (slot_idx, dir) in dir_rows.iter().enumerate() {
            with alloc = scratch { shard_keys.push(dir.key); }
            if bucket_bit_set(self.dirty_mask, dir.bucket) {
                let shard = self.shards.mount_slot(slot_idx).map_err(RunIdsError::Table)?;
                store.put(cx, dir.key, shard.raw).map_err(|why| RunIdsError::TableStore { cert, why })?;
            }
        }
        let manifest_key = table_key(cert, self.toolchain, tools);
        let manifest = self.write_manifest(scratch);
        store.put(cx, manifest_key, &manifest).map_err(|why| RunIdsError::TableStore { cert, why })?;
        if !shard_keys.is_empty() {
            store.index_beside(cx, manifest_key, shard_keys.as_slice()).map_err(|why| RunIdsError::TableStore { cert, why })?;
        }
        Ok(())
    }

    /// Reads the `BZRM` v6 manifest at `table_key(cert, toolchain, tools)` and binds its `BZRC`
    /// shards lazily over `snapshot` (ZERO eager shard gets, ZERO eager shard verification).
    pub(crate) fn from_record_with_snapshot<'m: 'a>(
        cx: &Cx,
        store: &mut dyn Store<'m>,
        snapshot: &'a crate::store::StoreSnapshot,
        cert: Key,
        toolchain: ToolchainId,
        tools: &[Tool; blaze_drive::key::KINDS],
        bump: Bump<'a>,
    ) -> Result<Option<RunIds<'a>>, RunIdsError<'static>> {
        let _cx = cx.span("run ids: read sharded body id table (lazy snapshot)");
        let held = store.get(cx, table_key(cert, toolchain, tools)).map_err(|why| RunIdsError::TableStore { cert, why })?;
        let Some(held) = held else { return Ok(None) };
        let ids = RunIds::read_with_snapshot(held.bytes, snapshot, bump).map_err(RunIdsError::Table)?;
        if ids.toolchain != toolchain {
            return Err(RunIdsError::Table(TableError::OtherToolchain));
        }
        Ok(Some(ids))
    }

    /// Reads the `BZRM` v6 table of certificate `cert` through `store`.
    /// When `flags == 0` (external shards) and no [`StoreSnapshot`] was supplied, borrows each
    /// shard's slice from `store` for `'m: 'a` and verifies each shard lazily on first mount via
    /// `PublishOnce`. Prefer [`RunIds::from_record_with_snapshot`] for 0-get lazy mounting.
    pub(crate) fn from_record<'m: 'a>(
        cx: &Cx,
        store: &mut dyn Store<'m>,
        cert: Key,
        toolchain: ToolchainId,
        tools: &[Tool; blaze_drive::key::KINDS],
        bump: Bump<'a>,
    ) -> Result<Option<RunIds<'a>>, RunIdsError<'static>> {
        let _cx = cx.span("run ids: read the body id table");
        let held = store.get(cx, table_key(cert, toolchain, tools)).map_err(|why| RunIdsError::TableStore { cert, why })?;
        let Some(held) = held else { return Ok(None) };
        let parsed = parse_manifest(held.bytes, bump).map_err(RunIdsError::Table)?;
        if parsed.toolchain != toolchain {
            return Err(RunIdsError::Table(TableError::OtherToolchain));
        }
        if (parsed.flags & MANIFEST_FLAG_BUNDLED) != 0 {
            let ids = RunIds::read(held.bytes, bump).map_err(RunIdsError::Table)?;
            return Ok(Some(ids));
        }
        let shards: &'a ShardTable<'a> = if parsed.dir.is_empty() {
            bump.alloc_val(ShardTable::empty())
        } else {
            let mut bucket_to_slot = [u16::MAX; SHARD_COUNT];
            let mut raw_slices: Vec<&'a [u8], Bump<'a>> = Vec::with_capacity_in(parsed.dir.len(), bump);
            let mut slots: Vec<bstd::sync::PublishOnce<Result<VerifiedShard<'a>, TableError>>, Bump<'a>> =
                Vec::with_capacity_in(parsed.dir.len(), bump);
            for (slot_idx, d) in (0u16..).zip(parsed.dir.iter()) {
                bucket_to_slot[usize::from(d.bucket)] = slot_idx;
                let shard_held = store
                    .get(cx, d.key)
                    .map_err(|why| RunIdsError::TableStore { cert, why })?
                    .ok_or_else(|| RunIdsError::Table(TableError::MissingShard { bucket: d.bucket, key: d.key }))?;
                raw_slices.push(shard_held.bytes);
                slots.push(bstd::sync::PublishOnce::new());
            }
            bump.alloc_val(ShardTable {
                dir: parsed.dir,
                bucket_to_slot,
                slots: slots.into_bump_slice(),
                source: ShardSource::InMemory(raw_slices.into_bump_slice()),
            })
        };
        let toolchain_read = Read { fact: toolchain_fact(), digest: parsed.toolchain.0 };
        Ok(Some(RunIds {
            toolchain: parsed.toolchain,
            toolchain_read,
            producers: parsed.producers,
            page_bits: parsed.page_bits,
            locked_reads_checkout: (parsed.flags & MANIFEST_FLAG_LOCKED_READS_CHECKOUT) != 0,
            total_bodies: parsed.total_bodies,
            total_edges: parsed.total_edges,
            crates: parsed.crates,
            grains: parsed.grains,
            crate_digests: parsed.crate_digests,
            crate_digest_bytes: parsed.crate_digest_bytes,
            shards,
            dirty_mask: [0; 4],
            today: parsed.today,
            slots: ProofSlots::new(bump),
            from: None,
        }))
    }

    /// Why the workspace body `item` has no reads, when it has none.
    pub(crate) fn missing(&self, item: ItemKey) -> Option<Missing> {
        match self.body(item)?.checked {
            Checked::Absent(missing) => Some(missing),
            Checked::Clean | Checked::Typed { .. } | Checked::Errors { .. } | Checked::Incomplete { .. } => None,
        }
    }

    /// Read-only `Send + Sync` view over this table's immutable manifest + lock-free shard table
    /// for parallel code workers (`engine_body_record.rs` `SnapshotTyped`).
    pub(crate) fn lookup(&self) -> IdsLookup<'a> {
        IdsLookup {
            toolchain: self.toolchain,
            toolchain_read: self.toolchain_read,
            producers: self.producers,
            crates: self.crates,
            grains: self.grains,
            crate_digests: self.crate_digests,
            shards: self.shards,
            today: self.today,
        }
    }

    /// The grain `item`'s body is keyed at; `None`: its key's prefix is of no crate of the list.
    pub(crate) fn grain(&self, item: ItemKey) -> Option<Grain> {
        self.lookup().grain(item)
    }

    /// What the store holds of the workspace body `item`'s check today; `None`: `item` is no
    /// workspace body the command named.
    pub(crate) fn checked(&self, item: ItemKey) -> Option<Checked> {
        self.body(item).map(|row| row.checked)
    }

    /// The `BodyCheck` (or `Signature`) task of the workspace body `item`'s row; `None`: no row.
    pub(crate) fn check_of(&self, item: ItemKey) -> Option<Name> {
        self.lookup().check_of(item)
    }

    /// THE GATE, asked at the call (states.md item 13): the proof that the fn `item` may run,
    /// by its grain.
    pub(crate) fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
        if is_synthetic_item_key(item) {
            return Ok(Runnable::synthetic(item));
        }
        let Some(row) = self.crate_of(item) else { return Err(NotRunnable::NoGrain { function: item }) };
        match row.grain {
            CrateGrain::Toolchain => Ok(Runnable::toolchain(item)),
            CrateGrain::Locked(_) => Ok(Runnable::locked(item)),
            CrateGrain::Workspace(_) => match self.body(item) {
                Some(row) => {
                    let ran = row.checked.runs(item)?;
                    self.proof_of(row.check).map_err(NotRunnable::Unread)?;
                    Ok(ran)
                }
                None => Err(NotRunnable::NoRow(self.no_row(item))),
            },
        }
    }

    /// What the table holds beside the workspace fn `item` it has no body row for ([`NoRow`]).
    /// Reads `under_called` straight from the manifest's `crate_digests` (ZERO shard mount!).
    pub(crate) fn no_row(&self, item: ItemKey) -> NoRow {
        let called = prefix_of(item);
        let mut held = NoRow { called, crates: [[0; 8]; NO_ROW_CRATES], named: 0, workspace: 0, called_held: false, under_called: 0 };
        for (b, tag) in self.crates.chunks_exact(CRATE_ROW).zip(self.grains.iter().copied()) {
            let Some(row) = lookup_row(crate_row(b, tag)) else { return held };
            if !matches!(row.grain, CrateGrain::Workspace(_)) {
                continue;
            }
            if usize::from(held.named) < NO_ROW_CRATES {
                held.crates[usize::from(held.named)] = row.prefix;
                held.named += 1;
            }
            held.workspace = held.workspace.saturating_add(1);
            held.called_held |= row.prefix == called;
        }
        held.under_called = self
            .crate_digests
            .binary_search_by_key(&called, |r| r.prefix)
            .ok()
            .map_or(0, |at| self.crate_digests[at].body_count);
        held
    }

    /// The crate row whose prefix is `item`'s: a binary search over the manifest's crate rows.
    fn crate_of(&self, item: ItemKey) -> Option<CrateRow> {
        if is_synthetic_item_key(item) {
            return None;
        }
        let prefix = prefix_of(item);
        let n = self.crates.len() / CRATE_ROW;
        let at = search(n, |i| Some(self.crates.get(i * CRATE_ROW..i * CRATE_ROW + 8)?.cmp(&prefix[..])))?;
        lookup_row(crate_row(self.crates.get(at * CRATE_ROW..(at + 1) * CRATE_ROW)?, *self.grains.get(at)?))
    }

    /// The body row of `item`: lazily mounts ONLY bucket `body_bucket(item)` via `PublishOnce`.
    fn body(&self, item: ItemKey) -> Option<BodyRow> {
        let bytes = self.shards.body_bytes_of(item)?;
        lookup_row(decode_body(bytes, 0))
    }

    /// The crate row of the crate `key` (its prefix's row, when the row is that crate's).
    fn crate_by_key(&self, key: CrateItemKey) -> Option<CrateRow> {
        let prefix = key.prefix();
        let n = self.crates.len() / CRATE_ROW;
        let at = search(n, |i| Some(self.crates.get(i * CRATE_ROW..i * CRATE_ROW + 8)?.cmp(&prefix[..])))?;
        let row = lookup_row(crate_row(self.crates.get(at * CRATE_ROW..(at + 1) * CRATE_ROW)?, *self.grains.get(at)?))?;
        (row.key == key).then_some(row)
    }

    /// `fact`'s row of today's table, borrowed from it.
    fn today_row(&self, fact: &[u8; 32]) -> Option<&Read> {
        self.today.binary_search_by_key(fact, |read| read.fact).ok().map(|at| &self.today[at])
    }
}

/// Shared crate-row + today-facts builder used by both `build_scoped` and `build_sharded_delta`.
/// Respects `reuse.unit_graph_unchanged()`: when `UnitGraph` changed, recomputes locked dep
/// closures fresh while still reusing unchanged workspace `CrateScope` reads.
#[expect(clippy::too_many_arguments, reason = "shared crate-row builder")]
fn build_crate_rows<'n, 'a, C: CrateTable<'n> + ?Sized>(
    crates: &C,
    toolchain: ToolchainId,
    scoped: Option<&crate::engine_check::ScopedUnits>,
    tools: &[Tool; blaze_drive::key::KINDS],
    answer: &mut dyn Answer,
    previous: Option<&RunIds<'_>>,
    reuse: Option<&dyn ReuseOracle>,
    bump: Bump<'a>,
) -> Result<(Scratch<'a, CrateRow>, Vec<Read, Bump<'a>>, ContentId, Read, bool), RunIdsError<'n>> {
    let alloc = bump.alloc();
    let producers = producers_of(tools);
    let toolchain_read = Read { fact: toolchain_fact(), digest: toolchain.0 };
    let mut facts: Vec<Read, Bump<'a>> = Vec::new_in(bump);
    facts.push(toolchain_read);

    let n = crates.len();
    let unit_graph_ok = reuse.map_or(false, |oracle| oracle.unit_graph_unchanged());
    let reuse_locked = previous.map_or(false, |prev| !prev.locked_reads_checkout)
        && unit_graph_ok
        && (0..n).all(|at| {
            if scoped.map_or(false, |s| !s.allows(at)) {
                return true;
            }
            match crates.place(at) {
                Place::Fetched { .. } => matches!(
                    previous.and_then(|prev| prev.crate_by_key(crates.key(at))),
                    Some(CrateRow { grain: CrateGrain::Locked(_), .. })
                ),
                Place::CheckoutDep => false,
                Place::Toolchain | Place::Checkout | Place::Unplaced { .. } => true,
            }
        });
    let (digests, locked_reads_checkout) = if reuse_locked {
        (with alloc = alloc { Scratch::new() }, false)
    } else {
        locked_digests(crates, toolchain, scoped, answer, alloc)?
    };
    let mut rows: Scratch<'a, CrateRow> = with alloc = alloc { Scratch::with_capacity(n) };
    for at in 0..n {
        if scoped.map_or(false, |s| !s.allows(at)) {
            continue;
        }
        let key = crates.key(at);
        let grain = match crates.place(at) {
            Place::Toolchain => CrateGrain::Toolchain,
            Place::Fetched { .. } if reuse_locked => {
                let read = match previous.and_then(|prev| prev.crate_by_key(key)) {
                    Some(CrateRow { grain: CrateGrain::Locked(read), .. }) => read,
                    Some(CrateRow { grain: CrateGrain::Toolchain | CrateGrain::Workspace(_), .. }) | None => {
                        return Err(RunIdsError::Unplaced {
                            krate: crates.name(at),
                            why: "the previous locked digest disappeared during reuse",
                        });
                    }
                };
                facts.push(read);
                CrateGrain::Locked(read)
            }
            Place::Fetched { .. } | Place::CheckoutDep => {
                let digest = digests.get(at).copied().unwrap_or(ABSENT.0);
                let read = Read { fact: locked_fact(key), digest };
                facts.push(read);
                CrateGrain::Locked(read)
            }
            Place::Checkout => {
                let scope = blaze_drive::key::crate_scope_name(&key);
                let prior = || match previous?.crate_by_key(key)?.grain {
                    CrateGrain::Workspace(read) => Some(read),
                    CrateGrain::Toolchain | CrateGrain::Locked(_) => None,
                };
                let today = || answer.out(scope)
                    .map(|out| out.map(|id| Read { fact: fact_of(scope), digest: id.0 }))
                    .map_err(|why| RunIdsError::EngineAnswer { name: scope, why });
                let read = if previous.is_some() && reuse.map_or(false, |oracle| oracle.unchanged(scope)) {
                    match prior() {
                        Some(read) => read,
                        None => today()?,
                    }
                } else {
                    today()?.or_else(|| prior().flatten())
                };
                facts.extend(read);
                CrateGrain::Workspace(read)
            }
            Place::Unplaced { why } => return Err(RunIdsError::Unplaced { krate: crates.name(at), why }),
        };
        with alloc = alloc { rows.push(CrateRow { prefix: key.prefix(), key, grain }); }
    }
    rows.sort_unstable_by_key(|row| row.prefix);
    if let Some(pair) = rows.windows(2).find(|pair| pair[0].prefix == pair[1].prefix) {
        let name = |key: CrateItemKey| (0..n).find(|at| crates.key(*at) == key).map_or("<unnamed>", |at| crates.name(at));
        return Err(RunIdsError::PrefixClash { first: name(pair[0].key), second: name(pair[1].key), prefix: pair[0].prefix });
    }

    facts.sort_unstable();
    facts.dedup();
    if let Some(pair) = facts.windows(2).find(|pair| pair[0].fact == pair[1].fact) {
        return Err(RunIdsError::TwoDigests { fact: pair[0].fact });
    }

    Ok((rows, facts, producers, toolchain_read, locked_reads_checkout))
}

/// The first of `n` rows where `before(i)` is false, `before` true on a prefix: O(log n).
fn partition(n: usize, before: impl Fn(usize) -> Option<bool>) -> Option<usize> {
    let (mut lo, mut hi) = (0usize, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if before(mid)? { lo = mid + 1 } else { hi = mid }
    }
    Some(lo)
}

/// The row of `n` sorted rows where `order(i)` is `Equal`: a binary search, O(log n).
fn search(n: usize, order: impl Fn(usize) -> Option<core::cmp::Ordering>) -> Option<usize> {
    let (mut lo, mut hi) = (0usize, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match order(mid)? {
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
            core::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

/// A cell read's fact: its name and cell as 32 bytes (beside [`fact_of`] for a whole read).
pub(crate) fn cell_fact(name: Name, cell: Cell) -> [u8; 32] {
    let mut h = Hasher::new(DRIVE_CELL_FACT_DOMAIN);
    h.update(&[name.kind.wire_byte()]).id(&name.subject).update(&cell.0);
    h.finish().0
}

/// Each crate's closure digest (the module doc, case 2), by row: a locked crate's over its key,
/// its pack and its dependencies' digests; a toolchain crate's the toolchain's id; a checkout
/// crate's [`ABSENT`] (never read: its bodies are keyed by their checks). Iterative, each crate
/// hashed once: O(crates + dependency edges).
fn locked_digests<'n, 'a, C: CrateTable<'n> + ?Sized>(
    crates: &C,
    toolchain: ToolchainId,
    scoped: Option<&crate::engine_check::ScopedUnits>,
    answer: &dyn Answer,
    alloc: Alloc<'a>,
) -> Result<(Scratch<'a, [u8; 32]>, bool), RunIdsError<'n>> {
    const UNSEEN: u8 = 0;
    const OPEN: u8 = 1;
    const DONE: u8 = 2;
    let n = crates.len();
    let mut digests: Scratch<'a, [u8; 32]> = with alloc = alloc { Scratch::with_capacity(n) };
    with alloc = alloc { digests.resize(n, ABSENT.0); }
    let mut state: Scratch<'a, u8> = with alloc = alloc { Scratch::with_capacity(n) };
    with alloc = alloc { state.resize(n, UNSEEN); }
    let mut deps: Scratch<'a, usize> = with alloc = alloc { Scratch::new() };
    let mut reads_checkout = false;
    // (row, nearest locked/checkout-dep requester for errors, its dependencies pushed)
    let mut stack: Scratch<'a, (usize, usize, bool)> = with alloc = alloc { Scratch::new() };
    for root in 0..n {
        if scoped.map_or(false, |s| !s.allows(root))
            || !matches!(crates.place(root), Place::Fetched { .. } | Place::CheckoutDep)
            || state.get(root).copied() == Some(DONE)
        {
            continue;
        }
        with alloc = alloc { stack.push((root, root, false)); }
        while let Some((at, requester, expanded)) = stack.pop() {
            let Some(&at_state) = state.get(at) else {
                continue;
            };
            if at_state == DONE {
                continue;
            }
            let place = crates.place(at);
            if !matches!(place, Place::Fetched { .. } | Place::CheckoutDep | Place::Checkout) {
                // Only locked, checkout-dep, or checkout crates reached from one are pushed.
                if let Some(slot) = state.get_mut(at) {
                    *slot = DONE;
                }
                continue;
            }
            deps.clear();
            crates.each_dep(at, &mut |dep| with alloc = alloc { deps.push(dep) });
            if !expanded {
                if at_state == OPEN {
                    return Err(RunIdsError::Cycle { krate: crates.name(at) });
                }
                if matches!(place, Place::CheckoutDep | Place::Checkout) {
                    reads_checkout = true;
                    let scope = blaze_drive::key::crate_scope_name(&crates.key(at));
                    let own_digest = match answer.checkout_dep_digest(scope, alloc)? {
                        Some(digest) => digest,
                        None if place == Place::Checkout => {
                            return Err(RunIdsError::LockedReadsWorkspace {
                                krate: crates.name(requester),
                                dep: crates.name(at),
                            });
                        }
                        None => {
                            return Err(RunIdsError::Unplaced {
                                krate: crates.name(at),
                                why: "a non-member checkout crate whose `CrateScope` inputs are not known today",
                            });
                        }
                    };
                    if let Some(slot) = digests.get_mut(at) {
                        *slot = own_digest;
                    }
                }
                if let Some(slot) = state.get_mut(at) {
                    *slot = OPEN;
                }
                with alloc = alloc { stack.push((at, requester, true)); }
                let dep_requester = if matches!(place, Place::Fetched { .. } | Place::CheckoutDep) {
                    at
                } else {
                    requester
                };
                for dep in deps.iter().copied() {
                    let Some(&dep_state) = state.get(dep) else {
                        return Err(RunIdsError::NoRow { krate: crates.name(at), dep });
                    };
                    match crates.place(dep) {
                        Place::Toolchain => {
                            if let Some(slot) = digests.get_mut(dep) {
                                *slot = toolchain.0;
                            }
                            if let Some(slot) = state.get_mut(dep) {
                                *slot = DONE;
                            }
                        }
                        Place::Unplaced { why } => return Err(RunIdsError::Unplaced { krate: crates.name(dep), why }),
                        Place::Fetched { .. } | Place::CheckoutDep | Place::Checkout if dep_state == OPEN => {
                            return Err(RunIdsError::Cycle { krate: crates.name(dep) });
                        }
                        Place::Fetched { .. } | Place::CheckoutDep | Place::Checkout if dep_state == UNSEEN => {
                            with alloc = alloc { stack.push((dep, dep_requester, false)); }
                        }
                        Place::Fetched { .. } | Place::CheckoutDep | Place::Checkout => {}
                    }
                }
                continue;
            }
            let dep_count = u64::try_from(deps.len()).unwrap_or(u64::MAX).to_le_bytes();
            let digest = match place {
                Place::Fetched { source, files } => {
                    let mut h = Hasher::new(LOCKED_DIGEST_DOMAIN);
                    h.id(&crates.key(at).0).id(&source).update(&files);
                    h.update(&dep_count);
                    for dep in deps.iter().copied() {
                        if let Some(dep_digest) = digests.get(dep) {
                            h.update(dep_digest);
                        }
                    }
                    h.finish().0
                }
                Place::CheckoutDep | Place::Checkout => {
                    let own_digest = digests.get(at).copied().unwrap_or(ABSENT.0);
                    let mut h = Hasher::new(CHECKOUT_DEP_DIGEST_DOMAIN);
                    h.id(&crates.key(at).0).update(&own_digest);
                    h.update(&dep_count);
                    for dep in deps.iter().copied() {
                        if let Some(dep_digest) = digests.get(dep) {
                            h.update(dep_digest);
                        }
                    }
                    h.finish().0
                }
                Place::Toolchain => toolchain.0,
                Place::Unplaced { why } => return Err(RunIdsError::Unplaced { krate: crates.name(at), why }),
            };
            if let Some(slot) = digests.get_mut(at) {
                *slot = digest;
            }
            if let Some(slot) = state.get_mut(at) {
                *slot = DONE;
            }
        }
    }
    Ok((digests, reads_checkout))
}

impl BodyIds for RunIds<'_> {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        if is_synthetic_item_key(item) {
            let mut h = Hasher::new(SYNTHETIC_BODY_DOMAIN);
            h.id(&self.producers).update(&self.toolchain.0).update(&item.0.to_be_bytes());
            return Some(BodyId { key: h.finish(), reads: core::slice::from_ref(&self.toolchain_read) });
        }
        let row = self.crate_of(item)?;
        match row.grain {
            CrateGrain::Toolchain => {
                let mut h = Hasher::new(TOOLCHAIN_BODY_DOMAIN);
                h.id(&self.producers).update(&self.toolchain.0).id(&row.key.0).update(&item.0.to_be_bytes());
                Some(BodyId { key: h.finish(), reads: core::slice::from_ref(&self.toolchain_read) })
            }
            CrateGrain::Locked(read) => {
                let mut h = Hasher::new(LOCKED_BODY_DOMAIN);
                h.id(&self.producers).id(&row.key.0).update(&item.0.to_be_bytes());
                // The crate's read is in today's table (`new` files every locked crate's read
                // there, one digest a fact): borrowed from it, the table's own.
                let read = self.today_row(&read.fact)?;
                Some(BodyId { key: h.finish(), reads: core::slice::from_ref(read) })
            }
            // No record valid today: no reads (the walk's `Unkeyed::NoRecord`). Else ONE read,
            // the check's proof, read by need (the gate read it already for a stepped body); one
            // that cannot be read is no id (the gate said why first, `NotRunnable::Unread`).
            CrateGrain::Workspace(_) => {
                let body = self.body(item)?;
                if matches!(body.checked, Checked::Absent(_)) {
                    return Some(BodyId { key: body.key, reads: &[] });
                }
                let proof = self.proof_of(body.check).ok()?;
                Some(BodyId { key: body.key, reads: core::slice::from_ref(&proof.read) })
            }
        }
    }

    /// A crate's fact from today's table; a workspace body's proof fact from its slot, its
    /// digest today the fold over today's digests ([`Proof::today`]), read by need.
    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        if let Some(read) = self.today_row(fact) {
            return Some(read.digest);
        }
        let slot = self.slots.slot_for_fact(self.shards, fact)?;
        self.settled(slot).ok().map(|proof| proof.today)
    }

    fn crate_fact(&self, item: ItemKey) -> Option<Read> {
        match self.crate_of(item)?.grain {
            CrateGrain::Toolchain => Some(self.toolchain_read),
            CrateGrain::Locked(read) => Some(read),
            CrateGrain::Workspace(read) => read,
        }
    }

    /// A crate of the pinned toolchain's shelf is the toolchain's (store/roots.rs
    /// `Rooted<Toolchain>`); a locked or workspace crate, and an item of no crate, the program's.
    fn class(&self, item: ItemKey) -> CodeClass {
        match self.crate_of(item).map(|row| row.grain) {
            Some(CrateGrain::Toolchain) => CodeClass::Toolchain,
            Some(CrateGrain::Locked(_) | CrateGrain::Workspace(_)) | None => CodeClass::Program,
        }
    }
}

#[cfg(test)]
mod delta_tests {
    use super::{
        Alloc, Answer, Asked, BodyFacts, BodyIds, BodyReads, BodyScratch, CapVec, Cell, Checked,
        CodeClass, ContentId, Covariant, CrateItemKey, CrateTable, Cx, Edge, Grain, ItemKey, Kind,
        LastError, Most, Name, NonZeroU32, Place, Production, Proof, ProofFold, ReadsFrom,
        ReuseOracle, RunIds, RunIdsError, Scratch, Seen, SyncAnswer, SyncWalkError, Today, Tool,
        ToolchainId, UnitRoot, UnitView, Unread, Vec, ViewKey, WalkFrom, Walked, at_view,
        body_fact, views_of_for, workspace_of_delta, workspace_of_scoped, workspace_of_scoped_sync,
    };
    use core::cell::Cell as CoreCell;

    const CORE_B: u8 = 0x11;
    const DEP_B: u8 = 0x21;
    const CRATE_A: u8 = 0x31;
    const CRATE_A_TEST: u8 = 0x32;
    const CRATE_B: u8 = 0x33;

    struct CrateDef {
        byte: u8,
        name: &'static str,
        place: Place,
        deps: &'static [usize],
    }

    struct MemCrates<'a>(&'a [CrateDef]);

    impl CrateTable<'static> for MemCrates<'_> {
        fn len(&self) -> usize {
            self.0.len()
        }
        fn key(&self, at: usize) -> CrateItemKey {
            let byte = self.0.get(at).map_or(0, |row| row.byte);
            CrateItemKey(ContentId([byte; 32]))
        }
        fn name(&self, at: usize) -> &'static str {
            self.0.get(at).map_or("", |row| row.name)
        }
        fn place(&self, at: usize) -> Place {
            self.0.get(at).map_or(Place::Toolchain, |row| row.place)
        }
        fn each_dep(&self, at: usize, each: &mut dyn FnMut(usize)) {
            if let Some(row) = self.0.get(at) {
                for &dep in row.deps {
                    each(dep);
                }
            }
        }
    }

    const CRATES: [CrateDef; 5] = [
        CrateDef { byte: CORE_B, name: "core", place: Place::Toolchain, deps: &[] },
        CrateDef { byte: DEP_B, name: "dep", place: Place::Fetched { source: ContentId([DEP_B; 32]), files: [0xee; 32] }, deps: &[0] },
        CrateDef { byte: CRATE_A, name: "crate_a", place: Place::Checkout, deps: &[1, 0] },
        CrateDef { byte: CRATE_A_TEST, name: "crate_a_test", place: Place::Checkout, deps: &[1, 0] },
        CrateDef { byte: CRATE_B, name: "crate_b", place: Place::Checkout, deps: &[2, 0] },
    ];

    fn item_key(byte: u8, low: u64) -> ItemKey {
        let mut b = [byte; 16];
        if let Some(tail) = b.get_mut(8..16) {
            tail.copy_from_slice(&low.to_be_bytes());
        }
        ItemKey(u128::from_be_bytes(b))
    }

    fn test_tools() -> [Tool; blaze_drive::key::KINDS] {
        core::array::from_fn(|at| Tool(ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])))
    }

    fn part(name: Name, locate: blaze_drive::Locate) -> blaze_drive::Part {
        blaze_drive::Part { name, locate, place: 0 }
    }

    struct CheckEntry<'a> {
        name: Name,
        facts: BodyFacts,
        covers: Scratch<'a, ItemKey>,
    }

    struct TreeEntry<'a> {
        name: Name,
        parts: Scratch<'a, blaze_drive::Part>,
    }

    struct SpyAnswer<'a> {
        trees: Covariant<'a, CapVec<TreeEntry<'a>>>,
        checks: Covariant<'a, CapVec<CheckEntry<'a>>>,
        outs: Covariant<'a, CapVec<(Name, ContentId)>>,
        skipped: Covariant<'a, CapVec<Name>>,
        opens: CoreCell<usize>,
        body_reads: CoreCell<usize>,
        out_reads: CoreCell<usize>,
    }

    impl<'a> SpyAnswer<'a> {
        fn new(alloc: Alloc<'a>) -> Self {
            Self {
                trees: Covariant::new(CapVec::new(), alloc),
                checks: Covariant::new(CapVec::new(), alloc),
                outs: Covariant::new(CapVec::new(), alloc),
                skipped: Covariant::new(CapVec::new(), alloc),
                opens: CoreCell::new(0),
                body_reads: CoreCell::new(0),
                out_reads: CoreCell::new(0),
            }
        }

        fn reset_counts(&self) {
            self.opens.set(0);
            self.body_reads.set(0);
            self.out_reads.set(0);
        }

        fn set_tree(&mut self, name: Name, parts: &[blaze_drive::Part], alloc: Alloc<'a>) {
            let mut list = with alloc = alloc { Scratch::with_capacity(parts.len()) };
            with alloc = alloc { list.extend_from_slice(parts); }
            if let Some(entry) = self.trees.iter_mut().find(|entry| entry.name == name) {
                entry.parts = list;
            } else {
                let owner = self.trees.get().1;
                with alloc = owner { self.trees.push(TreeEntry { name, parts: list }); }
            }
        }

        fn set_check(&mut self, name: Name, facts: BodyFacts, covers: &[ItemKey], alloc: Alloc<'a>) {
            let mut list = with alloc = alloc { Scratch::with_capacity(covers.len()) };
            with alloc = alloc { list.extend_from_slice(covers); }
            if let Some(entry) = self.checks.iter_mut().find(|entry| entry.name == name) {
                entry.facts = facts;
                entry.covers = list;
            } else {
                let owner = self.checks.get().1;
                with alloc = owner { self.checks.push(CheckEntry { name, facts, covers: list }); }
            }
        }

        fn remove_check(&mut self, name: Name) {
            if let Some(at) = self.checks.iter().position(|entry| entry.name == name) {
                self.checks.remove_swap(at);
            }
        }

        fn set_out(&mut self, name: Name, out: ContentId) {
            if let Some((_, slot)) = self.outs.iter_mut().find(|(n, _)| *n == name) {
                *slot = out;
            } else {
                let owner = self.outs.get().1;
                with alloc = owner { self.outs.push((name, out)); }
            }
        }
    }

    impl Today for SpyAnswer<'_> {
        fn out(&self, name: Name) -> Result<Option<ContentId>, LastError> {
            self.out_reads.set(self.out_reads.get().saturating_add(1));
            Ok(self.outs.iter().find(|(n, _)| *n == name).map(|(_, out)| *out))
        }
        fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
            None
        }
    }

    impl Answer for SpyAnswer<'_> {
        fn open(&mut self, _cx: &Cx, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
            self.opens.set(self.opens.get().saturating_add(1));
            let Some(entry) = self.trees.iter().find(|entry| entry.name == name) else { return Ok(false) };
            for p in entry.parts.iter().copied() {
                seen(Seen::Part(p))?;
            }
            seen(Seen::Payload(&[]))?;
            Ok(true)
        }
        fn skipped(&self, file: Name) -> bool {
            self.skipped.contains(&file)
        }
        fn body(
            &mut self,
            _cx: &Cx,
            check: Name,
            _tool: Tool,
            _known: Option<(ContentId, Name)>,
            out: &mut BodyScratch<'_>,
        ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
            self.body_reads.set(self.body_reads.get().saturating_add(1));
            out.clear();
            let Some(entry) = self.checks.iter().find(|entry| entry.name == check) else { return Ok(None) };
            out.extend_covers(entry.covers.iter().copied());
            Ok(Some(entry.facts))
        }
    }

    struct ChangedList<'a>(&'a [Name]);

    impl ReuseOracle for ChangedList<'_> {
        fn unchanged(&self, name: Name) -> bool {
            !self.0.contains(&name)
        }
    }

    fn unit_root(byte: u8, root: Name, is_test: bool) -> UnitRoot {
        UnitRoot {
            root,
            view: ViewKey::of_member(blaze_drive::view::MemberView::simple(&[byte], b"pkg", is_test)),
            prefix: CrateItemKey(ContentId([byte; 32])).prefix(),
            test_atom: blaze_expand::Tri::of(is_test),
        }
    }

    /// 1-line body edit in a multi-crate workspace with views, 0-cover `Signature` tasks,
    /// constructor `Signature` tasks, and failed checks: `workspace_of_delta` + `RunIds::from_walked`
    /// opens ZERO unchanged files/checks/crate-scopes and writes 100% byte-identical `BZRI` bytes
    /// to a fresh full `workspace_of_scoped` + `RunIds::new_scoped` build.
    #[test]
    fn incremental_run_ids_delta_is_byte_identical_and_skips_unchanged_records() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(3, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let alloc = blaze_own::testing::heap().alloc();
        let tools = test_tools();
        let body_tool = tools[Kind::BodyCheck.index()];
        let toolchain = ToolchainId([0x77; 32]);
        let crates = MemCrates(&CRATES);

        let rust = blaze_drive::Locate::File { edition: 2 };
        let src = blaze_drive::Locate::Source(ContentId([0x40; 32]));
        let pkg_a = Name::manifest(b"a/Cargo.toml");
        let pkg_b = Name::manifest(b"b/Cargo.toml");
        let a_lib = Name::file(b"a/src/lib.rs");
        let b_lib = Name::file(b"b/src/lib.rs");
        let b_extra = Name::file(b"b/src/extra.rs");
        let chk_a1 = Name::new(Kind::BodyCheck, ContentId([0x51; 32]));
        let sig_a_fn = Name::new(Kind::Signature, ContentId([0x52; 32])); // 0 covers (fn head)
        let sig_a_ctor = Name::new(Kind::Signature, ContentId([0x53; 32])); // constructor head
        let chk_b1 = Name::new(Kind::BodyCheck, ContentId([0x54; 32]));
        let chk_b_fail = Name::new(Kind::BodyCheck, ContentId([0x55; 32])); // failed check (0 covers)
        let chk_extra = Name::new(Kind::BodyCheck, ContentId([0x56; 32]));
        let chk_a_added = Name::new(Kind::BodyCheck, ContentId([0x57; 32]));

        let unit_a = unit_root(CRATE_A, a_lib, false);
        let unit_a_test = unit_root(CRATE_A_TEST, a_lib, true);
        let unit_b = unit_root(CRATE_B, b_lib, false);
        let units = [unit_a, unit_a_test, unit_b];
        let chk_a1_test = at_view(chk_a1, UnitView::At(unit_a_test.view));
        let scope_a = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A; 32])));
        let scope_a_test = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A_TEST; 32])));
        let scope_b = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_B; 32])));

        let mut ans = SpyAnswer::new(alloc);
        ans.set_tree(Name::units(), &[part(pkg_a, src), part(pkg_b, src)], alloc);
        ans.set_tree(pkg_a, &[part(a_lib, rust)], alloc);
        ans.set_tree(pkg_b, &[part(b_lib, rust)], alloc);
        ans.set_tree(a_lib, &[part(chk_a1, src), part(sig_a_fn, src), part(sig_a_ctor, src)], alloc);
        ans.set_tree(b_lib, &[part(chk_b1, src), part(chk_b_fail, src)], alloc);
        // `b_extra` exists in store already, NOT linked by `b_lib` yet.
        ans.set_tree(b_extra, &[part(chk_extra, src)], alloc);

        ans.set_check(chk_a1, BodyFacts { key: ContentId([0xa1; 32]), checked: Checked::Clean, text: ContentId([0xb1; 32]), file: a_lib }, &[item_key(CRATE_A, 1), item_key(CRATE_A, 2)], alloc);
        ans.set_check(chk_a1_test, BodyFacts { key: ContentId([0xa2; 32]), checked: Checked::Clean, text: ContentId([0xb1; 32]), file: a_lib }, &[item_key(CRATE_A_TEST, 1)], alloc);
        ans.set_check(sig_a_fn, BodyFacts { key: ContentId([0xa3; 32]), checked: Checked::Clean, text: ContentId([0xb2; 32]), file: a_lib }, &[], alloc);
        ans.set_check(sig_a_ctor, BodyFacts { key: ContentId([0xa4; 32]), checked: Checked::Clean, text: ContentId([0xb3; 32]), file: a_lib }, &[item_key(CRATE_A, 9), item_key(CRATE_A_TEST, 9)], alloc);
        ans.set_check(chk_b1, BodyFacts { key: ContentId([0xa5; 32]), checked: Checked::Clean, text: ContentId([0xb4; 32]), file: b_lib }, &[item_key(CRATE_B, 1)], alloc);
        ans.set_check(chk_b_fail, BodyFacts { key: ContentId([0xa6; 32]), checked: Checked::Errors { errors: NonZeroU32::MIN, first: 12 }, text: ContentId([0xb5; 32]), file: b_lib }, &[], alloc);
        ans.set_check(chk_extra, BodyFacts { key: ContentId([0xa7; 32]), checked: Checked::Clean, text: ContentId([0xb6; 32]), file: b_extra }, &[item_key(CRATE_B, 2)], alloc);

        ans.set_out(scope_a, ContentId([0xc1; 32]));
        ans.set_out(scope_a_test, ContentId([0xc2; 32]));
        ans.set_out(scope_b, ContentId([0xc3; 32]));

        // Initial baseline build.
        let Ok(base_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("base walk") };
        let Ok(prev_ids) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &base_walk.bodies, &base_walk.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("base RunIds") };
        assert!(prev_ids.matches_build(toolchain, &tools));

        // 1. 1-line body edit in `crate_a`: `chk_a1` and `scope_a` moved; `crate_b`, `sig_a_fn`,
        // `sig_a_ctor`, and `chk_a1_test` are unchanged (same edges).
        ans.set_check(
            chk_a1,
            BodyFacts { key: ContentId([0xd1; 32]), checked: Checked::Incomplete { rule: 99 }, text: ContentId([0xe1; 32]), file: a_lib },
            &[item_key(CRATE_A, 1)],
            alloc,
        );
        ans.set_out(scope_a, ContentId([0xf1; 32]));

        let changed = [chk_a1, scope_a];
        let oracle = ChangedList(&changed);
        ans.reset_counts();
        let Ok(delta_walk) = workspace_of_delta(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, &prev_ids, &oracle, alloc) else { panic!("delta walk 1") };
        let Ok(delta_ids) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &delta_walk, &mut ans, Some((&prev_ids, &oracle)), Most::USUAL, blaze_own::testing::bump()) else { panic!("delta RunIds 1") };
        assert_eq!(ans.opens.get(), 0, "1-line body edit with unchanged files must open 0 tree records");
        assert_eq!(ans.body_reads.get(), 1, "only the 1 changed check is read, once (no duplicate read in from_walked)");
        assert_eq!(ans.out_reads.get(), 1, "only the 1 changed CrateScope out is read");

        let Ok(fresh_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("fresh walk 1") };
        let Ok(fresh_ids) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &fresh_walk.bodies, &fresh_walk.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("fresh RunIds 1") };
        assert_eq!(delta_ids.write(alloc).as_slice(), fresh_ids.write(alloc).as_slice(), "1-line body edit delta must be 100% byte-identical to fresh RunIds");

        // 2. Structural edit (`same_edges == false`):
        // - `a_lib` adds `chk_a_added` and removes `sig_a_fn`.
        // - `b_lib` adds `mod extra;` pointing to `b_extra` whose own page is UNCHANGED (tests
        //   that newly reached unchanged files/checks are still opened and queried fresh!).
        ans.set_tree(a_lib, &[part(chk_a1, src), part(sig_a_ctor, src), part(chk_a_added, src)], alloc);
        ans.set_tree(b_lib, &[part(chk_b1, src), part(chk_b_fail, src), part(b_extra, rust)], alloc);
        ans.set_check(chk_a_added, BodyFacts { key: ContentId([0xd2; 32]), checked: Checked::Clean, text: ContentId([0xe2; 32]), file: a_lib }, &[item_key(CRATE_A, 42)], alloc);

        let changed2 = [a_lib, b_lib, chk_a_added];
        let oracle2 = ChangedList(&changed2);
        ans.reset_counts();
        let Ok(delta_walk2) = workspace_of_delta(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, &delta_ids, &oracle2, alloc) else { panic!("delta walk 2") };
        let Ok(delta_ids2) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &delta_walk2, &mut ans, Some((&delta_ids, &oracle2)), Most::USUAL, blaze_own::testing::bump()) else { panic!("delta RunIds 2") };
        // Opened: `a_lib`, `b_lib`, and newly reached `b_extra` (3); `Units`, `pkg_a`, `pkg_b` skipped!
        assert_eq!(ans.opens.get(), 3, "only changed files + newly reached file opened");
        // Body reads: 2 new plain (`chk_a_added`, `chk_extra`) + 1 new view (`chk_a_added` for
        // `unit_a_test`; rank-0 base holder `unit_a` and single-unit file `b_extra` are pruned by
        // `views_of_for` under `WalkFrom::Workspace`) = 3; all unchanged checks are skipped!
        assert_eq!(ans.body_reads.get(), 3, "unchanged checks and redundant base/single-unit views skipped");
        assert_eq!(ans.out_reads.get(), 0, "all CrateScopes unchanged");

        let Ok(fresh_walk2) = workspace_of_scoped(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("fresh walk 2") };
        let Ok(fresh_ids2) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &fresh_walk2.bodies, &fresh_walk2.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("fresh RunIds 2") };
        assert_eq!(delta_ids2.write(alloc).as_slice(), fresh_ids2.write(alloc).as_slice(), "structural edit delta must be 100% byte-identical to fresh RunIds");

        // 3. `PLACE_SKIPPED` toggle on `b_extra`: `b_extra`'s body must disappear from delta too.
        let owner = ans.skipped.get().1;
        with alloc = owner { ans.skipped.push(b_extra); }
        let changed3 = [b_extra];
        let oracle3 = ChangedList(&changed3);
        let Ok(delta_walk3) = workspace_of_delta(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, &delta_ids2, &oracle3, alloc) else { panic!("delta walk 3") };
        let Ok(delta_ids3) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &delta_walk3, &mut ans, Some((&delta_ids2, &oracle3)), Most::USUAL, blaze_own::testing::bump()) else { panic!("delta RunIds 3") };
        let Ok(fresh_walk3) = workspace_of_scoped(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("fresh walk 3") };
        let Ok(fresh_ids3) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &fresh_walk3.bodies, &fresh_walk3.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("fresh RunIds 3") };
        assert_eq!(delta_ids3.write(alloc).as_slice(), fresh_ids3.write(alloc).as_slice(), "PLACE_SKIPPED toggle delta must be 100% byte-identical to fresh RunIds");

        // 4. Scoped `WalkFrom::UnitRoots`: a changed `BodyCheck` that becomes `#[cfg(false)]`-cut
        // (`Answer::body` returns `Ok(None)`) drops its old row instead of carrying stale bytes.
        let scoped_units = [unit_a];
        let Ok(sc_base_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &scoped_units, WalkFrom::UnitRoots, None, alloc) else { panic!("scoped base walk") };
        let Ok(sc_prev_ids) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &sc_base_walk.bodies, &sc_base_walk.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("scoped base RunIds") };
        ans.remove_check(chk_a_added);
        let changed4 = [chk_a_added];
        let oracle4 = ChangedList(&changed4);
        let Ok(sc_delta_walk) = workspace_of_delta(&cx, &mut ans, body_tool, &scoped_units, WalkFrom::UnitRoots, &sc_prev_ids, &oracle4, alloc) else { panic!("scoped delta walk") };
        let Ok(sc_delta_ids) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &sc_delta_walk, &mut ans, Some((&sc_prev_ids, &oracle4)), Most::USUAL, blaze_own::testing::bump()) else { panic!("scoped delta RunIds") };
        let Ok(sc_fresh_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &scoped_units, WalkFrom::UnitRoots, None, alloc) else { panic!("scoped fresh walk") };
        let Ok(sc_fresh_ids) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &sc_fresh_walk.bodies, &sc_fresh_walk.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("scoped fresh RunIds") };
        assert_eq!(sc_delta_ids.write(alloc).as_slice(), sc_fresh_ids.write(alloc).as_slice(), "scoped cfg-cut delta must drop stale row and match fresh RunIds");
    }

    #[test]
    fn lazy_proof_slots_and_locked_reuse_stay_o_of_moved_and_stepped() {
        struct CountingCrates<'a> {
            inner: MemCrates<'a>,
            dep_calls: CoreCell<usize>,
        }
        impl CrateTable<'static> for CountingCrates<'_> {
            fn len(&self) -> usize {
                self.inner.len()
            }
            fn key(&self, at: usize) -> CrateItemKey {
                self.inner.key(at)
            }
            fn name(&self, at: usize) -> &'static str {
                self.inner.name(at)
            }
            fn place(&self, at: usize) -> Place {
                self.inner.place(at)
            }
            fn each_dep(&self, at: usize, each: &mut dyn FnMut(usize)) {
                self.dep_calls.set(self.dep_calls.get() + 1);
                self.inner.each_dep(at, each);
            }
        }
        struct StaticReads;
        impl BodyReads for StaticReads {
            fn proof(&self, check: Name, _most: u32) -> Result<Proof, Unread> {
                let mut fold = ProofFold::new(check);
                fold.read(&[0xab; 32], &ContentId([0x11; 32]), &ContentId([0x11; 32]));
                Ok(fold.finish())
            }
        }

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(9, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let alloc = blaze_own::testing::heap().alloc();
        let tools = test_tools();
        let body_tool = tools[Kind::BodyCheck.index()];
        let toolchain = ToolchainId([0x77; 32]);
        let crates = CountingCrates { inner: MemCrates(&CRATES), dep_calls: CoreCell::new(0) };

        let rust = blaze_drive::Locate::File { edition: 2 };
        let src = blaze_drive::Locate::Source(ContentId([0x40; 32]));
        let pkg_a = Name::manifest(b"a/Cargo.toml");
        let pkg_b = Name::manifest(b"b/Cargo.toml");
        let a_lib = Name::file(b"a/src/lib.rs");
        let b_lib = Name::file(b"b/src/lib.rs");
        let chk_a1 = Name::new(Kind::BodyCheck, ContentId([0x61; 32]));
        let chk_b1 = Name::new(Kind::BodyCheck, ContentId([0x62; 32]));
        let units = [unit_root(CRATE_A, a_lib, false), unit_root(CRATE_B, b_lib, false)];

        let mut ans = SpyAnswer::new(alloc);
        ans.set_tree(Name::units(), &[part(pkg_a, src), part(pkg_b, src)], alloc);
        ans.set_tree(pkg_a, &[part(a_lib, rust)], alloc);
        ans.set_tree(pkg_b, &[part(b_lib, rust)], alloc);
        ans.set_tree(a_lib, &[part(chk_a1, src)], alloc);
        ans.set_tree(b_lib, &[part(chk_b1, src)], alloc);
        ans.set_check(chk_a1, BodyFacts { key: ContentId([0xa1; 32]), checked: Checked::Clean, text: ContentId([0xb1; 32]), file: a_lib }, &[item_key(CRATE_A, 1)], alloc);
        ans.set_check(chk_b1, BodyFacts { key: ContentId([0xa2; 32]), checked: Checked::Clean, text: ContentId([0xb2; 32]), file: b_lib }, &[item_key(CRATE_B, 1)], alloc);
        ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A; 32]))), ContentId([0xc1; 32]));
        ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_B; 32]))), ContentId([0xc2; 32]));

        let Ok(base_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("base walk") };
        let Ok(base_ids) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &base_walk.bodies, &base_walk.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("base RunIds") };
        assert!(crates.dep_calls.get() > 0, "cold build computes locked dep closure");
        assert_eq!(base_ids.slots.checked_count(), 0, "new_scoped must not eagerly hash body_fact slots");
        assert!(!base_ids.slots.all_materialized(), "new_scoped must not eagerly build all slots");

        // Round-trip `RunIds::read` (delta anchor load) builds 0 proof slots.
        let base_bytes = base_ids.write(alloc);
        let Ok(prev_ids) = RunIds::read(base_bytes.as_slice(), blaze_own::testing::bump()) else { panic!("read prev") };
        assert_eq!(prev_ids.slots.checked_count(), 0, "RunIds::read must not eagerly build proof slots");
        assert!(!prev_ids.slots.all_materialized());

        // Delta build on 1-body edit reuses fetched locked dep closure (0 `each_dep` calls) and builds 0 slots.
        ans.set_check(chk_a1, BodyFacts { key: ContentId([0xd1; 32]), checked: Checked::Clean, text: ContentId([0xe1; 32]), file: a_lib }, &[item_key(CRATE_A, 1)], alloc);
        let changed = [chk_a1];
        let oracle = ChangedList(&changed);
        crates.dep_calls.set(0);
        ans.reset_counts();
        let Ok(delta_walk) = workspace_of_delta(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, &prev_ids, &oracle, alloc) else { panic!("delta walk") };
        let Ok(delta_ids) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &delta_walk, &mut ans, Some((&prev_ids, &oracle)), Most::USUAL, blaze_own::testing::bump()) else { panic!("delta RunIds") };
        assert_eq!(crates.dep_calls.get(), 0, "delta build must reuse locked dependency digests without re-walking deps");
        assert_eq!(ans.opens.get(), 0);
        assert_eq!(ans.body_reads.get(), 1);
        assert_eq!(delta_ids.slots.checked_count(), 0);
        assert!(!delta_ids.slots.all_materialized());

        // Byte-identical to fresh build.
        let Ok(fresh_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("fresh walk") };
        let Ok(fresh_ids) = RunIds::new_scoped(&cx, toolchain, &crates, None, &tools, &fresh_walk.bodies, &fresh_walk.edges, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("fresh RunIds") };
        assert_eq!(delta_ids.write(alloc).as_slice(), fresh_ids.write(alloc).as_slice());

        // Stepping 1 body settles only 1 slot without materializing `all`, and cold `today`
        // for the untouched check lazily builds `all` without double-counting the first check.
        let asked = Asked::default();
        let reads = StaticReads;
        let Ok(armed) = delta_ids.reading::<Production>(ReadsFrom::new(&reads, &asked, Most::USUAL)) else { panic!("arm reading") };
        assert!(armed.runnable(item_key(CRATE_A, 1)).is_ok());
        let Some(body_id) = armed.body_check(item_key(CRATE_A, 1)) else { panic!("body_check") };
        let Some(first_read) = body_id.reads.first() else { panic!("one proof read") };
        assert_eq!(armed.today(&first_read.fact), Some(first_read.digest));
        assert_eq!(asked.bodies(), 1, "only the 1 stepped body read its proof");
        assert_eq!(armed.slots.checked_count(), 1);
        assert!(!armed.slots.all_materialized(), "warm proof_of -> today path must never build all slots");

        // Cold `today` for untouched `chk_b1` lazily builds `all`, while `chk_a1` is not re-read.
        let b_fact = body_fact(chk_b1);
        assert!(armed.today(&b_fact).is_some());
        assert!(armed.slots.all_materialized());
        assert_eq!(asked.bodies(), 2);
        assert_eq!(armed.today(&first_read.fact), Some(first_read.digest));
        assert_eq!(asked.bodies(), 2, "already-settled slot must not be double-counted after `all` builds");
    }

    #[test]
    fn dep_typed_key_is_deterministic_input_complete_and_excludes_workspace_and_locals() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(10, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let alloc = blaze_own::testing::heap().alloc();
        let dep2_byte = 0x22u8;
        let make_crates = |dep_files: [u8; 32], dep2_files: [u8; 32]| {
            [
                CrateDef { byte: CORE_B, name: "core", place: Place::Toolchain, deps: &[] },
                CrateDef { byte: DEP_B, name: "dep", place: Place::Fetched { source: ContentId([DEP_B; 32]), files: dep_files }, deps: &[0] },
                CrateDef { byte: dep2_byte, name: "dep2", place: Place::Fetched { source: ContentId([dep2_byte; 32]), files: dep2_files }, deps: &[1, 0] },
                CrateDef { byte: CRATE_A, name: "crate_a", place: Place::Checkout, deps: &[2, 1, 0] },
            ]
        };
        let build_ids = |toolchain: ToolchainId, tools: &[Tool; blaze_drive::key::KINDS], crates: &[CrateDef]| {
            let mut ans = SpyAnswer::new(alloc);
            let table = MemCrates(crates);
            RunIds::new_scoped(&cx, toolchain, &table, None, tools, &[], &[], &mut ans, None, Most::USUAL, blaze_own::testing::bump())
                .unwrap_or_else(|e| panic!("RunIds::new_scoped failed: {e}"))
        };

        let tc1 = ToolchainId([0xaa; 32]);
        let tc2 = ToolchainId([0xab; 32]);
        let tools1 = test_tools();
        let mut tools2 = tools1;
        tools2[Kind::BodyCheck.index()] = Tool(ContentId([0xf9; 32]));

        let base_crates = make_crates([0xee; 32], [0xdd; 32]);
        let ids1 = build_ids(tc1, &tools1, &base_crates);
        let ids1_repeat = build_ids(tc1, &tools1, &base_crates);
        let ids_tc2 = build_ids(tc2, &tools1, &base_crates);
        let ids_tools2 = build_ids(tc1, &tools2, &base_crates);
        let moved_dep_crates = make_crates([0xef; 32], [0xdd; 32]);
        let ids_dep_moved = build_ids(tc1, &tools1, &moved_dep_crates);

        let tc_item_1 = item_key(CORE_B, 1);
        let tc_item_2 = item_key(CORE_B, 2);
        let dep_item_1 = item_key(DEP_B, 1);
        let dep_item_2 = item_key(DEP_B, 2);
        let dep2_item_1 = item_key(dep2_byte, 1);
        let ws_item = item_key(CRATE_A, 1);
        let unknown_item = item_key(0x99, 1);
        let local_bit = u64::from(blaze_id::ItemKey::INNER) << 56;
        let tc_local = item_key(CORE_B, 1 | local_bit);
        let dep_local = item_key(DEP_B, 1 | local_bit);
        assert!(blaze_ladder::front2::program::lazy::typed::is_local(tc_local));
        assert!(blaze_ladder::front2::program::lazy::typed::is_local(dep_local));

        let lookup1 = ids1.lookup();
        let lookup1_repeat = ids1_repeat.lookup();
        let lookup_tc2 = ids_tc2.lookup();
        let lookup_tools2 = ids_tools2.lookup();
        let lookup_dep_moved = ids_dep_moved.lookup();

        // Excluded kinds return None.
        assert_eq!(lookup1.dep_typed_key(ws_item), None, "workspace item must return None");
        assert_eq!(lookup1.dep_typed_key(unknown_item), None, "unknown crate item must return None");
        assert_eq!(lookup1.dep_typed_key(tc_local), None, "toolchain local item must return None");
        assert_eq!(lookup1.dep_typed_key(dep_local), None, "dependency local item must return None");

        // Determinism and exact CodeClass assignment.
        let (k_tc_1, c_tc_1) = lookup1.dep_typed_key(tc_item_1).expect("toolchain key");
        assert_eq!(c_tc_1, CodeClass::Toolchain);
        assert_eq!(lookup1_repeat.dep_typed_key(tc_item_1), Some((k_tc_1, CodeClass::Toolchain)));

        let (k_dep_1, c_dep_1) = lookup1.dep_typed_key(dep_item_1).expect("dep key");
        assert_eq!(c_dep_1, CodeClass::Program);
        assert_eq!(lookup1_repeat.dep_typed_key(dep_item_1), Some((k_dep_1, CodeClass::Program)));

        let (k_dep2_1, c_dep2_1) = lookup1.dep_typed_key(dep2_item_1).expect("dep2 key");
        assert_eq!(c_dep2_1, CodeClass::Program);

        // Distinct across items and crates.
        assert_ne!(k_tc_1, lookup1.dep_typed_key(tc_item_2).expect("tc item 2").0);
        assert_ne!(k_dep_1, lookup1.dep_typed_key(dep_item_2).expect("dep item 2").0);
        assert_ne!(k_tc_1, k_dep_1);
        assert_ne!(k_dep_1, k_dep2_1);

        // Distinct across toolchain id (affects toolchain AND deps whose Merkle closure depends on toolchain).
        assert_ne!(k_tc_1, lookup_tc2.dep_typed_key(tc_item_1).expect("tc2 key").0);
        assert_ne!(k_dep_1, lookup_tc2.dep_typed_key(dep_item_1).expect("dep under tc2").0);

        // Distinct across producer tool digests.
        assert_ne!(k_tc_1, lookup_tools2.dep_typed_key(tc_item_1).expect("tc under tools2").0);
        assert_ne!(k_dep_1, lookup_tools2.dep_typed_key(dep_item_1).expect("dep under tools2").0);

        // Distinct when locked crate files digest changes — propagates transitively to `dep2`
        // while leaving `core` (toolchain) unchanged!
        assert_eq!(k_tc_1, lookup_dep_moved.dep_typed_key(tc_item_1).expect("tc unchanged").0);
        assert_ne!(k_dep_1, lookup_dep_moved.dep_typed_key(dep_item_1).expect("dep moved").0);
        assert_ne!(k_dep2_1, lookup_dep_moved.dep_typed_key(dep2_item_1).expect("transitive dep2 moved").0);

        // AIR and checked bodies use distinct key domains and the same dependency inputs.
        assert_eq!(lookup1.dep_body_ir_key(ws_item), None);
        assert_eq!(lookup1.dep_body_ir_key(tc_local), None);
        let (ir_tc_1, ir_tc_class) = lookup1.dep_body_ir_key(tc_item_1).expect("tc dep_body_ir_key");
        let (ir_dep_1, ir_dep_class) = lookup1.dep_body_ir_key(dep_item_1).expect("dep dep_body_ir_key");
        assert_eq!(ir_tc_class, CodeClass::Toolchain);
        assert_eq!(ir_dep_class, CodeClass::Program);
        assert_ne!(ir_tc_1.0, k_tc_1.0, "AIR and checked-body key domains");
        assert_eq!(lookup1_repeat.dep_body_ir_key(tc_item_1), Some((ir_tc_1, CodeClass::Toolchain)));
        assert_ne!(ir_tc_1, lookup_tc2.dep_body_ir_key(tc_item_1).expect("tc2 ir").0);
        assert_ne!(ir_dep_1, lookup_dep_moved.dep_body_ir_key(dep_item_1).expect("dep moved ir").0);

        assert_ne!(ir_tc_1, lookup_tools2.dep_body_ir_key(tc_item_1).expect("tc under tools2").0);
    }

    #[test]
    fn views_of_prunes_single_unit_and_unambiguous_base_holder_only_for_whole_workspace() {
        let alloc = blaze_own::testing::heap().alloc();
        let a_lib = Name::file(b"a/src/lib.rs");
        let b_lib = Name::file(b"b/src/lib.rs");
        let shared = Name::file(b"shared.rs");
        let chk_a = Name::new(Kind::BodyCheck, ContentId([0x11; 32]));
        let chk_b = Name::new(Kind::BodyCheck, ContentId([0x22; 32]));
        let chk_s = Name::new(Kind::BodyCheck, ContentId([0x33; 32]));

        let mut edges: Scratch<'_, Edge> = with alloc = alloc { Scratch::new() };
        for e in [
            Edge::Walked(a_lib),
            Edge::Part { parent: a_lib, child: chk_a },
            Edge::Part { parent: a_lib, child: shared },
            Edge::Walked(b_lib),
            Edge::Part { parent: b_lib, child: chk_b },
            Edge::Part { parent: b_lib, child: shared },
            Edge::Walked(shared),
            Edge::Part { parent: shared, child: chk_s },
        ] {
            with alloc = alloc { edges.push(e); }
        }
        edges.sort_unstable();

        let u_a = unit_root(CRATE_A, a_lib, false);
        let u_a_test = unit_root(CRATE_A_TEST, a_lib, true);
        let u_b = unit_root(CRATE_B, b_lib, false);
        let units = [u_a, u_a_test, u_b];

        // Whole-workspace: `b_lib` (1 holder `u_b`) produces 0 views; `a_lib` skips rank-0 `u_a`
        // (keeps `u_a_test`); `shared` skips rank-0 `u_a` (keeps `u_b` and `u_a_test`).
        let whole_views = views_of_for(edges.as_slice(), &units, WalkFrom::Workspace, alloc);
        assert_eq!(whole_views.len(), 3, "expected 3 non-base views, got {:?}", whole_views.as_slice());
        assert!(whole_views.contains(&(at_view(chk_a, UnitView::At(u_a_test.view)), u_a_test.prefix)));
        assert!(whole_views.contains(&(at_view(chk_s, UnitView::At(u_a_test.view)), u_a_test.prefix)));
        assert!(whole_views.contains(&(at_view(chk_s, UnitView::At(u_b.view)), u_b.prefix)));

        // Colliding ViewKey on rank-0 must NOT prune rank-0 so `ViewOfAnotherUnit` still fires.
        let u_a_dup = UnitRoot { view: u_a.view, ..u_a_test };
        let colliding = views_of_for(edges.as_slice(), &[u_a, u_a_dup], WalkFrom::Workspace, alloc);
        assert!(
            colliding.contains(&(at_view(chk_a, UnitView::At(u_a.view)), u_a.prefix)),
            "colliding rank-0 view must be preserved"
        );

        // Scoped `WalkFrom::UnitRoots`: never prunes even 1-unit files (another out-of-scope unit
        // may hold rank 0 in the standing answer).
        let scoped_views = views_of_for(edges.as_slice(), &[u_a_test], WalkFrom::UnitRoots, alloc);
        assert_eq!(scoped_views.len(), 2, "scoped walk must retain all unit views: {:?}", scoped_views.as_slice());
    }

    #[test]
    fn sync_parallel_walk_and_sharding_are_byte_identical_to_serial() {
        const PAR_ALLOC: blaze_mem::Kept = blaze_mem::Kept(blaze_mem::Tag::Store);

        struct SyncTreeEntry {
            name: Name,
            parts: Vec<blaze_drive::Part, blaze_mem::Kept>,
        }
        struct SyncCheckEntry {
            name: Name,
            facts: BodyFacts,
            covers: Vec<ItemKey, blaze_mem::Kept>,
        }
        struct SyncSpy {
            trees: Vec<SyncTreeEntry, blaze_mem::Kept>,
            checks: Vec<SyncCheckEntry, blaze_mem::Kept>,
            skipped: Vec<Name, blaze_mem::Kept>,
        }
        impl SyncAnswer for SyncSpy {
            fn open(
                &self,
                name: Name,
                seen: &mut dyn FnMut(Seen<'_>) -> Result<(), SyncWalkError>,
            ) -> Result<bool, SyncWalkError> {
                let Some(entry) = self.trees.iter().find(|e| e.name == name) else { return Ok(false) };
                for &p in entry.parts.iter() {
                    seen(Seen::Part(p))?;
                }
                seen(Seen::Payload(&[]))?;
                Ok(true)
            }
            fn skipped(&self, file: Name) -> bool {
                self.skipped.contains(&file)
            }
            fn body(
                &self,
                check: Name,
                _tool: Tool,
                on_cover: &mut dyn FnMut(ItemKey),
            ) -> Result<Option<BodyFacts>, SyncWalkError> {
                let Some(entry) = self.checks.iter().find(|e| e.name == check) else { return Ok(None) };
                for &item in entry.covers.iter() {
                    on_cover(item);
                }
                Ok(Some(entry.facts))
            }
        }

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(11, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let alloc = blaze_own::testing::heap().alloc();
        let tools = test_tools();
        let body_tool = tools[Kind::BodyCheck.index()];
        let toolchain = ToolchainId([0x77; 32]);
        let crates = MemCrates(&CRATES);

        let rust = blaze_drive::Locate::File { edition: 2 };
        let src = blaze_drive::Locate::Source(ContentId([0x40; 32]));
        let pkg_a = Name::manifest(b"a/Cargo.toml");
        let pkg_b = Name::manifest(b"b/Cargo.toml");
        let a_lib = Name::file(b"a/src/lib.rs");
        let b_lib = Name::file(b"b/src/lib.rs");
        let unit_a = unit_root(CRATE_A, a_lib, false);
        let unit_a_test = unit_root(CRATE_A_TEST, a_lib, true);
        let unit_b = unit_root(CRATE_B, b_lib, false);
        let units = [unit_a, unit_a_test, unit_b];

        let mut serial_ans = SpyAnswer::new(alloc);
        let mut sync_ans = SyncSpy {
            trees: Vec::new_in(PAR_ALLOC),
            checks: Vec::new_in(PAR_ALLOC),
            skipped: Vec::new_in(PAR_ALLOC),
        };
        let add_tree = |serial: &mut SpyAnswer<'_>, sync: &mut SyncSpy, name: Name, parts: &[blaze_drive::Part]| {
            serial.set_tree(name, parts, alloc);
            let mut v = Vec::with_capacity_in(parts.len(), PAR_ALLOC);
            v.extend_from_slice(parts);
            sync.trees.push(SyncTreeEntry { name, parts: v });
        };
        let add_check = |serial: &mut SpyAnswer<'_>, sync: &mut SyncSpy, name: Name, facts: BodyFacts, covers: &[ItemKey]| {
            serial.set_check(name, facts, covers, alloc);
            let mut v = Vec::with_capacity_in(covers.len(), PAR_ALLOC);
            v.extend_from_slice(covers);
            sync.checks.push(SyncCheckEntry { name, facts, covers: v });
        };

        add_tree(&mut serial_ans, &mut sync_ans, Name::units(), &[part(pkg_a, src), part(pkg_b, src)]);
        add_tree(&mut serial_ans, &mut sync_ans, pkg_a, &[part(a_lib, rust)]);
        add_tree(&mut serial_ans, &mut sync_ans, pkg_b, &[part(b_lib, rust)]);

        let mut a_parts: Scratch<'_, blaze_drive::Part> = with alloc = alloc { Scratch::new() };
        let mut b_parts: Scratch<'_, blaze_drive::Part> = with alloc = alloc { Scratch::new() };
        for i in 0u8..48 {
            let mut sub_a = [0x10u8; 32];
            sub_a[0] = i;
            let chk_a = Name::new(Kind::BodyCheck, ContentId(sub_a));
            with alloc = alloc { a_parts.push(part(chk_a, src)); }
            add_check(
                &mut serial_ans,
                &mut sync_ans,
                chk_a,
                BodyFacts { key: ContentId([i.wrapping_add(1); 32]), checked: Checked::Clean, text: ContentId([i; 32]), file: a_lib },
                &[item_key(CRATE_A, u64::from(i) + 1)],
            );
            let chk_a_view = at_view(chk_a, UnitView::At(unit_a_test.view));
            add_check(
                &mut serial_ans,
                &mut sync_ans,
                chk_a_view,
                BodyFacts { key: ContentId([i.wrapping_add(0x80); 32]), checked: Checked::Clean, text: ContentId([i; 32]), file: a_lib },
                &[item_key(CRATE_A_TEST, u64::from(i) + 1)],
            );

            let mut sub_b = [0x20u8; 32];
            sub_b[0] = i;
            let chk_b = Name::new(Kind::BodyCheck, ContentId(sub_b));
            with alloc = alloc { b_parts.push(part(chk_b, src)); }
            add_check(
                &mut serial_ans,
                &mut sync_ans,
                chk_b,
                BodyFacts { key: ContentId([i.wrapping_add(0x40); 32]), checked: Checked::Clean, text: ContentId([i; 32]), file: b_lib },
                &[item_key(CRATE_B, u64::from(i) + 1)],
            );
        }
        add_tree(&mut serial_ans, &mut sync_ans, a_lib, a_parts.as_slice());
        add_tree(&mut serial_ans, &mut sync_ans, b_lib, b_parts.as_slice());
        serial_ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A; 32]))), ContentId([0xc1; 32]));
        serial_ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A_TEST; 32]))), ContentId([0xc2; 32]));
        serial_ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_B; 32]))), ContentId([0xc3; 32]));

        let Ok(serial_walk) = workspace_of_scoped(&cx, &mut serial_ans, body_tool, &units, WalkFrom::Workspace, None, alloc) else { panic!("serial walk") };
        let Ok(sync_walk) = workspace_of_scoped_sync(&cx, &sync_ans, body_tool, &units, WalkFrom::Workspace, alloc) else { panic!("sync walk") };
        let Ok(serial_ids) = RunIds::from_walked_with_page_bits(&cx, toolchain, &crates, None, &tools, &serial_walk, &mut serial_ans, None, 8, Most::USUAL, blaze_own::testing::bump()) else { panic!("serial ids") };
        let Ok(sync_ids) = RunIds::from_walked_with_page_bits(&cx, toolchain, &crates, None, &tools, &sync_walk, &mut serial_ans, None, 8, Most::USUAL, blaze_own::testing::bump()) else { panic!("sync ids") };
        assert_eq!(
            sync_ids.write(alloc).as_slice(),
            serial_ids.write(alloc).as_slice(),
            "parallel SyncAnswer cold walk + sharding must be 100% byte-identical to serial",
        );

        // Scoped `WalkFrom::UnitRoots` parity too.
        let scoped_units = [unit_a_test];
        let Ok(sc_serial_walk) = workspace_of_scoped(&cx, &mut serial_ans, body_tool, &scoped_units, WalkFrom::UnitRoots, None, alloc) else { panic!("scoped serial") };
        let Ok(sc_sync_walk) = workspace_of_scoped_sync(&cx, &sync_ans, body_tool, &scoped_units, WalkFrom::UnitRoots, alloc) else { panic!("scoped sync") };
        let Ok(sc_serial_ids) = RunIds::from_walked_with_page_bits(&cx, toolchain, &crates, None, &tools, &sc_serial_walk, &mut serial_ans, None, 8, Most::USUAL, blaze_own::testing::bump()) else { panic!("sc serial ids") };
        let Ok(sc_sync_ids) = RunIds::from_walked_with_page_bits(&cx, toolchain, &crates, None, &tools, &sc_sync_walk, &mut serial_ans, None, 8, Most::USUAL, blaze_own::testing::bump()) else { panic!("sc sync ids") };
        assert_eq!(
            sc_sync_ids.write(alloc).as_slice(),
            sc_serial_ids.write(alloc).as_slice(),
            "scoped SyncAnswer walk must match serial byte-for-byte",
        );
    }

    #[test]
    fn scoped_delta_from_whole_workspace_previous_filters_out_of_scope_units() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(12, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let alloc = blaze_own::testing::heap().alloc();
        let tools = test_tools();
        let body_tool = tools[Kind::BodyCheck.index()];
        let toolchain = ToolchainId([0x77; 32]);
        let crates = MemCrates(&CRATES);

        let rust = blaze_drive::Locate::File { edition: 2 };
        let src = blaze_drive::Locate::Source(ContentId([0x40; 32]));
        let pkg_a = Name::manifest(b"a/Cargo.toml");
        let a_lib = Name::file(b"a/src/lib.rs");
        let chk_a1 = Name::new(Kind::BodyCheck, ContentId([0x81; 32]));
        let sig_ctor = Name::new(Kind::Signature, ContentId([0x82; 32]));
        let unit_a = unit_root(CRATE_A, a_lib, false);
        let unit_a_test = unit_root(CRATE_A_TEST, a_lib, true);
        let all_units = [unit_a, unit_a_test];
        let chk_a1_test = at_view(chk_a1, UnitView::At(unit_a_test.view));

        let mut ans = SpyAnswer::new(alloc);
        ans.set_tree(Name::units(), &[part(pkg_a, src)], alloc);
        ans.set_tree(pkg_a, &[part(a_lib, rust)], alloc);
        ans.set_tree(a_lib, &[part(chk_a1, src), part(sig_ctor, src)], alloc);
        ans.set_check(chk_a1, BodyFacts { key: ContentId([0xa1; 32]), checked: Checked::Clean, text: ContentId([0xb1; 32]), file: a_lib }, &[item_key(CRATE_A, 1)], alloc);
        ans.set_check(chk_a1_test, BodyFacts { key: ContentId([0xa2; 32]), checked: Checked::Clean, text: ContentId([0xb1; 32]), file: a_lib }, &[item_key(CRATE_A_TEST, 1)], alloc);
        ans.set_check(sig_ctor, BodyFacts { key: ContentId([0xa3; 32]), checked: Checked::Clean, text: ContentId([0xb2; 32]), file: a_lib }, &[item_key(CRATE_A, 9), item_key(CRATE_A_TEST, 9)], alloc);
        ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A; 32]))), ContentId([0xc1; 32]));
        ans.set_out(blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([CRATE_A_TEST; 32]))), ContentId([0xc2; 32]));

        // Whole-workspace baseline `previous`.
        let Ok(whole_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &all_units, WalkFrom::Workspace, None, alloc) else { panic!("whole walk") };
        let Ok(whole_ids) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &whole_walk, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("whole ids") };

        // Scoped delta for `[unit_a_test]` alone reusing `whole_ids` (Phase 1A whole-workspace delta anchor):
        // must drop `CRATE_A`'s items from reused `sig_ctor` & `chk_a1` and match fresh scoped build!
        let changed: [Name; 0] = [];
        let oracle = ChangedList(&changed);
        let scoped_units = [unit_a_test];
        let Ok(delta_walk) = workspace_of_delta(&cx, &mut ans, body_tool, &scoped_units, WalkFrom::UnitRoots, &whole_ids, &oracle, alloc) else { panic!("scoped delta walk") };
        let Ok(fresh_walk) = workspace_of_scoped(&cx, &mut ans, body_tool, &scoped_units, WalkFrom::UnitRoots, None, alloc) else { panic!("scoped fresh walk") };
        let Ok(delta_ids) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &delta_walk, &mut ans, Some((&whole_ids, &oracle)), Most::USUAL, blaze_own::testing::bump()) else { panic!("scoped delta ids") };
        let Ok(fresh_ids) = RunIds::from_walked(&cx, toolchain, &crates, None, &tools, &fresh_walk, &mut ans, None, Most::USUAL, blaze_own::testing::bump()) else { panic!("scoped fresh ids") };
        assert_eq!(
            delta_ids.write(alloc).as_slice(),
            fresh_ids.write(alloc).as_slice(),
            "scoped delta reusing whole-workspace previous must filter out-of-scope units and match fresh scoped RunIds",
        );
    }

    /// A `[patch.crates-io]` non-member checkout dependency (e.g. `vendor/rustls`,
    /// `Place::CheckoutDep`) or a fetched crate depending on a workspace member
    /// (e.g. `blaze_ed25519`, `Place::Checkout`) folds the workspace member's coarse
    /// `checkout_dep_digest` + transitive closure into its locked digest while keeping the
    /// workspace member itself at `Grain::Workspace`. Editing the workspace member invalidates
    /// downstream locked digests even when `UnitGraph` is unchanged; missing coarse inputs are
    /// refused by name with `RunIdsError::LockedReadsWorkspace`, never guessed.
    #[test]
    fn checkout_dep_and_fetched_depending_on_workspace_member_key_and_invalidate_soundly() {
        struct CoarseAnswer<'a> {
            digests: &'a [(Name, [u8; 32])],
        }
        impl Today for CoarseAnswer<'_> {
            fn out(&self, _name: Name) -> Result<Option<ContentId>, LastError> {
                Ok(None)
            }
            fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
                None
            }
        }
        impl Answer for CoarseAnswer<'_> {
            fn open(
                &mut self,
                _cx: &Cx,
                _name: Name,
                _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>,
            ) -> Result<bool, RunIdsError<'static>> {
                Ok(false)
            }
            fn skipped(&self, _file: Name) -> bool {
                false
            }
            fn body(
                &mut self,
                _cx: &Cx,
                _check: Name,
                _tool: Tool,
                _known: Option<(ContentId, Name)>,
                out: &mut BodyScratch<'_>,
            ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
                out.clear();
                Ok(None)
            }
            fn checkout_dep_digest(
                &self,
                scope: Name,
                _alloc: Alloc<'_>,
            ) -> Result<Option<[u8; 32]>, RunIdsError<'static>> {
                Ok(self.digests.iter().find_map(|&(n, d)| (n == scope).then_some(d)))
            }
        }

        const ED25519: u8 = 0x41;
        const RUSTLS: u8 = 0x42;
        const QUINN: u8 = 0x43;
        const DIRECT: u8 = 0x44;
        const GRAPH: [CrateDef; 5] = [
            CrateDef { byte: CORE_B, name: "core", place: Place::Toolchain, deps: &[] },
            CrateDef { byte: ED25519, name: "blaze_ed25519", place: Place::Checkout, deps: &[0] },
            CrateDef { byte: RUSTLS, name: "rustls", place: Place::CheckoutDep, deps: &[1, 0] },
            CrateDef {
                byte: QUINN,
                name: "quinn_proto",
                place: Place::Fetched { source: ContentId([QUINN; 32]), files: [0x91; 32] },
                deps: &[2, 0],
            },
            CrateDef {
                byte: DIRECT,
                name: "direct_fetched",
                place: Place::Fetched { source: ContentId([DIRECT; 32]), files: [0x92; 32] },
                deps: &[1, 0],
            },
        ];
        // Graph without any `CheckoutDep` to specifically verify `reuse_locked` refuses stale
        // reuse when a `Place::Fetched` crate directly depends on a `Place::Checkout` crate.
        const DIRECT_ONLY: [CrateDef; 3] = [
            CrateDef { byte: CORE_B, name: "core", place: Place::Toolchain, deps: &[] },
            CrateDef { byte: ED25519, name: "blaze_ed25519", place: Place::Checkout, deps: &[0] },
            CrateDef {
                byte: DIRECT,
                name: "direct_fetched",
                place: Place::Fetched { source: ContentId([DIRECT; 32]), files: [0x92; 32] },
                deps: &[1, 0],
            },
        ];

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(19, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let tools = test_tools();
        let toolchain = ToolchainId([0x77; 32]);
        let ed_scope = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([ED25519; 32])));
        let rustls_scope = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([RUSTLS; 32])));

        let d_before = [(rustls_scope, [0x10; 32]), (ed_scope, [0x21; 32])];
        let d_after = [(rustls_scope, [0x10; 32]), (ed_scope, [0x22; 32])];
        let mut ans_before = CoarseAnswer { digests: &d_before };
        let mut ans_after = CoarseAnswer { digests: &d_after };
        let crates = MemCrates(&GRAPH);

        let Ok(before) = RunIds::new(&cx, toolchain, &crates, &tools, &[], &[], &mut ans_before, None, Most::USUAL, blaze_own::testing::bump()) else {
            panic!("RunIds::new must accept CheckoutDep/Fetched depending on workspace member with coarse digest");
        };
        let Ok(after) = RunIds::new(&cx, toolchain, &crates, &tools, &[], &[], &mut ans_after, None, Most::USUAL, blaze_own::testing::bump()) else {
            panic!("RunIds::new after edit must succeed");
        };

        assert_eq!(before.grain(item_key(ED25519, 1)), Some(Grain::Workspace), "workspace member stays Grain::Workspace");
        assert_eq!(before.grain(item_key(RUSTLS, 1)), Some(Grain::Dependency), "CheckoutDep is Grain::Dependency");
        assert_eq!(before.grain(item_key(QUINN, 1)), Some(Grain::Dependency), "Fetched over CheckoutDep is Grain::Dependency");
        assert_eq!(before.grain(item_key(DIRECT, 1)), Some(Grain::Dependency), "Fetched over Checkout is Grain::Dependency");

        for (label, byte) in [("rustls", RUSTLS), ("quinn_proto", QUINN), ("direct_fetched", DIRECT)] {
            let Some(b0) = before.body_check(item_key(byte, 7)) else { panic!("{label} before body_check") };
            let Some(b1) = after.body_check(item_key(byte, 7)) else { panic!("{label} after body_check") };
            assert_eq!(b0.key, b1.key, "{label}: body identity key stays stable");
            assert_ne!(
                b0.reads[0].digest, b1.reads[0].digest,
                "{label}: editing workspace member blaze_ed25519 must move downstream locked digest"
            );
        }

        // Delta reuse control (`UnitGraph` unchanged, no `CheckoutDep` present): `reuse_locked`
        // MUST NOT stale-reuse `direct_fetched` when its `Place::Checkout` dependency moved.
        let direct_crates = MemCrates(&DIRECT_ONLY);
        let d_only_before = [(ed_scope, [0x21; 32])];
        let d_only_after = [(ed_scope, [0x22; 32])];
        let mut ans_d0 = CoarseAnswer { digests: &d_only_before };
        let mut ans_d1 = CoarseAnswer { digests: &d_only_after };
        let alloc = blaze_own::testing::heap().alloc();
        let empty_walk = Walked {
            bodies: with alloc = alloc { Scratch::new() },
            edges: with alloc = alloc { Scratch::new() },
            facts: with alloc = alloc { Scratch::new() },
        };
        let Ok(prev_ids) = RunIds::from_walked(&cx, toolchain, &direct_crates, None, &tools, &empty_walk, &mut ans_d0, None, Most::USUAL, blaze_own::testing::bump()) else {
            panic!("direct baseline");
        };
        let prev_bytes = prev_ids.write(alloc);
        let Ok(prev_reloaded) = RunIds::read(prev_bytes.as_slice(), blaze_own::testing::bump()) else {
            panic!("reload prev_ids must preserve locked_reads_checkout flag");
        };
        let unchanged: [Name; 0] = [];
        let oracle = ChangedList(&unchanged);
        let Ok(next_ids) = RunIds::from_walked(&cx, toolchain, &direct_crates, None, &tools, &empty_walk, &mut ans_d1, Some((&prev_reloaded, &oracle)), Most::USUAL, blaze_own::testing::bump()) else {
            panic!("direct delta");
        };
        let Some(p0) = prev_ids.body_check(item_key(DIRECT, 7)) else { panic!("direct prev") };
        let Some(p1) = next_ids.body_check(item_key(DIRECT, 7)) else { panic!("direct next") };
        assert_ne!(p0.reads[0].digest, p1.reads[0].digest, "reuse_locked must not reuse stale digest across workspace dep edit");

        // Negative control: missing coarse digest for workspace member is refused by name, never guessed.
        let missing_ed = [(rustls_scope, [0x10; 32])];
        let mut ans_missing = CoarseAnswer { digests: &missing_ed };
        match RunIds::new(&cx, toolchain, &crates, &tools, &[], &[], &mut ans_missing, None, Most::USUAL, blaze_own::testing::bump()) {
            Err(RunIdsError::LockedReadsWorkspace { krate: "rustls", dep: "blaze_ed25519" }) => {}
            Err(other) => panic!("expected LockedReadsWorkspace(rustls -> blaze_ed25519), got {other}"),
            Ok(_) => panic!("missing workspace member coarse digest must be refused, never guessed"),
        }
    }
}
