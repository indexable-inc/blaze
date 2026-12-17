//! What keeps a record after its command (runtime.md design point 1 and row C5; blaze-cas
//! plain.rs, "Compaction"): under a reach sweep (`Liveness::Reached`) a record lives while an
//! unexpired root reaches it, so every record a later command reads must be named by a root
//! of its LIFETIME CLASS, and the class is a type (rule 76): a writer makes a record visible
//! after its command only through the one function of its class, which hands back
//! [`Rooted<C>`], the proof of which root names it and so which event lets it go.
//!
//! The classes:
//! - [`Answer`]: a checkout's answer for one request shape (the drive's sealed last answer,
//!   the engine's pointer, pages and task records, the rows' segments): named by the checkout's
//!   roots (`PlainPlace::pin`), let go of when the checkout is not built for blaze-cas
//!   `ROOT_LIFE_NS`.
//! - [`Program`]: a program's compiled code per (program, request shape) and user, like the
//!   start list it names: the code store's entries and pointers the run reached, and the start
//!   list's pointer and record ([`keep_program`]), named through ONE index record by the root
//!   [`ProgramRoot`] (made from the list's name), so a program that reached 100,000 code
//!   records costs a root of one key; renewed by a run of that program from any checkout, let
//!   go of when no checkout runs it for blaze-cas `ROOT_LIFE_NS`. It names the certificate's
//!   run tables too (`run_ids`, `run_names`: [`start_list::Today::tables`]).
//! - [`Toolchain`]: the toolchain's records for every project on it, by the root `tool.<id>`
//!   ([`keep_toolchain`]): std's compiled code (`CodeClass::Toolchain` writes), and from the
//!   engine's answer std's names records with the expansion records beside them; renewed by
//!   every command that reaches them, let go of after [`TOOLCHAIN_LIFE_NS`] unrenewed.
//!
//! The ENGINE path's records, each with the root that reaches it (the census):
//! - each standing row's task record (names, tree, outlines, heads, body results, lint
//!   findings, the unit graph), the answer's pages and the printed lines: the answer's
//!   `.pages` root, through one index (engine_answer.rs `save`, `CommandStore::pin_through`);
//! - a names record's expansion records (`ReservedTag::Expansion`): the index filed beside the names
//!   record (engine_store.rs `put_all`, blaze-cas `Plain::index_beside`), named by the same
//!   root; std's also by the toolchain root;
//! - the sealed pointer: the answer's root itself (`store.pin(name, ..)`);
//! - dependency heads: `engine-dependency-heads.<hex>`, one per tool set (so per toolchain),
//!   renewed by every request that lists heads (engine_seeds.rs);
//! - the rows-form answer's segments and roots: its checkout and tree roots
//!   (engine_answer_rows.rs `write_effects`).
//!
//! What a POINTER is to the sweep (blaze-keyed `ReservedTag::Pointer`; blaze-cas core.rs `live_of`, `copy_live`): a
//! record under its NAME's key, live only when a root reaches that name, and then only its
//! newest value; its TARGET is not followed. So a code key that is a pointer is kept by naming
//! both the code key and the content key it points at: [`keep_program`] names each (the walk's
//! `pointed` hits record both, a start-list row is resolved through `Lent::pointed` at exit).
//!
//! The program's keys and the start list are ONE fact (rule 30): the start list written at exit
//! is read back by [`start_list::rooted_keys`], which names the list's own pointer and record
//! and each code row's key and target; the walk's keys are what [`HomeCodeStore`] served or
//! made this run (it records every hit and every put as it answers them: the only way code
//! reaches the store). Nothing else decides what the program root names.
//!
//! [`HomeCodeStore`]: blaze_cli_store_ops::code_store::HomeCodeStore

use core::fmt;
use core::marker::PhantomData;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{INDEX_KEYS_MOST, IndexedRootUnion, Lent, LentError, ROOT_LIFE_NS, Sliced, beside_key};
use blaze_keyed::kind::{ReservedTag, Tag, TagReach, reach_of};
use blaze_core::Driver;
use blaze_hash::cap::Set;
use blaze_toolchain::ToolchainId;

use crate::guarded::{Scratch, guard};
use crate::start_list;
use crate::store::plain_place::StoreAlloc;

/// A lifetime class: which root names a record of it, so which event lets it go.
pub(crate) trait Class {
    /// The class in words, for a refusal and the cleanup line.
    const WHAT: &'static str;
}

/// A checkout's answer for one request shape (class (a) of the census).
#[derive(Debug)]
pub(crate) enum Answer {}

/// A program's code under one checkout and request shape (class (b)).
#[derive(Debug)]
pub(crate) enum Program {}

impl Class for Answer {
    const WHAT: &'static str = "a checkout's answer";
}

impl Class for Program {
    const WHAT: &'static str = "a program's code";
}

/// Code and records settled per toolchain: std's compiled code, the getter and ender (class
/// (c)), kept by the toolchain's root ([`keep_toolchain`]).
#[derive(Debug)]
pub(crate) enum Toolchain {}

impl Class for Toolchain {
    const WHAT: &'static str = "the toolchain's code";
}

/// A test suite's kept incremental results, head, postings and state (test_cache.rs).
#[derive(Debug)]
pub(crate) enum TestSuite {}

impl Class for TestSuite {
    const WHAT: &'static str = "a test suite's kept results";
}

/// A program's pre-placed relocatable mmap warm-boot image (`BZEX01`, boot_image.rs).
#[derive(Debug)]
pub(crate) enum WarmBootImage {}

impl Class for WarmBootImage {
    const WHAT: &'static str = "a program's warm boot image";
}

/// A checkout/workspace `RunIds` delta anchor and its `BZRM` manifest + `BZRC` radix shards.
#[derive(Debug)]
pub(crate) enum RunIdsAnchor {}

impl Class for RunIdsAnchor {
    const WHAT: &'static str = "a run ids delta anchor";
}

/// The proof that a root of class `C` names some keys from the next commit on: only the
/// functions of this module and `PlainPlace::pin`/`pin_through` make one (rule 76).
pub(crate) struct Rooted<C: Class> {
    /// The root's record key.
    pub(crate) root: CasKey,
    class: PhantomData<C>,
}

impl<C: Class> fmt::Debug for Rooted<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rooted").field("class", &C::WHAT).field("root", &self.root).finish()
    }
}

impl<C: Class> Rooted<C> {
    pub(crate) fn new(root: CasKey) -> Rooted<C> {
        Rooted { root, class: PhantomData }
    }
}

/// A root's name: a five-byte class word and the 64 hex of the 32-byte id it is kept by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RootName([u8; ROOT_NAME_LEN]);

const ROOT_NAME_LEN: usize = 5 + 64;

impl RootName {
    /// The program root of the start list `list`: `code.` and the 64 hex of the list name's key,
    /// so made from the same parts as [`start_list::ListName`] (the request shape, which holds
    /// the command and the program), per user and NOT per checkout (rule 30: the root and the
    /// list it names are one fact with one lifetime). Any run of that program from any checkout
    /// renews it; code records are keyed from text and shared across checkouts anyway.
    pub(crate) fn program(list: &start_list::ListName) -> RootName {
        RootName::of(b"code.", &list.id().0)
    }

    /// The toolchain root of `toolchain`: `tool.` and the 64 hex of its id. Every project on one
    /// toolchain shares it, so std's compiled code made for one is found by the next.
    pub(crate) fn toolchain(toolchain: ToolchainId) -> RootName {
        RootName::of(b"tool.", &toolchain.0)
    }

    /// The floor root of the published set `set` (blaze-remote published/set.rs `SetName::id`):
    /// `pubf.` and the 64 hex of the id. It names the one record holding the highest
    /// generation this home has taken for the set (store/published.rs `keep_floor`), kept as
    /// long as the toolchain's records are.
    pub(crate) fn published_floor(set: &blaze_ids::ContentId) -> RootName {
        RootName::of(b"pubf.", &set.0)
    }

    /// A test suite's kept results root: `test.` and the 64 hex of the suite's id.
    pub(crate) fn test_suite(suite: &blaze_ids::ContentId) -> RootName {
        RootName::of(b"test.", &suite.0)
    }

    /// A program's warm-boot image root: `boot.` and the 64 hex of the image root's id.
    pub(crate) fn warm_boot_image(image: &blaze_ids::ContentId) -> RootName {
        RootName::of(b"boot.", &image.0)
    }

    /// A `RunIds` delta anchor root: `rida.` and the 64 hex of its pointer key.
    pub(crate) fn run_ids_anchor(ptr: &CasKey) -> RootName {
        RootName::of(b"rida.", &ptr.0.0)
    }

    fn of(word: &[u8; 5], id: &[u8; 32]) -> RootName {
        let mut name = [0u8; ROOT_NAME_LEN];
        name[..5].copy_from_slice(word);
        name[5..].copy_from_slice(&blaze_hex::encode_array::<32, 64>(id));
        RootName(name)
    }

    /// The root's name: ASCII by construction.
    pub(crate) fn as_str(&self) -> &str {
        // The private constructor joins one of the five-byte ASCII literals
        // above with exactly 64 lowercase hex digits.
        core::str::from_utf8(&self.0).unwrap_or("")
    }
}

/// Why a root could not be set, by class and name (rule 19).
#[derive(Debug)]
pub enum RootError {
    /// The store refused the index or the root.
    Store { class: &'static str, root: RootName, why: LentError },
    /// The start list's keys could not be read back.
    List(start_list::ListError),
    /// The root named `root` (or one of the index records it names) is absent from the store
    /// (`Lent::get` returned `Ok(None)`): never masked as a wrong-tag error (rule 3).
    MissingIndexRecord { class: &'static str, root: RootName, key: CasKey },
    /// The root named `root` holds a record that is not an indexed root's, or names an index
    /// record of another tag: its keys cannot be carried into the renewed root.
    NotIndexed { class: &'static str, root: RootName, key: CasKey, tag: Tag },
}

impl fmt::Display for RootError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RootError::Store { class, root, why } => write!(f, "the root `{}` of {class} was not set: {why}", root.as_str()),
            RootError::List(why) => write!(f, "the program's root: {why}"),
            RootError::MissingIndexRecord { class, root, key } => {
                f.write_str("the root `")?;
                f.write_str(root.as_str())?;
                f.write_str("` of ")?;
                f.write_str(class)?;
                f.write_str(" names missing record ")?;
                const HEX: [u8; 16] = *b"0123456789abcdef";
                let mut hex = [0u8; 16];
                for (pair, &b) in hex.chunks_exact_mut(2).zip(key.0.0.iter()) {
                    if let [hi, lo] = pair {
                        *hi = HEX.get(usize::from(b >> 4)).copied().unwrap_or(b'?');
                        *lo = HEX.get(usize::from(b & 0x0f)).copied().unwrap_or(b'?');
                    }
                }
                if let Ok(s) = core::str::from_utf8(&hex) {
                    f.write_str(s)?;
                }
                f.write_str(" (absent from the store)")
            }
            RootError::NotIndexed { class, root, key, tag } => {
                write!(f, "the root `{}` of {class} names {:?} with tag {}, which is not an indexed root or an index record (blaze-keyed `ReservedTag::IndexedRoot`, `ReservedTag::Index`)", root.as_str(), key.0, tag.0)
            }
        }
    }
}

impl core::error::Error for RootError {}

/// What [`keep_program`] named.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct ProgramKept {
    /// Of the start list's code rows, those whose key the store no longer holds a target for:
    /// named by key alone, counted (rule 3: nothing quietly left out).
    pub(crate) stale_rows: u32,
}

/// The program's code kept for the next command of this program and request shape: one index
/// of every key the walk served or made (`walked`, the code store's record of this run), every
/// key the start list just written names (`list`: its bytes, `None` when the run kept no list)
/// and the certificate's run tables (`today.tables`), named by the program root of
/// `today.name` ([`RootName::program`]) for blaze-cas `ROOT_LIFE_NS` (renewed by each run that
/// names it again). Called once a run, after the list is written and before the commit after
/// the answer: the index, the root and the run's records ride that one flip.
pub(crate) fn keep_program<D: Driver>(lent: &Lent<D, StoreAlloc>, today: &start_list::Today, list: Option<&[u8]>, walked: &[CasKey]) -> Result<(Rooted<Program>, ProgramKept), RootError> {
    let root = RootName::program(&today.name);
    let mut keys: std::vec::Vec<CasKey, StoreAlloc> = std::vec::Vec::with_capacity_in(walked.len() + 64, *lent.alloc());
    keys.extend_from_slice(walked);
    keys.extend_from_slice(&today.tables);
    let mut kept = ProgramKept::default();
    if let Some(bytes) = list {
        kept.stale_rows = start_list::rooted_keys(lent, &today.name, bytes, &mut keys).map_err(RootError::List)?;
    }
    // The index sorts and dedups (blaze-cas `Plain::index`); its cap is the store's refusal.
    let store = |why| RootError::Store { class: Program::WHAT, root, why };
    let alloc = *lent.alloc();
    let mut indexes = with alloc = alloc { Scratch::with_capacity(1 + today.tables.len()) };
    with alloc = alloc { indexes.push(lent.index(&keys).map_err(store)?); }
    // Include any beside-index filed alongside a run table (`BZRM` manifest -> `BZRC` shards)
    // so `Liveness::Reached` follows one level into every referenced radix shard.
    for &table in &today.tables {
        let bkey = beside_key(table);
        if lent.tag_of(&bkey).map_err(store)?.map_or(false, |tag| ReservedTag::Index.is(tag)) {
            with alloc = alloc { indexes.push(bkey); }
        }
    }
    indexes.as_mut_slice().sort_unstable();
    indexes.dedup();
    let at = lent.root_through(root.as_str(), indexes.as_slice(), ROOT_LIFE_NS).map_err(store)?;
    Ok((Rooted::new(at), kept))
}

/// Pins a `RunIds` delta anchor (`ptr`, `anchor`, `table` manifest) plus the manifest's
/// `beside_key(table)` shard index (when present) under `rida.<ptr>` for [`ROOT_LIFE_NS`], so
/// reused `BZRC` radix shards survive `Liveness::Reached` GC sweeps across checkouts and edits.
pub(crate) fn keep_run_ids_anchor<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    anchor: CasKey,
    table: CasKey,
) -> Result<Rooted<RunIdsAnchor>, RootError> {
    let root = RootName::run_ids_anchor(&ptr);
    let store = |why| RootError::Store { class: RunIdsAnchor::WHAT, root, why };
    let alloc = *lent.alloc();
    let mut indexes = with alloc = alloc { Scratch::with_capacity(2) };
    with alloc = alloc { indexes.push(lent.index(&[ptr, anchor, table]).map_err(store)?); }
    let bkey = beside_key(table);
    if lent.tag_of(&bkey).map_err(store)?.map_or(false, |tag| ReservedTag::Index.is(tag)) {
        with alloc = alloc { indexes.push(bkey); }
    }
    indexes.as_mut_slice().sort_unstable();
    indexes.dedup();
    let at = lent.root_through(root.as_str(), indexes.as_slice(), ROOT_LIFE_NS).map_err(store)?;
    Ok(Rooted::new(at))
}

/// Renews an existing program root's lease in O(1) without overwriting or unrooting any of its
/// existing keys (used by default JIT `blaze build` and unchanged warm `blaze run` exits to keep
/// the JIT code/start-list root alive without replacing it).
///
/// Requires `&PgoKeyBundle` (Rule 30, Rule 54) so renewal can never drift from `run_own`'s or
/// `probe_direct_mmap_for_start`'s witness-specialized start-list name.
pub(crate) fn renew_program<D: Driver>(lent: &Lent<D, StoreAlloc>, pgo_keys: &crate::pgo_store::PgoKeyBundle) {
    let root = RootName::program(pgo_keys.start_list());
    // Harmless: `Renewed` is no failure; `Missing` (no `blaze run` rooted it yet, or it expired)
    // has nothing to renew, and the next run roots it anew.
    let _ = lent.renew_root(root.as_str(), ROOT_LIFE_NS);
}

/// Pins a test suite's kept incremental state (pointer, state record, head, postings, result
/// records) under `test.<id>` for [`ROOT_LIFE_NS`].
pub(crate) fn keep_test_suite<D: Driver>(lent: &Lent<D, StoreAlloc>, suite: &blaze_ids::ContentId, keys: &[CasKey]) -> Result<Rooted<TestSuite>, RootError> {
    let root = RootName::test_suite(suite);
    let store = |why| RootError::Store { class: TestSuite::WHAT, root, why };
    let index = lent.index(keys).map_err(store)?;
    let at = lent.root_through(root.as_str(), &[index], ROOT_LIFE_NS).map_err(store)?;
    Ok(Rooted::new(at))
}

/// Resolves each code key in `placed_keys` and appends both `key` and (when `key` is a
/// `ReservedTag::Pointer` targeting `ReservedTag::Code`) its target content key into `out`.
/// Reach does not follow pointers (`blaze-keyed::ReservedTag::Pointer`), so both keys must be
/// named in any root index that depends on placed code rows.
pub(crate) fn collect_code_keys_with_targets<D: Driver, A: core::alloc::Allocator>(
    lent: &Lent<D, StoreAlloc>,
    placed_keys: &[CasKey],
    out: &mut std::vec::Vec<CasKey, A>,
) -> Result<(), LentError> {
    for &key in placed_keys {
        out.push(key);
        match lent.pointed(ReservedTag::Code.tag(), &key) {
            Ok(Some(target)) => out.push(target),
            // Direct records have no edge. A pointer whose target is gone must fail publication.
            Err(LentError::PointerTag { key: direct }) => {
                if direct != key {
                    return Err(LentError::PointerTag { key: direct });
                }
            }
            Ok(None) => {}
            Err(why) => return Err(why),
        }
    }
    Ok(())
}

/// Renews an existing `boot.<id>` warm-boot image root's lease in O(1) without rewriting its
/// index record (used by unchanged warm `blaze run` / `jit-exec` exits where zero new code was
/// compiled and the existing `BZEX01` slab was reused verbatim).
pub(crate) fn renew_warm_boot_image<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    image: &blaze_ids::ContentId,
) {
    let root = RootName::warm_boot_image(image);
    let _ = lent.renew_root(root.as_str(), ROOT_LIFE_NS);
}

/// Pins a program's `BZEX01` warm-boot image CAS pointer, manifest and extent keys under `boot.<id>` for
/// [`ROOT_LIFE_NS`].
pub(crate) fn keep_warm_boot_image<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    image: &blaze_ids::ContentId,
    keys: &[CasKey],
) -> Result<Rooted<WarmBootImage>, RootError> {
    let root = RootName::warm_boot_image(image);
    let store = |why| RootError::Store { class: WarmBootImage::WHAT, root, why };
    let index = lent.index(keys).map_err(store)?;
    let at = lent.root_through(root.as_str(), &[index], ROOT_LIFE_NS).map_err(store)?;
    Ok(Rooted::new(at))
}

/// Pins a `BZEX01` warm-boot image's CAS keys (`image_keys`: pointer/manifest/extent + launch meta
/// pointer/record) TOGETHER with every placed row's verified code key and pointer target
/// (`placed_keys`) under `boot.<id>` for [`ROOT_LIFE_NS`]. Prevents disk-cap GC from sweeping a
/// placed row's content key out from under a still-live boot image when `code.<list>` is evicted
/// independently.
pub(crate) fn keep_warm_boot_image_with_placed<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    image: &blaze_ids::ContentId,
    image_keys: &[CasKey],
    placed_keys: &[CasKey],
) -> Result<Rooted<WarmBootImage>, RootError> {
    let root = RootName::warm_boot_image(image);
    let store = |why| RootError::Store { class: WarmBootImage::WHAT, root, why };
    let mut all: std::vec::Vec<CasKey, StoreAlloc> =
        std::vec::Vec::with_capacity_in(image_keys.len().saturating_add(placed_keys.len().saturating_mul(2)), *lent.alloc());
    all.extend_from_slice(image_keys);
    collect_code_keys_with_targets(lent, placed_keys, &mut all).map_err(store)?;
    let index = lent.index(&all).map_err(store)?;
    let at = lent.root_through(root.as_str(), &[index], ROOT_LIFE_NS).map_err(store)?;
    Ok(Rooted::new(at))
}

/// A toolchain root's life: twice a program's, and renewed by every command that reaches a
/// record of its class (decided 2026-11-17).
pub(crate) const TOOLCHAIN_LIFE_NS: u64 = 2 * ROOT_LIFE_NS;

/// Above this many indexes, compact the partial indexes and retain full ones intact.
pub(crate) const TOOLCHAIN_INDEXES_FOLD: usize = 64;

/// One decoder for the root and its indexes. Missing records are distinct
/// from malformed records so only the former can trigger a rebuild.
pub(crate) fn toolchain_keys<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    root: RootName,
    key: CasKey,
    reach: TagReach,
) -> Result<Option<&[[u8; 32]]>, RootError> {
    let class = Toolchain::WHAT;
    let Some(record) = lent.get(&key).map_err(|why| RootError::Store { class, root, why })? else {
        return Ok(None);
    };
    let malformed = || RootError::NotIndexed { class, root, key, tag: record.tag };
    if reach_of(record.tag) != reach {
        return Err(malformed());
    }
    blaze_own::pod::cast_slice::<u8, [u8; 32]>(record.bytes).map(Some).map_err(|_| malformed())
}

/// Only pointers require a newest-first probe. Ordinary leaves use the
/// indexed lookup, including for records outside the local namespace.
fn toolchain_target<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    root: RootName,
    key: CasKey,
) -> Result<Option<CasKey>, RootError> {
    let class = Toolchain::WHAT;
    let missing = RootError::MissingIndexRecord { class, root, key };
    match lent.tag_of(&key) {
        Ok(Some(_)) => Ok(None),
        Ok(None) => Err(missing),
        Err(LentError::PointerTag { .. }) => match lent.pointed(ReservedTag::Code.tag(), &key) {
            Ok(Some(target)) => Ok(Some(target)),
            Ok(None) => Err(missing),
            Err(why) => Err(RootError::Store { class, root, why }),
        },
        Err(why) => Err(RootError::Store { class, root, why }),
    }
}

/// A pointer is mutable across roots. Register its current target with every
/// live toolchain that names it before GC can evict the writer's own root.
/// Collect unique pointer targets and subtract the indexed keys in one pass.
/// Already-missing leaves or dangling pointers from pre-fix roots are skipped
/// here so GC still preserves every remaining live target; `warm-toolchain` and
/// `sysroot` detect and repair broken roots loudly.
pub(crate) fn register_toolchain_targets<D: Driver>(lent: &Lent<D, StoreAlloc>) -> Result<(), RootError> {
    for (name, base, expires) in lent.roots_expiring() {
        let Some(id) = name.strip_prefix("tool.") else { continue };
        let Ok(id) = blaze_hex::decode_lower_array::<32>(id.as_bytes()) else { continue };
        let root = RootName::toolchain(ToolchainId(id));
        if expires <= lent.wall_ns() {
            continue;
        }
        let store = |why| RootError::Store { class: Toolchain::WHAT, root, why };
        let Some(root_indexes) = toolchain_keys(lent, root, base, TagReach::Indexes)? else {
            continue;
        };
        let alloc = *lent.alloc();
        let mut indexes = with alloc = alloc { Scratch::new() };
        let mut lists = with alloc = alloc { Scratch::new() };
        for &raw in root_indexes {
            let index = CasKey(blaze_ids::ContentId(raw));
            with alloc = alloc { indexes.push(index); }
            let Some(keys) = toolchain_keys(lent, root, index, TagReach::IndexKeys)? else {
                continue;
            };
            with alloc = alloc { lists.push(keys); }
        }
        let mut missing = guard(Set::new(), alloc);
        for list in lists.as_slice() {
            for &raw in *list {
                let key = CasKey(blaze_ids::ContentId(raw));
                let target = match toolchain_target(lent, root, key) {
                    Ok(Some(target)) => target,
                    Ok(None) => continue,
                    Err(RootError::MissingIndexRecord { .. })
                    | Err(RootError::Store { why: LentError::TargetGone { .. }, .. }) => continue,
                    Err(why) => return Err(why),
                };
                with alloc = alloc { missing.0.insert(target.0.0) };
            }
        }
        for &list in lists.as_slice() {
            if missing.0.is_empty() {
                break;
            }
            for raw in list {
                missing.0.remove(raw);
            }
        }
        let life = expires.saturating_sub(lent.wall_ns());
        if !missing.0.is_empty() && life > 0 {
            let mut targets = with alloc = alloc { Scratch::with_capacity(missing.0.len()) };
            with alloc = alloc { targets.extend_from_iter(missing.0.iter().map(|&raw| CasKey(blaze_ids::ContentId(raw)))); }
            targets.as_mut_slice().sort_unstable();
            let mut added = with alloc = alloc { Scratch::new() };
            for chunk in targets.as_slice().chunks(INDEX_KEYS_MOST) {
                let idx = lent.index(chunk).map_err(store)?;
                with alloc = alloc { indexes.push(idx); }
                with alloc = alloc { added.push(idx); }
            }
            let union = IndexedRootUnion { indexes: indexes.as_slice(), added: added.as_slice(), expected_base: Some(base) };
            lent.root_through_union(root.as_str(), union, life).map_err(store)?;
            lent.release_lease();
            lent.commit().map_err(store)?;
        }
    }
    Ok(())
}

/// The toolchain's code kept for every later command on `toolchain`, whichever program or
/// project: the root `tool.<id>` ([`RootName::toolchain`]) names the index records it named
/// before (an expired root names nothing: its records are gone or going) and, when this
/// command made toolchain code (`made`, the code store's toolchain-class writes), bounded
/// indexes of those keys. Past [`TOOLCHAIN_INDEXES_FOLD`] indexes, repack partial indexes.
/// Set again for [`TOOLCHAIN_LIFE_NS`] by every command that calls it (every `blaze run`: a run
/// reaches the toolchain's getter and ender at the least): equal bytes within a day of
/// the last renewal write nothing (blaze-cas `set_root`). Answers `None` when there is nothing
/// to name: no earlier root and nothing made. `beside`: index records made with records of
/// `made` (blaze-cas `Plain::index_beside`: a names record's expansion records), named by the
/// root as they are, so reach keeps what they hold too (one level).
pub(crate) fn keep_toolchain<D: Driver>(lent: &Lent<D, StoreAlloc>, toolchain: ToolchainId, made: &[CasKey], beside: &[CasKey]) -> Result<Option<Rooted<Toolchain>>, RootError> {
    let root = RootName::toolchain(toolchain);
    // O(1) fast path on incremental edits where no new toolchain records were written: renew the
    // existing `tool.<id>` root lease in the manifest without reading, copying, sorting, or
    // re-probing every toolchain index record.
    if made.is_empty() && beside.is_empty() {
        return Ok(match lent.renew_root(root.as_str(), TOOLCHAIN_LIFE_NS) {
            blaze_cas::plain::Renewed::Fresh(key) | blaze_cas::plain::Renewed::Extended(key) => Some(Rooted::new(key)),
            blaze_cas::plain::Renewed::Missing => None,
        });
    }
    let store = |why| RootError::Store { class: Toolchain::WHAT, root, why };
    let missing_record = |key| RootError::MissingIndexRecord { class: Toolchain::WHAT, root, key };
    let alloc = *lent.alloc();
    let mut indexes = with alloc = alloc { Scratch::new() };
    let expected_base = lent.root_named(root.as_str());
    if let Some(key) = expected_base {
        let held = toolchain_keys(lent, root, key, TagReach::Indexes)?.ok_or_else(|| missing_record(key))?;
        with alloc = alloc { indexes.extend_from_iter(held.iter().map(|&raw| CasKey(blaze_ids::ContentId(raw)))); }
    }
    // Partition only after deduplication so repeated keys cannot spill into another index.
    let append_indexes = |keys: &mut blaze_own::cap::Vec<CasKey>,
                          out: &mut blaze_own::cap::Vec<CasKey>| -> Result<(), RootError> {
        keys.as_mut_slice().sort_unstable();
        keys.dedup();
        for chunk in keys.as_slice().chunks(INDEX_KEYS_MOST) {
            with alloc = alloc { out.push(lent.index(chunk).map_err(store)?); }
        }
        Ok(())
    };
    let mut added = with alloc = alloc { Scratch::with_capacity(usize::from(!made.is_empty()).saturating_add(beside.len())) };
    if !made.is_empty() {
        // A caller may have written only a new pointer to previously committed code.
        // Close this delta before indexing it, including when the pointer was retargeted.
        let mut keys = with alloc = alloc { Scratch::with_capacity(made.len()) };
        with alloc = alloc { keys.extend_from_slice(made); }
        for &key in made {
            if let Some(target) = toolchain_target(lent, root, key)? {
                with alloc = alloc { keys.push(target); }
            }
        }
        append_indexes(&mut keys, &mut added)?;
    }
    with alloc = alloc { added.extend_from_slice(beside); }
    with alloc = alloc { indexes.extend_from_slice(added.as_slice()); }
    // An equal index made again (the same keys, the same key) is one index (rule 25).
    indexes.as_mut_slice().sort_unstable();
    indexes.dedup();
    if indexes.is_empty() {
        return Ok(None);
    }
    let fold = indexes.len() > TOOLCHAIN_INDEXES_FOLD;
    if fold {
        // A concurrent commit merges only `added` into its refreshed root. Carry the
        // complete replacement there, including full indexes supplied by this command.
        added.clear();
        let mut keys = with alloc = alloc { Scratch::new() };
        for &index in indexes.as_slice() {
            let held = toolchain_keys(lent, root, index, TagReach::IndexKeys)?.ok_or_else(|| missing_record(index))?;
            if held.len() >= INDEX_KEYS_MOST {
                with alloc = alloc { added.push(index); }
            } else {
                with alloc = alloc { keys.extend_from_iter(held.iter().map(|&raw| CasKey(blaze_ids::ContentId(raw)))); }
            }
        }
        append_indexes(&mut keys, &mut added)?;
    }
    added.as_mut_slice().sort_unstable();
    added.dedup();
    let candidate = if fold { added.as_slice() } else { indexes.as_slice() };
    let at = lent
        .root_through_union(root.as_str(), IndexedRootUnion { indexes: candidate, added: added.as_slice(), expected_base }, TOOLCHAIN_LIFE_NS)
        .map_err(store)?;
    Ok(Some(Rooted::new(at)))
}

/// The command's cleanup line (the closing profile's, phases.rs, and `--stats`): the roots the
/// head names unexpired, the keys this command's roots name (and how many through index
/// records), what its one slice swept, the records its commit carried forward, and the leases
/// held.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct CleanupLine {
    pub roots: u32,
    pub keys: u64,
    pub indexed: u64,
    pub swept_bytes: u64,
    pub slices: u32,
    pub carried: u64,
    pub leases: u32,
    /// The put path's tally (blaze-cas `PutTally`, rule 16): up to the commit after the answer
    /// (the phases' commits and every copy before it), and from it on (that commit, the
    /// cleanup's merges, the seal's barriers). Set by plain_place.rs `after_answer`.
    pub put: PutLine,
}

/// The two stretches of a command's put path ([`CleanupLine::put`]).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct PutLine {
    pub before_answer: blaze_cas::plain::PutTally,
    pub after_answer: blaze_cas::plain::PutTally,
}

impl fmt::Display for CleanupLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "cleanup      roots: {} named {} keys ({} through index records); swept {} bytes in {} slice{}; carried {}; leases {}",
            self.roots,
            self.keys,
            self.indexed,
            self.swept_bytes,
            self.slices,
            if self.slices == 1 { "" } else { "s" },
            self.carried,
            self.leases,
        )?;
        write!(f, "\nstore put    before the answer's commit: {}\nstore put    from the answer's commit on: {}", self.put.before_answer, self.put.after_answer)
    }
}

impl CleanupLine {
    /// The line of the command whose store is `lent`, after its commit: the roots it set and
    /// the keys they name (blaze-cas `Plain::named`), its folded slice (`slice`, the commit's
    /// `take_sliced`: an aborted one swept nothing), what its commits carried forward, and the
    /// leases the head names (each flip drops the expired ones).
    pub(crate) fn of<D: Driver>(lent: &Lent<D, StoreAlloc>, slice: Option<Sliced>) -> CleanupLine {
        let named = lent.named();
        let (swept_bytes, slices) = match slice {
            Some(slice) if slice.segments > 0 && !slice.aborted => (slice.bytes_in.saturating_sub(slice.bytes_out), 1),
            Some(_) | None => (0, 0),
        };
        CleanupLine {
            roots: named.roots,
            keys: named.keys,
            indexed: named.indexed,
            swept_bytes,
            slices,
            carried: lent.carried(),
            leases: u32::try_from(lent.leases().len()).unwrap_or(u32::MAX),
            put: PutLine::default(),
        }
    }

    /// The part of the line known BEFORE the commit after the answer, for a profile written
    /// before it (`check` and `run` on the old path, main.rs): the roots this command set and
    /// the keys they name, and the leases. The slice and what the commit carries are known only
    /// after it: on `--stats` after the commit, and whole in a profile written after it (the
    /// engine's, engine_check.rs).
    pub(crate) fn before_commit<D: Driver>(lent: &Lent<D, StoreAlloc>) -> BeforeCommit {
        BeforeCommit(CleanupLine::of(lent, None))
    }
}

/// [`CleanupLine::before_commit`]: printed so it never says a slice ran or swept nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeforeCommit(pub CleanupLine);

impl fmt::Display for BeforeCommit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let it = &self.0;
        write!(
            f,
            "cleanup      before the commit: roots: {} named {} keys ({} through index records); leases {}; the slice and what the commit carried come after this profile (`--stats`)",
            it.roots, it.keys, it.indexed, it.leases,
        )
    }
}

#[cfg(test)]
mod tests {
    use core::time::Duration;

    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{Liveness, Settings as StoreSettings};
    use blaze_core::sim::{Faults, Sim};
    use blaze_core::{Completion, Driver, Effect, FileName, wait::Deadline};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{Namespace, ReservedTag, Tag, TagReach, reach_of};
    use blaze_toolchain::ToolchainId;

    use super::{RootError, TOOLCHAIN_INDEXES_FOLD, keep_toolchain};
    use crate::store::plain_place::{Facts, StoreAlloc, config, open};

    /// Shared handle over one simulated filesystem so two concurrent `Lent` processes can race on
    /// the same store in-process.
    #[derive(Clone)]
    struct SharedSim(std::rc::Rc<core::cell::RefCell<Sim>>);

    impl Driver for SharedSim {
        fn submit(&mut self, effects: &mut std::vec::Vec<Effect>) {
            self.0.borrow_mut().submit(effects);
        }

        fn poll(&mut self, out: &mut std::vec::Vec<Completion>, deadline: Deadline) -> usize {
            self.0.borrow_mut().poll(out, deadline)
        }

        fn in_flight(&self) -> usize {
            self.0.borrow().in_flight()
        }

        fn now(&self) -> Duration {
            self.0.borrow().now()
        }

        fn wall_ns(&self) -> u64 {
            self.0.borrow().wall_ns()
        }

        fn boot(&self) -> Result<blaze_core::Boot, blaze_core::NoBoot> {
            self.0.borrow().boot()
        }
    }

    fn open_shared(sim: &std::rc::Rc<core::cell::RefCell<Sim>>, nonce: u64, alloc: StoreAlloc) -> blaze_cas::plain::Lent<SharedSim, StoreAlloc> {
        let dir = FileName::new("roots_unit").expect("dir");
        let mut cfg = config(dir, &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
        cfg.liveness = Liveness::Reached;
        open(SharedSim(std::rc::Rc::clone(sim)), cfg, alloc).expect("open store")
    }

    fn key(label: &'static str, n: u32) -> CasKey {
        CasKey(ContentId::of(label, &n.to_le_bytes()))
    }

    #[test]
    fn toolchain_pins_pointer_target_and_rejects_a_swept_target() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(81, Faults::default())));
        let tc = ToolchainId([0x53; 32]);
        let code = ReservedTag::Code.tag();
        let target = key("tool code", 0);
        let dead = key("tool code", 1);
        let ptr = key("tool pointer", 0);
        let stale = key("tool pointer", 1);
        let moved = key("tool pointer", 2);
        let latest = key("tool code", 2);
        let pinned = key("tool metadata", 0);
        {
            let s = open_shared(&sim, 1, alloc);
            // The control makes this segment sparse enough for an under-budget sweep.
            s.set_temperature(blaze_cas::plain::Temperature::Cold);
            s.put(&target, Namespace::LOCAL, code, b"live").expect("target");
            s.put(&latest, Namespace::LOCAL, code, b"latest").expect("new target");
            s.put(&dead, Namespace::LOCAL, code, &[1; 4096]).expect("control");
            s.release_lease();
            s.commit().expect("commit targets");
        }
        {
            let s = open_shared(&sim, 2, alloc);
            // Keep the unrooted control pointer in a dense, separate stream so its
            // missing target is observable even when GC follows every rooted edge.
            s.set_temperature(blaze_cas::plain::Temperature::Warm);
            s.put(&pinned, Namespace::LOCAL, code, &[2; 4096]).expect("pinned record");
            s.point(code, &ptr, &target).expect("live pointer");
            s.point(code, &stale, &dead).expect("control pointer");
            s.point(code, &moved, &target).expect("initial pointer");
            keep_toolchain(&s, tc, &[ptr, moved, pinned], &[]).expect("publish without explicit target");
            s.release_lease();
            s.commit().expect("commit pointers");
            s.point(code, &moved, &latest).expect("retarget without updating the toolchain");
            s.commit().expect("commit retarget");
        }
        sim.borrow_mut().advance(Duration::from_nanos(super::ROOT_LIFE_NS));
        let gc = open_shared(&sim, 3, alloc);
        super::register_toolchain_targets(&gc).expect("mark newest targets");
        gc.compact_foreground(16).expect("sweep");
        drop(gc);
        let s = open_shared(&sim, 4, alloc);
        assert!(s.has_root(super::RootName::toolchain(tc).as_str()));
        assert!(s.get(&dead).expect("control read").is_none(), "no sweep ran");
        assert_eq!(s.pointed(code, &ptr).expect("resolve"), Some(target));
        assert_eq!(s.pointed(code, &moved).expect("resolve latest"), Some(latest));
        assert_eq!(s.get(&target).expect("read").expect("target").bytes, b"live");
        match keep_toolchain(&s, tc, &[stale], &[]) {
            Err(RootError::Store { why: super::LentError::TargetGone { name, target }, .. }) => {
                assert_eq!(name, stale);
                assert_eq!(target, dead);
            }
            other => panic!("expected a swept pointer target, got {other:?}"),
        }

        // Plant the legacy index directly, bypassing the publication guard.
        let root = super::RootName::toolchain(tc);
        let index = s.index(&[ptr, stale, moved, pinned]).expect("legacy index");
        s.root_through(root.as_str(), &[index], super::TOOLCHAIN_LIFE_NS).expect("legacy root");
        s.commit().expect("publish broken root");
        // GC target registration on a pre-fix broken root must still pin remaining live
        // targets without aborting on already-swept `stale -> dead`.
        super::register_toolchain_targets(&s).expect("register targets on pre-fix broken root");
        assert_eq!(s.pointed(code, &moved).expect("resolve latest after pre-fix register"), Some(latest));
        let heap = blaze_own::testing::heap();
        let triple = crate::graph::TargetTriple::Aarch64AppleDarwin;
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(81, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let err = io.need_err().expect("stderr");
        match crate::sysroot_stream::verify_warm_toolchain(&s, tc, triple, heap) {
            Err(crate::CliError::Sysroot(why)) => {
                assert!(matches!(
                    &*why,
                    crate::sysroot_stream::SysrootError::WalkStore {
                        why: super::LentError::TargetGone { name, target }, ..
                    } if *name == stale && *target == dead
                ));
                bstd::error::ignored(why, crate::Ignore::AssertedFailure);
            }
            other => panic!("expected sysroot verification to detect the swept target, got {other:?}"),
        }
        assert!(crate::sysroot_stream::prepare_warm_toolchain(&s, tc, triple, &cx, &err, heap).expect("repair"));
        let repaired = open_shared(&sim, 5, alloc);
        crate::sysroot_stream::verify_warm_toolchain(&repaired, tc, triple, heap).expect("healthy pins");
        assert!(!crate::sysroot_stream::prepare_warm_toolchain(&repaired, tc, triple, &cx, &err, heap).expect("reuse"));
    }

    /// Concurrent `keep_toolchain` across two stale processes MUST monotonically union-merge their
    /// indexes under the flip lock so neither process's indexes are silently dropped!
    #[test]
    fn keep_toolchain_concurrent_stale_processes_union_merge_monotonically() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(77, Faults::default())));
        let tc = ToolchainId([0x42; 32]);

        // Seed initial `tool.<tc>` with `k_base`.
        let k_base = key("tc base", 0);
        {
            let s = open_shared(&sim, 1, alloc);
            s.put(&k_base, Namespace::LOCAL, ReservedTag::Code.tag(), b"base-code").expect("put base");
            keep_toolchain(&s, tc, &[k_base], &[]).expect("seed keep_toolchain");
            s.release_lease();
            s.commit().expect("seed commit");
        }

        // Two concurrent processes open at the SAME generation (`gen=1`).
        let proc_a = open_shared(&sim, 2, alloc);
        let proc_b = open_shared(&sim, 3, alloc);

        let k_a = key("tc proc a", 1);
        proc_a.put(&k_a, Namespace::LOCAL, ReservedTag::Code.tag(), b"code-a").expect("put a");
        keep_toolchain(&proc_a, tc, &[k_a], &[]).expect("proc_a keep_toolchain");
        proc_a.release_lease();

        let k_b = key("tc proc b", 2);
        proc_b.put(&k_b, Namespace::LOCAL, ReservedTag::Code.tag(), b"code-b").expect("put b");
        keep_toolchain(&proc_b, tc, &[k_b], &[]).expect("proc_b keep_toolchain");
        proc_b.release_lease();

        // Process A commits first (`gen=2`), then stale Process B commits (`gen=3`).
        proc_a.commit().expect("proc_a commit");
        proc_b.commit().expect("proc_b commit");
        drop(proc_a);
        drop(proc_b);

        // Run GC compaction past lease/grace and verify ALL THREE keys survive!
        sim.borrow_mut().advance(Duration::from_secs(3600));
        let gc = open_shared(&sim, 4, alloc);
        let _ = gc.compact_foreground(16).expect("gc compact");
        let root_name = super::RootName::toolchain(tc);
        let root_key = gc.root_named(root_name.as_str()).expect("tool root live");
        let root_rec = gc.get(&root_key).expect("get root").expect("root record present");
        assert_eq!(reach_of(root_rec.tag), TagReach::Indexes);
        let mut reachable = std::collections::BTreeSet::new();
        for idx_chunk in root_rec.bytes.chunks_exact(32) {
            let idx_key = CasKey(ContentId(idx_chunk.try_into().expect("32 bytes")));
            let idx_rec = gc.get(&idx_key).expect("get idx").expect("index present");
            assert_eq!(reach_of(idx_rec.tag), TagReach::IndexKeys);
            for k_chunk in idx_rec.bytes.chunks_exact(32) {
                reachable.insert(CasKey(ContentId(k_chunk.try_into().expect("32 bytes"))));
            }
        }
        assert!(reachable.contains(&k_base), "base key must remain reachable");
        assert!(reachable.contains(&k_a), "concurrent proc_a key must NOT be dropped by stale proc_b");
        assert!(reachable.contains(&k_b), "proc_b key must be reachable");
        assert_eq!(gc.get(&k_a).expect("get a").expect("a present").bytes, b"code-a");
        assert_eq!(gc.get(&k_b).expect("get b").expect("b present").bytes, b"code-b");
    }

    /// Two `keep_toolchain` calls in the SAME process before a single `commit()` also preserve
    /// both calls' indexes without overwriting the first call.
    #[test]
    fn keep_toolchain_twice_before_commit_preserves_both_indexes() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(78, Faults::default())));
        let tc = ToolchainId([0x43; 32]);
        let s = open_shared(&sim, 1, alloc);
        let k1 = key("tc same proc", 1);
        let k2 = key("tc same proc", 2);
        s.put(&k1, Namespace::LOCAL, ReservedTag::Code.tag(), b"first").expect("put k1");
        s.put(&k2, Namespace::LOCAL, ReservedTag::Code.tag(), b"second").expect("put k2");
        keep_toolchain(&s, tc, &[k1], &[]).expect("first keep_toolchain");
        keep_toolchain(&s, tc, &[k2], &[]).expect("second keep_toolchain");
        s.release_lease();
        s.commit().expect("commit");
        drop(s);

        let reader = open_shared(&sim, 2, alloc);
        let root_name = super::RootName::toolchain(tc);
        let root_key = reader.root_named(root_name.as_str()).expect("tool root");
        let root_rec = reader.get(&root_key).expect("get root").expect("root present");
        let mut reachable = std::collections::BTreeSet::new();
        for idx_chunk in root_rec.bytes.chunks_exact(32) {
            let idx_key = CasKey(ContentId(idx_chunk.try_into().expect("32 bytes")));
            let idx_rec = reader.get(&idx_key).expect("get idx").expect("idx present");
            for k_chunk in idx_rec.bytes.chunks_exact(32) {
                reachable.insert(CasKey(ContentId(k_chunk.try_into().expect("32 bytes"))));
            }
        }
        assert!(reachable.contains(&k1), "first call's key must survive");
        assert!(reachable.contains(&k2), "second call's key must survive");
    }

    /// `keep_toolchain` MUST distinguish `RootError::MissingIndexRecord` (`Ok(None)`) from
    /// `RootError::NotIndexed` (wrong tag) — never masking missing records as wrong-tag errors!
    #[test]
    fn keep_toolchain_splits_missing_index_record_from_wrong_tag() {
        let alloc = blaze_own::testing::heap().alloc();
        let tc_wrong = ToolchainId([0x51; 32]);
        let tc_missing = ToolchainId([0x52; 32]);

        // Case 1: existing `tool.<tc>` is a plain root (`ReservedTag::Root`), NOT `IndexedRoot`
        // -> must report `RootError::NotIndexed` with the actual tag!
        {
            let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(79, Faults::default())));
            let s = open_shared(&sim, 1, alloc);
            let k0 = key("plain root item", 0);
            s.put(&k0, Namespace::LOCAL, Tag(1), b"plain-item").expect("put");
            let root_name = super::RootName::toolchain(tc_wrong);
            s.root_for(root_name.as_str(), &[k0], super::TOOLCHAIN_LIFE_NS).expect("plain root");
            s.release_lease();
            s.commit().expect("commit");
            let k1 = key("new tc item", 1);
            s.put(&k1, Namespace::LOCAL, ReservedTag::Code.tag(), b"code").expect("put k1");
            match keep_toolchain(&s, tc_wrong, &[k1], &[]) {
                Err(RootError::NotIndexed { tag, .. }) => assert_eq!(tag, ReservedTag::Root.tag()),
                other => panic!("expected RootError::NotIndexed(Root), got {other:?}"),
            }
        }

        // Case 2: folding > `TOOLCHAIN_INDEXES_FOLD` indexes where one `beside` index key is
        // absent from the store -> must report `RootError::MissingIndexRecord`, NOT `NotIndexed`!
        {
            let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(80, Faults::default())));
            let s = open_shared(&sim, 1, alloc);
            let mut valid_indexes = std::vec::Vec::new();
            for i in 0..TOOLCHAIN_INDEXES_FOLD {
                let k = key("fold item", u32::try_from(i).expect("fixture index"));
                s.put(&k, Namespace::LOCAL, ReservedTag::Code.tag(), &i.to_le_bytes()).expect("put");
                valid_indexes.push(s.index(&[k]).expect("index"));
            }
            let root_name = super::RootName::toolchain(tc_missing);
            s.root_through(root_name.as_str(), &valid_indexes, super::TOOLCHAIN_LIFE_NS).expect("root_through");
            s.release_lease();
            s.commit().expect("commit");

            let absent_index = key("missing index record", 999);
            match keep_toolchain(&s, tc_missing, &[], &[absent_index]) {
                Err(RootError::MissingIndexRecord { key: k, .. }) => assert_eq!(k, absent_index),
                other => panic!("expected RootError::MissingIndexRecord({absent_index:?}), got {other:?}"),
            }

            // Control: an EXISTING record with a non-index tag passed as `beside` during fold
            // MUST report `RootError::NotIndexed` with its actual tag!
            let wrong_tag_rec = key("wrong tag record", 1000);
            s.put(&wrong_tag_rec, Namespace::LOCAL, Tag(42), b"not-an-index").expect("put wrong tag");
            match keep_toolchain(&s, tc_missing, &[], &[wrong_tag_rec]) {
                Err(RootError::NotIndexed { key: k, tag, .. }) => {
                    assert_eq!(k, wrong_tag_rec);
                    assert_eq!(tag, Tag(42));
                }
                other => panic!("expected RootError::NotIndexed(Tag(42)), got {other:?}"),
            }
        }
    }

    /// Causal regression test (rule 23) for GC reachability of placed-row verified content keys:
    ///
    /// - A live `boot.<id>` root pinned via `keep_warm_boot_image_with_placed` preserves the
    ///   `BZEX01` pointer, manifest and extent, its `WarmLaunchMeta` (`meta_ptr`/`meta_rec`),
    ///   AND every placed row's code pointer + target content key across `Liveness::Reached` GC
    ///   compaction — even with no `code.<list>` root present!
    /// - Control: an unrooted code record placed in the same segment IS swept by GC.
    #[test]
    fn keep_warm_boot_image_with_placed_preserves_placed_content_keys_under_gc() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = std::rc::Rc::new(core::cell::RefCell::new(Sim::new(81, Faults::default())));
        let image = crate::boot_image::ImageKey(ContentId::of("warm boot img id", b"scripts-bin"));
        let meta_ptr = key("boot meta ptr", 3);
        let meta_rec = key("boot meta rec", 4);
        let placed_code_ptr = key("placed code ptr", 5);
        let placed_code_content = key("placed code content", 6);
        let placed_direct_content = key("placed direct content", 7);
        let unrooted_control = key("unrooted control code", 8);

        {
            let s = open_shared(&sim, 1, alloc);
            let keys = crate::boot_image::save_cas(&s, image, b"image bytes").expect("save boot extent");
            s.put(&meta_rec, Namespace::LOCAL, ReservedTag::Image.tag(), b"warm-meta").expect("put meta_rec");
            s.point(ReservedTag::Image.tag(), &meta_ptr, &meta_rec).expect("point meta_ptr");

            s.put(&placed_code_content, Namespace::LOCAL, ReservedTag::Code.tag(), b"placed-fn-entry").expect("put placed content");
            s.point(ReservedTag::Code.tag(), &placed_code_ptr, &placed_code_content).expect("point placed ptr");
            s.put(&placed_direct_content, Namespace::LOCAL, ReservedTag::Code.tag(), b"placed-direct-entry").expect("put direct content");
            s.put(&unrooted_control, Namespace::LOCAL, ReservedTag::Code.tag(), b"unrooted-entry").expect("put control");

            super::keep_warm_boot_image_with_placed(
                &s,
                &image.root_id(),
                &keys.with_companion(meta_ptr, meta_rec),
                &[placed_code_ptr, placed_direct_content],
            )
            .expect("keep_warm_boot_image_with_placed");
            s.release_lease();
            s.commit().expect("commit");
        }

        // Advance past lease + grace windows and run aggressive `Liveness::Reached` compaction.
        sim.borrow_mut().advance(Duration::from_secs(7200));
        {
            let gc = open_shared(&sim, 2, alloc);
            let _ = gc.compact_foreground(32).expect("gc compact pass 1");
            gc.release_lease();
            gc.commit().expect("gc commit 1");
        }
        sim.borrow_mut().advance(Duration::from_secs(7200));
        {
            let gc = open_shared(&sim, 3, alloc);
            let _ = gc.compact_foreground(32).expect("gc compact pass 2");
            let (keys, bytes) = crate::boot_image::load_cas(&gc, image)
                .expect("verify local manifest and extent").expect("boot image survives GC");
            assert_eq!(bytes, b"image bytes");
            assert_eq!(crate::boot_image::probe_cas(&gc, image).expect("probe image"), Some(keys.record));
            assert_eq!(gc.get(&meta_rec).expect("get meta_rec").expect("meta_rec survives GC").bytes, b"warm-meta");
            assert_eq!(
                gc.pointed(ReservedTag::Code.tag(), &placed_code_ptr).expect("pointed placed_code_ptr"),
                Some(placed_code_content),
                "placed code pointer must survive GC under boot.<id>"
            );
            assert_eq!(
                gc.get(&placed_code_content).expect("get placed_code_content").expect("placed content survives GC").bytes,
                b"placed-fn-entry"
            );
            assert_eq!(
                gc.get(&placed_direct_content).expect("get placed_direct_content").expect("direct placed content survives GC").bytes,
                b"placed-direct-entry"
            );
            assert!(
                gc.get(&unrooted_control).expect("get control").is_none(),
                "control: unrooted code record MUST be swept by Liveness::Reached GC"
            );
        }
    }
}
