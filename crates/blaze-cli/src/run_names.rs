//! The names records of a program's crates, made ONE way for `blaze check` and `blaze run`
//! (rule 30): front2's `Records` over front_load's `StoreLoad`, its `Log`, and the texts a body's
//! macro calls expand with ([`names_records_with_snapshot`]). body_types.rs `checker` makes them for a file's
//! owner; `blaze run` for the program's crate ([`names_in`]), which the lazy parent opens on its first
//! need of them (run_parent.rs `CommandFront`, blaze-ladder make_one.rs `NamesRecords`).
//!
//! WHICH CRATES `blaze run` READS: the program's crate (the member crate rooted at the picked
//! program's root, run_package.rs `Program::root`, in the crate list the `UnitGraph` record
//! holds) and its check scope (blaze-world check_scope.rs, the one rule of which crates a body
//! may see), each by its `CrateScope` record, the owner at 0: exactly what `blaze check` reads
//! for that root.
//!
//! WHERE THE RECORDS ARE FOUND. Every row is the engine's stored answer's ([`FromEngine`],
//! engine_check.rs `Standing`): the `UnitGraph`'s row and each crate's `CrateScope` row. A
//! test suite carries the rows it reads in [`Stood`]'s form, made in place from the answer
//! ([`found_tests_answered`]); nothing is put at a certificate, since the next start reads the
//! same answer.
//!
//! FORM (little-endian): [`MAGIC`] (16 bytes), the `UnitGraph` row's `at` and `out` (32 + 32),
//! the count `n` (u32), then `n` rows of (the crate's index in the list u32, its `CrateScope`
//! row's `at` 32, `out` 32), strictly increasing by index. Checked whole when opened.

use core::fmt;

use blaze_drive::{Input, Key, Name};
use blaze_ids::{ContentId, Hasher};
use blaze_ladder::front2::body_host::Sourced;
use blaze_ladder::front2::source::{Log, Records};
use blaze_ladder::run::make_one::NamesRecords;
use blaze_own::{Alloc, Vec};
use blaze_hash::cap::{Map, Set};
use blaze_core::SharedSet;
use blaze_scope::items_record::ItemsRecordError;
use blaze_scope::tests_record::{ShouldPanic, TestRow, TestsRecord, TestsRecordError};
use blaze_world::crate_list::{CrateGraph, CrateList};
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::Frame;
use core::cell::RefCell;
use std::alloc::Global;

use crate::CliError;
use crate::guarded::{Guarded, Scratch, dedup_sorted, guard};
use crate::body_types::{Kept, PackHome, SharedTrees, SyncLazyTrees, SyncPackDirs, TreesSeen};
use crate::engine_records::{EngineRecords, ReadCounts, ReadError};
use crate::front_load::{CrateRecords, StoreLoad};
use crate::job_texts::{JobTexts, Packs};
use crate::proc_runner::ProcRunner;
use crate::store::{SharedSnapshot, Store, StoreSnapshot};

/// Why run_names.rs drops an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    /// The snapshot's refusal of a build-script record, kept as the words of why a crate's
    /// environment could not be made ([`RunEnvs`]).
    EnvWords,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::EnvWords => "env-words: a crate's environment made by need keeps why it could not be made as words (`RunEnvs::made`, job_texts.rs `EnvsByNeed`), and each `env!` and include of that crate is refused by name; the snapshot's refusal is named in them",
        }
    }
}

#[cfg(test)]
#[path = "run_names_tests.rs"]
mod tests;

/// One crate the names records read: its records, its name, where the world placed its package
/// (`CrateInput::shown_from`) and its index in the names world (the proc-macro runner's key).
#[derive(Clone, Copy)]
pub(crate) struct Crate<'n> {
    pub(crate) records: CrateRecords<'n>,
    pub(crate) name: &'n str,
    pub(crate) package: &'n str,
    pub(crate) world_at: usize,
}

/// The names records over some crates, and what was made beside them.
pub(crate) struct Opened<'n> {
    pub(crate) records: &'n Records<'n>,
    /// The loader under them: what a check asks which expansion texts it did not serve.
    pub(crate) load: &'n StoreLoad<'n>,
    /// The texts a body's macro calls expand with (front2 body_host.rs).
    pub(crate) sources: &'n Sourced<'n, JobTexts<'n>>,
}

/// Why the names records over some crates could not be made: the crate by its place among
/// them (the caller names it: its words are the caller's crates').
#[derive(Debug)]
pub(crate) enum NamesError {
    /// A crate's items record could not be opened for its edition.
    #[expect(
        dead_code,
        reason = "no longer made: the edition is the load's (front_load.rs `CrateRecords::edition`); the variant goes with the port that makes `names_records` infallible, its matches in body_types.rs and `open` with it (lane S4, NOT DONE)"
    )]
    Items { at: usize, why: ItemsRecordError },
}


/// THE ONE WAY names records are made (rule 30): over `crates` in reader order (the owner at 0),
/// each crate a proc-macro caller by its place and its items record's edition, the texts served
/// from the checkout at `root`, the list's `packs` (opened before, or each at its first read:
/// job_texts.rs `Packs`) and `corrected` files, with `read` the checkout
/// files already read (a body job's own file), all kept in `frame` for the caller's lifetime.
/// `env` is the environment of the crate at 0 (a body job's owner, body_types.rs `owner_env`):
/// what a body's `env!` reads; every other crate's `env!` is refused by name (body_host.rs).
/// Nothing is read of a crate here: `Records::new` opens each on the first question about it.
/// COST: no items-record open here (each crate's edition is its load's); the records open each
/// crate's items record once, at its first question.
/// The worker borrows its phase's snapshot for expansion texts and its planner's outlines
/// for current file ranges.
#[expect(clippy::too_many_arguments, reason = "the names records' edge: each argument one input of them")]
pub(crate) fn names_records_with_snapshot<'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    crates: &[Crate<'n>],
    files: (impl Into<Packs<'n>>, Option<&'n [crate::engine_tasks::Outlined<'n>]>),
    corrected: &'n [(u32, &'n str, &'n str)],
    procs: Option<&'n ProcRunner<'static>>,
    read: std::vec::Vec<(&'n str, Option<&'n str>), Global>,
    env: Option<&'n blaze_scope::crate_env::CrateEnv<'n>>,
    snapshot: Option<&'n StoreSnapshot>,
    expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
    frame: &'n Frame,
    g: Alloc<'static>,
) -> Result<Opened<'n>, NamesError> {
    names_records_over(cx, root, ScopeCrates::Opened(crates), files, corrected, procs, read, env, snapshot, expansion_keys, frame, g)
}

/// The crates names records are read over, in reader order (the owner at 0): THE SEAM of piece C
/// (a) (rule 78), as front_load.rs [`CratesFrom`] serves them. [`ScopeCrates::Opened`]: each
/// crate's records opened before (the Heads stage, `blaze run`, the bodies' oracle arm);
/// [`ScopeCrates::ByNeed`]: the owner's opened, every other crate's at its first question.
#[derive(Clone, Copy)]
pub(crate) enum ScopeCrates<'a, 'n> {
    Opened(&'a [Crate<'n>]),
    ByNeed(ByNeedScope<'n>),
}

/// A scope whose crates past the owner are opened by need ([`ScopeCrates::ByNeed`]).
#[derive(Clone, Copy)]
pub(crate) struct ByNeedScope<'n> {
    pub(crate) own: Crate<'n>,
    pub(crate) rest: &'n [crate::front_load::Unopened],
    pub(crate) records: &'n dyn crate::front_load::OpenByNeed,
}

impl<'n> ScopeCrates<'_, 'n> {
    pub(crate) fn len(&self) -> usize {
        match self {
            ScopeCrates::Opened(crates) => crates.len(),
            ScopeCrates::ByNeed(scope) => scope.rest.len() + 1,
        }
    }

    /// Reader crate `k`'s package directory (`CrateInput::shown_from`), known without its record.
    pub(crate) fn package(&self, k: usize) -> Option<&'n str> {
        match self {
            ScopeCrates::Opened(crates) => crates.get(k).map(|one| one.package),
            ScopeCrates::ByNeed(scope) => match k {
                0 => Some(scope.own.package),
                k => scope.rest.get(k - 1).map(|one| one.package),
            },
        }
    }

    /// Reader crate `k`'s records, opened by need; `None` when there is no crate `k` or its
    /// record did not open (a job that asks it is refused by its load: front_load.rs
    /// `StoreLoad::refused`).
    pub(crate) fn records(&self, k: usize) -> Option<CrateRecords<'n>> {
        match self {
            ScopeCrates::Opened(crates) => crates.get(k).map(|one| one.records),
            ScopeCrates::ByNeed(scope) => match k {
                0 => Some(scope.own.records),
                k => scope.rest.get(k - 1).and_then(|one| scope.records.open(one).ok()),
            },
        }
    }
}

/// [`names_records_with_snapshot`] over either source of crates ([`ScopeCrates`]). On
/// [`ScopeCrates::ByNeed`], only the owner is listed as a caller at setup. Every crate after it
/// is a proc-macro caller too: its edition is read from its records, opened at its first call
/// (job_texts.rs `JobTexts::caller`). A body job lowers another crate's body (front2
/// opaque_auto.rs, the defining body of an `impl Trait`), and a call written there runs at
/// that body's crate. The run is keyed by the call and by the caller's package and edition
/// (rule 21), so it is the same whichever job asks for it. `env!` is still read for the owner
/// only: a dependency's `env!` is refused by name (job_texts.rs `crate_env`); a run's names
/// records ([`names_in`]) give every crate its own ([`RunEnvs`], through [`names_records_envs`]).
#[expect(clippy::too_many_arguments, reason = "the names records' edge: each argument one input of them")]
pub(crate) fn names_records_over<'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    crates: ScopeCrates<'_, 'n>,
    files: (impl Into<Packs<'n>>, Option<&'n [crate::engine_tasks::Outlined<'n>]>),
    corrected: &'n [(u32, &'n str, &'n str)],
    procs: Option<&'n ProcRunner<'static>>,
    read: std::vec::Vec<(&'n str, Option<&'n str>), Global>,
    env: Option<&'n blaze_scope::crate_env::CrateEnv<'n>>,
    snapshot: Option<&'n StoreSnapshot>,
    expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
    frame: &'n Frame,
    g: Alloc<'static>,
) -> Result<Opened<'n>, NamesError> {
    names_records_envs(cx, root, crates, files, corrected, crate::job_texts::Procs::of(procs), read, Envs { owner: env, rest: None }, snapshot, expansion_keys, frame, g)
}

/// The environments a names records' texts serve ([`JobTexts::env`], [`JobTexts::envs`]): the
/// owner's (crate 0), and every other crate's made by need (`None`: refused by name).
#[derive(Clone, Copy)]
pub(crate) struct Envs<'n> {
    pub(crate) owner: Option<&'n blaze_scope::crate_env::CrateEnv<'n>>,
    pub(crate) rest: Option<&'n dyn crate::job_texts::EnvsByNeed<'n>>,
}

/// [`names_records_over`] with the environments of [`Envs`]: THE ONE BODY of the names records.
#[expect(clippy::too_many_arguments, reason = "the names records' edge: each argument one input of them")]
pub(crate) fn names_records_envs<'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    crates: ScopeCrates<'_, 'n>,
    files: (impl Into<Packs<'n>>, Option<&'n [crate::engine_tasks::Outlined<'n>]>),
    corrected: &'n [(u32, &'n str, &'n str)],
    procs: crate::job_texts::Procs<'n>,
    read: std::vec::Vec<(&'n str, Option<&'n str>), Global>,
    envs: Envs<'n>,
    snapshot: Option<&'n StoreSnapshot>,
    expansion_keys: Option<&'n SharedSet<Key, blaze_own::SharedAlloc<'static>>>,
    frame: &'n Frame,
    g: Alloc<'static>,
) -> Result<Opened<'n>, NamesError> {
    let count = crates.len();
    let mut crate_names: Vec<&'n str, &'n Frame> = Vec::with_capacity_in(count, frame);
    let mut packages: Vec<&'n str, &'n Frame> = Vec::with_capacity_in(count, frame);
    // Each crate as a proc-macro caller, by its place, which is its `krate` in the records made
    // below in this order: its index in the names world and its edition.
    let mut callers: Vec<(usize, usize, blaze_expand::Edition), &'n Frame> = Vec::with_capacity_in(count, frame);
    // On a scope opened by need, every crate past the owner is a caller whose edition is read at
    // its first call (job_texts.rs `JobTexts::caller`).
    let mut by_need: Option<(&'n [crate::front_load::Unopened], &'n dyn crate::front_load::OpenByNeed)> = None;
    let from = match crates {
        ScopeCrates::Opened(crates) => {
            let mut records: Vec<CrateRecords<'n>, &'n Frame> = Vec::with_capacity_in(count, frame);
            for (at, one) in crates.iter().enumerate() {
                records.push(one.records);
                crate_names.push(one.name);
                packages.push(one.package);
                // The edition the load's one open read (front_load.rs `CrateRecords::edition`):
                // the section is not opened again here; the records made below open it once.
                callers.push((at, one.world_at, one.records.edition));
            }
            crate::front_load::CratesFrom::Opened(records.into_bump_slice())
        }
        ScopeCrates::ByNeed(scope) => {
            crate_names.push(scope.own.name);
            packages.push(scope.own.package);
            callers.push((0, scope.own.world_at, scope.own.records.edition));
            by_need = Some((scope.rest, scope.records));
            for one in scope.rest {
                crate_names.push(one.name);
                packages.push(one.package);
            }
            crate::front_load::CratesFrom::ByNeed { own: scope.own.records, own_world_at: scope.own.world_at, rest: scope.rest, records: scope.records }
        }
    };
    let (crate_names, packages): (&'n [&'n str], &'n [&'n str]) = (crate_names.into_bump_slice(), packages.into_bump_slice());
    let callers: &'n [(usize, usize, blaze_expand::Edition)] = callers.into_bump_slice();
    let texts: &'n JobTexts<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        JobTexts {
            cx,
            root,
            frame,
            packs: files.0.into(),
            outlined: files.1,
            corrected,
            // The first crate's environment (a body job's owner): what its bodies' `env!` reads;
            // every other crate's made at its first ask, when the caller gave a maker.
            env: envs.owner.map(|env| (0, env)),
            envs: envs.rest,
            read: RefCell::new(read),
            unread: RefCell::new(blaze_own::Vec::new_in(frame)),
            data: RefCell::new(std::vec::Vec::new()),
            left: RefCell::new(std::vec::Vec::new()),
            procs,
            own: None,
            callers,
            by_need,
            run_stopped: core::cell::Cell::new(None),
            proc_exports_cache: core::cell::OnceCell::new(),
            activity: None,
        },
        frame,
    ));
    let storage = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(blaze_own::Erased::new(frame), frame));
    let load: &'n StoreLoad<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(StoreLoad::from_crates(from, packages, texts, snapshot, expansion_keys, files.1, storage.bump(), storage.handle()), frame));
    let log: &'n Log<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(Log::new(crate_names, g), frame));
    let keys = load.keys(frame);
    let records: &'n Records<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(Records::new(keys, load, log, frame, g), frame));
    let sources: &'n Sourced<'n, JobTexts<'n>> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(Sourced(texts), frame));
    Ok(Opened { records, load, sources })
}

/// The record's first 16 bytes.
pub(crate) const MAGIC: [u8; 16] = *b"blaze run names1";

/// Magic bytes of the CAS-persisted per-unit-graph `TestsRecord` delta cache (`BZTI`):
/// stores 16-byte-aligned raw `TestsRecord` slices keyed by `(scope_at, crate_key)` so
/// unchanged suites on an incremental `blaze test` reuse their test inventories in 1 small
/// CAS read instead of opening every suite's full `CrateScope` record.
pub(crate) const TEST_INVENTORY_MAGIC: [u8; 4] = *b"BZTI";

/// Version of [`TEST_INVENTORY_MAGIC`].
pub(crate) const TEST_INVENTORY_VERSION: u32 = 1;

const TEST_INVENTORY_ALIGN: usize = 16;
const TEST_INVENTORY_HEADER: usize = 16;
const TEST_INVENTORY_ENTRY: usize = 80;
const TEST_INVENTORY_ZERO_PAD: [u8; 16] = [0u8; 16];

/// Zero-copy reader over a 16-byte-aligned `BZTI` delta cache buffer.
pub(crate) struct TestsDeltaCache<'b> {
    bytes: &'b [u8],
    count: usize,
}

impl<'b> TestsDeltaCache<'b> {
    /// Validates `bytes` as a 16-byte-aligned `BZTI` record (magic, version, directory bounds,
    /// strict `(scope_at, crate_key)` ordering, and 16-byte-aligned entry slices). Returns `None`
    /// on any mismatch so callers cleanly rebuild from `CrateScope` records.
    pub(crate) fn open(bytes: &'b [u8]) -> Option<Self> {
        if (bytes.as_ptr() as usize) % TEST_INVENTORY_ALIGN != 0 {
            return None;
        }
        if bytes.len() < TEST_INVENTORY_HEADER {
            return None;
        }
        if bytes.get(0..4) != Some(TEST_INVENTORY_MAGIC.as_slice()) {
            return None;
        }
        let version = u32::from_le_bytes(<[u8; 4]>::try_from(bytes.get(4..8)?).ok()?);
        if version != TEST_INVENTORY_VERSION {
            return None;
        }
        let count = usize::try_from(u32::from_le_bytes(<[u8; 4]>::try_from(bytes.get(8..12)?).ok()?)).ok()?;
        let reserved = u32::from_le_bytes(<[u8; 4]>::try_from(bytes.get(12..16)?).ok()?);
        if reserved != 0 || count > MOST_ROWS {
            return None;
        }
        let dir_end = count.checked_mul(TEST_INVENTORY_ENTRY)?.checked_add(TEST_INVENTORY_HEADER)?;
        if dir_end > bytes.len() {
            return None;
        }
        let mut prev_key: Option<([u8; 32], [u8; 32])> = None;
        for i in 0..count {
            let base = TEST_INVENTORY_HEADER + i * TEST_INVENTORY_ENTRY;
            let scope_at = <[u8; 32]>::try_from(bytes.get(base..base + 32)?).ok()?;
            let crate_key = <[u8; 32]>::try_from(bytes.get(base + 32..base + 64)?).ok()?;
            let offset = usize::try_from(u32::from_le_bytes(<[u8; 4]>::try_from(bytes.get(base + 64..base + 68)?).ok()?)).ok()?;
            let len = usize::try_from(u32::from_le_bytes(<[u8; 4]>::try_from(bytes.get(base + 68..base + 72)?).ok()?)).ok()?;
            if bytes.get(base + 72..base + 80) != Some([0u8; 8].as_slice()) {
                return None;
            }
            if prev_key.map_or(false, |prev| prev >= (scope_at, crate_key)) {
                return None;
            }
            prev_key = Some((scope_at, crate_key));
            if offset < dir_end || offset % TEST_INVENTORY_ALIGN != 0 {
                return None;
            }
            if offset.checked_add(len)? > bytes.len() {
                return None;
            }
        }
        Some(Self { bytes, count })
    }

    fn entry_keys(&self, i: usize) -> Option<([u8; 32], [u8; 32])> {
        let base = TEST_INVENTORY_HEADER + i * TEST_INVENTORY_ENTRY;
        let scope_at = <[u8; 32]>::try_from(self.bytes.get(base..base + 32)?).ok()?;
        let crate_key = <[u8; 32]>::try_from(self.bytes.get(base + 32..base + 64)?).ok()?;
        Some((scope_at, crate_key))
    }

    fn entry_slice(&self, i: usize) -> Option<&'b [u8]> {
        let base = TEST_INVENTORY_HEADER + i * TEST_INVENTORY_ENTRY;
        let offset = usize::try_from(u32::from_le_bytes(<[u8; 4]>::try_from(self.bytes.get(base + 64..base + 68)?).ok()?)).ok()?;
        let len = usize::try_from(u32::from_le_bytes(<[u8; 4]>::try_from(self.bytes.get(base + 68..base + 72)?).ok()?)).ok()?;
        self.bytes.get(offset..offset.checked_add(len)?)
    }

    /// Looks up the 16-byte-aligned raw `TestsRecord` slice for `(scope_at, crate_key)` in O(log N).
    pub(crate) fn get(&self, scope_at: Key, crate_key: blaze_id::CrateItemKey) -> Option<&'b [u8]> {
        let target = (scope_at.0.0, crate_key.0.0);
        let mut lo = 0usize;
        let mut hi = self.count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let key = self.entry_keys(mid)?;
            match key.cmp(&target) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return self.entry_slice(mid),
            }
        }
        None
    }

    /// Iterates `(scope_at, crate_key, raw_tests_record)` in sorted order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (Key, blaze_id::CrateItemKey, &'b [u8])> + '_ {
        (0..self.count).filter_map(|i| {
            let (scope_at, crate_key) = self.entry_keys(i)?;
            let slice = self.entry_slice(i)?;
            Some((Key(ContentId(scope_at)), blaze_id::CrateItemKey(ContentId(crate_key)), slice))
        })
    }

    /// Deterministically encodes `(scope_at, crate_key, tests_bytes)` entries into a `BZTI` record
    /// with every payload slice padded to a 16-byte boundary (rule 25).
    pub(crate) fn encode<'a>(
        entries: &[(Key, blaze_id::CrateItemKey, &[u8])],
        alloc: Alloc<'a>,
    ) -> Option<Scratch<'a, u8>> {
        let mut sorted = with alloc = alloc {
            let mut sorted = Scratch::with_capacity(entries.len());
            sorted.extend_from_slice(entries);
            sorted
        };
        sorted.sort_unstable_by(|a, b| (a.0.0.0, a.1.0.0).cmp(&(b.0.0.0, b.1.0.0)));
        let mut kept = 0;
        for read in 0..sorted.len() {
            let row = sorted[read];
            if kept == 0 || (sorted[kept - 1].0, sorted[kept - 1].1) != (row.0, row.1) {
                sorted[kept] = row;
                kept += 1;
            }
        }
        sorted.truncate(kept);
        if sorted.len() > MOST_ROWS {
            return None;
        }
        let count_u32 = u32::try_from(sorted.len()).ok()?;
        let dir_end = TEST_INVENTORY_HEADER.checked_add(sorted.len().checked_mul(TEST_INVENTORY_ENTRY)?)?;
        let mut total = dir_end;
        for &(_, _, slice) in sorted.iter() {
            let padded = slice.len().checked_add(TEST_INVENTORY_ALIGN - 1)? & !(TEST_INVENTORY_ALIGN - 1);
            total = total.checked_add(padded)?;
        }
        if total > isize::MAX as usize {
            return None;
        }
        with alloc = alloc {
            let mut out = Scratch::with_capacity(total);
            out.extend_from_slice(&TEST_INVENTORY_MAGIC);
            out.extend_from_slice(&TEST_INVENTORY_VERSION.to_le_bytes());
            out.extend_from_slice(&count_u32.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
            let mut offset = dir_end;
            for &(scope_at, crate_key, slice) in sorted.iter() {
                let off_u32 = u32::try_from(offset).ok()?;
                let len_u32 = u32::try_from(slice.len()).ok()?;
                out.extend_from_slice(&scope_at.0.0);
                out.extend_from_slice(&crate_key.0.0);
                out.extend_from_slice(&off_u32.to_le_bytes());
                out.extend_from_slice(&len_u32.to_le_bytes());
                out.extend_from_slice(&[0u8; 8]);
                let padded = slice.len().checked_add(TEST_INVENTORY_ALIGN - 1)? & !(TEST_INVENTORY_ALIGN - 1);
                offset = offset.checked_add(padded)?;
            }
            for &(_, _, slice) in sorted.iter() {
                out.extend_from_slice(slice);
                let rem = slice.len() % TEST_INVENTORY_ALIGN;
                if rem != 0 {
                    let pad = TEST_INVENTORY_ALIGN - rem;
                    out.extend_from_slice(TEST_INVENTORY_ZERO_PAD.get(..pad)?);
                }
            }
            Some(out)
        }
    }
}

/// The head: the magic, the `UnitGraph` row, the count.
const HEAD: usize = 16 + 32 + 32 + 4;

/// One crate's row: its index, its row's `at` and `out`.
const ROW: usize = 4 + 32 + 32;

/// The most crates a record names (rule 18): far above any program's check scope.
pub(crate) const MOST_ROWS: usize = 1 << 20;

/// Where a run finds the rows of the names it reads: the `UnitGraph`'s, and each crate's
/// `CrateScope` row by its index in the list and its name.
pub(crate) trait Answered {
    fn graph(&self) -> Option<Input>;
    fn crate_input(&self, at: usize, name: Name) -> Option<Input>;
    /// The row of the build-script run `name` of the crate at list index `at` (body_types.rs
    /// `owner_script`): what the crate's environment joins ([`RunEnvs`]). `None`: no row, or
    /// a row that failed.
    fn script_input(&self, at: usize, name: Name) -> Option<Input>;
}

/// The rows of the engine's stored answer (engine_check.rs `Standing`): the unit graph's row,
/// and each crate's `CrateScope` row as the check's names stage gave it (`NamesStage::input_of`:
/// its record key and out, `None` for a crate that failed). Every row is the answer's, so a
/// start keeps no record of its own of them: the next start reads the same answer.
#[derive(Clone, Copy)]
pub(crate) struct FromEngine<'s> {
    pub(crate) graph: Input,
    pub(crate) names: &'s dyn Fn(Name) -> Option<Input>,
}

impl Answered for FromEngine<'_> {
    fn graph(&self) -> Option<Input> {
        Some(self.graph)
    }

    fn crate_input(&self, _at: usize, name: Name) -> Option<Input> {
        (self.names)(name)
    }

    fn script_input(&self, _at: usize, name: Name) -> Option<Input> {
        (self.names)(name)
    }
}

/// Why a record's bytes are not one of this form.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FormError {
    Short { len: usize },
    Magic,
    Rows { count: usize },
    Length { len: usize, want: usize },
    Unsorted { row: usize },
    /// A crates' build-script rows over another graph row than the crates' rows
    /// ([`Stood::with_scripts`]).
    Graph,
}

impl fmt::Display for FormError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FormError::Short { len } => write!(f, "{len} bytes, shorter than the head's {HEAD}"),
            FormError::Magic => write!(f, "its first 16 bytes are not `blaze run names1`"),
            FormError::Rows { count } => write!(f, "it names {count} crates, more than the {MOST_ROWS} a record may"),
            FormError::Length { len, want } => write!(f, "{len} bytes where its count makes {want}"),
            FormError::Unsorted { row } => write!(f, "row {row}'s crate index is not above the row before it"),
            FormError::Graph => f.write_str("its build-script rows are over another `UnitGraph` row than its crates' rows"),
        }
    }
}

/// The rows a request that stood reads: the record of its certificate, checked whole, read in
/// place (each crate a binary search over its rows), and the crates' build-script rows in the
/// same row form ([`Stood::with_scripts`]; none for a record opened alone).
#[derive(Clone, Copy)]
pub(crate) struct Stood<'b> {
    graph: Input,
    rows: &'b [u8],
    scripts: &'b [u8],
}

/// The row of crate index `at` among `rows` (rows of [`ROW`] bytes, strictly increasing by
/// index), named `name`: a binary search.
fn row_at(rows: &[u8], at: usize, name: Name) -> Option<Input> {
    let want = u32::try_from(at).ok()?;
    let (mut low, mut high) = (0, rows.len() / ROW);
    while low < high {
        let mid = low + (high - low) / 2;
        let here = u32_at(rows, mid * ROW)?;
        if here == want {
            let row = mid * ROW;
            return Some(Input { name, at: Key(ContentId(word(rows, row + 4)?)), out: ContentId(word(rows, row + 36)?) });
        }
        if here < want {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    None
}

fn word(b: &[u8], at: usize) -> Option<[u8; 32]> {
    b.get(at..at.checked_add(32)?)?.try_into().ok()
}

fn u32_at(b: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(at..at.checked_add(4)?)?.try_into().ok()?))
}

fn mapped_unit(bytes: &[u8], index: usize) -> Result<usize, RunNamesError> {
    let raw = index.checked_mul(4).and_then(|at| u32_at(bytes, at))
        .ok_or(RunNamesError::TestMap { unit: index, why: "unit outside the crate index map" })?;
    usize::try_from(raw).map_err(|_| RunNamesError::TestMap { unit: index, why: "crate index exceeds usize" })
}

impl<'b> Stood<'b> {
    /// `bytes` checked whole: the magic, the count against [`MOST_ROWS`] and the length, each
    /// row's index above the one before. O(rows).
    pub(crate) fn open(bytes: &'b [u8]) -> Result<Stood<'b>, FormError> {
        if bytes.len() < HEAD {
            return Err(FormError::Short { len: bytes.len() });
        }
        if bytes[..16] != MAGIC {
            return Err(FormError::Magic);
        }
        let short = || FormError::Short { len: bytes.len() };
        let count = u32_at(bytes, 80).ok_or_else(short)? as usize;
        if count > MOST_ROWS {
            return Err(FormError::Rows { count });
        }
        let want = HEAD + count * ROW;
        if bytes.len() != want {
            return Err(FormError::Length { len: bytes.len(), want });
        }
        let rows = &bytes[HEAD..];
        for row in 1..count {
            if u32_at(rows, row * ROW).ok_or_else(short)? <= u32_at(rows, (row - 1) * ROW).ok_or_else(short)? {
                return Err(FormError::Unsorted { row });
            }
        }
        let graph = Input {
            name: Name::unit_graph(),
            at: Key(ContentId(word(bytes, 16).ok_or_else(short)?)),
            out: ContentId(word(bytes, 48).ok_or_else(short)?),
        };
        Ok(Stood { graph, rows, scripts: &[] })
    }

    /// These rows with `scripts`' rows as the crates' build-script rows: a second record of
    /// this form (its rows each a crate's `Script` row by the crate's index) over the same
    /// graph row; another graph's is refused.
    pub(crate) fn with_scripts(self, scripts: Stood<'b>) -> Result<Stood<'b>, FormError> {
        if scripts.graph != self.graph {
            return Err(FormError::Graph);
        }
        Ok(Stood { scripts: scripts.rows, ..self })
    }
}

impl Answered for Stood<'_> {
    fn graph(&self) -> Option<Input> {
        Some(self.graph)
    }

    fn crate_input(&self, at: usize, name: Name) -> Option<Input> {
        row_at(self.rows, at, name)
    }

    fn script_input(&self, at: usize, name: Name) -> Option<Input> {
        row_at(self.scripts, at, name)
    }
}

/// The record of `graph` and `rows` (each crate's index and row; any order, one each) in `frame`.
fn encode<'f>(graph: Input, rows: &[(usize, Input)], frame: &'f Frame, scratch: Alloc<'_>) -> Result<&'f [u8], RunNamesError> {
    if rows.len() > MOST_ROWS {
        return Err(RunNamesError::Form(FormError::Rows { count: rows.len() }));
    }
    let mut sorted = with alloc = scratch { Scratch::with_capacity(rows.len()) };
    for (at, input) in rows.iter() {
        let at = u32::try_from(*at).map_err(|_| RunNamesError::Form(FormError::Rows { count: *at }))?;
        with alloc = scratch {
            sorted.push((at, *input));
        }
    }
    sorted.sort_unstable_by_key(|(at, _)| *at);
    let mut out = Vec::with_capacity_in(HEAD + ROW * sorted.len(), frame);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&graph.at.0.0);
    out.extend_from_slice(&graph.out.0);
    let count = u32::try_from(sorted.len()).map_err(|_| RunNamesError::Form(FormError::Rows { count: sorted.len() }))?;
    out.extend_from_slice(&count.to_le_bytes());
    for (row, (at, input)) in sorted.iter().enumerate() {
        if row > 0 && sorted[row - 1].0 == *at {
            return Err(RunNamesError::Form(FormError::Unsorted { row }));
        }
        out.extend_from_slice(&at.to_le_bytes());
        out.extend_from_slice(&input.at.0.0);
        out.extend_from_slice(&input.out.0);
    }
    Ok(out.into_bump_slice())
}

/// The program's crates as the answer has them: the crate list, the program's crate, and each
/// crate of its check scope in reader order (the program's at 0) with its `CrateScope` row; the
/// lang crates by their place among those.
pub(crate) struct Program {
    graph: Input,
    list: CrateList<'static>,
    crates: Scratch<'static, (usize, Input)>,
    /// The build-script row of each crate of `crates` that has one, by its index in `list`,
    /// sorted: what that crate's environment joins, made at its first `env!` ([`RunEnvs`]).
    scripts: Scratch<'static, (usize, Input)>,
    lang: Scratch<'static, usize>,
    /// The program's own crate, by its index in `list`.
    owner: usize,
}

impl Program {
    /// The program's crates for its native image (engine_native.rs `image_for`): its own crate
    /// first, then every other crate of its check scope, each by its key and its names row.
    /// Read from the one crate list this program already holds: the unit graph is not read
    /// again for it. `closed` is not a fact the image reads, and is `false` for every crate.
    pub(crate) fn closure_in<'a>(&self, alloc: Alloc<'a>) -> Scratch<'a, crate::engine_seeds::CrateAt> {
        let at_of = |at: usize, names_at: Option<Key>| {
            let key = self.list.key(at);
            let mut prefix = [0u8; 8];
            prefix.copy_from_slice(&key.0.0[..8]);
            crate::engine_seeds::CrateAt { prefix, key, names_at, member: self.list.member(at), closed: false, toolchain: CrateGraph::toolchain(&self.list, at) }
        };
        with alloc = alloc {
            let mut closure = Scratch::with_capacity(self.crates.len() + 1);
            let own = self.crates.iter().find(|(at, _)| *at == self.owner).map(|(_, input)| input.at);
            closure.push(at_of(self.owner, own));
            closure.extend_from_iter(self.crates.iter().filter(|(at, _)| *at != self.owner).map(|(at, input)| at_of(*at, Some(input.at))));
            closure
        }
    }
}

/// Why the names records of `blaze run` could not be had.
#[derive(Debug)]
pub(crate) enum RunNamesError {
    /// The answer holds no `UnitGraph` row: no lock matched, so no crate list.
    NoGraph,
    /// A store read or put, or the crate list's read (work.rs `payload`); boxed, as `CliError`
    /// holds this type.
    Store(blaze_own::Box<CliError, Global>),
    /// The `UnitGraph` record holds no crate list: its world could not be made (its finding says why).
    WorldNotMade,
    /// No member crate of a `Bin` unit has its root at `root`, the picked program's crate root
    /// (run_package.rs `Program::root`; [`program_row`]).
    NoProgramCrate { root: std::boxed::Box<str> },
    /// Two `Bin` units' member crates have their root at `root` ([`program_row`]).
    TwoProgramCrates { root: std::boxed::Box<str>, first: &'static str, second: &'static str },
    /// No member crate is at place `at` of the list ([`Owner::At`]).
    NoMemberAt { at: usize },
    TestGraph(blaze_unit_graph::record::RecordRefused),
    TestMap { unit: usize, why: &'static str },
    TestTarget { package: &'static str, crate_name: &'static str, why: &'static str },
    TestRecord { package: &'static str, crate_name: &'static str, why: TestsRecordError },
    /// The answer holds no `CrateScope` row for a crate the program's check reads.
    NotAnswered { crate_name: &'static str },
    /// A crate's `CrateScope` record could not be read in place as its names, items and
    /// expansion texts (engine_records.rs: not in the store, not of this form, from the arena, or
    /// misaligned), by the record. Boxed, as `Store` is: the error holds a `LoadError`, whose
    /// `Store` holds a `CliError`, which holds this type.
    Records { crate_name: &'static str, error: blaze_own::Box<ReadError, Global> },
    /// The program's check scope was refused (blaze-world check_scope.rs), by its rule.
    Scope { rule: &'static str },
    /// The list's packs could not be opened (body_types.rs `open_trees`).
    Trees { why: &'static str },
    /// A crate's items record could not be opened for its edition ([`NamesError::Items`]).
    Items { crate_name: &'static str, why: ItemsRecordError },
    /// The record of the certificate is not of this form.
    Form(FormError),
}

impl fmt::Display for RunNamesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let at = "blaze-cli run_names.rs";
        match self {
            RunNamesError::NoGraph => write!(f, "the answer holds no `UnitGraph` row (no lock file matched), so the program's crates are not known ({at})"),
            RunNamesError::Store(error) => write!(f, "the program's names records: {error}"),
            RunNamesError::WorldNotMade => write!(f, "the `UnitGraph` record holds no crate list: the crates' world could not be made (its finding says why; {at})"),
            RunNamesError::NoProgramCrate { root } => write!(f, "no binary unit's member crate has its root at `{root}`, the program `blaze run` starts ({at})"),
            RunNamesError::TwoProgramCrates { root, first, second } => write!(f, "two binary units' crates, `{first}` and `{second}`, have their root at `{root}` ({at})"),
            RunNamesError::NoMemberAt { at: place } => write!(f, "the crate list has no member crate at place {place} ({at})"),
            RunNamesError::TestGraph(why) => write!(f, "the start's unit graph: {why}"),
            RunNamesError::TestMap { unit, why } => write!(f, "the start's map of units to crates, at graph unit {unit}: {why} ({at})"),
            RunNamesError::TestTarget { package, crate_name, why } => write!(f, "package `{package}`, test target crate `{crate_name}`: {why} ({at})"),
            RunNamesError::TestRecord { package, crate_name, why } => write!(f, "package `{package}`, target crate `{crate_name}` tests record: {why} ({at})"),
            RunNamesError::NotAnswered { crate_name } => write!(f, "the answer holds no `CrateScope` row for crate `{crate_name}`, which the program's check reads ({at})"),
            RunNamesError::Records { crate_name, error } => write!(f, "crate `{crate_name}`: {error} ({at})"),
            RunNamesError::Scope { rule } => write!(f, "the program's check scope was refused: {rule}"),
            RunNamesError::Trees { why } => write!(f, "{why}"),
            RunNamesError::Items { crate_name, why } => write!(f, "the program's names records: the items record of `{crate_name}`: {why:?}"),
            RunNamesError::Form(error) => write!(f, "the record of the program's names rows at the certificate: {error} ({at})"),
        }
    }
}

/// Why [`names_in`] made no names records: the one way it fails. Plain data, so `Send`: a code
/// worker that makes its own names records sends it to the export's dispatcher (engine_export.rs
/// `ExportFromWorker::NamesFailed`), where a [`RunNamesError`] (which holds a `CliError`) cannot go.
#[derive(Clone, Debug)]
pub(crate) enum NamesInError {
    /// The items record of `crate_name` could not be opened for its edition ([`NamesError::Items`]).
    Items { crate_name: &'static str, why: ItemsRecordError },
}

impl fmt::Display for NamesInError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NamesInError::Items { crate_name, why } => write!(f, "the program's names records: the items record of `{crate_name}`: {why:?}"),
        }
    }
}

impl From<NamesInError> for RunNamesError {
    fn from(error: NamesInError) -> RunNamesError {
        match error {
            NamesInError::Items { crate_name, why } => RunNamesError::Items { crate_name, why },
        }
    }
}

/// A store's refusal, boxed (`RunNamesError::Store`).
fn stored(error: CliError) -> RunNamesError {
    RunNamesError::Store(blaze_own::Box::new_in(error, Global))
}

/// Crate `crate_name`'s record not read, boxed (`RunNamesError::Records`).
fn unread(crate_name: &'static str, error: ReadError) -> RunNamesError {
    RunNamesError::Records { crate_name, error: blaze_own::Box::new_in(error, Global) }
}

/// Which member crate of the list is the program's.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Owner {
    /// The one at this place in the list: `run`'s binary ([`program_row`], by its unit's kind)
    /// or `test`'s unit ([`TestUnit`]), each of which shares its root with another crate (the
    /// binary's test unit; the library a test unit is compiled from), so never found by root.
    At(usize),
}

/// One runnable Cargo unit, even when the unit has no test functions.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TestUnit<'m> {
    pub(crate) at: usize,
    pub(crate) key: blaze_id::CrateItemKey,
    pub(crate) package: &'static str,
    pub(crate) target: &'m str,
    pub(crate) tests: TestRows<'m>,
    /// Its edition, as its items record says (front_load.rs `CrateRecords::edition`): what its
    /// code is built for (run_parent.rs `builder_for`).
    pub(crate) edition: blaze_surface::Edition,
    /// Whether Cargo/Blaze exposes `CARGO_BIN_EXE_<name>` to this unit (integration tests and
    /// benchmarks only; `blaze_scope::crate_env::env_of`).
    pub(crate) expose_bins: bool,
}

/// A harness supplies one row per marked function. A custom harness supplies its own main
/// as the single runnable entry, and has no tests section in its scope record.
#[derive(Clone, Copy, Debug)]
pub(crate) enum TestRows<'m> {
    Harness(TestsRecord<'m>),
    Main(blaze_id::ItemKey),
}

impl<'m> TestRows<'m> {
    pub(crate) fn harnessed(self) -> bool {
        matches!(self, Self::Harness(_))
    }

    pub(crate) fn len(self) -> usize {
        match self {
            Self::Harness(tests) => tests.len(),
            Self::Main(_) => 1,
        }
    }

    pub(crate) fn row(self, at: usize) -> Result<Option<TestRow<'m>>, TestsRecordError> {
        match self {
            Self::Harness(tests) => tests.row(at),
            Self::Main(key) => Ok((at == 0).then_some(TestRow { key, path: "main", ignore: None, should_panic: ShouldPanic::No, bench: false })),
        }
    }
}

/// A workspace binary target (`[[bin]]`) belonging to a selected package, served via a
/// `CARGO_BIN_EXE_<bin_name>` launcher stub when any selected test suite exposes it (`test.md` piece 17).
#[derive(Clone, Copy)]
pub(crate) struct BinUnit<'m> {
    pub(crate) at: usize,
    pub(crate) key: blaze_id::CrateItemKey,
    pub(crate) package: &'m str,
    pub(crate) bin_name: &'m str,
    pub(crate) edition: blaze_surface::Edition,
}

pub(crate) struct TestInventory<'m> {
    pub(crate) suites: Scratch<'static, (Found<'m>, TestUnit<'m>)>,
    pub(crate) bins: Scratch<'static, (Found<'m>, BinUnit<'m>)>,
    walked: Option<CrateList<'static>>,
}

impl TestInventory<'_> {
    pub(crate) fn list(&self) -> Option<&CrateList<'static>> {
        self.walked.as_ref()
    }
}

/// One row of the graph's unit-to-crate map per unit, including those with no crate.
/// The world's indices and the crate-list indices have different orders: only their
/// crate keys join them. Root paths are shared by libraries, binaries and their harnesses.
/// Each unit's row of the crate list `list` ([`test_map`]: 4 bytes a unit, `u32::MAX` for a
/// unit that is no crate), kept in the store under the sealed graph's out: the names world is
/// made only on its miss. Copied into `frame` (a few bytes a unit).
/// COST: one get; on a miss, the names world once a command and one put.
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one thing it holds")]
fn unit_map<'f, 'm>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    store: &mut dyn Store<'m>,
    facts: &mut crate::work::Facts<'f, impl crate::sweep::Stamps>,
    graph: &Input,
    list: &CrateList<'_>,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<&'f [u8], RunNamesError> {
    let mut digest = Hasher::new("blaze test: unit rows of a sealed unit graph 1");
    digest.id(&graph.out);
    let map_key = Key(digest.finish());
    if let Some(held) = store.get(cx, map_key).map_err(stored)? {
        return Ok(frame.alloc_slice_copy(held.bytes));
    }
    let erased = blaze_own::Erased::new(frame);
    crate::body_types::names_world(cx, root, store, facts, graph, frame, erased.handle())
        .map_err(stored)?.map_err(|why| RunNamesError::Scope { rule: why })?;
    let names = facts.names.as_ref().ok_or_else(|| RunNamesError::WorldNotMade)?;
    let made = test_map(names, list, heap.alloc())?;
    store.put(cx, map_key, &made).map_err(stored)?;
    Ok(frame.alloc_slice_copy(&made))
}

/// Structural identity of a target-side workspace-member crate row shared between `UnitGraph`'s
/// `Unit` and `CrateList`'s row encoding (`blaze-world/src/list.rs`). When a target unit and a
/// target-side member crate row match uniquely on this signature, [`program_row`] and [`tests_of`]
/// resolve the row directly in O(units + crates) with zero `unit_map` store reads and zero
/// `names_world` / `units::lay` filesystem walks.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct MemberUnitSig<'a> {
    pub(crate) package: &'a str,
    pub(crate) version: &'a str,
    pub(crate) crate_name: &'a str,
    pub(crate) root: &'a str,
    pub(crate) test: bool,
    pub(crate) bin: Option<&'a str>,
    pub(crate) test_or_bench: bool,
    pub(crate) proc_macro: bool,
    pub(crate) build_script: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberRowSlot {
    One(usize),
    Ambiguous,
}

/// Direct O(units + crates) bijection between target-side workspace-member units and `CrateList`
/// rows. Any unit or crate-list row that is not uniquely identified returns `None` from
/// [`MemberUnitIndex::resolve`], falling back cleanly to [`unit_map`].
pub(crate) struct MemberUnitIndex<'k, 'a> {
    unit_counts: Guarded<'a, Map<MemberUnitSig<'k>, u32>>,
    by_sig: Guarded<'a, Map<MemberUnitSig<'k>, MemberRowSlot>>,
}

pub(crate) fn unit_member_sig<'a>(unit: &'a blaze_unit_graph::Unit<'_>) -> Option<MemberUnitSig<'a>> {
    if unit.for_host || matches!(unit.kind, blaze_unit_graph::UnitKind::BuildScript) {
        return None;
    }
    Some(MemberUnitSig {
        package: unit.name.as_str(),
        version: unit.version.as_str(),
        crate_name: unit.crate_name.as_str(),
        root: unit.root.as_str(),
        test: unit.cfg.iter().any(|c| c.name == "test" && c.value.is_none()),
        bin: match &unit.kind {
            blaze_unit_graph::UnitKind::Bin(name) => Some(name.as_str()),
            blaze_unit_graph::UnitKind::Lib | blaze_unit_graph::UnitKind::ProcMacro
            | blaze_unit_graph::UnitKind::BuildScript | blaze_unit_graph::UnitKind::Test { .. }
            | blaze_unit_graph::UnitKind::IntegrationTest(_) | blaze_unit_graph::UnitKind::Example(_)
            | blaze_unit_graph::UnitKind::Bench(_) => None,
        },
        test_or_bench: matches!(
            unit.kind,
            blaze_unit_graph::UnitKind::IntegrationTest(_) | blaze_unit_graph::UnitKind::Bench(_)
        ),
        proc_macro: matches!(unit.kind, blaze_unit_graph::UnitKind::ProcMacro),
        build_script: unit.build_script.is_some(),
    })
}

pub(crate) fn scanned_unit_member_sig<'a>(unit: &blaze_unit_graph::record::ScannedUnit<'a>) -> Option<MemberUnitSig<'a>> {
    use blaze_unit_graph::record::ScannedKind;
    if unit.for_host || matches!(unit.kind, ScannedKind::BuildScript) {
        return None;
    }
    Some(MemberUnitSig {
        package: unit.name,
        version: unit.version,
        crate_name: unit.crate_name,
        root: unit.root,
        test: unit.has_test_cfg,
        bin: match unit.kind {
            ScannedKind::Bin(name) => Some(name),
            ScannedKind::Lib | ScannedKind::ProcMacro | ScannedKind::BuildScript
            | ScannedKind::Test { .. } | ScannedKind::IntegrationTest { .. }
            | ScannedKind::Example { .. } | ScannedKind::Bench { .. } => None,
        },
        test_or_bench: matches!(unit.kind, ScannedKind::IntegrationTest { .. } | ScannedKind::Bench { .. }),
        proc_macro: matches!(unit.kind, ScannedKind::ProcMacro),
        build_script: unit.has_build_script,
    })
}

fn list_member_sig<'a>(list: &'a CrateList<'_>, r: usize) -> Option<MemberUnitSig<'a>> {
    if !list.member(r) || CrateGraph::toolchain(list, r) || CrateGraph::side(list, r) != blaze_world::Side::Target {
        return None;
    }
    let env = list.env_facts(r);
    let (package, version) = env.package?;
    let root = list.root(r).strip_prefix(list.shown_from(r))?;
    Some(MemberUnitSig {
        package,
        version,
        crate_name: CrateGraph::name(list, r),
        root,
        test: list.test(r),
        bin: env.bin,
        test_or_bench: env.test_or_bench,
        proc_macro: CrateGraph::proc_macro(list, r),
        build_script: env.build_script,
    })
}

impl<'k, 'a> MemberUnitIndex<'k, 'a> {
    pub(crate) fn build(units: &'k [blaze_unit_graph::Unit<'_>], list: &'k CrateList<'_>, alloc: Alloc<'a>) -> Self {
        let rows = (0..CrateGraph::len(list)).filter_map(|r| list_member_sig(list, r).map(|sig| (r, sig)));
        Self::build_from_rows(units, rows, CrateGraph::len(list), alloc)
    }

    pub(crate) fn build_from_rows(
        units: &'k [blaze_unit_graph::Unit<'_>],
        rows: impl IntoIterator<Item = (usize, MemberUnitSig<'k>)>,
        rows_cap: usize,
        alloc: Alloc<'a>,
    ) -> Self {
        let mut unit_counts = with alloc = alloc { guard(Map::<MemberUnitSig<'k>, u32>::with_capacity(units.len()), alloc) };
        for unit in units {
            if let Some(sig) = unit_member_sig(unit) {
                match unit_counts.0.get_mut(&sig) {
                    Some(count) => *count = count.saturating_add(1),
                    None => {
                        with alloc = alloc {
                            unit_counts.0.insert(sig, 1u32);
                        }
                    }
                }
            }
        }
        let mut by_sig = with alloc = alloc { guard(Map::<MemberUnitSig<'k>, MemberRowSlot>::with_capacity(rows_cap), alloc) };
        for (r, sig) in rows {
            match by_sig.0.get_mut(&sig) {
                Some(slot) => *slot = MemberRowSlot::Ambiguous,
                None => {
                    with alloc = alloc {
                        by_sig.0.insert(sig, MemberRowSlot::One(r));
                    }
                }
            }
        }
        Self { unit_counts, by_sig }
    }

    pub(crate) fn resolve(&self, unit: &'k blaze_unit_graph::Unit<'_>) -> Option<usize> {
        let sig = unit_member_sig(unit)?;
        if self.unit_counts.0.get(&sig).copied() != Some(1) {
            return None;
        }
        match self.by_sig.0.get(&sig).copied() {
            Some(MemberRowSlot::One(row)) => Some(row),
            Some(MemberRowSlot::Ambiguous) | None => None,
        }
    }

    pub(crate) fn build_scanned(units: &[blaze_unit_graph::record::ScannedUnit<'k>], list: &'k CrateList<'_>, alloc: Alloc<'a>) -> Self {
        let mut unit_counts = with alloc = alloc { guard(Map::<MemberUnitSig<'k>, u32>::with_capacity(units.len()), alloc) };
        for unit in units {
            if let Some(sig) = scanned_unit_member_sig(unit) {
                match unit_counts.0.get_mut(&sig) {
                    Some(count) => *count = count.saturating_add(1),
                    None => {
                        with alloc = alloc {
                            unit_counts.0.insert(sig, 1u32);
                        }
                    }
                }
            }
        }
        let rows_cap = CrateGraph::len(list);
        let mut by_sig = with alloc = alloc { guard(Map::<MemberUnitSig<'k>, MemberRowSlot>::with_capacity(rows_cap), alloc) };
        for r in 0..rows_cap {
            if let Some(sig) = list_member_sig(list, r) {
                match by_sig.0.get_mut(&sig) {
                    Some(slot) => *slot = MemberRowSlot::Ambiguous,
                    None => {
                        with alloc = alloc {
                            by_sig.0.insert(sig, MemberRowSlot::One(r));
                        }
                    }
                }
            }
        }
        Self { unit_counts, by_sig }
    }

    pub(crate) fn resolve_scanned(&self, unit: &blaze_unit_graph::record::ScannedUnit<'k>) -> Option<usize> {
        let sig = scanned_unit_member_sig(unit)?;
        if self.unit_counts.0.get(&sig).copied() != Some(1) {
            return None;
        }
        match self.by_sig.0.get(&sig).copied() {
            Some(MemberRowSlot::One(row)) => Some(row),
            Some(MemberRowSlot::Ambiguous) | None => None,
        }
    }
}

/// `run`'s program crate: the crate list's row of the unit of kind `Bin` (never `for_host`)
/// whose crate root is `program_root` (checkout-relative: run_package.rs `Program::root`).
///
/// Resolved directly via [`MemberUnitIndex`] (matching `list.test(r)`, `env_facts(r).bin`,
/// package, version, crate name, and relative root) with zero `unit_map` reads or `units::lay`
/// filesystem walks; falls back to [`unit_map`] only if a unit signature is ambiguous.
/// COST: one unit-graph payload decode, O(units + crates).
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one thing it holds")]
pub(crate) fn program_row<'f, 'm>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    answered: &dyn Answered,
    store: &mut dyn Store<'m>,
    facts: &mut crate::work::Facts<'f, impl crate::sweep::Stamps>,
    program_root: &str,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<usize, RunNamesError> {
    let _cx = cx.span("run names: the program's unit");
    let graph = answered.graph().ok_or_else(|| RunNamesError::NoGraph)?;
    let list = facts.bodies.list(cx, store, &graph, frame).map_err(stored)?.ok_or_else(|| RunNamesError::WorldNotMade)?;
    let bytes = crate::work::payload(cx, store, &graph, frame).map_err(stored)?;
    let erased = blaze_own::Erased::new(frame);
    let units = blaze_unit_graph::record::scan_units(bytes.unit_graph(graph.name).map_err(stored)?.graph, erased.handle()).map_err(RunNamesError::TestGraph)?;
    let direct = MemberUnitIndex::build_scanned(units.as_slice(), &list, erased.handle());
    let mut mapping: Option<&'f [u8]> = None;
    let mut owner: Option<usize> = None;
    for unit in units.iter() {
        let index = unit.index;
        if unit.for_host || !matches!(unit.kind, blaze_unit_graph::record::ScannedKind::Bin(_)) {
            continue;
        }
        let at = match direct.resolve_scanned(unit) {
            Some(at) => at,
            None => {
                let map_bytes = match mapping {
                    Some(map_bytes) => map_bytes,
                    None => {
                        let map_bytes = unit_map(cx, root, store, facts, &graph, &list, heap, frame)?;
                        if map_bytes.len() != units.len() * 4 {
                            return Err(RunNamesError::TestMap { unit: units.len(), why: "the number of indices differs from the unit graph" });
                        }
                        mapping = Some(map_bytes);
                        map_bytes
                    }
                };
                mapped_unit(map_bytes, index)?
            }
        };
        // `u32::MAX`: a unit that is no crate of the list.
        if at >= CrateGraph::len(&list) || !list.member(at) || list.root(at).strip_prefix("/0/") != Some(program_root) {
            continue;
        }
        match owner {
            Some(first) if first != at => {
                return Err(RunNamesError::TwoProgramCrates { root: std::boxed::Box::from(program_root), first: CrateGraph::name(&list, first), second: CrateGraph::name(&list, at) });
            }
            Some(_) | None => owner = Some(at),
        }
    }
    owner.ok_or_else(|| RunNamesError::NoProgramCrate { root: std::boxed::Box::from(program_root) })
}

fn test_map(
    names: &crate::names::Names<'_>,
    list: &CrateList<'_>,
    alloc: Alloc<'static>,
) -> Result<Scratch<'static, u8>, RunNamesError> {
    let world = names.made().ok_or_else(|| RunNamesError::WorldNotMade)?.world();
    let capacity = world.crate_of_unit.len().checked_mul(4)
        .ok_or(RunNamesError::TestMap { unit: world.crate_of_unit.len(), why: "unit map byte length overflows usize" })?;
    let mut bytes = with alloc = alloc { Scratch::with_capacity(capacity) };
    for (unit, krate) in world.crate_of_unit.iter().enumerate() {
        let row = match krate {
            None => u32::MAX,
            Some(at) => {
                let index = usize::try_from(*at).map_err(|_| RunNamesError::TestMap { unit, why: "its crate index exceeds usize" })?;
                let key = world.crates.get(index).ok_or(RunNamesError::TestMap { unit, why: "its crate index is outside the world" })?.input.key;
                let row = list.find(key).ok_or_else(|| RunNamesError::TestMap { unit, why: "the world's crate key is absent from its crate list" })?;
                u32::try_from(row).map_err(|_| RunNamesError::TestMap { unit, why: "its crate index exceeds u32" })?
            }
        };
        with alloc = alloc { bytes.extend_from_slice(&row.to_le_bytes()); }
    }
    Ok(bytes)
}

/// Cargo's runnable targets over a zero-copy [`blaze_unit_graph::record::ScannedUnit`].
fn scanned_test_target<'a>(unit: &blaze_unit_graph::record::ScannedUnit<'a>) -> Option<(&'static str, &'a str, bool)> {
    use blaze_unit_graph::record::ScannedKind;
    let (kind, name, harness, test, met) = match unit.kind {
        ScannedKind::Test { bin: None } => {
            let target = if unit.crate_name == unit.name { "" } else { unit.crate_name };
            return Some(("lib", target, true));
        }
        ScannedKind::Test { bin: Some(name) } => return Some(("bin", name, true)),
        ScannedKind::IntegrationTest { name, harness, test, required_features_met } => ("test", name, harness, test, required_features_met),
        ScannedKind::Example { name, harness, test, required_features_met } => ("example", name, harness, test, required_features_met),
        ScannedKind::Bench { name, harness, test, required_features_met } => ("bench", name, harness, test, required_features_met),
        ScannedKind::Lib | ScannedKind::ProcMacro | ScannedKind::BuildScript | ScannedKind::Bin(_) => return None,
    };
    (test && met).then_some((kind, name, harness))
}

/// Find the user-written main by the same item facts as the program entry. An associated
/// function named main is not the program's entry.
fn main_test(
    records: CrateRecords<'_>, package: &'static str, crate_name: &'static str, alloc: Alloc<'_>,
) -> Result<blaze_id::ItemKey, RunNamesError> {
    let items_error = |why| RunNamesError::Items { crate_name, why };
    let items = blaze_scope::items_record::ItemsRecord::open(records.items, alloc).map_err(items_error)?;
    for row in 0..items.items() {
        let Some(item) = items.identity_at(row).map_err(|why| items_error(why.into()))? else { continue };
        if item.module == items.root_module() && item.name == Some("main") && item.kind == blaze_surface::ItemKind::Function
            && items.member_owner(item.key).map_err(items_error)?.is_none()
        {
            return Ok(item.key);
        }
    }
    Err(RunNamesError::TestTarget { package, crate_name, why: "the harnessless target has no main function in its crate root" })
}

/// The test suites of `selected` over the engine's stored answer (engine_start.rs `run_tests`):
/// every row is the answer's ([`FromEngine`]), so nothing is put at a certificate and nothing is
/// asked again. The rows cover all the answer's crates, independent of the selection; the
/// separate graph map binds each Cargo unit number to its row of this exact crate list.
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one thing it holds")]
pub(crate) fn found_tests_answered<'s, 'f: 's, 'm: 's>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    answered: &dyn Answered,
    store: &mut dyn Store<'m>,
    facts: &mut crate::work::Facts<'f, impl crate::sweep::Stamps>,
    read: &mut EngineRecords<'m>,
    selected: &[&str],
    bin: Option<&str>,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<TestInventory<'s>, RunNamesError> {
    let (inventory, _) = found_tests_answered_cached(cx, root, answered, store, facts, read, selected, bin, &[], None, heap, frame)?;
    Ok(inventory)
}

/// [`found_tests_answered`] using an optional 16-byte-aligned `BZTI` delta cache (`prev_cache`)
/// so unchanged harnessed suites with identical `(scope_at, crate_key)` reuse their `TestsRecord`
/// slices with zero `CrateScope` store reads. Returns updated `BZTI` bytes when any suite missed.
/// When `target_roots` is non-empty (sorted checkout-relative target roots from `CheckScope::Test`
/// for `--lib` / `--test <name>` / `--bin <name>`), only suites whose crate root appears in
/// `target_roots` are opened, so unchecked sibling targets are never queried.
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one thing it holds")]
pub(crate) fn found_tests_answered_cached<'s, 'f: 's, 'm: 's, 'c: 's>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    answered: &dyn Answered,
    store: &mut dyn Store<'m>,
    facts: &mut crate::work::Facts<'f, impl crate::sweep::Stamps>,
    read: &mut EngineRecords<'m>,
    selected: &[&str],
    bin: Option<&str>,
    target_roots: &[&str],
    prev_cache: Option<&'c [u8]>,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<(TestInventory<'s>, Option<Scratch<'static, u8>>), RunNamesError> {
    let (answer, list) = rows_of(cx, answered, store, facts, heap, frame)?;
    tests_of(cx, root, answer, list, store, facts, read, selected, bin, target_roots, prev_cache, heap, frame)
}

/// The graph's row and each listed crate's row of `answered`, in [`Stood`]'s form (in `frame`),
/// with the graph's crate list. COST: the list's read (once a command) and O(crates).
fn rows_of<'f, 'm>(
    cx: &Cx,
    answered: &dyn Answered,
    store: &mut dyn Store<'m>,
    facts: &mut crate::work::Facts<'f, impl crate::sweep::Stamps>,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<(Stood<'f>, CrateList<'static>), RunNamesError> {
    let graph = answered.graph().ok_or_else(|| RunNamesError::NoGraph)?;
    let list = facts.bodies.list(cx, store, &graph, frame).map_err(stored)?.ok_or_else(|| RunNamesError::WorldNotMade)?;
    let alloc = heap.alloc();
    let mut rows = with alloc = alloc { Scratch::new() };
    // Each crate's build-script row too: what its environment joins when one of its bodies is
    // lowered by need ([`RunEnvs`]). A row naming a script of no kind is skipped here and
    // refused by name at that crate's first `env!` (body_types.rs `owner_script`).
    let mut scripts = with alloc = alloc { Scratch::new() };
    for at in 0..CrateGraph::len(&list) {
        if let Some(input) = answered.crate_input(at, blaze_drive::key::crate_scope_name(&list.key(at))) {
            with alloc = alloc { rows.push((at, input)); }
        }
        if let Ok(Some(script)) = crate::body_types::owner_script(&list, at) {
            if let Some(input) = answered.script_input(at, script) {
                with alloc = alloc { scripts.push((at, input)); }
            }
        }
    }
    let encoded = encode(graph, &rows, frame, alloc)?;
    let encoded_scripts = encode(graph, &scripts, frame, alloc)?;
    let stood = Stood::open(encoded).map_err(RunNamesError::Form)?;
    let stood = stood.with_scripts(Stood::open(encoded_scripts).map_err(RunNamesError::Form)?).map_err(RunNamesError::Form)?;
    Ok((stood, list))
}

/// The suites of `selected` over `answer`'s rows and the graph's crate list `list`; with `bin`
/// (`--bin <name>`), only that binary target's suite (R3); with non-empty sorted `target_roots`
/// (`--lib`, `--test <name>`, `--bin <name>`), only suites whose checkout-relative root is listed.
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one thing it holds")]
fn tests_of<'s, 'f: 's, 'm: 's, 'c: 's>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    answer: Stood<'s>,
    list: CrateList<'static>,
    store: &mut dyn Store<'m>,
    facts: &mut crate::work::Facts<'f, impl crate::sweep::Stamps>,
    read: &mut EngineRecords<'m>,
    selected: &[&str],
    bin: Option<&str>,
    target_roots: &[&str],
    prev_cache: Option<&'c [u8]>,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<(TestInventory<'s>, Option<Scratch<'static, u8>>), RunNamesError> {
    let graph = answer.graph;
    let bytes = crate::work::payload(cx, store, &graph, frame).map_err(stored)?;
    let erased = blaze_own::Erased::new(frame);
    let units = blaze_unit_graph::record::scan_units(bytes.unit_graph(graph.name).map_err(stored)?.graph, erased.handle()).map_err(RunNamesError::TestGraph)?;
    let direct = MemberUnitIndex::build_scanned(units.as_slice(), &list, erased.handle());
    let mut mapping: Option<&'f [u8]> = None;
    let snapshot = run_snapshot(store)?;
    let delta = prev_cache.and_then(TestsDeltaCache::open);
    let scratch = erased.handle();
    let mut delta_entries = with alloc = scratch { Scratch::new() };
    let mut delta_dirty = false;
    let alloc = heap.alloc();
    let mut suites = with alloc = alloc { Scratch::new() };
    let mut bins = with alloc = alloc { Scratch::new() };
    let mut bin_packages = guard(Set::new(), alloc);
    for unit in units.iter() {
        let index = unit.index;
        let Some((kind, target_name, harness)) = scanned_test_target(unit) else { continue };
        if bin.map_or(false, |bin| kind != "bin" || target_name != bin) {
            continue;
        }
        // run_package::test_packages orders the selection by package name.
        if selected.binary_search(&unit.name).is_err() {
            continue;
        }
        let at = match direct.resolve_scanned(unit) {
            Some(at) => at,
            None => {
                let map_bytes = match mapping {
                    Some(map_bytes) => map_bytes,
                    None => {
                        let map_bytes = unit_map(cx, root, store, facts, &graph, &list, heap, frame)?;
                        if map_bytes.len() != units.len() * 4 {
                            return Err(RunNamesError::TestMap { unit: units.len(), why: "the number of indices differs from the unit graph" });
                        }
                        mapping = Some(map_bytes);
                        map_bytes
                    }
                };
                mapped_unit(map_bytes, index)?
            }
        };
        if at >= CrateGraph::len(&list) || !list.member(at) {
            return Err(RunNamesError::TestMap { unit: index, why: "the selected target has no member crate at its mapped index" });
        }
        if !target_roots.is_empty()
            && !list.root(at).strip_prefix("/0/").map_or(false, |r| target_roots.binary_search(&r).is_ok())
        {
            continue;
        }
        let name = CrateGraph::name(&list, at);
        let key = list.key(at);
        let input = answer.crate_input(at, blaze_drive::key::crate_scope_name(&key)).ok_or_else(|| RunNamesError::NotAnswered { crate_name: name })?;
        let Some((package, version)) = list.env_facts(at).package else {
            return Err(RunNamesError::TestMap { unit: index, why: "the selected target's crate has no package" });
        };
        if package != unit.name || version != unit.version || name != unit.crate_name {
            return Err(RunNamesError::TestMap { unit: index, why: "the mapped crate does not belong to this unit" });
        }
        // Harnessed suites first probe the `BZTI` delta cache by `(input.at, key)` (zero
        // `CrateScope` store reads for unchanged suites); misses read ONLY the `tests` section
        // (`1` store get per changed suite) and take their edition directly from
        // `unit.edition.syntax`. Only harnessless targets open `records` to locate `fn main`.
        let (tests, edition) = if harness {
            let bytes: &'s [u8] = if let Some(cached) = delta.as_ref().and_then(|c| c.get(input.at, key)) {
                cached
            } else {
                let bytes = read.tests(cx, store, &input).map_err(|why| unread(name, why))?;
                if bytes.is_empty() {
                    return Err(RunNamesError::TestTarget { package, crate_name: name, why: "the harnessed target's scope has no tests record" });
                }
                delta_dirty = true;
                bytes
            };
            let rows = TestsRecord::open(bytes).map_err(|why| RunNamesError::TestRecord { package, crate_name: name, why })?;
            if rows.key() != key {
                return Err(RunNamesError::TestTarget { package, crate_name: name, why: "the tests record belongs to a different unit" });
            }
            with alloc = scratch {
                delta_entries.push((input.at, key, bytes));
            }
            (TestRows::Harness(rows), crate::units::syntax_of(unit.edition.syntax))
        } else {
            let records = read.records(cx, store, &input, key, heap.alloc()).map_err(|why| unread(name, why))?;
            (TestRows::Main(main_test(records, package, name, heap.alloc())?), records.edition)
        };
        let target = if target_name.is_empty() {
            kind
        } else {
            crate::work::held_str(bstd::mem::format_in!(frame, "{kind}:{target_name}").as_str(), frame)
        };
        let expose_bins = matches!(
            unit.kind,
            blaze_unit_graph::record::ScannedKind::IntegrationTest { .. } | blaze_unit_graph::record::ScannedKind::Bench { .. }
        );
        with alloc = alloc {
            if expose_bins {
                bin_packages.0.insert(package);
            }
            suites.push((
                Found::Stood(answer, blaze_own::Share::share(&snapshot)),
                TestUnit { at, key, package, target, tests, edition, expose_bins },
            ));
        }
    }
    // Collect advertised workspace `[[bin]]` targets for packages with selected integration/bench
    // suites, propagating missing or unreadable engine records rather than silently omitting them.
    if !bin_packages.0.is_empty() {
        for unit in units.iter() {
            let index = unit.index;
            if unit.for_host {
                continue;
            }
            let blaze_unit_graph::record::ScannedKind::Bin(bin_name) = unit.kind else { continue };
            if !bin_packages.0.contains(&unit.name) {
                continue;
            }
            let at = match direct.resolve_scanned(unit) {
                Some(at) => at,
                None => {
                    let map_bytes = match mapping {
                        Some(map_bytes) => map_bytes,
                        None => {
                            let map_bytes = unit_map(cx, root, store, facts, &graph, &list, heap, frame)?;
                            if map_bytes.len() != units.len() * 4 {
                                return Err(RunNamesError::TestMap { unit: units.len(), why: "the number of indices differs from the unit graph" });
                            }
                            mapping = Some(map_bytes);
                            map_bytes
                        }
                    };
                    mapped_unit(map_bytes, index)?
                }
            };
            if at >= CrateGraph::len(&list) || !list.member(at) {
                return Err(RunNamesError::TestMap { unit: index, why: "the advertised binary target has no member crate at its mapped index" });
            }
            let name = CrateGraph::name(&list, at);
            let key = list.key(at);
            let input = answer.crate_input(at, blaze_drive::key::crate_scope_name(&key)).ok_or_else(|| RunNamesError::NotAnswered { crate_name: name })?;
            let records = read.records(cx, store, &input, key, heap.alloc()).map_err(|why| unread(name, why))?;
            let Some((package, version)) = list.env_facts(at).package else {
                return Err(RunNamesError::TestMap { unit: index, why: "the advertised binary target's crate has no package" });
            };
            if package != unit.name || version != unit.version || name != unit.crate_name {
                return Err(RunNamesError::TestMap { unit: index, why: "the mapped binary crate does not belong to this unit" });
            }
            let bin_name = crate::work::held_str(bin_name, frame);
            with alloc = alloc {
                bins.push((
                    Found::Stood(answer, blaze_own::Share::share(&snapshot)),
                    BinUnit { at, key, package, bin_name, edition: records.edition },
                ));
            }
        }
    }
    suites.sort_unstable_by(|(_, a), (_, b)| (a.package, a.target, a.key).cmp(&(b.package, b.target, b.key)));
    bins.sort_unstable_by(|(_, a), (_, b)| (a.package, a.bin_name, a.key).cmp(&(b.package, b.bin_name, b.key)));
    // Keep the first sorted target per package and binary, dropping duplicate snapshots once.
    let mut kept = 0;
    for read in 0..bins.len() {
        if kept == 0 || bins[kept - 1].1.package != bins[read].1.package || bins[kept - 1].1.bin_name != bins[read].1.bin_name {
            bins.swap(kept, read);
            kept += 1;
        }
    }
    bins.truncate(kept);
    let updated_cache = if delta_dirty && !delta_entries.is_empty() {
        // Preserve untouched suites from the prior `BZTI` cache for this unit graph (e.g. when a
        // filtered `-p <pkg>` run updates one suite) while replacing stale entries for any
        // `crate_key` refreshed in this run.
        if let Some(prev) = delta {
            let mut refreshed_keys = with alloc = scratch {
                let mut keys = Scratch::with_capacity(delta_entries.len());
                keys.extend_from_iter(delta_entries.iter().map(|&(_, ck, _)| ck));
                keys
            };
            refreshed_keys.sort_unstable();
            dedup_sorted(&mut refreshed_keys);
            for (scope_at, ck, raw) in prev.iter() {
                if refreshed_keys.binary_search(&ck).is_err() {
                    with alloc = scratch {
                        delta_entries.push((scope_at, ck, raw));
                    }
                }
            }
        }
        TestsDeltaCache::encode(delta_entries.as_slice(), heap.alloc())
    } else {
        None
    };
    Ok((TestInventory { suites, bins, walked: Some(list) }, updated_cache))
}

/// The program's crates from `answered`: the crate list of its `UnitGraph` row (read once a
/// command, `Kept::list`), the member crate `owner` names ([`Owner`]: `run`'s from its `Bin`
/// unit, [`program_row`]; `test`'s by its unit's place), its `CrateScope`
/// record's `no_core`, and its check scope's crates, each by its row.
/// COST: the list's read and the program's records once a command (in place, through `read`:
/// engine_records.rs); the scope, O(crates + edges).
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn program_of<'m>(
    cx: &Cx,
    answered: &dyn Answered,
    owner: Owner,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    heap: &'static blaze_own::Heap,
    scratch: &Frame,
) -> Result<Program, RunNamesError> {
    let _cx = cx.span("run names: the program's crates");
    let graph = answered.graph().ok_or_else(|| RunNamesError::NoGraph)?;
    let list = kept.list(cx, store, &graph, scratch).map_err(stored)?.ok_or_else(|| RunNamesError::WorldNotMade)?;
    let owner = match owner {
        Owner::At(at) if at < CrateGraph::len(&list) && list.member(at) => at,
        Owner::At(at) => return Err(RunNamesError::NoMemberAt { at }),
    };
    let input_of = |at: usize| answered.crate_input(at, blaze_drive::key::crate_scope_name(&list.key(at))).ok_or_else(|| RunNamesError::NotAnswered { crate_name: CrateGraph::name(&list, at) });
    let own = input_of(owner)?;
    let records = read.records(cx, store, &own, list.key(owner), heap.alloc()).map_err(|error| unread(CrateGraph::name(&list, owner), error))?;
    // A `#![no_core]` program links no sysroot crate (body_types.rs `prepare`, the same read).
    let no_core = blaze_scope::names_record::NamesRecord::open(records.names_proof).crate_root().head().no_core;
    let scope = blaze_world::check_scope::check_scope_in(&list, owner, no_core, heap.alloc()).map_err(|refused| RunNamesError::Scope { rule: refused.rule() })?;
    let alloc = heap.alloc();
    let mut crates = with alloc = alloc { Scratch::with_capacity(scope.readers().len()) };
    let mut scripts = with alloc = alloc { Scratch::new() };
    for at in scope.crates() {
        with alloc = alloc { crates.push((at, input_of(at)?)); }
        // A row naming a script of no kind, or a script with no row in the answer, is refused
        // by name at the crate's first `env!` ([`RunEnvs`]), never here: a crate whose bodies
        // read no environment needs none.
        if let Ok(Some(script)) = crate::body_types::owner_script(&list, at) {
            if let Some(input) = answered.script_input(at, script) {
                with alloc = alloc { scripts.push((at, input)); }
            }
        }
    }
    scripts.sort_unstable_by_key(|(at, _)| *at);
    let mut lang = with alloc = alloc { Scratch::new() };
    crate::front_load::lang_places_of(&scope, &list, |place| with alloc = alloc { lang.push(place) });
    Ok(Program { graph, list, crates, scripts, lang, owner })
}

/// Where the program's names rows are, found when the program starts: the program's crates
/// (`run`, [`found_answered`]), or a test suite's rows of the answer in [`Stood`]'s form
/// ([`found_tests_answered`]), its crates found when the parent first needs them.
pub(crate) enum Found<'b> {
    Walked(Program, SharedSnapshot),
    Stood(Stood<'b>, SharedSnapshot),
}

fn run_snapshot(store: &dyn Store<'_>) -> Result<SharedSnapshot, RunNamesError> {
    store.lazy_snapshot().map_err(stored)?.ok_or_else(|| stored(CliError::Text { what: "the run names reader needs a committed store snapshot for expansion text" }))
}

impl Found<'_> {
    /// The crate list the program's crates were found in (what run_ids.rs `RunIds::new` takes);
    /// `None` for a suite's rows.
    pub(crate) fn list(&self) -> Option<&CrateList<'static>> {
        match self {
            Found::Walked(program, _) => Some(&program.list),
            Found::Stood(..) => None,
        }
    }

    /// The program [`found_answered`] found; `None` for a suite's rows.
    pub(crate) fn program(&self) -> Option<&Program> {
        match self {
            Found::Walked(program, _) => Some(program),
            Found::Stood(..) => None,
        }
    }

    /// The committed store's snapshot the names records read in place: what a runner made by
    /// need reads the unit graph's record from (engine_start.rs `RunProcs`).
    pub(crate) fn snapshot(&self) -> &StoreSnapshot {
        match self {
            Found::Walked(_, snapshot) | Found::Stood(_, snapshot) => &**snapshot,
        }
    }
}

/// [`Found`] over the engine's stored answer (engine_start.rs `run_program`): the program's
/// crates found from `answered`'s rows ([`FromEngine`]), always; nothing put at a certificate,
/// since the next start reads the same answer. COST: as [`program_of`].
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one thing it holds")]
pub(crate) fn found_answered<'m>(
    cx: &Cx,
    answered: &dyn Answered,
    owner: Owner,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    heap: &'static blaze_own::Heap,
    scratch: &Frame,
) -> Result<Found<'m>, RunNamesError> {
    let program = program_of(cx, answered, owner, store, kept, read, heap, scratch)?;
    Ok(Found::Walked(program, run_snapshot(store)?))
}

/// The names records of `found` (the lazy parent's `names` closure, called at most once): for a
/// suite's rows the program's crates are found from them first ([`program_of`] over [`Stood`]).
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn names_of<'n, 'm: 'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    found: &'n Found<'_>,
    owner: Owner,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    env: &'n crate::fetch::FetchEnv<'_>,
    dirs: &'n SyncPackDirs,
    procs: crate::job_texts::Procs<'n>,
    seen: &'n TreesSeen,
    frame: &'n Frame,
    heap: &'static blaze_own::Heap,
) -> Result<NamesRecords<'n>, RunNamesError> {
    let _cx = cx.span("run names: open the names records");
    let crates = crates_of(cx, found, owner, store, kept, read, env, dirs, frame, heap)?;
    Ok(names_in(cx, root, crates, procs, seen, None, frame)?)
}

/// [`names_of`], opening every dependency crate past the owner on demand through `by_need`
/// (`front_load::ScopeRecords`, rule 77) instead of eagerly reading and mapping every crate in
/// the check scope upfront.
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn names_of_by_need<'n, 'm: 'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    found: &'n Found<'_>,
    owner: Owner,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    by_need: &'n dyn crate::front_load::OpenByNeed,
    env: &'n crate::fetch::FetchEnv<'_>,
    dirs: &'n SyncPackDirs,
    procs: crate::job_texts::Procs<'n>,
    seen: &'n TreesSeen,
    frame: &'n Frame,
    heap: &'static blaze_own::Heap,
) -> Result<NamesRecords<'n>, RunNamesError> {
    let _cx = cx.span("run names: open the names records");
    let crates = crates_of_by_need(cx, found, owner, store, kept, read, by_need, env, dirs, frame, heap)?;
    Ok(names_in(cx, root, crates, procs, seen, None, frame)?)
}

/// The [`RunCrates`] of `found` ([`names_of`]'s first half, on the command thread): what every
/// names records of the program are made of, each code worker's too (test_drive.rs `CodePool`).
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn crates_of<'n, 'm: 'n>(
    cx: &Cx,
    found: &'n Found<'_>,
    owner: Owner,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    env: &'n crate::fetch::FetchEnv<'_>,
    dirs: &'n SyncPackDirs,
    frame: &'n Frame,
    heap: &'static blaze_own::Heap,
) -> Result<RunCrates<'n>, RunNamesError> {
    match found {
        Found::Walked(program, snapshot) => read_crates(cx, program, snapshot, store, kept, read, env, dirs, frame, heap),
        Found::Stood(rows, snapshot) => {
            let program = program_of(cx, rows, owner, store, kept, read, heap, frame)?;
            read_crates(cx, &program, snapshot, store, kept, read, env, dirs, frame, heap)
        }
    }
}

/// [`crates_of`] opening only the owner crate upfront and deferring every other crate in the
/// check scope (`core`, `alloc`, `std`, deps) to `by_need` (`front_load::ScopeRecords`, shared
/// across all suites and `CodePool` workers so each touched crate, module bitmap, and pack
/// `FileItems` is opened at most once per command; rules 74 and 77).
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn crates_of_by_need<'n, 'm: 'n>(
    cx: &Cx,
    found: &'n Found<'_>,
    owner: Owner,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    by_need: &'n dyn crate::front_load::OpenByNeed,
    env: &'n crate::fetch::FetchEnv<'_>,
    dirs: &'n SyncPackDirs,
    frame: &'n Frame,
    heap: &'static blaze_own::Heap,
) -> Result<RunCrates<'n>, RunNamesError> {
    match found {
        Found::Walked(program, snapshot) => read_crates_by_need(cx, program, snapshot, store, kept, read, by_need, env, dirs, frame, heap),
        Found::Stood(rows, snapshot) => {
            let program = program_of(cx, rows, owner, store, kept, read, heap, frame)?;
            read_crates_by_need(cx, &program, snapshot, store, kept, read, by_need, env, dirs, frame, heap)
        }
    }
}

/// What the run's parent read to make its names records, its closing line (rule 16):
/// `names read: crates K, sections in place B bytes, copied C bytes; trees opened T of N`. The
/// crates are the records opened (engine_records.rs `ReadCounts`: a second ask is a hit, not
/// counted again); the trees, the list's packs mapped at their first read ([`TreesSeen`]).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct NamesRead {
    pub(crate) reads: ReadCounts,
    pub(crate) trees_opened: u32,
    pub(crate) trees: u32,
    /// The body ids' line beside it (run_ids.rs `IdsLine`), when the run made them.
    pub(crate) ids: Option<crate::run_ids::IdsLine>,
}

impl NamesRead {
    pub(crate) fn of(reads: ReadCounts, seen: &TreesSeen) -> NamesRead {
        let (trees_opened, trees) = seen.opened();
        NamesRead { reads, trees_opened, trees, ids: None }
    }

    /// With the body ids' line, printed as a second `run` line of the profile.
    pub(crate) fn with_ids(self, ids: crate::run_ids::IdsLine) -> NamesRead {
        NamesRead { ids: Some(ids), ..self }
    }
}

impl fmt::Display for NamesRead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "names read: crates {}, sections in place {} bytes, copied {} bytes; trees opened {} of {}",
            self.reads.records,
            self.reads.sections.saturating_sub(self.reads.copied),
            self.reads.copied,
            self.trees_opened,
            self.trees
        )?;
        // phases.rs prints this value after `run          `: the second line is indented alike.
        match self.ids {
            Some(ids) => write!(f, "\nrun          {ids}"),
            None => Ok(()),
        }
    }
}

/// The environment of each crate of a run's names records, made at the first ask for it
/// (job_texts.rs `EnvsByNeed`): what a body of that crate lowered by need reads through
/// `env!`/`option_env!`, its includes' package folder and `file!()`, made by the one
/// construction `blaze check` makes its body owner's with (body_types.rs `row_env`, rule 30):
/// the crate list's facts of its row and, when it has a build script, the payload of its
/// `Script` row in the answer, read in place from the committed snapshot. The Reference: `env!`
/// reads the environment "of the crate being compiled"; for a dependency that is ITS package's
/// `CARGO_PKG_*` and `CARGO_MANIFEST_DIR` and its build script's `cargo:rustc-env`.
///
/// THE READ (rule 21): every answer a body's expansion takes from it is in that call's read
/// list (blaze-expand cx.rs: `ReadKind::Env` with the value's digest; an include's bytes), and
/// what it is made from is the answer's: the crate list is the `UnitGraph` row's and the script
/// row the answer's, both under the answer's root, which certifies the run (start_list.rs
/// `Certificate::of_answer`): an edited `version` or a changed `rustc-env` is another answer.
/// COST: per crate asked, its list row and at most one record read in place; never at setup.
pub(crate) struct RunEnvs<'n> {
    list: &'n CrateList<'static>,
    /// Reader crate `k`'s row of `list` (the names records' order, the owner at 0).
    rows: &'n [usize],
    /// [`Program::scripts`]: each crate's build-script row by its row of `list`, sorted.
    scripts: &'n [(usize, Input)],
    snapshot: &'n StoreSnapshot,
    /// The canonical home root whose file area holds a native script's stored `OUT_DIR` files.
    home_root: Option<crate::store::HomeRoot<'n>>,
    frame: &'n Frame,
    /// Reader crate `k`'s environment, or the words of why it could not be made: made once.
    made: Vec<core::cell::OnceCell<Result<&'n blaze_scope::crate_env::CrateEnv<'n>, &'static str>>, &'n Frame>,
}

impl<'n> RunEnvs<'n> {
    pub(crate) fn new(list: &'n CrateList<'static>, rows: &'n [usize], scripts: &'n [(usize, Input)], snapshot: &'n StoreSnapshot, home_root: Option<crate::store::HomeRoot<'n>>, frame: &'n Frame) -> RunEnvs<'n> {
        let mut made = Vec::with_capacity_in(rows.len(), frame);
        made.resize_with(rows.len(), core::cell::OnceCell::new);
        RunEnvs { list, rows, scripts, snapshot, home_root, frame, made }
    }

    /// The one making of list row `at`'s environment.
    fn make(&self, at: usize) -> Result<&'n blaze_scope::crate_env::CrateEnv<'n>, &'static str> {
        let script = match crate::body_types::owner_script(self.list, at)? {
            None => None,
            Some(name) => {
                let found = self.scripts.binary_search_by_key(&at, |(row, _)| *row).ok().and_then(|i| self.scripts.get(i)).filter(|(_, input)| input.name == name);
                let (_, input) = found.ok_or("its build-script run has no row in the answer, or a row that failed (run_names.rs `Program::scripts`)")?;
                let bytes = self.snapshot.get(input.at).map_err(|why| {
                    bstd::error::ignored(why, Ignore::EnvWords);
                    "its build-script record could not be read from the store's snapshot (the snapshot refused the read)"
                })?;
                let bytes = bytes.ok_or("its build-script record is not in the store's snapshot")?;
                match blaze_drive::record::open(bytes) {
                    Ok(blaze_drive::record::Stored::Whole(view)) => Some(view.payload),
                    Ok(blaze_drive::record::Stored::Shape(_)) => return Err("its build-script record is a shape, with no payload"),
                    Err(_) => return Err("its build-script record is not one of this tool's records"),
                }
            }
        };
        crate::body_types::row_env(self.list, at, script, self.home_root, self.frame)
    }
}

impl<'n> crate::job_texts::EnvsByNeed<'n> for RunEnvs<'n> {
    fn env_of(&self, krate: usize) -> Option<&'n blaze_scope::crate_env::CrateEnv<'n>> {
        let (&at, slot) = self.rows.get(krate).zip(self.made.get(krate))?;
        slot.get_or_init(|| self.make(at)).ok()
    }
}

/// How [`RunCrates`] holds the program's crates: either every crate opened upfront (`Opened`), or
/// only the owner opened upfront with dependencies opened lazily by need (`ByNeed`) through a
/// command-wide [`crate::front_load::ScopeRecords`].
#[derive(Clone, Copy)]
enum RunScope<'n> {
    Opened(&'n [Crate<'n>]),
    ByNeed(ByNeedScope<'n>),
}

/// What every names records of one program are made of, read ONCE on the command thread
/// ([`read_crates`] / [`read_crates_by_need`]: each crate's records read in place through the
/// store's mapping): the crate list, the crates, each crate's list row and build-script row, the
/// lang crates, the list's corrected texts and where its trees are opened from. All borrowed and
/// read only, so it is `Sync`: the command's code workers (test_drive.rs `CodePool`, D194) each
/// make their own names records of it ([`names_in`]), and the command thread makes its own the
/// same way ([`names_of`]).
///
/// WHAT IS SHARED, AND WHAT IS NOT (D194 piece 2): shared read only are the crates' records
/// (views of the store's mapping, or opened lazily on demand through `ScopeRecords` with shared
/// `VerifiedModules` and `FileItems` caches), the list, the snapshot, the corrected texts, the
/// command-wide lazy pack cache ([`SyncLazyTrees`]), the command-scoped pack directories
/// ([`SyncPackDirs`]), and the packs' home; per maker of names records ([`names_in`], one a worker
/// a suite) are its open/refusal counter ([`TreesSeen`]), the environments made by need
/// ([`RunEnvs`]: `OnceCell`), and the records' own memo (`Records`, the `Log`, the job texts), all
/// in that maker's frame.
#[derive(Clone, Copy)]
pub(crate) struct RunCrates<'n> {
    list: &'n CrateList<'static>,
    crates: RunScope<'n>,
    /// Reader crate `k`'s row of `list` (the owner at 0).
    rows: &'n [usize],
    /// [`Program::scripts`], sorted by row.
    scripts: &'n [(usize, Input)],
    lang: &'n [usize],
    corrected: &'static [(u32, &'static str, &'static str)],
    /// Command-wide lazy pack opener (`Kept::lazy_trees`), shared across every suite and worker
    /// so each pack is verified and mapped at most once.
    packs: &'static SyncLazyTrees<'static>,
    /// Command-scoped pack directory cache (`shelf` and `sources`), dropped cleanly when the
    /// command returns instead of leaking one secondary driver per suite.
    dirs: &'n SyncPackDirs,
    snapshot: &'n StoreSnapshot,
    /// Where the list's packs are opened from (the home, its file tree, the heap a mapping is
    /// kept on); its `home` is also where a native script's stored `OUT_DIR` files are.
    from: PackHome<'n>,
    /// The command's heap: the names records' tables (`names_records_envs`'s `g`).
    heap: &'static blaze_own::Heap,
}

impl<'n> RunCrates<'n> {
    /// Names-world crate indexes belonging to the selected package.
    pub(crate) fn package_crates<'a>(&'a self, package: &'a str) -> impl Iterator<Item = usize> + 'a {
        self.rows.iter().enumerate().filter_map(move |(reader, &world)| {
            (self.list.package(world) == package).then_some(reader)
        })
    }

    /// The read-only `Send + Sync` store snapshot taken after check finished, covering both
    /// committed segments and uncommitted check puts (`Visibility::InArena`).
    pub(crate) fn snapshot(&self) -> &'n StoreSnapshot {
        self.snapshot
    }
}

/// The [`RunCrates`] of `program`, in `frame`: each crate's records read IN PLACE from the
/// store's mapping through `read` (engine_records.rs, the one reader of `blaze check` too).
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn read_crates<'n, 'm: 'n>(
    cx: &Cx,
    program: &Program,
    snapshot: &'n StoreSnapshot,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    env: &'n crate::fetch::FetchEnv<'_>,
    dirs: &'n SyncPackDirs,
    frame: &'n Frame,
    heap: &'static blaze_own::Heap,
) -> Result<RunCrates<'n>, RunNamesError> {
    let list: &'n CrateList<'static> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(program.list, frame));
    let mut crates: Vec<Crate<'n>, &'n Frame> = Vec::with_capacity_in(program.crates.len(), frame);
    for (at, input) in program.crates.iter() {
        let crate_name = CrateGraph::name(list, *at);
        let records: CrateRecords<'m> = read.records(cx, store, input, list.key(*at), heap.alloc()).map_err(|error| RunNamesError::Records { crate_name, error: blaze_own::Box::new_in(error, Global) })?;
        crates.push(Crate { records, name: crate_name, package: list.shown_from(*at), world_at: *at });
    }
    let (packs, corrected) = kept.lazy_trees(env, program.graph.out, program.list).map_err(|why| RunNamesError::Trees { why })?;
    let mut rows: Vec<usize, &'n Frame> = Vec::with_capacity_in(program.crates.len(), frame);
    rows.extend(program.crates.iter().map(|(at, _)| *at));
    let mut scripts: Vec<(usize, Input), &'n Frame> = Vec::with_capacity_in(program.scripts.len(), frame);
    scripts.extend_from_slice(&program.scripts);
    let mut lang: Vec<usize, &'n Frame> = Vec::with_capacity_in(program.lang.len(), frame);
    lang.extend_from_slice(&program.lang);
    Ok(RunCrates { list, crates: RunScope::Opened(crates.into_bump_slice()), rows: rows.into_bump_slice(), scripts: scripts.into_bump_slice(), lang: lang.into_bump_slice(), corrected, packs, dirs, snapshot, from: PackHome::of(env), heap })
}

/// Like [`read_crates`], opening only the owner crate upfront (typically already cached in `read`
/// from `program_of` / `tests_of`) and deferring all dependency/toolchain crates to `by_need`.
#[expect(clippy::too_many_arguments, reason = "the StartProgram site's edge: each argument one thing it holds")]
pub(crate) fn read_crates_by_need<'n, 'm: 'n>(
    cx: &Cx,
    program: &Program,
    snapshot: &'n StoreSnapshot,
    store: &mut dyn Store<'m>,
    kept: &mut Kept,
    read: &mut EngineRecords<'m>,
    by_need: &'n dyn crate::front_load::OpenByNeed,
    env: &'n crate::fetch::FetchEnv<'_>,
    dirs: &'n SyncPackDirs,
    frame: &'n Frame,
    heap: &'static blaze_own::Heap,
) -> Result<RunCrates<'n>, RunNamesError> {
    let list: &'n CrateList<'static> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(program.list, frame));
    let scope = match program.crates.split_first() {
        Some((&(own_at, own_input), rest_rows)) => {
            let own_name = CrateGraph::name(list, own_at);
            let own_records: CrateRecords<'m> = read
                .records(cx, store, &own_input, list.key(own_at), heap.alloc())
                .map_err(|error| unread(own_name, error))?;
            let own = Crate { records: own_records, name: own_name, package: list.shown_from(own_at), world_at: own_at };
            let mut rest: Vec<crate::front_load::Unopened, &'n Frame> = Vec::with_capacity_in(rest_rows.len(), frame);
            for &(at, input) in rest_rows {
                rest.push(crate::front_load::Unopened {
                    input,
                    key: list.key(at),
                    world_at: at,
                    name: CrateGraph::name(list, at),
                    package: list.shown_from(at),
                });
            }
            RunScope::ByNeed(ByNeedScope { own, rest: rest.into_bump_slice(), records: by_need })
        }
        None => RunScope::Opened(&[]),
    };
    let (packs, corrected) = kept.lazy_trees(env, program.graph.out, program.list).map_err(|why| RunNamesError::Trees { why })?;
    let mut rows: Vec<usize, &'n Frame> = Vec::with_capacity_in(program.crates.len(), frame);
    rows.extend(program.crates.iter().map(|(at, _)| *at));
    let mut scripts: Vec<(usize, Input), &'n Frame> = Vec::with_capacity_in(program.scripts.len(), frame);
    scripts.extend_from_slice(&program.scripts);
    let mut lang: Vec<usize, &'n Frame> = Vec::with_capacity_in(program.lang.len(), frame);
    lang.extend_from_slice(&program.lang);
    Ok(RunCrates {
        list,
        crates: scope,
        rows: rows.into_bump_slice(),
        scripts: scripts.into_bump_slice(),
        lang: lang.into_bump_slice(),
        corrected,
        packs,
        dirs,
        snapshot,
        from: PackHome::of(env),
        heap,
    })
}

/// The names records over `crates`, in `frame`, on the calling thread (`cx`'s): the list's trees
/// each opened at the first read of a text from it (counted in `seen`), every crate's
/// environment made at its first ask, and `procs` the proc-macro runner a body's call reads.
/// Everything it makes is this caller's own (the doc of [`RunCrates`]); nothing in `crates` is
/// written.
pub(crate) fn names_in<'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    crates: RunCrates<'n>,
    procs: crate::job_texts::Procs<'n>,
    seen: &'n TreesSeen,
    impl_shelf: Option<&'n dyn blaze_ladder::front2::buckets::ShelfSource>,
    frame: &'n Frame,
) -> Result<NamesRecords<'n>, NamesInError> {
    let RunCrates { list, crates: opened, rows, scripts, lang, corrected, packs, dirs, snapshot, from, heap } = crates;
    // The trees: shared command-wide mapping cache and command-scoped pack directories, so
    // multi-suite `blaze test` never leaks per-suite drivers/FDs or duplicate pack mappings.
    let trees = SharedTrees::new(packs, from.fs, dirs, seen);
    // Every crate's environment, each made at its first ask ([`RunEnvs`]): a body lowered by
    // need reads its own crate's, as `blaze check` gives a body its owner's.
    let envs: &'n RunEnvs<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(RunEnvs::new(list, rows, scripts, snapshot, from.home_root, frame), frame));
    let envs = Envs { owner: None, rest: Some(envs) };
    let trees = (trees, None);
    let scope = match opened {
        RunScope::Opened(crates) => ScopeCrates::Opened(crates),
        RunScope::ByNeed(scope) => ScopeCrates::ByNeed(scope),
    };
    let made = names_records_envs(cx, root, scope, trees, corrected, procs, std::vec::Vec::new_in(Global), envs, Some(snapshot), None, frame, heap.alloc()).map_err(|error| match error {
        NamesError::Items { at, why } => NamesInError::Items { crate_name: rows.get(at).map_or("?", |&world_at| CrateGraph::name(list, world_at)), why },
    })?;
    Ok(NamesRecords { records: made.records, frame, lang_crates: lang, body_sources: Some(made.sources), impl_shelf })
}

#[cfg(test)]
mod delta_tests {
    use blaze_drive::Key;
    use blaze_id::CrateItemKey;
    use blaze_ids::ContentId;
    use blaze_own::cap::Vec;
    use blaze_scope::tests_record::TestsRecord;

    use super::{TEST_INVENTORY_MAGIC, TEST_INVENTORY_VERSION, TestsDeltaCache};
    use crate::guarded::{Scratch, guard};

    /// Builds a valid 67-byte `BZTS` record (64-byte header + 3-byte strings tail, intentionally
    /// non-16-byte-multiple so inter-entry 16-byte padding in `BZTI` is exercised).
    fn make_bzts<'a>(ck: CrateItemKey) -> Scratch<'a, u8> using alloc: blaze_own::Alloc<'a> {
        let mut out = Scratch::with_capacity(67);
        out.extend_from_slice(b"BZTS");
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes()); // count = 0
        out.extend_from_slice(&64u32.to_le_bytes()); // strings_at = HEADER
        out.extend_from_slice(&3u32.to_le_bytes()); // strings_len = 3
        out.extend_from_slice(&[0u8; 12]); // padding to KEY_AT = 32
        out.extend_from_slice(&ck.0.0);
        out.extend_from_slice(b"abc");
        out
    }

    #[test]
    fn tests_delta_cache_round_trips_aligned_and_opens_zero_copy() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();

        let ck0 = CrateItemKey(ContentId::of("delta test", b"suite0"));
        let ck1 = CrateItemKey(ContentId::of("delta test", b"suite1"));
        let s0 = Key(ContentId::of("delta scope", b"s0"));
        let s1 = Key(ContentId::of("delta scope", b"s1"));
        let s1_new = Key(ContentId::of("delta scope", b"s1_new"));

        let tr0 = with alloc = alloc { make_bzts(ck0) };
        let tr1 = with alloc = alloc { make_bzts(ck1) };

        // Unsorted input must encode deterministically in sorted order.
        let enc_a = TestsDeltaCache::encode(&[(s1, ck1, tr1.as_slice()), (s0, ck0, tr0.as_slice())], alloc).expect("encode a");
        let enc_b = TestsDeltaCache::encode(&[(s0, ck0, tr0.as_slice()), (s1, ck1, tr1.as_slice())], alloc).expect("encode b");
        assert_eq!(enc_a.as_slice(), enc_b.as_slice(), "BZTI encoding must be deterministic (rule 25)");

        let aligned = blaze_scope::resolve::aligned(enc_a.as_slice(), bump);
        let opened = TestsDeltaCache::open(aligned).expect("open BZTI");
        let hit0 = opened.get(s0, ck0).expect("hit suite0");
        let hit1 = opened.get(s1, ck1).expect("hit suite1");
        assert!(opened.get(s1_new, ck1).is_none(), "edited suite scope_at must miss");
        assert_eq!(TestsRecord::open(hit0).expect("aligned open tr0").key(), ck0);
        assert_eq!(TestsRecord::open(hit1).expect("aligned open tr1").key(), ck1);
    }

    #[test]
    fn previous_inventory_magic_is_refused() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();

        let empty = TestsDeltaCache::encode(&[], alloc).expect("encode empty");
        assert_eq!(&empty[0..4], &TEST_INVENTORY_MAGIC);
        assert_eq!(u32::from_le_bytes([empty[4], empty[5], empty[6], empty[7]]), TEST_INVENTORY_VERSION);

        let mut old_magic = with alloc = alloc { guard(Vec::from_slice(empty.as_slice()), alloc) };
        old_magic.0[3] = b'0';
        assert!(TestsDeltaCache::open(blaze_scope::resolve::aligned(old_magic.0.as_slice(), bump)).is_none(), "old magic must be refused");

        let mut old_ver = with alloc = alloc { guard(Vec::from_slice(empty.as_slice()), alloc) };
        old_ver.0[4..8].copy_from_slice(&0u32.to_le_bytes());
        assert!(TestsDeltaCache::open(blaze_scope::resolve::aligned(old_ver.0.as_slice(), bump)).is_none(), "previous version 0 must be refused");
    }
}
