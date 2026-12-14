//! The command's store on blaze-cas's plain store (D114 piece (b); drive.md,
//! "The store under the command"): ONE store a user of each form, at `<home>/.blaze/`
//! [`STORE_DIR`] ([`PlaceName::THIS`], D160), read and written by every checkout and worktree;
//! records read IN PLACE.
//!
//! Apart from immutable records lent directly by the request's world, bytes are owned by
//! blaze-cas's [`Lent`] (the plain store's segment mappings,
//! never unmapped while it is open, and this command's puts in an arena of chunks that never
//! move): its one `unsafe` lives there (plain/lent.rs), so this crate keeps
//! `#![forbid(unsafe_code)]`. [`PlainPlace`] is the handle over `&'m Lent`: a get returns
//! [`Held<'m>`], whose bytes borrow the world or the `Lent`, never the handle, so a later get (which may map
//! another segment), a put (which may add a chunk) or a commit leaves them as they are.
//!
//! WRITES. A put is copied once into the arena. When a checkpoint comes due or the arena
//! passes [`COMMIT_BYTES`], a flush writes command-private mapped segments so the arena can
//! be freed. [`after_answer`] publishes those segments, the remaining payloads, and all staged
//! roots in one manifest flip.
//!
//! Generic over the driver (rule 78): the simulation in the tests, bstd's lent driver in the
//! command (one driver a process: drive.md).

use core::fmt;
use core::marker::PhantomData;
use core::alloc::Allocator;

use blaze_cas::Key as CasKey;
use blaze_own::Alloc;
use blaze_cas::plain::{Committed, Driven, Lent, LentCounts, LentError, Liveness, Par, PlaceName, PlainConfig, Probes, ROOT_LIFE_NS, Serial, Settings, Snapshot, SnapshotError, Visibility};
use blaze_core::{Driver, FileName};
use blaze_drive::Key;
use blaze_keyed::kind::{Namespace, ReservedTag, Tag};
use blaze_keyed::store::StoreError;
use bstd::cx::Cx;

use super::roots::{Answer, Rooted};

/// The allocator the command's store lives in: the process's heap, as the handle `main` was
/// handed (`heap.alloc()` of its `&'static blaze_own::Heap`, D120), passed down to [`open`].
/// The `Lent`'s arena and every scratch list about the store are made in it.
pub type StoreAlloc = Alloc<'static>;

/// Stores of other forms beside this blaze's: the note said once, and what cleanup removes.
#[path = "forms.rs"]
pub(crate) mod forms;

/// The root of every store's folder under blaze's folder in the home (drive.md): it
/// holds blaze's cache directory tag, the store of each form a blaze on this machine made
/// ([`STORE_DIR`]), and, from format 4 and before, that store's files directly (the legacy
/// layout, [`forms`]).
pub(crate) const STORE_ROOT: &str = blaze_paths::home::names::STORE;

/// THE PLACE OF THIS BLAZE'S STORE (D160): `v2/store/<forms>`, the forms every blaze must agree
/// on to read it, named by blaze-cas alone ([`PlaceName::THIS`] from [`blaze_cas::plain::FORMS`]).
/// Nothing else names the store's folder: every reader of it
/// goes through this constant, and a bump of either form moves it, so a blaze of a new form
/// makes its own folder beside the old, and none stops because another wrote a store.
//
// Stable const code, no unsafe: `STORE_DIR_JOINED.bytes` is a constant of a type with no
// `Drop` and no interior mutability, so a borrow of it is promoted to `'static` (RFC 1414);
// `split_at` and `str::from_utf8` are `const fn`, and a name that is not UTF-8 fails the build.
pub(crate) const STORE_DIR: &str = match core::str::from_utf8(STORE_DIR_JOINED.bytes.split_at(STORE_DIR_JOINED.len).0) {
    Ok(it) => it,
    Err(_) => panic!("the store's place is UTF-8"),
};

const STORE_DIR_JOINED: Joined = Joined::of(STORE_ROOT, PlaceName::THIS.as_str());

/// Two names joined by a `/`, made at compile time (no allocator: rule 11).
struct Joined {
    bytes: [u8; 64],
    len: usize,
}

impl Joined {
    const fn of(root: &str, leaf: &str) -> Joined {
        let (root, leaf) = (root.as_bytes(), leaf.as_bytes());
        assert!(root.len() + 1 + leaf.len() <= 64, "a store's place is short");
        let mut bytes = [0u8; 64];
        let mut i = 0;
        while i < root.len() {
            bytes[i] = root[i];
            i += 1;
        }
        bytes[i] = b'/';
        let mut j = 0;
        while j < leaf.len() {
            bytes[i + 1 + j] = leaf[j];
            j += 1;
        }
        Joined { bytes, len: root.len() + 1 + leaf.len() }
    }
}

// Every drive record is filed under [`ReservedTag::Drive`] in the plain store's index (the
// drive record's own head says which drive kind it is), and an expansion record (blaze-scope
// expansion_records.rs: a macro call's text and origin column, keyed by their bytes, put after
// its crate's `CrateScope` record) under [`ReservedTag::Expansion`]: a family apart from the
// drive records', read only when a body reads a text a macro wrote. Both are blaze-keyed's
// reservations, the one registry of reserved tags.

/// The store's effect tags on the lent driver (`PlainConfig::tags`).
const STORE_TAGS: u64 = 1 << 50;

/// Past this many uncommitted bytes in the arena, a put stages the previous payloads first.
/// 32 MiB bounds the transient `Arena + lay_out` spike to ~64 MiB on large cold builds
/// while incremental edits (a few KB to a few MB) still commit once after the answer.
pub(crate) const COMMIT_BYTES: u64 = 32 << 20;

/// Answer-save batches stage at this watermark.
pub(crate) const ANSWER_BATCH_COMMIT_BYTES: u64 = 512 << 20;

/// Minimum uncommitted arena size before a stage boundary (`flush_puts_if_large`) flushes eagerly
/// so large cold-stage arenas (`Names`/`Heads`) free before the next stage allocates while tiny
/// incremental edits stay in the shared `InArena` and commit once in `after_answer`.
pub(crate) const STAGE_FLUSH_BYTES: u64 = COMMIT_BYTES;

/// Uncommitted byte ceiling below which a zero-slice foreground `after_answer` commit with zero
/// unmapped or unsealed prior segments runs directly on the calling thread (`Serial`) instead of
/// passing `CxPar`, avoiding pool dispatch on tiny warm incremental edits (`< 256 KiB`) while
/// never degenerating to single-threaded `check_parked_par` / `Verified::check_par` when any
/// unmapped or unsealed segment exists.
pub(crate) const SMALL_COMMIT_BYTES: u64 = 256 << 10;

/// THE PUT PATH'S SEAM (blaze-cas plain/arena.rs, rule 78): where a reader finds a record this
/// command put and has not staged. `AfterCommit`: each phase stages its puts
/// (`CommandStore::commit_puts`) before the next phase's workers read them from a segment.
/// `InArena`: the one copy a put makes is read in place by every reader and snapshot; a phase
/// boundary is a checkpoint ([`PlainPlace::checkpoint`]: staging only past [`COMMIT_BYTES`] or
/// [`CHECKPOINT_AGE_NS`]), and the commit after the answer writes the rest.
pub(crate) const VISIBILITY: Visibility = Visibility::InArena { shared: blaze_mem::Kept(blaze_mem::Tag::Store) };

/// Under `Visibility::InArena`, a phase boundary stages a batch once its oldest put has waited
/// this long. A short incremental command generally writes one segment per namespace after
/// its answer. Only where a segment boundary falls
/// depends on it, never a record's bytes or key (blaze-cas plain/arena_tests.rs
/// `checkpoints_at_any_points_give_the_same_records_and_answer_pointer`).
pub(crate) const CHECKPOINT_AGE_NS: u64 = 30_000_000_000;

/// The checkpoint rule, alone (`checkpoint_tests` below): `uncommitted` bytes put
/// and not committed, the oldest seen `waited_ns` ago at a phase boundary.
fn checkpoint_due(uncommitted: u64, waited_ns: u64, watermark: u64) -> bool {
    uncommitted > watermark || (uncommitted > 0 && waited_ns >= CHECKPOINT_AGE_NS)
}

/// The stage-boundary flush rule (`checkpoint_tests` below): flush early at a stage boundary
/// only when uncommitted puts have grown to at least [`STAGE_FLUSH_BYTES`].
fn stage_flush_due(uncommitted: u64, watermark: u64) -> bool {
    uncommitted > 0 && uncommitted >= watermark
}

fn capped_watermark(watermark: u64, cap_bytes: u64) -> u64 {
    watermark.min(cap_bytes / 2).max(1)
}

/// Why the store refused, by name (rule 19).
#[derive(Debug)]
pub enum PlaceError {
    /// The plain store would not open: its own typed error.
    Open { why: StoreError },
    /// The store's owner refused (two values, a namespace not writable, the arena, the store).
    Lent(LentError),
    /// A snapshot of the committed segments could not be taken (blaze-cas plain/snapshot.rs).
    Snapshot(SnapshotError),
    /// The calling thread could not be held at the after-answer class ([`after_answer`]).
    #[cfg(target_os = "macos")]
    Qos(blaze_core::threads::qos::QosError),
}

impl fmt::Display for PlaceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PlaceError::Open { why } => write!(f, "the store under the home's .blaze/{STORE_DIR} would not open: {why}"),
            PlaceError::Lent(error) => write!(f, "the store under the home's .blaze/{STORE_DIR}: {error}"),
            PlaceError::Snapshot(error) => write!(f, "the store under the home's .blaze/{STORE_DIR}: {error}"),
            #[cfg(target_os = "macos")]
            PlaceError::Qos(error) => write!(f, "the store's work after the answer under the home's .blaze/{STORE_DIR}: {error}"),
        }
    }
}

impl From<LentError> for PlaceError {
    fn from(error: LentError) -> PlaceError {
        PlaceError::Lent(error)
    }
}

/// The facts the store is opened with, passed in from the command's start (rule 75).
#[derive(Clone, Copy, Debug)]
pub struct Facts {
    /// The machine's boot (the driver's fact, hashed to 64 bits), or `None`: then every
    /// segment is taken as of another boot and checked once (blaze-cas `PlainConfig::boot`).
    pub boot: Option<u64>,
    /// Drawn at random by the caller: two processes never name a segment alike.
    pub nonce: u64,
}

/// The plain store's configuration for the folder `dir` (as the driver names it), its lists in
/// `alloc`, the store's.
pub(crate) fn config(dir: FileName, settings: &Settings, facts: Facts, alloc: StoreAlloc) -> PlainConfig<StoreAlloc> {
    PlainConfig {
        dir,
        tags: STORE_TAGS,
        cap_bytes: settings.cap_bytes(),
        // No boot fact: the nonce, a boot no segment was written in.
        boot: facts.boot.unwrap_or(facts.nonce),
        nonce: facts.nonce,
        durable: settings.durable,
        // The caller adds the checkout's and the home's spellings ([`PlainPlace::machine`]).
        machine: PlainConfig::empty_machine(alloc),
        writes: settings.writes(alloc),
        reads: settings.reads(alloc),
        // Reachability GC (`Liveness::Reached`, runtime.md C5): keeps what unexpired roots reach
        // (store/roots.rs: program root, toolchain root, answer `.pages` root and expansion
        // indexes, dependency-heads root, rows-form roots) and what any running command's lease
        // keeps, sweeping superseded/expired records in post-answer compaction slices. The old
        // drive path is deleted.
        liveness: Liveness::Reached,
        // The jittered doubling, its jitter the nonce (drawn from the granted `Rng`: the
        // simulation's draw under it); `Fixed` is a test's control only.
        lock_step: blaze_cas::plain::LockStep::Backoff,
    }
}

/// The store opened lazily over `driver` (nothing mapped: a segment is mapped at its first
/// probe), owned by a [`Lent`] whose arena is in `alloc`, the caller's (rule 75).
pub fn open<D: Driver>(driver: D, cfg: PlainConfig<StoreAlloc>, alloc: StoreAlloc) -> Result<Lent<D, StoreAlloc>, PlaceError> {
    open_par(driver, cfg, alloc, &Serial)
}

/// Marks a real native store root (e.g. `<HOME>/.blaze/store`) excluded from Time Machine
/// (`com.apple.metadata:com_apple_backup_excludeItem`) and Spotlight (`.metadata_never_index`) on
/// macOS. Read-only and zero-write once already set; a no-op on other targets.
pub(crate) fn exclude_store_from_backup(store_root: &std::path::Path) -> Result<(), PlaceError> {
    #[cfg(target_os = "macos")]
    {
        Driven::<blaze_core::Native, StoreAlloc>::exclude_from_backup(store_root)
            .map_err(|why| PlaceError::Open { why })?;
    }
    #[cfg(not(target_os = "macos"))]
    let _ = store_root;
    Ok(())
}

/// Parallel twin of [`open`]: verifies large earlier-boot segments through `par`.
pub fn open_par<D: Driver, P: Par>(
    driver: D,
    cfg: PlainConfig<StoreAlloc>,
    alloc: StoreAlloc,
    par: &P,
) -> Result<Lent<D, StoreAlloc>, PlaceError> {
    open_par_at(driver, None, cfg, alloc, par)
}

/// Opens the plain store through `driver`, and on macOS marks `host_store_root` (when given for
/// a real native store directory, e.g. `<HOME>/.blaze/store`) excluded from Time Machine and
/// Spotlight after the store's folder exists.
pub fn open_par_at<D: Driver, P: Par>(
    driver: D,
    host_store_root: Option<&std::path::Path>,
    cfg: PlainConfig<StoreAlloc>,
    alloc: StoreAlloc,
    par: &P,
) -> Result<Lent<D, StoreAlloc>, PlaceError> {
    // The root path is read only by the native pread path, which this module never takes.
    let store = Driven::with_par(driver, std::path::Path::new("/"), cfg, alloc, par).map_err(|why| PlaceError::Open { why })?;
    if let Some(store_root) = host_store_root {
        exclude_store_from_backup(store_root)?;
    }
    Ok(Lent::with_visibility(store, alloc, VISIBILITY))
}

/// The proof that [`Held::bytes`] are the bytes filed under the key asked (rule 74). Only this
/// module makes one. It is earned in one of three ways:
/// 1. the bytes lie in a segment proved once this boot: by its manifest row (written or checked
///    this boot), by its seal, or by the full check of its length, layout and digest at its
///    first hit after a restart (blaze-cas plain probe.rs);
/// 2. the bytes were made by this command, lent immutably from its world or copied into
///    the `Lent`'s arena by this tool;
/// 3. the bytes were fetched, checked against their signed statement and digest at the fetch,
///    and adopted by a flip (from then on, case 1).
///
/// It proves the bytes, not the form of the record they hold: a reader's form check is its own.
#[derive(Clone, Copy, Debug)]
pub struct Checked<'m> {
    _private: PhantomData<&'m ()>,
}

impl<'s> Checked<'s> {
    /// A snapshot read's bytes with their proof as this crate's [`Checked`] (way 1 above): the
    /// store's [`blaze_cas::plain::Proof`] is made only from a segment proved this boot, so the
    /// `Proved` it rides in is the evidence, and the `Checked` lives exactly as long as the bytes
    /// it proves (`'s`, the snapshot's borrow). The way a pool worker's read
    /// (`Snapshot::get_proved`) reaches the engine's `StoreProof`.
    pub fn of_snapshot(proved: blaze_cas::plain::Proved<'s>) -> (&'s [u8], Checked<'s>) {
        (proved.bytes, Checked { _private: PhantomData })
    }
}

/// The record under `key` in `snapshot`, in place for the snapshot's borrow `'s`, with the
/// store's proof beside its bytes ([`Checked::of_snapshot`]): a pool worker's [`PlainPlace::get`]
/// (a `Snapshot` is `Send + Sync`, the `Lent` is not), so a reader hands the proof on (the
/// engine's `Sealed::by_store`) instead of hashing the bytes again (rule 74). A snapshot lists
/// committed segments alone, so `place` is never the arena's copy: only a misaligned payload
/// (which the store's layout never writes) is not in place. `None`: absent.
pub(crate) fn snapshot_get<'s, A: Allocator>(snapshot: &'s Snapshot<A>, key: Key) -> Result<Option<Held<'s>>, SnapshotError> {
    Ok(snapshot.get_proved(&CasKey(key.0))?.map(|proved| {
        let (bytes, proof) = Checked::of_snapshot(proved);
        Held { bytes, proof, place: blaze_cas::plain::Aligned16::new(bytes).map_err(blaze_cas::plain::NotInPlace::Misaligned) }
    }))
}

/// Reads `key`'s bytes with the store's proof inside `f` without lending them past the call
/// (never pins an uncommitted shared arena, and hands `Checked` to readers that skip re-hashing
/// bytes the store already proved, rule 74).
pub(crate) fn lent_with_checked<D: Driver, R>(
    lent: &Lent<D, StoreAlloc>,
    key: Key,
    f: impl FnOnce(&[u8], Checked<'_>) -> R,
) -> Result<Option<R>, PlaceError> {
    Ok(lent.with_bytes(&CasKey(key.0), |_tag, _ns, bytes| f(bytes, Checked { _private: PhantomData }))?)
}

/// A record lent in place for `'m`, the life of the [`Lent`] borrowed.
#[derive(Clone, Copy, Debug)]
pub struct Held<'m> {
    pub bytes: &'m [u8],
    pub proof: Checked<'m>,
    /// The same bytes as a segment's mapping, aligned, for a reader that reads them in place
    /// (engine_records.rs); or why they are not: this command's own put, the arena's copy
    /// (blaze-cas lent.rs `Lend::in_place`).
    pub place: Result<blaze_cas::plain::Aligned16<'m>, blaze_cas::plain::NotInPlace>,
}

/// A planted bug of the tests (`plain_place_tests.rs`): each one the oracle must catch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PlacePlant {
    None,
    /// A pin does nothing: compaction past the cap lets a running program's records go.
    ForgetsPin,
    #[cfg(test)]
    /// An intermediate flush publishes the staged half of the answer.
    FlushPublishesPendingRoots,
}

/// What the store did this command, for `--stats` and the profile.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    pub lent: LentCounts,
    pub probes: Probes,
    /// Segments mapped of those the head names.
    pub mapped: u32,
    pub named: u32,
    /// Arena batches written on the command's path.
    pub commits: u32,
    pub segments_written: u32,
}

/// The store handle the command's `Store` seam is implemented on: the namespace a record goes
/// to is decided here (drive.md). The live index only participates in reads.
pub struct PlainPlace<'m, D: Driver> {
    lent: &'m Lent<D, StoreAlloc>,
    live: blaze_hash::Map<Key, &'m [u8], blaze_hash::DigestState, StoreAlloc>,
    /// Whether this machine may write [`Namespace::PUBLIC`] (a trusted builder).
    public_writer: bool,
    plant: PlacePlant,
    commits: u32,
    segments_written: u32,
    watermark: u64,
    /// `Visibility::InArena`: the wall time (the store's driver's clock) of the first phase
    /// boundary that saw uncommitted puts, from which [`CHECKPOINT_AGE_NS`] runs; cleared by
    /// each commit.
    aging_since: Option<u64>,
}

impl<'m, D: Driver, S: super::Sharing> super::CommandStore<'m, '_, D, S> {
    /// Lend only this request's locally produced bytes. Fetched bytes must go through
    /// the store's verification path. A live entry never counts as a durable put.
    pub(crate) fn live_record(&mut self, key: Key, bytes: &'m [u8]) -> Result<(), crate::CliError> {
        if let Some(&old) = self.place.live.get(&key) {
            if old != bytes {
                return Err(crate::CliError::Text { what: "two different live records under one key (plain_place.rs live_record)" });
            }
        } else {
            self.place.live.insert(key, bytes);
        }
        Ok(())
    }

    /// Subsequent publication checks must prove availability in the store itself.
    pub(crate) fn clear_live_records(&mut self) {
        self.place.live.clear();
    }
}

impl<'m, D: Driver> PlainPlace<'m, D> {
    /// A phase boundary under `Visibility::InArena`: stages the arena when it
    /// is past [`COMMIT_BYTES`], or has waited [`CHECKPOINT_AGE_NS`] since the first boundary
    /// that saw it; else nothing (the phase's records are read from the shared arena). Whether
    /// it staged. Under `AfterCommit`, every boundary stages.
    pub fn checkpoint(&mut self) -> Result<bool, PlaceError> {
        self.checkpoint_par(&Serial)
    }

    /// Parallel phase checkpoint.
    pub fn checkpoint_par<P: Par>(&mut self, par: &P) -> Result<bool, PlaceError> {
        let uncommitted = self.lent.uncommitted_bytes();
        if self.lent.visibility() == Visibility::AfterCommit {
            self.flush_intermediate_par(par)?;
            return Ok(true);
        }
        if uncommitted == 0 {
            return Ok(false);
        }
        let now = self.lent.wall_ns();
        let since = *self.aging_since.get_or_insert(now);
        if checkpoint_due(uncommitted, now.saturating_sub(since), self.watermark) {
            self.flush_intermediate_par(par)?;
            return Ok(true);
        }
        Ok(false)
    }
    /// `public_writer`: whether the settings name this machine a trusted writer.
    pub fn new(lent: &'m Lent<D, StoreAlloc>, public_writer: bool) -> PlainPlace<'m, D> {
        PlainPlace::planted(lent, public_writer, PlacePlant::None)
    }

    pub(crate) fn planted(lent: &'m Lent<D, StoreAlloc>, public_writer: bool, plant: PlacePlant) -> PlainPlace<'m, D> {
        PlainPlace {
            lent, public_writer, plant, commits: 0, segments_written: 0,
            live: blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::DigestState,
                alloc: *lent.alloc(),
                capacity: None,
            }),
            watermark: capped_watermark(STAGE_FLUSH_BYTES, lent.cap_bytes()), aging_since: None,
        }
    }

    /// Whether this machine is a trusted builder that may write [`Namespace::PUBLIC`].
    pub fn is_public_writer(&self) -> bool {
        self.public_writer
    }

    /// The record's namespace (drive.md): `PUBLIC` only when every name in it is
    /// public AND this machine is a trusted builder; else `LOCAL`.
    pub fn namespace(&self, all_names_public: bool) -> Namespace {
        if all_names_public && self.public_writer { Namespace::PUBLIC } else { Namespace::LOCAL }
    }

    /// Adds what names this machine (the checkout's and the home's paths, in each spelling the
    /// caller knows) to the scan of every put into a shared namespace (rule 25).
    pub fn machine(&self, paths: &[&std::path::Path]) {
        self.lent.machine(paths);
    }

    fn live_held(&self, key: Key) -> Option<Held<'m>> {
        let &bytes = self.live.get(&key)?;
        Some(Held {
            bytes,
            proof: Checked { _private: PhantomData },
            place: blaze_cas::plain::Aligned16::new(bytes).map_err(blaze_cas::plain::NotInPlace::Misaligned),
        })
    }

    /// The record under `key`, in place, for `'m`: a live record, this command's own put, else the committed
    /// record of the first namespace read that holds it. `None`: absent.
    pub fn get(&self, key: Key) -> Result<Option<Held<'m>>, PlaceError> {
        if let Some(held) = self.live_held(key) {
            return Ok(Some(held));
        }
        let lent: &'m Lent<D, StoreAlloc> = self.lent;
        Ok(lent.get(&CasKey(key.0))?.map(|lend| Held { bytes: lend.bytes, proof: Checked { _private: PhantomData }, place: lend.in_place() }))
    }

    /// Stable in-place lookup. A live slice can be lent for `'m` without pinning a CAS
    /// arena. Misalignment is reported by `Held::place` since a CAS snapshot cannot
    /// supply a live record.
    pub fn get_committed(&self, key: Key) -> Result<super::Committed<'m>, PlaceError> {
        if let Some(held) = self.live_held(key) {
            return Ok(super::Committed::Found(held));
        }
        let lent: &'m Lent<D, StoreAlloc> = self.lent;
        Ok(match lent.get_committed(&CasKey(key.0))? {
            blaze_cas::plain::CommittedLend::Found(lend) => {
                super::Committed::Found(Held { bytes: lend.bytes, proof: Checked { _private: PhantomData }, place: lend.in_place() })
            }
            blaze_cas::plain::CommittedLend::InArena => super::Committed::InArena,
            blaze_cas::plain::CommittedLend::Absent => super::Committed::Absent,
        })
    }

    /// Non-lending existence check (uncommitted puts or committed segments); never pins an arena.
    pub fn contains(&self, key: Key) -> Result<bool, PlaceError> {
        Ok(self.live.contains_key(&key) || self.lent.tag_of(&CasKey(key.0))?.is_some())
    }

    /// Reads `key`'s bytes inside `f` without lending them past the call; never pins an arena.
    pub fn with_bytes<R>(&self, key: Key, f: impl FnOnce(&[u8]) -> R) -> Result<Option<R>, PlaceError> {
        if let Some(&bytes) = self.live.get(&key) {
            return Ok(Some(f(bytes)));
        }
        Ok(self.lent.with_bytes(&CasKey(key.0), |_tag, _ns, bytes| f(bytes))?)
    }

    /// Stages arena puts at a stage boundary when they reach [`STAGE_FLUSH_BYTES`] or have
    /// waited [`CHECKPOINT_AGE_NS`]. Under `Visibility::AfterCommit`, stages whenever the
    /// arena has puts. Returns `true` when staging ran.
    pub fn flush_puts_if_large(&mut self) -> Result<bool, PlaceError> {
        self.flush_puts_if_large_par(&Serial)
    }

    /// Parallel stage-boundary flush.
    pub fn flush_puts_if_large_par<P: Par>(&mut self, par: &P) -> Result<bool, PlaceError> {
        let uncommitted = self.lent.uncommitted_bytes();
        if self.lent.visibility() == Visibility::AfterCommit {
            if uncommitted > 0 {
                self.flush_intermediate_par(par)?;
                return Ok(true);
            }
            return Ok(false);
        }
        if stage_flush_due(uncommitted, self.watermark) {
            self.flush_intermediate_par(par)?;
            return Ok(true);
        }
        self.checkpoint_par(par)
    }

    /// Stage-boundary flush: delegates to [`PlainPlace::flush_puts_if_large`] so intermediate
    /// stages flush large (`>= STAGE_FLUSH_BYTES`) arenas while small edits stay in the shared
    /// `InArena` until [`after_answer`].
    pub fn flush_puts(&mut self) -> Result<(), PlaceError> {
        self.flush_puts_par(&Serial)
    }

    /// Parallel stage-boundary flush when the caller does not need its outcome.
    pub fn flush_puts_par<P: Par>(&mut self, par: &P) -> Result<(), PlaceError> {
        let _ = self.flush_puts_if_large_par(par)?;
        Ok(())
    }

    /// Number of commits completed through this handle so far.
    pub fn commits(&self) -> u32 {
        self.commits
    }

    /// Number of shared arenas pinned past commit on the underlying `Lent`.
    pub fn kept_arenas(&self) -> usize {
        self.lent.kept_arenas()
    }

    /// `bytes` under `key`, copied once into the arena. A key held with equal bytes is left as
    /// it is (rule 25); with other bytes it is refused (rule 21). Past [`COMMIT_BYTES`]
    /// uncommitted, one commit first.
    pub fn put(&mut self, key: Key, all_names_public: bool, bytes: &[u8]) -> Result<(), PlaceError> {
        self.put_parts(key, all_names_public, &[bytes])
    }

    /// [`PlainPlace::put`] of the concatenation of `parts`, never joined (blaze-cas
    /// `Lent::put_parts`).
    pub fn put_parts(&mut self, key: Key, all_names_public: bool, parts: &[&[u8]]) -> Result<(), PlaceError> {
        self.put_parts_par(key, all_names_public, parts, &Serial)
    }

    /// Parallel twin of [`PlainPlace::put_parts`]: commits past [`COMMIT_BYTES`] through `par`,
    /// never splitting a root-staging transaction once root edits are pending.
    pub fn put_parts_par<P: Par>(&mut self, key: Key, all_names_public: bool, parts: &[&[u8]], par: &P) -> Result<(), PlaceError> {
        self.stage_drive_parts(key, all_names_public, parts, par, false)
    }

    pub(crate) fn stage_drive_parts<P: Par>(&mut self, key: Key, all_names_public: bool, parts: &[&[u8]], par: &P, refresh: bool) -> Result<(), PlaceError> {
        if self.lent.uncommitted_bytes() > self.watermark {
            self.flush_intermediate_par(par)?;
        }
        let key = CasKey(key.0);
        let namespace = self.namespace(all_names_public);
        let tag = ReservedTag::Drive.tag();
        if refresh {
            self.lent.refresh_parts(&key, namespace, tag, parts)?;
        } else {
            self.lent.put_parts(&key, namespace, tag, parts)?;
        }
        Ok(())
    }

    /// Batched local-namespace write path for answer pages and header shards: constructs one `par`
    /// handle and commits cleanly whenever uncommitted arena bytes cross [`ANSWER_BATCH_COMMIT_BYTES`],
    /// keeping exact `TwoValues` verification while avoiding per-page `CxPar` / namespace dispatch
    /// overhead. Returns the number of items written, or `(failed_index, error)` on failure so
    /// callers can render a rich `TwoValues` clash diagnostic for the exact failing key.
    pub(crate) fn put_local_batch_par<P: Par>(
        lent: &Lent<D, StoreAlloc>,
        items: &[(Key, &[u8])],
        par: &P,
    ) -> Result<usize, (usize, PlaceError)> {
        if items.is_empty() {
            return Ok(0);
        }
        let tag = ReservedTag::Drive.tag();
        let mut with_crc: blaze_own::Vec<(CasKey, Tag, &[u8], u32), StoreAlloc> = blaze_own::Vec::with_capacity_in(items.len(), *lent.alloc());
        if items.len() >= 32 && par.workers() > 1 {
            let mut crcs: blaze_own::Vec<u32, StoreAlloc> = blaze_own::Vec::with_capacity_in(items.len(), *lent.alloc());
            crcs.resize(items.len(), 0);
            let grain = items.len().div_ceil(par.workers().saturating_mul(2)).max(8);
            par.for_each_mut_chunks(crcs.as_mut_slice(), grain, |start, chunk| {
                for (offset, dst) in chunk.iter_mut().enumerate() {
                    if let Some(&(key, bytes)) = items.get(start.saturating_add(offset)) {
                        *dst = blaze_cas::plain::record_crc(&key.0, tag, bytes);
                    }
                }
            });
            for (&(key, bytes), crc) in items.iter().zip(crcs.into_iter()) {
                with_crc.push((CasKey(key.0), tag, bytes, crc));
            }
        } else {
            for &(key, bytes) in items {
                let cas_key = CasKey(key.0);
                let crc = blaze_cas::plain::record_crc(&cas_key.0, tag, bytes);
                with_crc.push((cas_key, tag, bytes, crc));
            }
        }
        Self::put_local_batch_with_crc_par(lent, with_crc.as_slice(), par)
    }

    /// Pre-CRC'd batched local-namespace write path for answer pages and header shards: accepts
    /// worker-computed `(CasKey, Tag, &[u8], crc)` records (skipping serial CRC-32C on the main
    /// thread), skips segment probing on a cold store or probes mapped segments in parallel via
    /// `par`. Splits even an oversized input batch at the arena watermark, preserving record
    /// order, exact `TwoValues` checks, and the original index of a failed put.
    pub(crate) fn put_local_batch_with_crc_par<P: Par>(
        lent: &Lent<D, StoreAlloc>,
        items: &[(CasKey, Tag, &[u8], u32)],
        par: &P,
    ) -> Result<usize, (usize, PlaceError)> {
        Self::put_local_batch_with_watermark(lent, items, ANSWER_BATCH_COMMIT_BYTES, par)
    }

    fn put_local_batch_with_watermark<P: Par>(
        lent: &Lent<D, StoreAlloc>,
        items: &[(CasKey, Tag, &[u8], u32)],
        watermark: u64,
        par: &P,
    ) -> Result<usize, (usize, PlaceError)> {
        let watermark = capped_watermark(watermark, lent.cap_bytes());
        let mut start = 0;
        while start < items.len() {
            if lent.uncommitted_bytes() > watermark {
                Self::commit_intermediate(lent, par).map_err(|err| (start, PlaceError::from(err)))?;
            }
            // Count input bytes conservatively. Equal puts can consume less arena space.
            let mut bytes = lent.uncommitted_bytes();
            let mut end = start;
            while end < items.len() && bytes <= watermark {
                bytes = bytes.saturating_add(items[end].2.len() as u64);
                end += 1;
            }
            lent.put_batch_with_crc(Namespace::LOCAL, &items[start..end], par)
                .map_err(|(idx, err)| (start + idx, PlaceError::from(err)))?;
            start = end;
        }
        Ok(items.len())
    }

    /// A record keyed by its own bytes (an expansion record: `tag` [`ReservedTag::Expansion`]) that many
    /// owners of either namespace may name: equal bytes already held under `key`, this
    /// command's or committed, in any namespace and under any tag (a record a remote fetch
    /// filed under [`ReservedTag::Drive`]), is [`Put::Same`], so a toolchain crate's public record and a
    /// workspace crate's local one share it; else put in the namespace `all_names_public` (its
    /// owner's) says. Other bytes under `key` are refused (rule 21).
    pub fn put_record(&mut self, key: Key, all_names_public: bool, tag: Tag, bytes: &[u8]) -> Result<blaze_keyed::store::Put, PlaceError> {
        self.put_record_par(key, all_names_public, tag, bytes, &Serial)
    }

    /// Parallel twin of [`PlainPlace::put_record`]: commits past [`COMMIT_BYTES`] through `par`.
    pub fn put_record_par<P: Par>(&mut self, key: Key, all_names_public: bool, tag: Tag, bytes: &[u8], par: &P) -> Result<blaze_keyed::store::Put, PlaceError> {
        if self.lent.uncommitted_bytes() > self.watermark {
            self.flush_intermediate_par(par)?;
        }
        // Asked by comparison, never by a get: a get of this command's own put keeps its arena
        // chunk, and every record put beside it, out of place after the commit (blaze-cas
        // lent.rs `holds`). An expansion record two units of one wave both put did that to
        // the names records beside it (clap, tempo, 2026-11-17).
        if self.lent.holds(&CasKey(key.0), bytes)? {
            return Ok(blaze_keyed::store::Put::Same);
        }
        Ok(self.lent.put_parts(&CasKey(key.0), self.namespace(all_names_public), tag, &[bytes])?)
    }

    /// The record the root `name` is, in place (its bytes the 32-byte keys it names, in order):
    /// a root is a name in the newest manifest, not a probe (drive.md). `None`: no
    /// root of that name. Uses the root's creation generation as a segment-locality hint so warm
    /// reads avoid mapping older/larger segments.
    pub fn root(&self, name: &str) -> Result<Option<Held<'m>>, PlaceError> {
        let lent: &'m Lent<D, StoreAlloc> = self.lent;
        Ok(lent.get_root(name)?.map(|lend| Held { bytes: lend.bytes, proof: Checked { _private: PhantomData }, place: lend.in_place() }))
    }

    /// Keeps `keys` under the root `name` from the next commit on, for blaze-cas
    /// `ROOT_LIFE_NS` from it (each commit that names them again renews it): cleanup keeps
    /// every record an unexpired root names (a running program's code records; a checkout's
    /// last answer for each request shape: drive.md), and nothing else past a
    /// command's lease. The one function of the [`Answer`] class (store/roots.rs): its
    /// [`Rooted`] says the root expires with the checkout.
    pub(crate) fn pin(&self, name: &str, keys: &[Key]) -> Result<Rooted<Answer>, PlaceError> {
        if self.plant == PlacePlant::ForgetsPin {
            return Ok(Rooted::new(CasKey(blaze_ids::ContentId([0; 32]))));
        }
        let mut cas = Vec::with_capacity_in(keys.len(), *self.lent.alloc());
        cas.extend(keys.iter().map(|key| CasKey(key.0)));
        Ok(Rooted::new(self.lent.root_for(name, &cas, ROOT_LIFE_NS)?))
    }

    /// [`PlainPlace::pin`] through index records: the root `name` names one index of `keys`
    /// and the index filed beside each of `owners` that this store holds ([`PlainPlace::beside`]),
    /// so reach keeps `keys` and every record an owner was put with (a names record's expansion
    /// records: engine_store.rs `put_all`), with no read of the owners. An owner with no index
    /// beside it was put with none.
    pub(crate) fn pin_through(&self, name: &str, keys: &[Key], owners: &[Key]) -> Result<Rooted<Answer>, PlaceError> {
        if self.plant == PlacePlant::ForgetsPin {
            return Ok(Rooted::new(CasKey(blaze_ids::ContentId([0; 32]))));
        }
        let mut cas = Vec::with_capacity_in(keys.len(), *self.lent.alloc());
        cas.extend(keys.iter().map(|key| CasKey(key.0)));
        let mut indexes = Vec::with_capacity_in(owners.len() + 1, *self.lent.alloc());
        indexes.push(self.lent.index(&cas)?);
        for owner in owners {
            if let Some(beside) = self.beside(*owner)? {
                indexes.push(beside);
            }
        }
        Ok(Rooted::new(self.lent.root_through(name, &indexes, ROOT_LIFE_NS)?))
    }

    /// The unexpired root `name` renewed in O(1) for `life_ns` from the next commit without
    /// reading, probing, sorting, or hashing the keys it holds (`Lent::renew_root`): a command
    /// that answered from what the root reaches without writing it again (`engine-check` whose
    /// certificate stood) still renews it, so a checkout built every day never sees its answer
    /// expire. Answers whether there was such a live root (an expired one is never named again: a
    /// slice may have swept what it named). Within `TOUCH_NS` of its full life nothing is queued
    /// and no flip is owed.
    pub(crate) fn renew(&self, name: &str, life_ns: u64) -> Result<bool, PlaceError> {
        Ok(self.lent.renew_root(name, life_ns).is_live())
    }

    /// O(segments + roots + retired) check of whether compaction or GC housekeeping is due at
    /// `now_ns` (`Lent::needs_housekeeping`).
    pub fn needs_housekeeping(&self, now_ns: u64) -> bool {
        self.lent.needs_housekeeping(now_ns)
    }

    /// The index of the records `owner` was put with, filed beside it (blaze-cas
    /// `Plain::index_beside`): put with its owner, before any root names it.
    pub(crate) fn index_beside(&self, owner: Key, keys: &[Key]) -> Result<CasKey, PlaceError> {
        let mut cas = Vec::with_capacity_in(keys.len(), *self.lent.alloc());
        cas.extend(keys.iter().map(|key| CasKey(key.0)));
        Ok(self.lent.index_beside(CasKey(owner.0), &cas)?)
    }

    /// Pre-sorted, pre-hashed, pre-CRC'd twin of [`PlainPlace::index_beside`]
    /// (`Lent::index_beside_presorted`).
    #[allow(dead_code)]
    pub(crate) fn index_beside_presorted(&self, owner_beside: CasKey, bytes: &[u8], crc: u32) -> Result<CasKey, PlaceError> {
        Ok(self.lent.index_beside_presorted(owner_beside, bytes, crc)?)
    }

    /// Batched twin of [`PlainPlace::index_beside_presorted`] (`Lent::index_beside_presorted_batch_par`).
    pub(crate) fn index_beside_presorted_batch_par<P: Par>(
        lent: &Lent<D, StoreAlloc>,
        items: &[(CasKey, &[u8], u32)],
        par: &P,
    ) -> Result<(), PlaceError> {
        Ok(lent.index_beside_presorted_batch_par(items, par)?)
    }

    /// The index filed beside `owner` when this store holds one (an index record there, by
    /// its tag): `None` when `owner` was put with no records beside it.
    pub(crate) fn beside(&self, owner: Key) -> Result<Option<CasKey>, PlaceError> {
        let key = blaze_cas::plain::beside_key(CasKey(owner.0));
        Ok(self.lent.tag_of(&key)?.filter(|tag| ReservedTag::Index.is(*tag)).map(|_| key))
    }

    /// The store's owner, for a class root of store/roots.rs written beside the engine's
    /// (the toolchain's, [`super::roots::keep_toolchain`]).
    pub(crate) fn lent(&self) -> &'m Lent<D, StoreAlloc> {
        self.lent
    }

    /// Every segment named mapped, and every one parked checked: restricted to explicit
    /// maintenance, scrub, GC, and whole-store audit paths (never CLI/JIT boot; Rule 16, Rule 54).
    pub fn map_all_for_maintenance(&self) -> Result<(), PlaceError> {
        self.map_all_par_for_maintenance(&Serial)
    }

    /// Parallel twin of [`PlainPlace::map_all_for_maintenance`]: verifies large earlier-boot segments through `par`.
    pub fn map_all_par_for_maintenance<P: Par>(&self, par: &P) -> Result<(), PlaceError> {
        Ok(self.lent.map_all_par_for_maintenance(par)?)
    }

    /// What is not yet committed, laid out as one segment per namespace, and one flip.
    pub fn commit(&mut self) -> Result<(), PlaceError> {
        self.commit_par(&Serial)
    }

    /// Parallel twin of [`PlainPlace::commit`]: runs `TwoValues` verification, BLAKE3 segment
    /// sealing, and Bloom construction through `par`.
    pub fn commit_par<P: Par>(&mut self, par: &P) -> Result<(), PlaceError> {
        let _phase = crate::code_pool::enter_active_phase(
            crate::code_pool::BuildPhase::Commit,
            1,
            "store::commit",
        );
        let committed = self.lent.commit_par(par)?;
        self.note_commit(committed);
        Ok(())
    }

    fn flush_intermediate_par<P: Par>(&mut self, par: &P) -> Result<(), PlaceError> {
        let _phase = crate::code_pool::enter_active_phase(
            crate::code_pool::BuildPhase::Commit,
            1,
            "store::flush",
        );
        #[cfg(test)]
        if self.plant == PlacePlant::FlushPublishesPendingRoots {
            return self.commit_par(par);
        }
        let committed = Self::commit_intermediate(self.lent, par)?;
        self.note_commit(committed);
        Ok(())
    }

    fn commit_intermediate<P: Par>(lent: &Lent<D, StoreAlloc>, par: &P) -> Result<Committed<StoreAlloc>, LentError> {
        let cap = lent.cap_bytes();
        if cap != u64::MAX
            && lent.staged_bytes().saturating_add(lent.uncommitted_bytes()) > cap / 2
        {
            return if lent.has_pending_roots() {
                lent.flush_payloads_par(par)
            } else {
                lent.commit_par(par)
            };
        }
        lent.stage_payloads_par(par)
    }

    fn note_commit(&mut self, committed: Committed<StoreAlloc>) {
        self.aging_since = None;
        self.commits += 1;
        self.segments_written += u32::try_from(committed.segments.len()).unwrap_or(u32::MAX);
    }

    /// A `Send + Sync` snapshot of committed and staged segments with its list in `alloc`.
    /// Under `Visibility::InArena` it also sees the arena puts at the time of the snapshot.
    pub fn snapshot_in<B: Allocator>(&self, alloc: B) -> Result<Snapshot<B>, PlaceError> {
        self.lent.snapshot_in(alloc).map_err(PlaceError::Snapshot)
    }

    /// Lazy on-demand `Send + Sync` snapshot for CLI/JIT startup paths (maps 0 extra segments
    /// upfront on native OS drivers; maps individual segments on Ribbon sidecar hit).
    pub fn lazy_snapshot_in<B: Allocator>(&self, alloc: B) -> Result<Snapshot<B>, PlaceError> {
        self.lent.open_lazy_snapshot_in(alloc).map_err(PlaceError::Snapshot)
    }

    /// This command's counts so far (before the commit after the answer: [`after_answer`]).
    pub fn counts(&self) -> Counts {
        let (mapped, named) = self.lent.mapped_of_named();
        Counts { lent: self.lent.counts(), probes: self.lent.probes(), mapped, named, commits: self.commits, segments_written: self.segments_written }
    }
}

/// What the store did after the answer was printed ([`after_answer`]).
#[derive(Clone, Copy, Default, Debug)]
pub struct AfterAnswer {
    pub segments_written: u32,
    /// Whether the exit tail's seal flipped.
    pub sealed: bool,
    /// Cleanup slices this command's flips named (at most blaze-cas `CLEANUP_SLICES_MOST`).
    pub compaction_slices: u32,
    /// The cleanup line: roots set, keys named, what the slice swept, carried, leases.
    pub cleanup: super::roots::CleanupLine,
    /// The calling thread's QoS class around it (the measure of [`AFTER_ANSWER_QOS`]).
    pub qos: QosSeen,
}

/// The seam (rule 78) of the class the work after the answer runs at (thoughts.md 2.5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AfterAnswerQos {
    /// The calling thread as it is: blaze-cas lowers it to `utility` inside `fold_slice` and
    /// `seal` (`lower_this_thread`) and never gives it back, so a commit with no slice folded
    /// before it runs at the caller's class, and the caller's thread stays lowered after. The
    /// control.
    AsCalled,
    /// The whole stretch held at most at `blaze_core::threads::qos::AFTER_ANSWER` (`utility`),
    /// the caller's class given back after on every way out, a panic's included
    /// (`blaze_core::threads::qos::Lowered`). macOS only: Linux has no class, and its lowering
    /// (nice 19, the idle IO class) cannot be given back by an unprivileged thread, so there it
    /// is `AsCalled` (blaze_core::threads::qos's module doc).
    Scoped,
}

/// The choice [`after_answer`] makes: scoped (2026-11-21), `AsCalled` kept as the tested
/// control.
pub const AFTER_ANSWER_QOS: AfterAnswerQos = AfterAnswerQos::Scoped;

/// The calling thread's QoS class (a `qos_class_t`; 0 off macOS, which has no classes) as
/// [`after_answer`] was called and as its last step ended.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct QosSeen {
    pub called_at: u32,
    pub ran_at: u32,
}

/// The calling thread's class, as [`QosSeen`] holds it.
fn qos_now() -> Result<u32, PlaceError> {
    #[cfg(target_os = "macos")]
    return Ok(blaze_core::threads::qos::this_thread().map_err(PlaceError::Qos)?.0.raw());
    #[cfg(not(target_os = "macos"))]
    return Ok(0);
}

/// After the answer is printed, never waited on by it (the command's outer function calls it
/// once every handle over `lent` is gone): with `slices` past zero, one cleanup slice written
/// with no lock (pruning and sweeping bounded by blaze-cas `SLICE_BYTES`; a size-tiered merge,
/// `Tiers`, not cut by it, its bytes amortised to at most 16 a byte committed and 1.25 MiB a
/// commit, and after it a namespace of `S` bytes names at most `segments_most(S)` segments;
/// every copy a k-way merge streamed within blaze-cas `merge_holds_most`, 8 MiB of records,
/// 1 MiB of index and 20 bytes an input at most at once); this
/// command's lease let go of (its answer's roots, set before, keep what it made); the commit of
/// what is left and the staged segments in one flip, which names the slice too; then, while
/// blaze-cas `Plain::cleanup_goes_on` says so (only merges go on: a pruning slice ends the
/// cleanup, and so does a sweep unless a namespace's merge is due next, which sweep mode plans
/// before any sweep; so a cold build's dead records cost each command one slice),
/// one more slice a namespace still over its bound,
/// each named by a flip of its own, within the work budget (the bytes they read at most the
/// amortisation's bound of what this command committed, and one slice more; the rest is the
/// next command's); then the exit tail's seal. No lock is taken for writing cleanup, so no
/// command waits on it (blaze-cas `Driven::fold_slice`); its flips hold the lock for
/// milliseconds each, as a commit's.
///
/// THE PROFILE (rules 16, 17): each step is a span under `cx`, and a span's row carries the
/// meter's numbers of its stretch (bstd telemetry/brief.rs: `hashed` the bytes fed to BLAKE3,
/// `calls` and `in calls` the system calls and their time, `allocs` and `heap`), so the row
/// names which step took the time, which hashed the segment digest's bytes and which made the
/// syncs. Where each number comes from, as the code reads (blaze-cas plain/core.rs):
/// - the fold: a size-tiered merge's copy (`stream_segment`), every byte of it hashed for its
///   footer's digest as it is written, records already committed included; its `map_all`
///   first (a parked segment of an earlier boot checked whole: a digest of every byte);
/// - the commit: the remaining arena puts copied into the layout, sealed and written, then
///   published alongside the staged segments in one flip. The staged segments share one batch
///   of barriers before the flip;
/// - more slices: each a merge's copy (hashed as the fold's) and a flip of its own;
/// - the seal: ONE `Effect::Barrier` (`F_BARRIERFSYNC`, Linux `fdatasync`) on EACH local
///   segment of this boot awaiting a seal (`Plain::seal`), then one flip.
///
/// At [`AFTER_ANSWER_QOS`]: the class it ran at and the caller's are in [`AfterAnswer::qos`].
pub fn after_answer<D: Driver>(cx: &Cx, lent: &Lent<D, StoreAlloc>, slices: u32) -> Result<AfterAnswer, PlaceError> {
    after_answer_at(cx, lent, slices, AFTER_ANSWER_QOS)
}

/// [`after_answer`] at the class choice `qos`: the seam's two sides, for its test.
///
/// When `slices == 0` (foreground CLI commit-and-exit where background `blaze gc --background`
/// handles compaction and exit-tail sealing asynchronously), the calling thread stays at its
/// foreground QoS class (never throttled onto E-cores or behind background GC) and performs ONE
/// commit flip with ZERO redundant `F_BARRIERFSYNC` / second flip. When `slices > 0` (inline
/// compaction + seal), `qos` scopes the lowering to `AFTER_ANSWER` (`utility`) and restores the
/// caller's class on every exit.
pub(crate) fn after_answer_at<D: Driver>(cx: &Cx, lent: &Lent<D, StoreAlloc>, slices: u32, qos: AfterAnswerQos) -> Result<AfterAnswer, PlaceError> {
    let called_at = qos_now()?;
    let lower_scoped = slices > 0 && qos == AfterAnswerQos::Scoped;
    let (mut done, ran_at) = after_answer_steps(cx, lent, slices, lower_scoped)?;
    done.qos = QosSeen { called_at, ran_at };
    Ok(done)
}

/// [`after_answer`]'s steps: keeps `lent.commit()` at caller QoS (P-cores), while scoping
/// inline cleanup (`fold_slice`, `clean_on`) and exit-tail sealing (`seal`) to `AFTER_ANSWER`
/// when `lower_scoped` is true.
fn after_answer_steps<D: Driver>(cx: &Cx, lent: &Lent<D, StoreAlloc>, slices: u32, lower_scoped: bool) -> Result<(AfterAnswer, u32), PlaceError> {
    #[cfg(not(target_os = "macos"))]
    let _ = lower_scoped;
    let cx = cx.span("store after answer");
    // The put path's tally up to here includes the phases' staging writes.
    let before = lent.put_tally();
    if slices > 0 {
        let _cx = cx.span("store after answer: fold a cleanup slice (map, merge copy hashed whole)");
        #[cfg(target_os = "macos")]
        let _fold_qos = if lower_scoped {
            Some(blaze_core::threads::qos::Lowered::at_most(blaze_core::threads::qos::AFTER_ANSWER).map_err(PlaceError::Qos)?)
        } else {
            None
        };
        lent.fold_slice()?;
    }
    lent.release_lease();
    let committed = {
        let commit_cx = cx.span("store after answer: commit (batch copy, layout copy, segment digest, flip)");
        if slices == 0
            && lent.staged_segments_len() == 0
            && lent.uncommitted_bytes() <= SMALL_COMMIT_BYTES
            && !lent.has_unmapped_or_unsealed_segments()
        {
            // Fast foreground incremental commit: all existing segments are already mapped and
            // sealed, so write only the small incremental segment + root delta manifest directly
            // on the calling thread without waking worker threads.
            lent.commit_par(&Serial)?
        } else {
            let par = super::CxPar::new(&commit_cx);
            lent.commit_par(&par)?
        }
    };
    let first = lent.take_sliced();
    #[cfg(target_os = "macos")]
    let _tail_qos = if lower_scoped {
        Some(blaze_core::threads::qos::Lowered::at_most(blaze_core::threads::qos::AFTER_ANSWER).map_err(PlaceError::Qos)?)
    } else {
        None
    };
    let (slice, swept) = if slices > 0 {
        let clean_cx = cx.span("store after answer: more cleanup slices (each a merge copy hashed whole, a flip)");
        let par = super::CxPar::new(&clean_cx);
        lent.clean_on_par(first, &par)?
    } else {
        (first, 0)
    };
    // Only run the exit-tail barrier + second manifest flip (`lent.seal()`) when running inline
    // maintenance (`slices > 0`). On the foreground exit path (`slices == 0`), `lent.commit()`
    // already persisted the new segment atomically with this boot's id (`proved == boot`, zero
    // re-hashing on subsequent same-boot reads), while `blaze gc --background` seals segments
    // asynchronously for cross-reboot fast-open (and across a power cut, blaze-cas verifies any
    // unsealed segment whole on first read, preserving 100% crash durability).
    let sealed = if slices > 0 {
        let _cx = cx.span("store after answer: seal (a barrier a segment of this boot unsealed, a flip)");
        lent.seal()?
    } else {
        false
    };
    let ran_at = qos_now()?;
    let mut cleanup = {
        let _cx = cx.span("store after answer: the cleanup line");
        super::roots::CleanupLine::of(lent, slice)
    };
    if slices > 0 {
        cleanup.slices = swept;
    }
    cleanup.put = super::roots::PutLine { before_answer: before, after_answer: lent.put_tally().since(before) };
    Ok((
        AfterAnswer {
            segments_written: u32::try_from(committed.segments.len()).unwrap_or(u32::MAX),
            sealed,
            compaction_slices: cleanup.slices,
            cleanup,
            qos: QosSeen::default(),
        },
        ran_at,
    ))
}

/// The tests' context for [`after_answer`] (its spans): a simulated world's root, its own
/// world beside the test's `Sim` store driver. The one home of it for every test of the
/// store's commit after the answer.
#[cfg(test)]
pub(crate) fn test_cx() -> Cx {
    let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
    io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context")
}

#[cfg(test)]
#[path = "plain_place_tests.rs"]
mod tests;

/// The checkpoint rule's bounds (`checkpoint_due`): nothing put is never due; past
/// `COMMIT_BYTES` always; at `CHECKPOINT_AGE_NS` waited, any bytes; below both, not due. Under
/// the simulation, a store's clock is the sim's (`Lent::wall_ns`), so `PlainPlace::checkpoint`
/// falls where its tape says.
#[cfg(test)]
mod checkpoint_tests {
    use blaze_cas::plain::Settings;
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_drive::Key;
    use blaze_ids::ContentId;

    use super::{
        CHECKPOINT_AGE_NS, COMMIT_BYTES, Facts, PlainPlace, STAGE_FLUSH_BYTES, after_answer, checkpoint_due, config, open,
        stage_flush_due, test_cx,
    };

    #[test]
    fn a_checkpoint_is_due_past_the_bytes_or_the_age_and_never_with_nothing_put() {
        assert!(!checkpoint_due(0, u64::MAX, COMMIT_BYTES), "nothing put: nothing to commit");
        assert!(checkpoint_due(COMMIT_BYTES + 1, 0, COMMIT_BYTES), "past the bytes, at once");
        assert!(!checkpoint_due(COMMIT_BYTES, CHECKPOINT_AGE_NS - 1, COMMIT_BYTES), "at the bytes and under the age: not yet");
        assert!(checkpoint_due(1, CHECKPOINT_AGE_NS, COMMIT_BYTES), "one byte, waited the age");
        assert!(!stage_flush_due(0, STAGE_FLUSH_BYTES), "zero bytes never triggers stage flush");
        assert!(!stage_flush_due(STAGE_FLUSH_BYTES - 1, STAGE_FLUSH_BYTES), "below the watermark stays in the shared arena");
        assert!(stage_flush_due(STAGE_FLUSH_BYTES, STAGE_FLUSH_BYTES), "at the watermark stages the arena");
    }

    #[test]
    fn small_stage_flush_stays_in_arena_visible_to_snapshots_and_commits_once_after_answer() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(1), nonce: 5151 }, alloc);
        let lent = open(Sim::new(11, Faults::default()), cfg, alloc).expect("the store opens");
        let mut place = PlainPlace::new(&lent, false);
        let k = Key(ContentId::of("small stage flush key", b"v1"));
        place.put(k, false, b"small edit record").expect("put");
        assert!(!place.flush_puts_if_large().expect("flush_puts_if_large"), "small stage must not commit mid-command");
        assert_eq!(place.commits(), 0, "zero intermediate commits on small edit");
        // In-process readers and snapshots see the uncommitted InArena put immediately.
        let snap = place.snapshot_in(alloc).expect("snapshot");
        assert_eq!(
            snap.get(&blaze_cas::Key(k.0)).expect("snapshot get"),
            Some(&b"small edit record"[..]),
            "InArena snapshot sees uncommitted record across stages"
        );
        drop(snap);
        drop(place);
        let done = after_answer(&test_cx(), &lent, 0).expect("after_answer");
        assert_eq!(done.segments_written, 1, "after_answer commits everything once");
    }
}

/// The after-answer class's seam, on the simulation's store: with `slices > 0` (inline cleanup +
/// seal), scoped runs at `utility` and restores the caller's class while `AsCalled` leaves it
/// lowered; with `slices == 0` (foreground CLI commit-and-exit), it runs at full foreground QoS
/// (`UserInitiated`) with 1 commit and 0 seal barriers/flips.
#[cfg(all(test, target_os = "macos"))]
mod qos_tests {
    use blaze_cas::plain::Settings;
    use blaze_core::{
        FileName,
        sim::{Faults, Sim},
        threads::qos::{self, Qos},
    };
    use blaze_drive::Key;
    use blaze_ids::ContentId;

    use super::{AfterAnswerQos, Facts, PlainPlace, after_answer_at, config, open, test_cx};

    fn at(slices: u32, choice: AfterAnswerQos) -> (super::AfterAnswer, Qos) {
        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    qos::set_this_thread(Qos::UserInitiated, 0).expect("the caller's class");
                    let alloc = blaze_own::testing::heap().alloc();
                    let cfg = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(1), nonce: 4242 }, alloc);
                    let lent = open(Sim::new(1, Faults::default()), cfg, alloc).expect("the store opens");
                    let mut place = PlainPlace::new(&lent, false);
                    place.put(Key(ContentId::of("qos test key", b"v1")), false, b"payload").expect("put");
                    drop(place);
                    let done = after_answer_at(&test_cx(), &lent, slices, choice).expect("the work after the answer");
                    (done, qos::this_thread().expect("the class after").0)
                })
                .join()
                .expect("the caller's thread")
        })
    }

    #[test]
    fn scoped_the_work_after_the_answer_runs_at_utility_and_the_caller_gets_its_class_back() {
        let (done, after) = at(1, AfterAnswerQos::Scoped);
        assert_eq!(done.qos, super::QosSeen { called_at: Qos::UserInitiated.raw(), ran_at: qos::AFTER_ANSWER.raw() });
        assert_eq!(after, Qos::UserInitiated, "the caller's class given back");
        assert!(done.sealed, "inline maintenance (`slices > 0`) seals the exit tail");
        let (done, after) = at(1, AfterAnswerQos::AsCalled);
        assert_eq!(done.qos.called_at, Qos::UserInitiated.raw());
        assert_eq!(after, Qos::Utility, "as called with inline maintenance, blaze-cas's lowering stays");
    }

    #[test]
    fn foreground_zero_slice_commit_keeps_foreground_qos_and_skips_second_seal_barrier() {
        let (done, after) = at(0, AfterAnswerQos::Scoped);
        assert_eq!(done.segments_written, 1, "one segment committed");
        assert!(!done.sealed, "zero-slice foreground commit does not run a redundant second seal flip");
        assert_eq!(done.cleanup.put.after_answer.disk.barriers, 0, "zero foreground barriers on commit");
        assert_eq!(done.qos, super::QosSeen { called_at: Qos::UserInitiated.raw(), ran_at: Qos::UserInitiated.raw() });
        assert_eq!(after, Qos::UserInitiated, "foreground commit never throttles the calling thread onto E-cores");
    }

    #[test]
    fn small_incremental_commit_and_batched_put_local_are_crash_durable() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(7, Faults::default());
        let cfg = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(1), nonce: 7777 }, alloc);
        let lent = open(sim, cfg, alloc).expect("the store opens");
        let k1 = Key(ContentId::of("batch put", b"k1"));
        let k2 = Key(ContentId::of("batch put", b"k2"));
        let k3 = Key(ContentId::of("batch put", b"k3"));
        let items: [(Key, &[u8]); 3] = [(k1, b"alpha"), (k2, b"beta-payload"), (k3, b"gamma-payload-3")];
        let written = PlainPlace::put_local_batch_par(&lent, &items, &blaze_cas::plain::Serial).expect("batch put");
        assert_eq!(written, 3);
        assert!(lent.uncommitted_bytes() <= super::SMALL_COMMIT_BYTES);
        let done = after_answer_at(&test_cx(), &lent, 0, AfterAnswerQos::Scoped).expect("small commit");
        assert_eq!(done.segments_written, 1);
        assert!(!done.sealed);
        let sim = lent.into_store().into_driver();

        let cfg2 = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(2), nonce: 7778 }, alloc);
        let reopened = open(sim, cfg2, alloc).expect("reopen after small commit");
        // Lazy reopen of an unsealed prior-boot segment MUST report unmapped/unsealed segments so
        // `after_answer` passes `CxPar` rather than `&Serial` if verification is triggered.
        assert!(
            reopened.has_unmapped_or_unsealed_segments(),
            "lazy reopen with unsealed prior-boot segment must not qualify for &Serial commit"
        );
        for (k, expected) in items {
            let held = reopened.get(&blaze_cas::Key(k.0)).expect("get").expect("durable record");
            assert_eq!(held.bytes, expected);
        }
        reopened.map_all_for_maintenance().expect("map_all_for_maintenance");
        for _ in 0..2u8 {
            if !reopened.seal_foreground().expect("seal_foreground") || !reopened.needs_seal() {
                break;
            }
        }
        assert!(
            !reopened.has_unmapped_or_unsealed_segments(),
            "once all segments are mapped and sealed, small commit may take &Serial fast path"
        );
    }

    #[test]
    fn open_par_at_excludes_host_store_root_idempotently() {
        use std::os::unix::fs::MetadataExt as _;

        let store_root = std::env::temp_dir().join(format!(
            "blaze-plain-place-exclude-{}-{}",
            std::process::id(),
            blaze_core::system_wall_ns()
        ));
        let _ = std::fs::remove_dir_all(&store_root);
        std::fs::create_dir_all(&store_root).expect("mkdir store_root");

        let alloc = blaze_own::testing::heap().alloc();
        let cfg1 = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(1), nonce: 8801 }, alloc);
        let lent1 = match super::open_par_at(Sim::new(9, Faults::default()), Some(&store_root), cfg1, alloc, &blaze_cas::plain::Serial) {
            Ok(lent) => lent,
            Err(why) => panic!("first open_par_at failed: {why}"),
        };
        let marker = store_root.join(".metadata_never_index");
        let marker_meta1 = std::fs::symlink_metadata(&marker).expect("Spotlight marker created");
        assert!(marker_meta1.is_file() && marker_meta1.len() == 0);
        let dir_meta1 = std::fs::symlink_metadata(&store_root).expect("dir stat 1");
        let dir_ctime1 = (dir_meta1.ctime(), dir_meta1.ctime_nsec());
        let sim = lent1.into_store().into_driver();

        let cfg2 = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(1), nonce: 8802 }, alloc);
        let _lent2 = match super::open_par_at(sim, Some(&store_root), cfg2, alloc, &blaze_cas::plain::Serial) {
            Ok(lent) => lent,
            Err(why) => panic!("second open_par_at failed: {why}"),
        };
        let marker_meta2 = std::fs::symlink_metadata(&marker).expect("Spotlight marker preserved");
        assert_eq!(marker_meta2.ino(), marker_meta1.ino(), "second open must not recreate .metadata_never_index");
        let dir_meta2 = std::fs::symlink_metadata(&store_root).expect("dir stat 2");
        assert_eq!((dir_meta2.ctime(), dir_meta2.ctime_nsec()), dir_ctime1, "second open must not rewrite xattr");

        let _ = std::fs::remove_dir_all(&store_root);
    }
}
