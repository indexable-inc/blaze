//! The plain store's thin driver: [`Plain`]'s effects carried out on a [`Driver`] (the native
//! one, or the simulation in tests), reads into a caller's buffer by `pread`, the fetch-on-miss
//! seam (blaze-keyed's [`Source`] and [`Verifier`]: one home, rule 30).

use core::{alloc::Allocator, ops::Range, time::Duration};
// Rust std's, each a bstd gap of the native driver (the report of 2026-11-27's wave): the
// effect queues' process heap (blaze-core's `Driver`), the pread files, the paths, the pid.
use std::{
    alloc::Global,
    collections::BTreeMap,
    path::{Path, PathBuf},
    process,
};

use blaze_core::{Completion, Driver, Done, Effect, FileName, LockMode, Native, Tag as EffectTag, wait::Deadline};
use blaze_ids::ContentId;
use blaze_int::Int;
use blaze_own::Share;
use blaze_keyed::{
    exec::RecordRef,
    kind::{Namespace, Tag},
    store::{ENTRY, FOOTER, HEADER, Holder, Located, Put, Refused, SegmentId, SegmentLen, SegmentRef, Source, Statement, StoreError, StoreFile, TwoValues, Verifier},
};

use super::{
    core::{Batch, CommitDurability, CommitRootMap, CommitScope, Committed, Found, GcPlan, Got, LentRecord, Liveness, PidCheck, PidLiveness, Plain, PlainConfig, Probe, Probes, PutError, Renewed, Report, Scrubbed, Sliced, TAGS},
    extent::{ExtentError, ExtentLend},
    format::{self, Segment},
    par::{Par, Serial},
    settings::Settings,
};
use crate::{Corrupt, Key};

mod extent_write;

/// The store's default tags precede the driver's head, extent and pull requests.
const STORE_TAGS: u64 = 1 << 50;
const OWN_TAGS: u64 = STORE_TAGS + TAGS;

/// A driver with effects in flight and no completion for this long has stalled: an error
/// naming what the store waited for.
const STALL: Duration = Duration::from_secs(120);

/// An OS call's failure, by name: the call, what it was on, its errno (0 when the error is not
/// the system's).
fn os(call: &'static str, what: &'static str, error: &std::io::Error) -> StoreError {
    StoreError::Os { call, what, errno: error.raw_os_error().unwrap_or(0) }
}

/// A directory of segments, `<digest hex>.seg`, each beside its `<digest hex>.statement` (a
/// [`Statement`], [`Statement::LEN`] bytes): the one [`Source`] built here (a bundle unpacked on
/// disk, a test's bucket). Its `find` reads each segment's header and footer and probes its
/// index by ranged reads, as a bucket's index shard is probed.
pub struct LocalDir {
    dir: PathBuf,
}

#[cfg(unix)]
fn file_read_exact_at(file: &std::fs::File, out: &mut [u8], at: u64) -> std::io::Result<()> {
    use std::os::unix::fs::FileExt as _;
    file.read_exact_at(out, at)
}

#[cfg(windows)]
fn file_read_exact_at(file: &std::fs::File, mut out: &mut [u8], mut at: u64) -> std::io::Result<()> {
    use std::os::windows::fs::FileExt as _;
    while !out.is_empty() {
        let n = file.seek_read(out, at)?;
        if n == 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "failed to fill whole buffer on positioned read",
            ));
        }
        out = out.get_mut(n..).ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, "positioned read exceeded its buffer")
        })?;
        at = at.checked_add(n.widen_to::<u64>()).ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::InvalidInput, "positioned read offset overflow")
        })?;
    }
    Ok(())
}

impl LocalDir {
    pub fn new(dir: impl Into<PathBuf>) -> LocalDir {
        LocalDir { dir: dir.into() }
    }

    fn path(&self, digest: &ContentId, ext: &str) -> PathBuf {
        // `{:x}`: ContentId's LowerHex, all 64 digits (blaze-ids, the id's own home).
        self.dir.join(format!("{digest:x}.{ext}"))
    }

    /// Puts a segment's bytes and its statement in the directory, unchanged; the segment it is.
    pub fn put(&self, bytes: &[u8], statement: &Statement) -> Result<SegmentId, StoreError> {
        let described = format::check_segment(bytes)?;
        let seg_id = format::segment_id(&described.digest);
        std::fs::create_dir_all(&self.dir).map_err(|e| StoreError::Io {
            doing: "creating a local source's directory",
            file: StoreFile::Directory,
            error: format!("{}: {e}", self.dir.display()),
        })?;
        let seg_path = self.path(&described.digest, "seg");
        std::fs::write(&seg_path, bytes).map_err(|e| StoreError::Io {
            doing: "writing a local source's segment",
            file: StoreFile::Segment { id: seg_id },
            error: format!("{} ({} bytes): {e}", seg_path.display(), bytes.len()),
        })?;
        let stmt_path = self.path(&described.digest, "statement");
        std::fs::write(&stmt_path, statement.encode()).map_err(|e| StoreError::Io {
            doing: "writing a local source's statement",
            file: StoreFile::Segment { id: seg_id },
            error: format!("{}: {e}", stmt_path.display()),
        })?;
        Ok(SegmentId(described.digest))
    }

    /// `out.len()` bytes at `at` of the segment `digest`: one `pread`.
    fn read_at(&self, digest: &ContentId, at: u64, out: &mut [u8]) -> Result<(), StoreError> {
        let seg_id = format::segment_id(digest);
        let seg_path = self.path(digest, "seg");
        let file = std::fs::File::open(&seg_path).map_err(|e| StoreError::Io {
            doing: "opening a local source's segment",
            file: StoreFile::Segment { id: seg_id },
            error: format!("{}: {e}", seg_path.display()),
        })?;
        file_read_exact_at(&file, out, at).map_err(|e| StoreError::Io {
            doing: "reading a local source's segment",
            file: StoreFile::Segment { id: seg_id },
            error: format!("{} at byte {at} ({} bytes): {e}", seg_path.display(), out.len()),
        })
    }
}


impl Source for LocalDir {
    fn find(&mut self, namespace: Namespace, keys: &[RecordRef], found: &mut [Option<Located>]) -> Result<(), StoreError> {
        if found.len() != keys.len() {
            return Err(StoreError::Other { what: "a find's answer is one slot for each key asked" });
        }
        found.fill(None);
        let entries = match std::fs::read_dir(&self.dir) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => {
                return Err(StoreError::Io {
                    doing: "listing a local source's directory",
                    file: StoreFile::Directory,
                    error: format!("{}: {e}", self.dir.display()),
                });
            }
            Ok(entries) => entries,
        };
        let mut digests: Vec<(ContentId, u64)> = Vec::new_in(Global);
        for entry in entries {
            let entry = entry.map_err(|e| StoreError::Io {
                doing: "reading an entry of a local source's directory",
                file: StoreFile::Directory,
                error: format!("{}: {e}", self.dir.display()),
            })?;
            let name = entry.file_name();
            if let Some(stem) = name.to_str().and_then(|it| it.strip_suffix(".seg")) {
                let digest = match blaze_hex::decode_array::<32>(stem.as_bytes()) {
                    Ok(bytes) => ContentId(bytes),
                    Err(
                        blaze_hex::DecodeError::Length { .. }
                        | blaze_hex::DecodeError::NotADigit { .. }
                        | blaze_hex::DecodeError::OddLength { .. }
                        | blaze_hex::DecodeError::OutputTooSmall(..),
                    ) => continue,
                };
                let len = entry
                    .metadata()
                    .map_err(|e| StoreError::Io {
                        doing: "stating a local source's segment",
                        file: StoreFile::Segment { id: format::segment_id(&digest) },
                        error: format!("{}: {e}", entry.path().display()),
                    })?
                    .len();
                digests.push((digest, len));
            }
        }
        // By digest, so the answer does not depend on the directory's order.
        digests.sort_unstable();
        for (digest, len) in digests {
            let segment = SegmentId(digest);
            SegmentLen::new(len).map_err(|why| StoreError::Wire { what: "a local source's segment length", why })?;
            let seg_id = format::segment_id(&digest);
            let seg_path = self.path(&digest, "seg");
            // Open the segment descriptor once per segment instead of re-opening on header, footer,
            // and every `find_ranged` bisection `pread`.
            let file = std::fs::File::open(&seg_path).map_err(|e| StoreError::Io {
                doing: "opening a local source's segment",
                file: StoreFile::Segment { id: seg_id },
                error: format!("{}: {e}", seg_path.display()),
            })?;
            let read_file = |at: u64, out: &mut [u8]| -> Result<(), StoreError> {
                file_read_exact_at(&file, out, at).map_err(|e| StoreError::Io {
                    doing: "reading a local source's segment",
                    file: StoreFile::Segment { id: seg_id },
                    error: format!("{} at byte {at} ({} bytes): {e}", seg_path.display(), out.len()),
                })
            };
            let mut head = [0u8; HEADER];
            let mut foot = [0u8; FOOTER];
            read_file(0, &mut head)?;
            read_file(len - FOOTER.widen_to::<u64>(), &mut foot)?;
            let Some(described) = format::describe(&head, &foot, len) else {
                return Err(StoreError::Layout { segment, what: "a local source's file is not a plain segment of this format", at: 0 });
            };
            if described.namespace != namespace {
                continue;
            }
            let reference = SegmentRef::new(segment, len, described.index_at, described.count).map_err(|why| StoreError::Wire { what: "a local source's segment", why })?;
            for (key, slot) in keys.iter().zip(found.iter_mut()) {
                if slot.is_some() {
                    continue;
                }
                let index_at = described.index_at;
                let hit = format::find_ranged(segment, described.count, &key.key, |at, out| read_file(index_at + at, out))?;
                if let Some((_, entry)) = hit {
                    if entry.at < HEADER.widen_to::<u64>() || entry.at.checked_add(u64::from(entry.len)).map_or(true, |end| end > index_at) {
                        return Err(StoreError::Layout { segment, what: "a local source's record is outside the payload area", at: entry.at });
                    }
                    if entry.tag != key.tag {
                        // A read of kind `key.tag` met another kind's record (rule 21).
                        return Err(StoreError::TwoValues(TwoValues { key: key.key, tag: key.tag, len: None, held_tag: entry.tag, held_len: u64::from(entry.len), held: Holder::Committed, differs_at: None }));
                    }
                    *slot = Some(Located { segment: reference, at: entry.at, len: entry.len });
                }
            }
        }
        Ok(())
    }

    fn fetch_into(&mut self, segment: &SegmentRef, range: Range<u64>, out: &mut [u8]) -> Result<(), StoreError> {
        let wanted = range.end.saturating_sub(range.start);
        if range.start > range.end || range.end > segment.size() || out.len().widen_to::<u64>() != wanted {
            return Err(StoreError::Fetched { segment: segment.digest(), len: out.len().widen_to::<u64>(), wanted });
        }
        self.read_at(&segment.digest().0, range.start, out)
    }

    fn statement(&mut self, segment: &SegmentRef) -> Result<Statement, StoreError> {
        use std::io::Read as _;
        let stmt_path = self.path(&segment.digest().0, "statement");
        // Only one extra byte is needed to reject a trailing suffix.
        let mut bytes = Vec::with_capacity_in(Statement::LEN + 1, Global);
        std::fs::File::open(&stmt_path)
            .and_then(|file| file.take((Statement::LEN + 1).widen_to::<u64>()).read_to_end(&mut bytes))
            .map_err(|e| StoreError::Io {
                doing: "reading a local source's statement",
                file: StoreFile::Segment { id: format::segment_id(&segment.digest().0) },
                error: format!("{}: {e}", stmt_path.display()),
            })?;
        Statement::decode(&bytes).map_err(|why| StoreError::Wire { what: "a local source's statement", why })
    }
}

/// Reset-safe identity of the committed `head` file on disk: combines the head slot's full
/// manifest coordinates (`generation`, `log`, `manifest_at`, `manifest_len`, `manifest_crc`) with
/// the path-resolved `(dev, ino)` from `Stat`, so a resident daemon detects external commits,
/// `blaze clean --store`, and wipe+recreate to the same generation number (even when an `io_uring`
/// driver retains a cached descriptor for the unlinked old `head` inode).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HeadIdentity {
    pub generation: u64,
    pub log: u64,
    pub manifest_at: u64,
    pub manifest_len: u32,
    pub manifest_crc: u32,
    pub dev: u64,
    pub ino: u64,
}

/// The plain store driven on the calling thread, what it keeps in the caller's `A`. The
/// effect queues stay blaze-core's process-heap vectors (`Driver::submit`, `Driver::poll`).
pub struct Driven<D: Driver, A: Allocator + Clone> {
    driver: D,
    root: PathBuf,
    core: Plain<A>,
    effects: Vec<Effect>,
    done: Vec<Completion>,
    /// Completions of the driver's own effects, by tag.
    own: Vec<Completion>,
    /// Each mapped segment opened once more for `pread` ([`Driven::get_into`]), native only.
    files: BTreeMap<FileName, std::fs::File>,
    /// Index watermark into `Plain::maps` for `O(delta)` `open_files()` scans.
    opened_maps: usize,
    /// Commits whose targeted commit-root mapping did not settle within its bounded rounds and so
    /// mapped every segment ([`Driven::unsettled_root_maps`]).
    unsettled_root_maps: u32,
    /// The test's power cut ([`Driven::cut`]).
    #[cfg(test)]
    cut: Option<Cut>,
    /// Test-only knob to suppress automatic tiered merging on commit when a test intentionally
    /// constructs many unmerged segments (e.g. `sidecar_tests` exercising 120-segment skipping).
    #[cfg(test)]
    auto_merge: bool,
}

/// Where a test's power cut falls ([`Driven::cut`]): every run from then on stops, as if the
/// process and the machine went down there.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Cut {
    /// After this many more completions.
    After(u32),
    /// At the first completion after a run's flip landed: between the flip and what its
    /// commit asks after it (a late sync), a window a drawn count almost never hits.
    AtFlip,
}

fn open_for_pread(root: &Path, files: &mut BTreeMap<FileName, std::fs::File>, id: u64, file: &FileName) -> Result<(), StoreError> {
    if !files.contains_key(file) {
        let path = root.join(file.as_str());
        let opened = std::fs::File::open(&path).map_err(|e| StoreError::Io {
            doing: "opening a mapped segment for pread",
            file: StoreFile::Segment { id },
            error: format!("{}: {e}", path.display()),
        })?;
        files.insert(file.share(), opened);
    }
    Ok(())
}

impl<A: Allocator + Clone> Driven<Native, A> {
    /// The plain store in `root/plain`, made if missing, on the native driver over `root`. It
    /// reads and writes the namespaces `settings` name ([`Settings::reads`],
    /// [`Settings::writes`]): everything [`Namespace::LOCAL`] by default. What it keeps is in
    /// `alloc`, the caller's.
    pub fn open(root: &Path, settings: &Settings, alloc: A) -> Result<Driven<Native, A>, StoreError> {
        Driven::open_with_par(root, settings, alloc, &Serial)
    }

    /// Parallel twin of [`Driven::open`]: verifies large earlier-boot segments through `par`.
    pub fn open_with_par<P: Par>(root: &Path, settings: &Settings, alloc: A, par: &P) -> Result<Driven<Native, A>, StoreError> {
        let dir = FileName::new("plain").ok_or(StoreError::Other { what: "invalid plain store directory name" })?;
        let at = root.join(dir.as_str());
        std::fs::create_dir_all(&at).map_err(|e| StoreError::Io {
            doing: "creating the plain store's directory",
            file: StoreFile::Directory,
            error: format!("{}: {e}", at.display()),
        })?;
        exclude_from_backup(&at)?;
        let driver = blaze_core::native(root, 2).map_err(|e| os("making the native driver", "the store's root", &e))?;
        let nonce = nonce();
        let spelled = root.as_os_str().as_encoded_bytes();
        let mut machine = PlainConfig::empty_machine(alloc.clone());
        machine.insert(spelled);
        let cfg = PlainConfig {
            dir,
            tags: STORE_TAGS,
            cap_bytes: settings.cap_bytes(),
            // No boot id on this OS: every open checks every segment, never none. A boot id
            // that could not be read is the open's error (`boot`).
            boot: boot()?.unwrap_or(nonce),
            nonce,
            durable: settings.durable,
            // The store's own root, in the spelling it was opened by; the caller adds the
            // checkout's and the home's ([`Driven::machine`]).
            machine,
            writes: settings.writes(alloc.clone()),
            reads: settings.reads(alloc.clone()),
            // The keyed handle's callers root nothing of their own.
            liveness: Liveness::Everything,
            lock_step: crate::plain::LockStep::Backoff,
        };
        let mut it = Driven::with_par(driver, root, cfg, alloc, par)?;
        it.set_pid(process::id());
        it.set_staged_owner_check(&OsPidCheck);
        it.open_files()?;
        Ok(it)
    }

    /// The record under `key` read into `out` by one `pread` of its proved segment (no mapping
    /// is touched, nothing is checked); its tag, or `None` when no namespace read holds it.
    pub fn get_into(&mut self, key: &Key, out: &mut Vec<u8>) -> Result<Option<Tag>, StoreError> {
        let Some(found) = self.get(key)? else { return Ok(None) };
        let Some(placed) = self.core.placed(found) else {
            // Put and not yet committed: in memory.
            let got = self.core.got(found);
            out.clear();
            out.extend_from_slice(got.bytes);
            return Ok(Some(got.tag));
        };
        // A segment mapped at this probe is opened for pread now, once.
        self.open_files()?;
        let seg_id = format::segment_id(&placed.segment);
        // A staged mapping can be renamed after open_files passed it.
        open_for_pread(&self.root, &mut self.files, seg_id, &placed.file)?;
        let file = self.files.get(&placed.file).ok_or(StoreError::Unfinished { what: "opening a mapped segment for pread" })?;
        let len = placed.len.widen_to::<usize>();
        out.try_reserve_exact(len.saturating_sub(out.len())).map_err(|e| StoreError::Io {
            doing: "allocating a record for pread",
            file: StoreFile::Segment { id: seg_id },
            error: format!("{len} bytes: {e}"),
        })?;
        out.resize(len, 0);
        file_read_exact_at(file, out, placed.at).map_err(|e| StoreError::Io {
            doing: "reading a proved record via pread",
            file: StoreFile::Segment { id: seg_id },
            error: format!("{} key {:x} at byte {} ({} bytes): {e}", placed.file.as_str(), placed.key.0, placed.at, placed.len),
        })?;
        Ok(Some(placed.tag))
    }

    fn open_files(&mut self) -> Result<(), StoreError> {
        let count = self.core.mapped_count();
        for at in self.opened_maps..count {
            let (seg_id, file) = self.core.mapped_segment_file(at).ok_or(StoreError::Unfinished {
                what: "locating a mapped segment for pread",
            })?;
            open_for_pread(&self.root, &mut self.files, seg_id, file)?;
            self.opened_maps = at + 1;
        }
        Ok(())
    }

    /// [`Driven::commit_with`], then the new segments opened for `pread`.
    pub fn commit(&mut self, batches: &[&Batch]) -> Result<Committed<A>, StoreError> {
        self.commit_par(batches, &Serial)
    }

    /// Parallel twin of [`Driven::commit`]: runs `TwoValues` verification, BLAKE3 segment sealing,
    /// and Ribbon construction through `par`, then opens the new segments for `pread`.
    pub fn commit_par<P: Par>(&mut self, batches: &[&Batch], par: &P) -> Result<Committed<A>, StoreError> {
        let committed = self.commit_with_par(batches, par)?;
        self.open_files()?;
        Ok(committed)
    }
}

fn fetch_segments(found: &[Option<Located>]) -> Result<BTreeMap<SegmentId, SegmentRef>, StoreError> {
    let mut segments = BTreeMap::new();
    for it in found.iter().flatten() {
        let segment = it.segment.digest();
        if let Some(previous) = segments.insert(segment, it.segment) {
            if previous != it.segment {
                return Err(StoreError::Layout {
                    segment, what: "conflicting fetched layouts for one segment digest", at: it.segment.index_at(),
                });
            }
        }
    }
    Ok(segments)
}

impl<D: Driver, A: Allocator + Clone> Driven<D, A> {
    // All seven requests must route to `own`, even when a caller relocates
    // Plain's TAGS-wide range over part of the default driver range.
    fn driver_tags(&self) -> u64 {
        if self.core.owns(EffectTag(OWN_TAGS)) || self.core.owns(EffectTag(OWN_TAGS + 6)) {
            0
        } else {
            OWN_TAGS
        }
    }

    /// The store `cfg` names, opened on `driver` (whose root is `root`), what it keeps in
    /// `alloc`.
    pub fn with(driver: D, root: &Path, cfg: PlainConfig<A>, alloc: A) -> Result<Driven<D, A>, StoreError> {
        Driven::with_par(driver, root, cfg, alloc, &Serial)
    }

    /// Parallel twin of [`Driven::with`]: verifies large earlier-boot segments through `par`.
    pub fn with_par<P: Par>(driver: D, root: &Path, cfg: PlainConfig<A>, alloc: A, par: &P) -> Result<Driven<D, A>, StoreError> {
        Driven::with_core_par(driver, root, Plain::new(cfg, alloc), par)
    }

    /// Marks `dir` excluded from Time Machine (`com.apple.metadata:com_apple_backup_excludeItem`)
    /// and Spotlight (`.metadata_never_index`) on macOS. Read-only and zero-write once already
    /// set; a no-op on other targets.
    pub fn exclude_from_backup(dir: &Path) -> Result<(), StoreError> {
        exclude_from_backup(dir)
    }

    /// [`Driven::with`], its store opened with `plant`.
    #[cfg(test)]
    pub(crate) fn planted(driver: D, root: &Path, cfg: PlainConfig<A>, alloc: A, plant: super::core::Plant) -> Result<Driven<D, A>, StoreError> {
        let mut it = Driven::bare(driver, root, Plain::planted(cfg, alloc, plant));
        it.core.open(&mut it.effects);
        it.opened_par(&Serial)
    }

    /// A power cut where `at` says (`None`: none).
    #[cfg(test)]
    pub(crate) fn cut(&mut self, at: Option<Cut>) {
        self.cut = at;
    }

    /// Suppresses automatic tiered merging on commit for tests that deliberately construct many
    /// unmerged segments to measure multi-segment probing and Ribbon rejection.
    #[cfg(test)]
    pub(crate) fn disable_auto_merge(&mut self) {
        self.auto_merge = false;
    }

    fn bare(driver: D, root: &Path, mut core: Plain<A>) -> Driven<D, A> {
        core.set_stream_commits(true);
        Driven {
            driver,
            root: root.to_owned(),
            core,
            effects: Vec::new_in(Global),
            done: Vec::new_in(Global),
            own: Vec::new_in(Global),
            files: BTreeMap::new(),
            opened_maps: 0,
            unsettled_root_maps: 0,
            #[cfg(test)]
            cut: None,
            #[cfg(test)]
            auto_merge: true,
        }
    }

    fn with_core_par<P: Par>(driver: D, root: &Path, core: Plain<A>, par: &P) -> Result<Driven<D, A>, StoreError> {
        let mut it = Driven::bare(driver, root, core);
        it.core.open(&mut it.effects);
        it.opened_par(par)
    }

    /// The open (asked already) run to its end and its report handed.
    fn opened_par<P: Par>(mut self, par: &P) -> Result<Driven<D, A>, StoreError> {
        use core::sync::atomic::{AtomicU32, Ordering::Relaxed};
        // Several opens can share the process's PID and nonce. Reserve once
        // per driver before submitting the initial read and map requests.
        static NEXT_OWNER: blaze_own::CachePadded<AtomicU32> = blaze_own::CachePadded::new(AtomicU32::new(0));
        let Ok(previous) = NEXT_OWNER.fetch_update(Relaxed, Relaxed, |n| n.checked_add(1)) else {
            return Err(StoreError::Other { what: "private segment owner space exhausted" });
        };
        self.core.set_stage_owner(previous + 1)?;
        let it = &mut self;
        it.run_par("opening the plain store", par)?;
        if !it.core.ready() {
            // Its driver went idle first.
            return Err(StoreError::Unfinished { what: "an open" });
        }
        if !it.core.named_rows().is_empty() {
            it.load_extent_directory(0)?;
        }
        // Hand the report only after all fallible opening requests have finished.
        it.hand_losses(0);
        it.unroot_holed_par(par)?;
        Ok(self)
    }

    /// D200: before any reader sees the store, every root that reaches a record a power cut
    /// took is dropped, by one flip, so a reader finds a root whole or no root, never a root
    /// with a hole (a lost record is rebuilt as on a first run).
    ///
    /// When: only when this open can have lost something a root reaches: the generation names
    /// a root ([`Plain::names_a_root`]) and an earlier boot's unsealed tail (from the rows, [`Plain::earlier_tail`]), or the open
    /// reported losses (a mark an earlier open left: its unrooting flip did not land). Then
    /// every row is mapped and the tail checked whole (the check its first probe would make
    /// this boot anyway), and only if something is lost are the roots walked
    /// ([`Plain::holed_roots`]: a find for each root, index and named key).
    ///
    /// Crash-safe and idempotent: the unrooting is one flip, which also clears the marks of
    /// the losses this open reported ([`Plain::handed`]), so a kill before it lands leaves the
    /// roots and the marks both, and the next open, seeing the marks, walks and drops again; a
    /// kill after leaves no root and no mark. Never half a root: a root is one manifest row.
    fn unroot_holed_par<P: Par>(&mut self, par: &P) -> Result<(), StoreError> {
        if !self.core.names_a_root() || (!self.core.earlier_tail() && self.core.report().lost.is_empty()) {
            return Ok(());
        }
        self.map_all_par_for_maintenance(par)?;
        if self.core.report().lost.is_empty() || self.core.keeps_holed_root() {
            return Ok(());
        }
        let holed = self.core.holed_roots();
        if holed.is_empty() {
            return Ok(());
        }
        for name in holed.iter() {
            blaze_trace::warn!(target: "blaze_cas::plain", root = %name, "a root reached a record lost in a power cut: dropped before any reader saw it (D200); what it named is made again as on a first run");
            self.core.unroot(name);
        }
        self.commit_with_par(&[], par)?;
        Ok(())
    }

    /// One flip that clears the "lost, not yet reported" marks of the losses this open
    /// reported, for a process that makes no commit or compaction of its own (whose flip
    /// would clear them at no cost): `false` when there were none.
    pub fn acknowledge(&mut self) -> Result<bool, StoreError> {
        if !self.core.acknowledge(&mut self.effects) {
            return Ok(false);
        }
        self.run("clearing the marks of reported losses")?;
        Ok(true)
    }

    /// Runs until nothing is in flight, the store's completions to it, the driver's own kept.
    fn run(&mut self, what: &'static str) -> Result<(), StoreError> {
        self.run_with_par(what, &[], &[], &Serial)
    }

    fn run_par<P: Par>(&mut self, what: &'static str, par: &P) -> Result<(), StoreError> {
        self.run_with_par(what, &[], &[], par)
    }

    fn run_with_par<P: Par>(&mut self, what: &'static str, batches: &[&Batch], records: &[LentRecord<'_>], par: &P) -> Result<(), StoreError> {
        let _span = blaze_trace::info_span!("plain.wait", what).entered();
        let mut since = self.driver.now();
        #[cfg(test)]
        let flipped_from = self.core.generation();
        loop {
            self.driver.submit(&mut self.effects);
            if self.driver.in_flight() == 0 {
                break;
            }
            let stall = Deadline::after(since, STALL);
            let got = self.driver.poll(&mut self.done, stall);
            if got == 0 && stall.passed(self.driver.now()) {
                // Effects in flight and no completion for [`STALL`].
                return Err(StoreError::Stalled { waited_for: what });
            }
            if got > 0 {
                let wall = self.driver.wall_ns();
                for completion in self.done.drain(..) {
                    #[cfg(test)]
                    {
                        let now = match &mut self.cut {
                            Some(Cut::After(0)) => true,
                            Some(Cut::After(left)) => {
                                *left -= 1;
                                false
                            }
                            Some(Cut::AtFlip) => self.core.generation() != flipped_from,
                            None => false,
                        };
                        if now {
                            // The power cut: this completion and the rest, of every run, reach nothing.
                            self.cut = Some(Cut::After(0));
                            return Err(StoreError::Unfinished { what: "a run the test's power cut stopped" });
                        }
                    }
                    if self.core.owns(completion.tag) {
                        self.core.complete_with_par(completion, wall, batches, records, par, &mut self.effects);
                    } else {
                        self.own.push(completion);
                    }
                }
                // Refresh AFTER processing completions so CPU work inside `Plain::complete`
                // (e.g. compaction planning/copying on huge stores) never causes the next newly
                // submitted I/O to start with an already-expired stall deadline.
                since = self.driver.now();
            }
        }
        match self.core.broken() {
            Some(why) => Err(why.clone()),
            None => {
                if let Some(from) = self.core.extent_reload.take() {
                    self.load_extent_directory(from)?;
                }
                Ok(())
            }
        }
    }

    fn load_extent_directory(&mut self, from: usize) -> Result<(), StoreError> {
        let file = self.core.extent_file();
        // This file is optional. Just like ribbon, a missing or torn index
        // leaves the canonical verified BLPS lookup available.
        let doing = "opening the extent directory";
        match self.extent_effect(doing, |tag| {
            Effect::Map { file: file.share(), extent: blaze_core::Extent::Whole, tag }
        })? {
            Done::Mapped(map) => self.core.restore_extents(map.bytes(), from),
            Done::Failed(error) => {
                // A store that has never admitted an extent has no directory.
                blaze_trace::debug!(target: "blaze_cas::plain", file = %file, "extent directory unavailable, using BLPS indexes: {error}");
            }
            other => return Err(extent_write::extent_io(doing, &file, other)),
        }
        Ok(())
    }

    /// Lend the exact mapped payload. Only a missing or invalid hint takes
    /// the ordinary search path, which authenticates its result before reuse.
    pub fn get_extent(&mut self, key: Key) -> Result<Option<ExtentLend<'_>>, ExtentError> {
        use super::core::ExtentProbe;
        let before = self.core.probes().probes;
        let lost = self.core.report().lost.len();
        let (map, loc) = loop {
            match self.core.probe_extent(key, self.driver.wall_ns(), &mut self.effects)? {
                ExtentProbe::Map => self.run("mapping a store extent")?,
                ExtentProbe::Hit(map, loc) => {
                    self.core.count_get(before);
                    self.hand_losses(lost);
                    break (map, loc);
                }
                ExtentProbe::Search => {
                    self.hand_losses(lost);
                    let Some(found) = self.get(&key)? else { return Ok(None) };
                    let Some(hit) = self.core.recover_extent(found)? else { return Ok(None) };
                    break hit;
                }
            }
        };
        Ok(Some(self.core.try_mapped_at(map).ok_or(ExtentError::CorruptEnvelope)?.lend_extent(loc, self.core.generation())?))
    }

    pub fn core(&self) -> &Plain<A> {
        &self.core
    }

    pub(crate) fn core_mut(&mut self) -> &mut Plain<A> {
        &mut self.core
    }

    pub fn driver(&mut self) -> &mut D {
        &mut self.driver
    }

    /// The driver back, the store let go of (a test's simulation, crashed and opened again).
    pub fn into_driver(self) -> D {
        self.driver
    }

    pub fn report(&self) -> &Report {
        self.core.report()
    }

    /// [`Plain::sidecar_corrupt`]: the `ribbon` records whose validation failed, so their segments are
    /// probed instead.
    pub fn sidecar_corrupt(&self) -> u32 {
        self.core.sidecar_corrupt()
    }

    /// The record under `key` in the namespaces read, found by [`Plain::find`]: a segment
    /// mapped at the first probe that reaches it (at most one a step, each step run to its
    /// completion), an earlier boot's unsealed segment checked whole at its first hit. Read the
    /// bytes with [`Driven::got`]. `None`: absent. The command's main thread reads this way;
    /// pool tasks read through the handle after [`Driven::map_all`].
    pub fn get(&mut self, key: &Key) -> Result<Option<Found>, StoreError> {
        self.get_hinted(key, None)
    }

    /// [`Driven::get`] with an optional segment-generation locality hint (e.g. a manifest root's
    /// generation): probes already-mapped segments first, then the hinted generation's segment,
    /// then remaining segments in probe order with Ribbon filtering.
    pub fn get_hinted(&mut self, key: &Key, hint_gen: Option<u64>) -> Result<Option<Found>, StoreError> {
        let before = self.core.probes().probes;
        let lost = self.core.report().lost.len();
        self.core.set_probe_hint(hint_gen);
        // Bounded: each map is of a row not mapped before, and the generation names few.
        let result = loop {
            let now = self.driver.wall_ns();
            match self.core.find_read(key, now, &mut self.effects) {
                Ok(Probe::Hit(found)) => break Ok(Some(found)),
                Ok(Probe::Absent) => break Ok(None),
                Ok(Probe::Map) => {
                    if let Err(err) = self.run("mapping a segment at its first probe") {
                        break Err(err);
                    }
                }
                Err(err) => break Err(err),
            }
        };
        self.core.set_probe_hint(None);
        let found = result?;
        self.core.count_get(before);
        self.hand_losses(lost);
        Ok(found)
    }

    /// Opens root `name` with its manifest generation as a probe hint and counts a hit
    /// toward S3-FIFO at the next commit.
    pub fn get_root(&mut self, name: &str) -> Result<Option<Found>, StoreError> {
        let Some((key, generation)) = self.core.root_target(name) else {
            return Ok(None);
        };
        let found = self.get_hinted(&key, Some(generation))?;
        if found.is_some() {
            self.core.note_root_hit(name, key);
        }
        Ok(found)
    }

    /// The NEWEST record under `key` in [`Namespace::LOCAL`] ([`Plain::find_newest`]): what a
    /// pointer is read by. Mapped as [`Driven::get`] maps; read the bytes with [`Driven::got`].
    pub fn newest(&mut self, key: &Key) -> Result<Option<Found>, StoreError> {
        let before = self.core.probes().probes;
        let lost = self.core.report().lost.len();
        // Bounded: each map is of a row not mapped before, and the generation names few.
        let found = loop {
            let now = self.driver.wall_ns();
            match self.core.find_newest(Namespace::LOCAL, key, now, &mut self.effects)? {
                Probe::Hit(found) => break Some(found),
                Probe::Absent => break None,
                Probe::Map => self.run("mapping a segment at a pointer's first probe")?,
            }
        };
        self.core.count_get(before);
        self.hand_losses(lost);
        Ok(found)
    }

    /// The bytes of what [`Driven::get`] found, in place, borrowed from the store.
    pub fn got(&self, found: Found) -> Got<'_> {
        self.core.got(found)
    }

    pub fn has(&mut self, key: &Key) -> Result<bool, StoreError> {
        Ok(self.get(key)?.is_some())
    }

    /// Every row mapped and every parked row checked: whole from now on
    /// ([`Plain::map_all_for_maintenance`]). Restricted to explicit maintenance, scrub, GC, and
    /// whole-store audit paths so no CLI/JIT boot path can accidentally scan 33 GiB on launch
    /// (Rule 16, Rule 54).
    pub fn map_all_for_maintenance(&mut self) -> Result<(), StoreError> {
        self.map_all_par_for_maintenance(&Serial)
    }

    /// Parallel twin of [`Driven::map_all_for_maintenance`]: verifies large earlier-boot segments through `par`.
    pub fn map_all_par_for_maintenance<P: Par>(&mut self, par: &P) -> Result<(), StoreError> {
        if self.core.whole() && self.core.broken().is_none() && self.core.ready() {
            return Ok(());
        }
        let lost = self.core.report().lost.len();
        let now = self.driver.wall_ns();
        if !self.core.map_all_par_for_maintenance(now, par, &mut self.effects)? {
            return Ok(());
        }
        if !self.effects.is_empty() {
            self.run_par("mapping every segment named", par)?;
        }
        if !self.core.whole() {
            return Err(StoreError::Unfinished { what: "mapping every segment named" });
        }
        self.hand_losses(lost);
        Ok(())
    }

    /// Log and hand the losses discovered by this open, probe or mapping pass.
    fn hand_losses(&mut self, from: usize) {
        let lost = &self.core.report().lost;
        if lost.len() <= from {
            return;
        }
        for lost in lost.iter().skip(from) {
            blaze_trace::warn!(target: "blaze_cas::plain", file = %lost.file, records = ?lost.records, "lost in a power cut: {}", lost.why);
        }
        self.core.handed();
    }

    /// `(segments mapped, segments named)`: `--stats` "segments mapped N of M named".
    pub fn mapped_of_named(&self) -> (u32, u32) {
        self.core.mapped_of_named()
    }

    /// What the gets probed: `--stats` "probes per get (mean, most)".
    pub fn probes(&self) -> Probes {
        self.core.probes()
    }

    /// The explicit scrub ([`Plain::scrub`]): every record's CRC-32C against its bytes now,
    /// over a whole store.
    pub fn scrub(&mut self) -> Result<Vec<Corrupt, A>, StoreError> {
        self.map_all_for_maintenance()?;
        Ok(self.core.scrub())
    }

    pub fn put(&mut self, key: Key, namespace: Namespace, tag: Tag, value: &[u8]) -> Result<Put, PutError> {
        self.core.put(key, namespace, tag, value)
    }

    pub fn root(&mut self, name: &str, keys: &[Key]) -> Result<Key, StoreError> {
        self.root_names_held(name, keys, &|_| false)?;
        self.core.root(name, keys)
    }

    /// D200's set-time guard, the one home of it: every key a root record names directly is
    /// `own` (put by the caller and not yet handed to this store: a `Lent`'s arena) or found
    /// as [`Driven::get`] finds (put uncommitted here, or committed in a namespace read; a row
    /// mapped at its first probe), else [`StoreError::RootNamesUnheld`] naming the root and
    /// the first such key. A name no one put is a writer's bug, refused here on every boot;
    /// what a power cut lost is the open's ([`Driven::unroot_holed`]).
    ///
    /// Cost, per key: `own` (a `Lent`'s hash lookup), then this store's held batches (a
    /// `BTreeMap` lookup per namespace), then the rows in probe order (a binary search of each
    /// row's sorted entries, until a hit). An indexed root names its indexes alone here; what an
    /// index holds is not looked for. Counted in [`super::PutPath::root_probes`].
    pub(crate) fn root_names_held(&mut self, name: &str, keys: &[Key], own: &dyn Fn(&Key) -> bool) -> Result<(), StoreError> {
        // Bounded before any probe: the bound the root's own setting refuses past
        // (`ROOT_KEYS_MOST` direct records, `ROOT_INDEXES_MOST` indexes: equal).
        if keys.len() > super::core::ROOT_KEYS_MOST {
            return Err(StoreError::IndexOver { keys: keys.len().widen_to::<u64>(), most: super::core::ROOT_KEYS_MOST.widen_to::<u64>() });
        }
        self.core.count_root_probes(keys.len().widen_to::<u64>());
        for key in keys {
            if own(key) || self.get(key)?.is_some() {
                continue;
            }
            return Err(StoreError::RootNamesUnheld { root: name.to_owned(), key: key.0 });
        }
        Ok(())
    }

    /// [`Driven::root_for`], with `own` the caller's puts not yet handed here
    /// ([`Driven::root_names_held`]).
    pub(crate) fn root_for_owned(&mut self, name: &str, keys: &[Key], life_ns: u64, own: &dyn Fn(&Key) -> bool) -> Result<Key, StoreError> {
        self.root_names_held(name, keys, own)?;
        self.core.root_for(name, keys, life_ns)
    }

    /// [`Driven::root_through`], with `own` the caller's puts not yet handed here.
    pub(crate) fn root_through_owned(&mut self, name: &str, indexes: &[Key], life_ns: u64, own: &dyn Fn(&Key) -> bool) -> Result<Key, StoreError> {
        self.root_names_held(name, indexes, own)?;
        self.core.root_through(name, indexes, life_ns)
    }

    /// Monotonic union twin of [`Driven::root_through_owned`]: validates all indexes are held,
    /// then queues an atomic union-merge update so concurrent writers updating `name` never drop
    /// each other's indexes under the flip lock.
    pub(crate) fn root_through_union_owned(
        &mut self,
        name: &str,
        union: super::core::IndexedRootUnion<'_>,
        life_ns: u64,
        own: &dyn Fn(&Key) -> bool,
    ) -> Result<Key, StoreError> {
        self.root_names_held(name, union.indexes, own)?;
        self.root_names_held(name, union.added, own)?;
        self.core.root_through_union(name, union, life_ns)
    }

    pub fn unroot(&mut self, name: &str) {
        self.core.unroot(name)
    }

    /// Writes the store's puts and `batches` as one segment for each namespace that holds
    /// records, and flips to a generation naming them, driven until done.
    pub fn commit_with(&mut self, batches: &[&Batch]) -> Result<Committed<A>, StoreError> {
        self.commit_records_par(batches, &[], &Serial)
    }

    /// Parallel twin of [`Driven::commit_with`]: runs `TwoValues` verification, BLAKE3 segment
    /// sealing, Ribbon construction, and targeted prior-boot segment checks through `par`.
    pub fn commit_with_par<P: Par>(&mut self, batches: &[&Batch], par: &P) -> Result<Committed<A>, StoreError> {
        self.commit_records_par(batches, &[], par)
    }

    /// Maps and verifies ONLY the unmapped/parked local segments whose Ribbon filter matches at
    /// least one key being committed in `batches`, `records`, or `self.core.held` (plus any
    /// segment lacking a valid Ribbon filter), leaving non-matching prior-boot segments unmapped
    /// and unhashed during foreground commits ([`Plain::map_for_commit_par`]).
    fn map_for_commit_par<P: Par>(&mut self, batches: &[&Batch], records: &[LentRecord<'_>], par: &P) -> Result<(), StoreError> {
        if self.core.whole() && self.core.broken().is_none() && self.core.ready() {
            return Ok(());
        }
        let lost = self.core.report().lost.len();
        let now = self.driver.wall_ns();
        if self.core.map_for_commit_par(batches, records, now, par, &mut self.effects)? && !self.effects.is_empty() {
            self.run_par("mapping commit-matching segments", par)?;
        }
        self.hand_losses(lost);
        Ok(())
    }

    /// Maps ONLY the segments whose Ribbon filter matches pending `Liveness::Reached` root
    /// edits in [`Plain::reused_par`], resolving `other_roots` via per-root Ribbon filters in
    /// `O(matching segments)`.
    fn map_for_commit_roots_par<P: Par>(&mut self, par: &P) -> Result<(), StoreError> {
        if self.core.whole() && self.core.broken().is_none() && self.core.ready() {
            return Ok(());
        }
        // Bounded to `COMMIT_ROOT_MAP_ROUNDS` (6) targeted rounds (edited+prior roots ->
        // changed+replaced indexes -> leaf keys -> Ribbon-matching other_roots -> bounded
        // matching other_roots indexes -> final Ready check).
        let rounds = Plain::<A>::COMMIT_ROOT_MAP_ROUNDS;
        for _ in 0..rounds {
            let lost = self.core.report().lost.len();
            let now = self.driver.wall_ns();
            match self.core.map_for_commit_roots_par(now, par, &mut self.effects)? {
                CommitRootMap::Ready => {
                    self.hand_losses(lost);
                    return Ok(());
                }
                CommitRootMap::Mapped => {
                    if !self.effects.is_empty() {
                        self.run_par("mapping commit-root segments", par)?;
                    }
                    self.hand_losses(lost);
                }
                CommitRootMap::NeedAll => {
                    self.hand_losses(lost);
                    self.map_all_par_for_maintenance(par)?;
                    return Ok(());
                }
            }
        }
        // Not settled within bounded targeted rounds: fall back to whole map, counted and traced.
        self.unsettled_root_maps = self.unsettled_root_maps.saturating_add(1);
        let _span = blaze_trace::info_span!("plain.commit_roots_unsettled", rounds = rounds).entered();
        self.map_all_par_for_maintenance(par)
    }

    /// How many commits' targeted commit-root mapping did not settle within its bounded rounds, so
    /// that the commit mapped every segment (slower; the result is the same).
    pub fn unsettled_root_maps(&self) -> u32 {
        self.unsettled_root_maps
    }

    /// [`Driven::commit_with`] with records borrowed from private chunks or shared arena slabs.
    /// The driver keeps lending them to [`Plain::commit_records`] and its write completions.
    pub fn commit_records(&mut self, batches: &[&Batch], records: &[LentRecord<'_>]) -> Result<Committed<A>, StoreError> {
        self.commit_records_par(batches, records, &Serial)
    }

    /// Parallel twin of [`Driven::commit_records`]: runs `TwoValues` verification, BLAKE3 segment
    /// sealing, Ribbon construction, and targeted prior-boot segment verification through `par`.
    pub fn commit_records_par<P: Par>(&mut self, batches: &[&Batch], records: &[LentRecord<'_>], par: &P) -> Result<Committed<A>, StoreError> {
        self.commit_scoped_par(CommitScope::All, batches, records, par)
    }

    /// Writes and maps the payloads in command-private segments for a later durable commit.
    pub fn stage_payloads_par<P: Par>(&mut self, batches: &[&Batch], records: &[LentRecord<'_>], par: &P) -> Result<Committed<A>, StoreError> {
        self.commit_scoped_par(CommitScope::StagePayloads, batches, records, par)
    }

    pub(super) fn commit_scoped_par<P: Par>(&mut self, scope: CommitScope, batches: &[&Batch], records: &[LentRecord<'_>], par: &P) -> Result<Committed<A>, StoreError> {
        // Strict foreground vs background boundary: foreground commits uphold an O(new bytes)
        // complexity invariant — writing ONLY this run's delta segment + manifest flip with zero
        // synchronous tier merging (`merged_bytes == 0`) and Ribbon-filtered segment mapping only.
        // All tier compaction runs exclusively in detached `blaze gc --background` or explicit
        // `compact*` / `fold_tiered_slice*` calls.
        let writing = self.core.holds_uncommitted() || batches.iter().any(|it| !it.is_empty()) || !records.is_empty();
        #[cfg(test)]
        let mut auto_folded = false;
        if self.core.needs_whole_for_commit() {
            self.map_all_par_for_maintenance(par)?;
        }
        if writing {
            #[cfg(test)]
            if scope == CommitScope::All && self.auto_merge && !self.core.slice_parked() && self.core.planted_foreground_tier_merge() {
                self.map_all_par_for_maintenance(par)?;
                let now = self.driver.wall_ns();
                if self.core.fold_tiered_slice(now, &mut self.effects)? {
                    self.run_par("auto-merging tiers on commit", par)?;
                }
                auto_folded = self.core.slice_parked();
            } else {
                self.map_for_commit_par(batches, records, par)?;
            }
            #[cfg(not(test))]
            self.map_for_commit_par(batches, records, par)?;
        }
        if scope == CommitScope::All && !self.core.whole() {
            self.map_for_commit_roots_par(par)?;
        }
        let now = self.driver.wall_ns();
        self.core.commit_scoped_par(scope, batches, records, now, par, &mut self.effects)?;
        // Stamp write start after pre-write CPU/mmap work (`lay_out_plan_par`, `reused_par`) and
        // right before submitting the first segment file effects to the driver.
        self.core.stamp_commit_write_start(self.driver.wall_ns());
        self.run_with_par("committing", batches, records, par)?;
        #[cfg(test)]
        if auto_folded {
            drop(self.core.take_sliced());
        }
        match self.core.take_committed() {
            Some(outcome) => outcome,
            None => Err(StoreError::Unfinished { what: "a commit" }),
        }
    }

    /// Up to `slices` compaction slices until one says there is no more: a pruning or sweeping
    /// slice bounded by [`super::SLICE_BYTES`], a tiered merge by the amortisation (module doc). Lowers the calling thread first ([`lower_this_thread`]): call it after
    /// the command has answered, or from a background helper, never before a build's first read.
    pub fn compact(&mut self, slices: u32) -> Result<Vec<Sliced, A>, StoreError> {
        self.compact_par(slices, &Serial)
    }

    /// Parallel twin of [`Driven::compact`]: hashes streamed merged segments and verifies parked
    /// segments through `par` at lowered thread priority.
    pub fn compact_par<P: Par>(&mut self, slices: u32, par: &P) -> Result<Vec<Sliced, A>, StoreError> {
        lower_this_thread()?;
        self.compact_foreground_par(slices, par)
    }

    /// [`Driven::compact`] at the calling thread's current priority (no [`lower_this_thread`]):
    /// for foreground `blaze gc` or a caller that already manages thread QoS itself.
    pub fn compact_foreground(&mut self, slices: u32) -> Result<Vec<Sliced, A>, StoreError> {
        self.compact_foreground_par(slices, &Serial)
    }

    /// Parallel twin of [`Driven::compact_foreground`]: runs compaction streaming BLAKE3 hashing
    /// and parked-segment verification through `par`.
    pub fn compact_foreground_par<P: Par>(&mut self, slices: u32, par: &P) -> Result<Vec<Sliced, A>, StoreError> {
        let mut out = Vec::new_in(self.core.alloc().clone());
        for _ in 0..slices {
            let lost = self.core.report().lost.len();
            if !self.core.compact(&mut self.effects) {
                return Err(StoreError::Busy { phase: self.core.what() });
            }
            self.run_par("compacting", par)?;
            self.hand_losses(lost);
            let sliced = self.core.take_sliced().ok_or(StoreError::Unfinished { what: "a compaction slice" })?;
            out.push(sliced);
            if !sliced.more || sliced.aborted || (sliced.segments == 0 && sliced.evicted_roots == 0 && sliced.removed == 0 && sliced.orphans == 0) {
                break;
            }
        }
        Ok(out)
    }

    /// Explicitly runs one lossless tiered-merge slice ([`Plain::fold_tiered_slice`]) through
    /// `par` and parks it for the next commit's flip. Foreground commits never invoke this
    /// synchronously; it runs strictly via explicit maintenance or background GC.
    pub fn fold_tiered_slice_par<P: Par>(&mut self, par: &P) -> Result<bool, StoreError> {
        self.map_all_par_for_maintenance(par)?;
        let now = self.driver.wall_ns();
        let lost = self.core.report().lost.len();
        if self.core.fold_tiered_slice(now, &mut self.effects)? {
            self.run_par("folding tiered slice", par)?;
        }
        self.hand_losses(lost);
        Ok(self.core.slice_parked())
    }

    /// Serial twin of [`Driven::fold_tiered_slice_par`].
    pub fn fold_tiered_slice(&mut self) -> Result<bool, StoreError> {
        self.fold_tiered_slice_par(&Serial)
    }

    /// Read-only inspection of what a GC pass would reclaim now ([`Plain::plan_gc`]).
    pub fn plan_gc(&mut self) -> Result<GcPlan, StoreError> {
        let now = self.driver.wall_ns();
        let lost = self.core.report().lost.len();
        while self.core.map_compact_reach(now, true, &mut self.effects)? {
            self.run("mapping GC reachability candidates")?;
        }
        self.hand_losses(lost);
        self.core.plan_gc(now)
    }

    /// Whether total committed segment bytes exceed the high watermark of a finite budget.
    pub fn over_budget(&self) -> bool {
        self.core.over_budget()
    }

    /// Total committed segment bytes.
    pub fn total_bytes(&self) -> u64 {
        self.core.bytes()
    }

    /// Configured store byte budget (`u64::MAX` = unlimited).
    pub fn cap_bytes(&self) -> u64 {
        self.core.cap_bytes()
    }

    /// Overrides the store byte budget for this open handle (e.g. `blaze gc --max-gb`).
    pub fn set_cap(&mut self, cap_bytes: u64) {
        self.core.set_cap(cap_bytes);
    }

    /// Sets the lifetime stream for records committed through this handle.
    pub fn set_temperature(&mut self, temperature: super::Temperature) {
        self.core.set_temperature(temperature);
    }

    /// After the answer: one cleanup slice written with no lock, for the next commit's flip to
    /// name ([`Plain::fold_slice`]), on a lowered thread. Whether one is parked; a slice that
    /// found nothing to do is [`Driven::take_sliced`]'s at once.
    pub fn fold_slice(&mut self) -> Result<bool, StoreError> {
        lower_this_thread()?;
        let lost = self.core.report().lost.len();
        if self.core.fold_slice(&mut self.effects)? {
            self.run("writing a cleanup slice")?;
            self.hand_losses(lost);
        }
        Ok(self.core.slice_parked())
    }

    /// The last slice's outcome, once: a folded one's after the commit that flipped it.
    pub fn take_sliced(&mut self) -> Option<Sliced> {
        self.core.take_sliced()
    }

    /// [`Plain::root_for`].
    pub fn root_for(&mut self, name: &str, keys: &[Key], life_ns: u64) -> Result<Key, StoreError> {
        self.root_for_owned(name, keys, life_ns, &|_| false)
    }

    /// [`Plain::index`].
    pub fn index(&mut self, keys: &[Key]) -> Result<Key, StoreError> {
        self.core.index(keys)
    }

    /// [`Plain::root_through`].
    pub fn root_through(&mut self, name: &str, indexes: &[Key], life_ns: u64) -> Result<Key, StoreError> {
        self.root_through_owned(name, indexes, life_ns, &|_| false)
    }

    /// [`Plain::hint_replaced_indexes`].
    pub fn hint_replaced_indexes(&mut self, indexes: &[Key]) {
        self.core.hint_replaced_indexes(indexes);
    }

    /// O(1) lease renewal for an already-live root `name` ([`Plain::renew_root`]): checks the
    /// manifest's root entry against the driver's wall clock without probing or hashing held keys.
    pub fn renew_root(&mut self, name: &str, life_ns: u64) -> Renewed {
        let now = self.driver.wall_ns();
        self.core.renew_root(name, life_ns, now)
    }

    /// O(1) lease renewal AND exact-key reliance for an already-live sibling root `name`
    /// ([`Plain::rely_root`]): restores this process's open-time key atomically under the flip
    /// lock if concurrent GC evicted it OR a concurrent writer replaced it with another key.
    pub fn rely_root(&mut self, name: &str, life_ns: u64) -> Renewed {
        let now = self.driver.wall_ns();
        self.core.rely_root(name, life_ns, now)
    }

    /// Whether any root edits or fresh-shortcut relied roots are currently staged for the next
    /// commit transaction ([`Plain::has_pending_roots`]).
    pub fn has_pending_roots(&self) -> bool {
        self.core.has_pending_roots()
    }

    /// O(segments + roots + retired) check of whether compaction or GC housekeeping is due at
    /// `now_ns` ([`Plain::needs_housekeeping`]).
    pub fn needs_housekeeping(&self, now_ns: u64) -> bool {
        self.core.needs_housekeeping(now_ns)
    }

    /// Whether detached `blaze gc --background` should be spawned at `now_ns`
    /// ([`Plain::needs_bg_gc`]): fires immediately on urgent triggers and batches routine
    /// unsealed-segment sealing past [`Plain::BG_GC_UNSEALED_SEGMENTS`] / [`Plain::BG_GC_UNSEALED_BYTES`].
    pub fn needs_bg_gc(&self, now_ns: u64) -> bool {
        self.core.needs_bg_gc(now_ns)
    }

    /// Whether any live local segment is unmapped, parked-unchecked, or unsealed
    /// ([`Plain::has_unmapped_or_unsealed_segments`]).
    pub fn has_unmapped_or_unsealed_segments(&self) -> bool {
        self.core.has_unmapped_or_unsealed_segments()
    }

    /// [`Plain::index_beside`].
    pub fn index_beside(&mut self, owner: Key, keys: &[Key]) -> Result<Key, StoreError> {
        self.core.index_beside(owner, keys)
    }

    /// [`Plain::index_beside_presorted`].
    pub fn index_beside_presorted(&mut self, owner_beside: Key, bytes: &[u8], crc: u32) -> Result<Key, StoreError> {
        self.core.index_beside_presorted(owner_beside, bytes, crc)
    }

    /// [`Plain::index_beside_presorted_batch_par`].
    pub fn index_beside_presorted_batch_par<P: Par>(&mut self, items: &[(Key, &[u8], u32)], par: &P) -> Result<(), StoreError> {
        self.core.index_beside_presorted_batch_par(items, par)
    }

    /// [`Plain::release_lease`].
    pub fn release_lease(&mut self) {
        self.core.release_lease()
    }

    /// [`Plain::rearm_lease`], refreshing `opened_ns` to the driver's current wall clock.
    pub fn rearm_lease(&mut self) {
        let now_ns = self.driver.wall_ns();
        self.core.rearm_lease(now_ns)
    }

    /// [`Plain::set_commit_durability`].
    pub fn set_commit_durability(&mut self, durability: CommitDurability) {
        self.core.set_commit_durability(durability)
    }

    /// [`Plain::set_pid`].
    pub fn set_pid(&mut self, pid: u32) {
        self.core.set_pid(pid)
    }

    pub(super) fn set_staged_owner_check(&mut self, check: &'static (dyn PidCheck + Sync)) {
        self.core.set_staged_owner_check(check);
    }

    /// [`Plain::set_external_reader_since`].
    pub fn set_external_reader_since(&mut self, since_ns: Option<u64>, scanned_ns: u64) {
        self.core.set_external_reader_since(since_ns, scanned_ns);
    }

    /// [`Plain::set_session_pinned`].
    pub fn set_session_pinned(&mut self, pinned: bool) {
        self.core.set_session_pinned(pinned);
    }

    /// Host filesystem root path when backed by a real OS driver (used by lazy `Snapshot`s).
    pub(crate) fn direct_mmap_root(&self) -> Option<String> {
        self.driver.direct_mmap_root()
    }

    /// [`Plain::reclaim_dead_leases`].
    pub fn reclaim_dead_leases(&mut self, check: &dyn PidCheck) -> u32 {
        self.core.reclaim_dead_leases(check)
    }

    /// Reads at most [`format::HEAD_LEN`] + 1 bytes of `head` through the driver (zero segment
    /// opens or mmaps, bounded allocation) alongside a path-based `Stat` and returns the
    /// reset-safe [`HeadIdentity`] on disk (`None` when fresh or missing).
    pub fn head_identity_on_disk(&mut self) -> Result<Option<HeadIdentity>, StoreError> {
        let first = self.driver_tags();
        let stat_tag = EffectTag(first);
        let read_tag = EffectTag(first + 1);
        if self.driver.in_flight() != 0 || !self.own.is_empty() || !self.effects.is_empty() {
            return Err(StoreError::Busy { phase: "reading the head generation" });
        }
        let head = self.core.head_file().share();
        // `Effect::Stat` always resolves `head` by path (`OP_STATX` on Linux `io_uring`), whereas
        // `Effect::Read` may read from a kept descriptor in `Uring::names` if `head` was
        // unlinked externally (e.g. `blaze clean --store`). Carrying `(dev, ino)` from `Stat`
        // guarantees any replaced `head` inode produces a distinct `HeadIdentity`.
        self.effects.push(Effect::Stat { file: head.share(), tag: stat_tag });
        self.effects.push(Effect::Read { file: head, at: 0, len: format::HEAD_LEN + 1, tag: read_tag });
        self.run("reading the head generation")?;
        let mut head_stat: Option<Option<(u64, u64)>> = None;
        let mut read_bytes = None;
        let mut stat_error = None;
        let mut read_error = None;
        for completion in self.own.drain(..) {
            if completion.tag == stat_tag {
                match completion.done {
                    Done::Stat(Some(meta)) if meta.dir => {
                        stat_error.get_or_insert(StoreError::Other { what: "the store head is a directory" });
                    }
                    Done::Stat(meta) => head_stat = Some(meta.map(|m| (m.dev, m.ino))),
                    Done::Failed(error) | Done::Broken { error, .. } => {
                        stat_error.get_or_insert(StoreError::Io { doing: "reading the head generation", file: StoreFile::Head, error: error.0 });
                    }
                    other => {
                        stat_error.get_or_insert(StoreError::Io { doing: "stating the head", file: StoreFile::Head, error: format!("unexpected completion {}", other.kind()) });
                    }
                }
            } else if completion.tag == read_tag {
                match completion.done {
                    Done::Read(bytes) => read_bytes = Some(bytes),
                    Done::Failed(error) | Done::Broken { error, .. } => {
                        read_error.get_or_insert(StoreError::Io { doing: "reading the head generation", file: StoreFile::Head, error: error.0 });
                    }
                    other => {
                        read_error.get_or_insert(StoreError::Io { doing: "reading the head generation", file: StoreFile::Head, error: format!("unexpected completion {}", other.kind()) });
                    }
                }
            }
        }
        if let Some(error) = stat_error {
            return Err(error);
        }
        let Some((dev, ino)) = head_stat.ok_or(StoreError::Unfinished { what: "stating the head" })? else {
            return Ok(None);
        };
        if let Some(error) = read_error {
            return Err(error);
        }
        let Some(bytes) = read_bytes else {
            return Err(StoreError::Unfinished { what: "reading the head generation" });
        };
        match format::read_head(&bytes) {
            format::HeadRead::Committed(newest, _, _) => Ok(Some(HeadIdentity {
                generation: newest.generation,
                log: newest.log,
                manifest_at: newest.manifest_at,
                manifest_len: newest.manifest_len,
                manifest_crc: newest.manifest_crc,
                dev,
                ino,
            })),
            format::HeadRead::Fresh { .. } => Ok(None),
            format::HeadRead::Version { found, .. } => Err(StoreError::Format { what: format::HEAD_SLOT, found, wanted: format::FORMAT }),
            format::HeadRead::Refused(why) => Err(why),
        }
    }

    /// Reads only the fixed [`format::HEAD_LEN`] bytes of `head` through the driver (zero segment
    /// opens or mmaps) and returns the current committed generation on disk (`0` when fresh or
    /// missing).
    pub fn head_generation_on_disk(&mut self) -> Result<u64, StoreError> {
        Ok(self.head_identity_on_disk()?.map_or(0, |id| id.generation))
    }

    /// The exit tail sealed ([`Plain::seal`]): a command calls it after it answered, before or
    /// beside [`Driven::compact`], on a lowered thread. One barrier per segment this boot wrote
    /// and none sealed, then one flip; the next boot's open proves them with no byte read.
    /// Whether anything was sealed.
    pub fn seal(&mut self) -> Result<bool, StoreError> {
        lower_this_thread()?;
        self.seal_foreground()
    }

    /// [`Driven::seal`] at the calling thread's current priority (no [`lower_this_thread`]):
    /// for foreground `blaze gc`.
    pub fn seal_foreground(&mut self) -> Result<bool, StoreError> {
        if !self.core.seal(&mut self.effects) {
            return Ok(false);
        }
        self.run("sealing the exit tail")?;
        Ok(true)
    }

    /// One slice of the background pass ([`Plain::scrub_next`]), on a lowered thread: the
    /// helper a command leaves after its answer calls it until it returns `None` (every sealed
    /// segment walked this boot) or the helper expires. A rot it finds is in
    /// [`Driven::report`]'s losses, handed to the caller with the slice.
    pub fn scrub_next(&mut self, budget_bytes: u64) -> Result<Option<Scrubbed>, StoreError> {
        lower_this_thread()?;
        self.map_all_for_maintenance()?;
        let Some(slice) = self.core.scrub_next(budget_bytes, &mut self.effects) else { return Ok(None) };
        if !self.core.ready() {
            self.run("recording the background pass")?;
        }
        if slice.rot.is_some() {
            // Handed to the caller with the slice: the next flip clears its mark.
            self.core.handed();
        }
        Ok(Some(slice))
    }

    /// Adds `paths` (the checkout's, the home's, in each spelling the caller knows) to what a
    /// put into a shared namespace is scanned for ([`super::PlainConfig::machine`]).
    pub fn machine(&mut self, paths: &[&Path]) {
        for path in paths {
            self.machine_spelled(&[path.as_os_str().as_encoded_bytes()]);
        }
    }

    /// [`Driven::machine`] of paths as their bytes, in each spelling the caller knows: no
    /// `Path` (Rust std's) is named.
    pub fn machine_spelled(&mut self, spellings: &[&[u8]]) {
        for spelled in spellings {
            self.core.machine(spelled);
        }
    }

    /// Fetches what `source` holds of `keys` in `namespace` (one of the namespaces the store
    /// reads, and the only one asked): each segment it names is verified ([`Verifier`]: before
    /// a byte of it is fetched), fetched whole, checked once (its digest is its id, its
    /// namespace the one asked, its layout), written here unchanged, and named in a new
    /// generation. The segments adopted, by id.
    ///
    /// The fetch buffer is the global heap, not the caller's frame: the bytes are handed to the
    /// segment's write ([`Effect::WriteUnsynced`] owns a `Vec<u8>` of the global heap), so a
    /// frame's buffer would be copied once more.
    pub fn fetch_missing(&mut self, source: &mut dyn Source, verifier: &dyn Verifier, namespace: Namespace, keys: &[RecordRef]) -> Result<Vec<u64, A>, StoreError> {
        if !self.core.reads().contains(&namespace) {
            return Err(StoreError::Other { what: "a fetch from a namespace this store does not read: a key is never answered from a namespace the caller did not ask for" });
        }
        // What is held is asked of every row, not of the mapped ones alone.
        self.map_all_for_maintenance()?;
        let alloc = self.core.alloc().clone();
        let owner = blaze_own::Erased::new(&alloc);
        let scratch = owner.handle();
        let mut missing = crate::scratch_vec::<RecordRef>(0, scratch);
        with (alloc = scratch) { missing.try_reserve_exact(keys.len()) }.map_err(|e| StoreError::Io {
            doing: "allocating missing fetch records", file: StoreFile::Directory, error: format!("{} records: {e}", keys.len()),
        })?;
        for ask in keys {
            match self.core.get_in(&[namespace], &Key(ask.key)) {
                None => with (alloc = scratch) { missing.push(*ask) },
                Some(got) if got.tag != ask.tag => return Err(StoreError::TwoValues(TwoValues {
                    key: ask.key, tag: ask.tag, len: None, held_tag: got.tag, held_len: got.bytes.len().widen_to::<u64>(),
                    held: if self.core.held_get(namespace, &Key(ask.key)).is_some() { Holder::ThisProcess } else { Holder::Committed },
                    differs_at: None,
                })),
                Some(_) => {}
            }
        }
        missing.sort_unstable_by_key(|it| (it.key, it.tag.0));
        if missing.windows(2).any(|pair| matches!(pair, [a, b] if a.key == b.key && a.tag != b.tag)) {
            return Err(StoreError::Other { what: "one fetch requested different record kinds under the same key" });
        }
        missing.dedup();
        if missing.is_empty() {
            return Ok(Vec::new_in(alloc.clone()));
        }
        let mut found = crate::scratch_vec::<Option<Located>>(0, scratch);
        with (alloc = scratch) { found.try_reserve_exact(missing.len()) }.map_err(|e| StoreError::Io {
            doing: "allocating fetch locations", file: StoreFile::Directory, error: format!("{} locations: {e}", missing.len()),
        })?;
        with (alloc = scratch) { found.resize(missing.len(), None); }
        source.find(namespace, &missing, &mut found)?;
        let segments = fetch_segments(&found)?;
        drop(found);
        drop(missing);
        let mut wanted = crate::scratch_vec::<SegmentRef>(0, scratch);
        with (alloc = scratch) { wanted.try_reserve_exact(segments.len()) }.map_err(|e| StoreError::Io {
            doing: "allocating fetch references", file: StoreFile::Directory, error: format!("{} segments: {e}", segments.len()),
        })?;
        with (alloc = scratch) { wanted.extend_from_iter(segments.into_values()); }
        self.pull(source, verifier, namespace, &wanted)
    }

    /// Fetches whole segments a source names (a bundle: std for a toolchain, target and cfg
    /// set), each verified and checked as [`Driven::fetch_missing`] says, and names them here.
    pub fn pull(&mut self, source: &mut dyn Source, verifier: &dyn Verifier, namespace: Namespace, wanted: &[SegmentRef]) -> Result<Vec<u64, A>, StoreError> {
        // The adopted segments are mapped as their flip lands: a whole store.
        self.map_all_for_maintenance()?;
        let mut adopted = Vec::new_in(self.core.alloc().clone());
        adopted.try_reserve_exact(wanted.len()).map_err(|e| StoreError::Io {
            doing: "allocating fetched segment rows", file: StoreFile::Directory, error: format!("{} segments: {e}", wanted.len()),
        })?;
        let mut ids = Vec::new_in(self.core.alloc().clone());
        ids.try_reserve_exact(wanted.len()).map_err(|e| StoreError::Io {
            doing: "allocating fetched segment IDs", file: StoreFile::Directory, error: format!("{} segments: {e}", wanted.len()),
        })?;
        let first = self.driver_tags() + 5;
        let write_tag = EffectTag(first);
        let barrier_tag = EffectTag(first + 1);
        let staged = wanted.iter().try_for_each(|want| {
            let segment = want.digest();
            let statement = source.statement(want)?;
            if statement.namespace != namespace {
                return Err(StoreError::Refused { segment, why: Refused::Namespace { found: statement.namespace, wanted: namespace } });
            }
            verifier.verify(&statement, want).map_err(|why| StoreError::Refused { segment, why })?;
            // The length is the reference's, checked by its constructor against the most a
            // segment is: nothing past it is ever allocated.
            let Ok(len) = usize::try_from(want.size()) else {
                return Err(StoreError::Layout {
                    segment, what: "a fetched segment does not fit the address space", at: want.size(),
                });
            };
            let mut bytes = Vec::new_in(Global);
            bytes.try_reserve_exact(len).map_err(|e| StoreError::Io {
                doing: "allocating a fetched segment", file: StoreFile::Segment { id: format::segment_id(&segment.0) },
                error: format!("{len} bytes: {e}"),
            })?;
            bytes.resize(len, 0);
            source.fetch_into(want, 0..want.size(), &mut bytes)?;
            let described = format::check_segment(&bytes)?;
            if described.digest != segment.0 {
                return Err(StoreError::Refused { segment, why: Refused::Digest { found: described.digest, wanted: segment } });
            }
            if described.namespace != namespace {
                return Err(StoreError::Namespace { found: described.namespace, wanted: namespace });
            }
            if described.count != statement.records || described.count != want.count() || described.index_at != want.index_at() {
                return Err(StoreError::Layout { segment, what: "the fetched index disagrees with its reference or signed record count", at: described.index_at });
            }
            let mut seg = Segment::of(&described, want.size());
            // A producer can sign a valid digest over inconsistent record checksums.
            // Check before staging, since adoption grants a local segment proof.
            for row in seg.run(&bytes).chunks_exact(ENTRY) {
                let entry = format::Entry::read(row);
                let at = usize::try_from(entry.at).map_err(|_| StoreError::Layout {
                    segment, what: "fetched record offset exceeds the address space", at: entry.at,
                })?;
                let payload = bytes.get(at..)
                    .and_then(|tail| tail.get(..entry.len.widen_to::<usize>()))
                    .ok_or(StoreError::Layout { segment, what: "truncated fetched record", at: entry.at })?;
                if format::record_crc(&entry.key, entry.tag, payload) != entry.crc {
                    return Err(StoreError::Layout { segment, what: "record CRC-32C mismatch", at: entry.at });
                }
            }
            seg.temperature = format::temperature(&bytes).ok_or(StoreError::Layout {
                segment, what: "missing segment footer", at: described.index_at,
            })?;
            let temp = self.core.fresh_pull_temp()?;
            let write = Effect::WriteUnsynced { file: temp.share(), bytes, tag: write_tag };
            let barrier = Effect::Barrier { file: temp.share(), tag: barrier_tag };
            adopted.push((seg, Some(temp)));
            #[cfg(test)]
            let ignore_broken = self.core.plant() == super::core::Plant::PullIgnoresBroken;
            #[cfg(not(test))]
            let ignore_broken = false;
            for (tag, effect, doing) in [
                (write_tag, write, "writing a fetched segment"),
                (barrier_tag, barrier, "ordering a fetched segment"),
            ] {
                if self.driver.in_flight() != 0 || self.own.iter().any(|c| c.tag == tag) {
                    return Err(StoreError::Busy { phase: doing });
                }
                self.effects.push(effect);
                self.run(doing)?;
                let at = self.own.iter().position(|c| c.tag == tag).ok_or(StoreError::Unfinished { what: doing })?;
                let done = self.own.swap_remove(at).done;
                let completed = if tag == write_tag {
                    matches!(done, Done::Written) || (ignore_broken && matches!(done, Done::Broken { .. }))
                } else {
                    matches!(done, Done::Ordered | Done::Synced)
                };
                if !completed {
                    let error = if let Done::Failed(error) | Done::Broken { error, .. } = done {
                        error.0
                    } else {
                        format!("unexpected completion {}", done.kind())
                    };
                    return Err(StoreError::Io { doing, file: StoreFile::Segment { id: seg.id }, error });
                }
            }
            ids.push(seg.id);
            Ok(())
        });
        if let Err(why) = staged {
            // Include the current file even when its write only partially completed.
            for (_, temp) in adopted {
                if let Some(file) = temp {
                    self.effects.push(self.core.remove_staged(file));
                }
            }
            if !self.effects.is_empty() {
                if let Err(cleanup) = self.run("discarding fetched segments") {
                    blaze_trace::warn!(target: "blaze_cas::plain", "fetch staging failed ({why}), discarding fetched segments failed: {cleanup}");
                }
            }
            return Err(why);
        }
        if adopted.is_empty() {
            return Ok(ids);
        }
        self.core.adopt_staged(adopted, &mut self.effects)?;
        self.run("naming fetched segments")?;
        Ok(ids)
    }

    /// Marks segments as pushed to a shared bucket: compaction never rewrites them. `ids` in
    /// the store's allocator ([`Plain::alloc`]).
    pub fn publish(&mut self, ids: Vec<u64, A>) -> Result<(), StoreError> {
        self.core.publish(ids, &mut self.effects)?;
        self.run("marking segments published")
    }
}

/// Non-blocking exclusive advisory file lock (`Effect::Lock` / `Effect::Unlock`) over any
/// [`Driver`] (native or simulated), automatically released on drop. Used by `blaze gc` so
/// at most one background GC process runs against a store root at a time without blocking.
pub struct ExclusiveLock<D: Driver> {
    driver: D,
    lock_tag: EffectTag,
    unlock_tag: EffectTag,
    held: bool,
}

impl<D: Driver> ExclusiveLock<D> {
    /// Attempts to acquire an exclusive lock on `file` without waiting. Returns `Ok(Some(lock))`
    /// when acquired, `Ok(None)` when another process already holds it (`Done::Contended`), or
    /// `Err(StoreError)` on I/O failure or stall.
    pub fn try_acquire(mut driver: D, file: FileName) -> Result<Option<ExclusiveLock<D>>, StoreError> {
        let lock_tag = EffectTag(1u64 << 58);
        let unlock_tag = EffectTag((1u64 << 58) + 1);
        let mut effects = core::iter::once(Effect::Lock { file, mode: LockMode::Exclusive, tag: lock_tag }).collect();
        let mut done = core::default::Default::default();
        let mut acquired = None;
        driver.submit(&mut effects);
        let start = driver.now();
        let deadline = Deadline::after(start, Duration::from_secs(5));
        while driver.in_flight() > 0 {
            driver.poll(&mut done, deadline);
            for completion in done.drain(..) {
                if completion.tag != lock_tag {
                    continue;
                }
                match completion.done {
                    Done::Locked => acquired = Some(true),
                    Done::Contended => acquired = Some(false),
                    Done::Failed(error) => {
                        return Err(StoreError::Io { doing: "acquiring exclusive gc lock", file: StoreFile::FlipLock, error: error.0 });
                    }
                    Done::Broken { error, .. } => {
                        return Err(StoreError::Io { doing: "acquiring exclusive gc lock", file: StoreFile::FlipLock, error: error.0 });
                    }
                    Done::Read(..) | Done::ReadInto { .. } | Done::ReadMany(..) | Done::Appended | Done::Synced
                    | Done::Ordered | Done::WrittenBack | Done::Truncated | Done::Written | Done::Listed(..)
                    | Done::Renamed | Done::Moded | Done::Private(..) | Done::Timed | Done::Cloned | Done::Copied { .. }
                    | Done::Prewarmed { .. } | Done::Linked | Done::Stat(..) | Done::Removed | Done::Unlocked
                    | Done::Changed { .. } | Done::Journaled(..) | Done::Stamped(..) | Done::Entries(..) | Done::Unwatched
                    | Done::Pressed { .. } | Done::Flushed | Done::Fired | Done::Mapped(..) | Done::MappedWrite(..)
                    | Done::Exited(..) | Done::Accepted { .. } | Done::Connected { .. } | Done::Unlistened
                    | Done::Sent(..) | Done::HungUp | Done::Bound { .. } | Done::Datagrams(..) | Done::SentDatagrams(..)
                    | Done::DatagramsFailed { .. } | Done::Unbound | Done::Resolved(..) | Done::Unresolved(..)
                    | Done::Wall(..) | Done::Random(..) | Done::Roots(..) | Done::Untrusted(..) | Done::MadeDir
                    | Done::RemovedDir | Done::Ancestors(..) | Done::Allocated | Done::Discarded | Done::Advised
                    | Done::Swapped | Done::WrittenMany { .. } => {
                        return Err(StoreError::Other { what: "unexpected completion while acquiring exclusive gc lock" });
                    }
                }
            }
            if acquired.is_some() || deadline.passed(driver.now()) {
                break;
            }
        }
        match acquired {
            Some(true) => Ok(Some(ExclusiveLock { driver, lock_tag, unlock_tag, held: true })),
            Some(false) => Ok(None),
            None => Err(StoreError::Stalled { waited_for: "acquiring exclusive gc lock" }),
        }
    }
}

impl<D: Driver> Drop for ExclusiveLock<D> {
    fn drop(&mut self) {
        if !self.held {
            return;
        }
        self.held = false;
        let mut effects = core::iter::once(Effect::Unlock { lock: self.lock_tag, tag: self.unlock_tag }).collect();
        let mut done = core::default::Default::default();
        self.driver.submit(&mut effects);
        let deadline = Deadline::after(self.driver.now(), Duration::from_secs(1));
        while self.driver.in_flight() > 0 && !deadline.passed(self.driver.now()) {
            self.driver.poll(&mut done, deadline);
            done.clear();
        }
    }
}

/// Native Unix [`PidCheck`] via `kill(pid, 0)` (outside `#![blaze::sans_io]`, rules 14, 75).
#[derive(Clone, Copy, Default, Debug)]
pub struct OsPidCheck;

impl PidCheck for OsPidCheck {
    fn check_pid(&self, pid: u32) -> PidLiveness {
        #[cfg(unix)]
        {
            let Ok(pid_i32) = i32::try_from(pid) else {
                return PidLiveness::Unknown;
            };
            if pid_i32 <= 0 {
                return PidLiveness::Dead;
            }
            match blaze_sys::posix::signal::kill(pid_i32, 0) {
                Ok(()) | Err(blaze_sys::Errno::Perm) => PidLiveness::Alive,
                Err(blaze_sys::Errno::Srch) => PidLiveness::Dead,
                Err(other) => {
                    // Any errno other than EPERM/ESRCH (e.g. EINVAL) leaves liveness indeterminate.
                    let _: blaze_sys::Errno = other;
                    PidLiveness::Unknown
                }
            }
        }
        #[cfg(not(unix))]
        {
            let _ = pid;
            PidLiveness::Unknown
        }
    }
}

/// Lowers the calling thread for background work: at most utility QoS on macOS
/// (`pthread_set_qos_class_self_np`, preserving `QOS_CLASS_BACKGROUND` if already lower);
/// nice 19 and the idle IO class on Linux, both per thread there. One way: an unprivileged
/// thread cannot raise itself again.
pub fn lower_this_thread() -> Result<(), StoreError> {
    #[cfg(target_os = "macos")]
    {
        // A class that cannot be read is an error, not "lower it anyway": that could raise a
        // thread already below utility (background) to utility.
        let (current, _) = blaze_core::threads::qos::this_thread().map_err(|e| StoreError::Os { call: e.call, what: "the calling thread's QoS class", errno: e.errno })?;
        if !current.above(blaze_core::threads::qos::Qos::Utility) {
            return Ok(());
        }
        blaze_core::threads::qos::set_this_thread(blaze_core::threads::qos::Qos::Utility, 0)
            .map_err(|e| StoreError::Os { call: "pthread_set_qos_class_self_np(QOS_CLASS_UTILITY)", what: "the calling thread", errno: e.errno })?;
    }
    #[cfg(target_os = "linux")]
    {
        if let Err(errno) = blaze_sys::posix::proc::set_nice(19) {
            return Err(StoreError::Os { call: "setpriority(PRIO_PROCESS, 0, 19)", what: "the calling thread", errno: i32::from(errno.raw()) });
        }
        if let Err(errno) = blaze_sys::linux::task::ioprio_set(blaze_sys::linux::task::IoPriority::IDLE) {
            return Err(StoreError::Os { call: "ioprio_set(IOPRIO_CLASS_IDLE)", what: "the calling thread", errno: i32::from(errno.raw()) });
        }
    }
    Ok(())
}

/// Marks `dir` excluded from Time Machine and Spotlight on macOS:
/// 1. The sticky attribute `tmutil addexclusion` sets
///    (`com.apple.metadata:com_apple_backup_excludeItem`, a binary plist of the string
///    `com.apple.backupd`), which follows the directory if it moves. Checked first with
///    `fgetxattr` on a read-only directory descriptor so repeated opens on an already-excluded
///    directory perform zero APFS metadata write transactions; `setxattr` runs only on `ENOATTR`.
/// 2. An empty 0-byte `.metadata_never_index` marker file in `dir` so Spotlight (`mds`) skips
///    indexing the store subtree. Checked first with `symlink_metadata` so repeated opens do
///    zero writes; created with `create_new(true)` (ignoring `AlreadyExists` races) when absent.
///
/// `CACHEDIR.TAG` (written by the first commit) covers the tools that honour it elsewhere.
fn exclude_from_backup(dir: &Path) -> Result<(), StoreError> {
    #[cfg(target_os = "macos")]
    {
        use std::os::fd::AsRawFd as _;
        use std::os::unix::ffi::OsStrExt as _;
        const NAME: &core::ffi::CStr = c"com.apple.metadata:com_apple_backup_excludeItem";
        const VALUE: &[u8] = b"bplist00_\x10\x11com.apple.backupd\x08\x00\x00\x00\x00\x00\x00\x01\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x1c";
        // `<sys/errno.h>` on macOS: `ENOATTR` is 93 (distinct from `ENODATA` = 96).
        const ENOATTR: i32 = 93;
        let file = std::fs::File::open(dir).map_err(|e| os("open", "the plain store's directory", &e))?;
        // SAFETY: `file` keeps its descriptor open for this call, `NAME` is a static C string, and
        // passing a null buffer with size 0 queries the attribute's presence/length without writing.
        let existing = unsafe {
            blaze_sys::posix::proc::fgetxattr(file.as_raw_fd(), NAME.as_ptr(), core::ptr::null_mut(), 0, 0, 0)
        };
        if existing < 0 {
            let err = std::io::Error::last_os_error();
            if err.raw_os_error() != Some(ENOATTR) {
                return Err(os("fgetxattr(com.apple.metadata:com_apple_backup_excludeItem)", "the plain store's directory", &err));
            }
            // A path the system gave holds no NUL; one that does is refused as the kernel would.
            let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).map_err(|why| StoreError::Io {
                doing: "preparing the store directory for setxattr",
                file: StoreFile::Directory,
                error: format!("{}: {why}", dir.display()),
            })?;
            // SAFETY: both strings are NUL-terminated and live across the call; `VALUE` is
            // `VALUE.len()` bytes; position 0, no options.
            let rc = unsafe { blaze_sys::posix::proc::setxattr(path.as_ptr(), NAME.as_ptr(), VALUE.as_ptr().cast(), VALUE.len(), 0, 0) };
            if rc != 0 {
                return Err(os("setxattr(com.apple.metadata:com_apple_backup_excludeItem)", "the plain store's directory", &std::io::Error::last_os_error()));
            }
        }
        let marker = dir.join(".metadata_never_index");
        match std::fs::symlink_metadata(&marker) {
            Ok(_) => {}
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                match std::fs::OpenOptions::new().write(true).create_new(true).open(&marker) {
                    Ok(_) => {}
                    Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(err) => return Err(os("create(.metadata_never_index)", "the plain store's directory", &err)),
                }
            }
            Err(err) => return Err(os("lstat(.metadata_never_index)", "the plain store's directory", &err)),
        }
    }
    let _ = dir;
    Ok(())
}

/// The machine's boot as a number: Linux's `boot_id`, macOS's `kern.bootsessionuuid`, hashed.
///
/// `Ok(None)` only where this OS has no boot id to give (no `/proc` boot id file on Linux, no
/// `kern.bootsessionuuid` name on macOS, any other OS): the documented case for the per-process
/// nonce, under which every earlier segment is checked whole. A read that fails for any other
/// reason (EACCES, EIO) is the open's error, never that slower route taken silently.
fn boot() -> Result<Option<u64>, StoreError> {
    #[cfg(target_os = "linux")]
    let id: Option<Vec<u8>> = match std::fs::read("/proc/sys/kernel/random/boot_id") {
        Ok(id) => Some(id),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => return Err(os("read", "the machine's boot id (/proc/sys/kernel/random/boot_id)", &error)),
    };
    #[cfg(target_os = "macos")]
    let id: Option<Vec<u8>> = {
        let mut buf = [0u8; 64];
        match blaze_sys::posix::thread::sysctl_bytes(c"kern.bootsessionuuid", &mut buf) {
            Ok(Some(len)) => {
                let id = buf.get(..len).ok_or(StoreError::Other { what: "boot session UUID exceeds the sysctl buffer" })?;
                Some(id.to_vec())
            }
            Ok(None) => None,
            Err(errno) => {
                return Err(StoreError::Os {
                    call: "sysctlbyname(kern.bootsessionuuid)",
                    what: "the machine's boot id",
                    errno: i32::from(errno.raw()),
                });
            }
        }
    };
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    let id: Option<Vec<u8>> = None;
    let Some(id) = id else { return Ok(None) };
    Ok((!id.is_empty()).then(|| format::id_of("blaze plain store boot 1", &[&id])))
}

/// This process's: its pid, the wall clock and an address, hashed.
fn nonce() -> u64 {
    let here = 0u8;
    let address = core::ptr::from_ref(&here).addr().widen_to::<u64>().to_le_bytes();
    format::id_of("blaze plain store nonce 1", &[&std::process::id().to_le_bytes(), &blaze_core::system_wall_ns().to_le_bytes(), &address])
}

#[cfg(test)]
mod sota10_commit_floor_tests {
    use super::{
        CommitDurability, ContentId, Deadline, Driven, Driver, Duration, ENTRY, Effect, FOOTER,
        FileName, Global, HEADER, Key, Liveness, Located, Namespace, OWN_TAGS, Path, Plain,
        PlainConfig, Range, RecordRef, Refused, SegmentId, SegmentLen, SegmentRef, Share, Source,
        Statement, StoreError, TAGS, Tag, Verifier, fetch_segments, format,
    };
    use crate::{must_ok, must_some};
    use super::super::{
        core::{LockStep, Plant, ROOT_LIFE_NS, TIER_SEGMENTS_MOST},
        test_root,
    };
    use blaze_core::sim::{Faults, Sim};
    use blaze_mem::Frame;

    const TAG: Tag = Tag(1);

    fn make_cfg<'a>(n: u64, boot: u64, durable: bool, liveness: Liveness, cap_bytes: u64, root: &'a Frame) -> PlainConfig<&'a Frame> {
        let mut writes = Vec::new_in(root);
        writes.push(Namespace::LOCAL);
        let mut reads = Vec::new_in(root);
        reads.push(Namespace::LOCAL);
        PlainConfig {
            dir: must_some(FileName::new("plain"), "dir"),
            tags: n * TAGS,
            cap_bytes,
            boot,
            nonce: 7_000 + n,
            durable,
            machine: PlainConfig::empty_machine(root),
            writes,
            reads,
            liveness,
            lock_step: LockStep::Backoff,
        }
    }

    fn test_key(n: u32) -> Key {
        Key(ContentId::of("sota10 commit floor test key", &n.to_le_bytes()))
    }

    #[test]
    fn relocated_plain_tags_cannot_consume_the_driver_head_probe() {
        let root = test_root();
        for tags in [OWN_TAGS, OWN_TAGS + 1, OWN_TAGS - TAGS + 1] {
            let mut cfg = make_cfg(1, 1, true, Liveness::Everything, u64::MAX, &root);
            cfg.tags = tags;
            let sim = Sim::new(19, Faults::default());
            let mut store = must_ok(Driven::with(sim, Path::new("/sim"), cfg, &root), "open");
            must_ok(store.put(test_key(1), Namespace::LOCAL, TAG, b"payload"), "put");
            let generation = must_ok(store.commit_with(&[]), "commit").generation;
            assert_eq!(must_ok(store.head_generation_on_disk(), "probe"), generation);
        }
    }

    #[test]
    fn directory_at_head_is_not_a_missing_store() {
        let root = test_root();
        let cfg = make_cfg(1, 1, true, Liveness::Everything, u64::MAX, &root);
        let mut store = must_ok(Driven::with(Sim::new(19, Faults::default()), Path::new("/sim"), cfg, &root), "open");
        let head = store.core.head_file().share();
        store.driver.delete(&head);
        assert_eq!(must_ok(store.head_identity_on_disk(), "missing"), None);
        store.driver.mkdir(&head);
        assert!(matches!(store.head_identity_on_disk(), Err(StoreError::Other { what: "the store head is a directory" })));
    }

    #[test]
    fn fetch_deduplicates_only_equal_segment_references() {
        let digest = SegmentId(test_key(1).0);
        let located = |index_at: u64| {
            let len = index_at + must_ok(u64::try_from(ENTRY + FOOTER), "metadata size");
            let segment = must_ok(SegmentRef::new(digest, len, index_at, 1), "reference");
            Some(Located { segment, at: must_ok(u64::try_from(HEADER), "header"), len: 1 })
        };
        let first = located(4096);
        let second = located(8192);
        assert_eq!(must_ok(fetch_segments(&[first, first]), "equal references").len(), 1);
        for pair in [[first, second], [second, first]] {
            assert!(matches!(fetch_segments(&pair), Err(StoreError::Layout { .. })));
        }
    }

    #[test]
    fn fetch_cannot_hide_a_conflicting_kind_as_a_hit_or_duplicate() {
        let root = test_root();
        let cfg = make_cfg(1, 1, true, Liveness::Everything, u64::MAX, &root);
        let mut store = must_ok(Driven::with(Sim::new(19, Faults::default()), Path::new("/sim"), cfg, &root), "open");
        let key = test_key(1);
        let asks = [RecordRef { key: key.0, tag: TAG }, RecordRef { key: key.0, tag: Tag(2) }];
        let mut source = blaze_keyed::store::NoSource;
        struct Unexpected;
        impl Verifier for Unexpected {
            fn verify(&self, _: &Statement, _: &SegmentRef) -> Result<(), Refused> {
                panic!("a conflicting request must fail before verification")
            }
        }
        let verifier = Unexpected;
        assert!(matches!(store.fetch_missing(&mut source, &verifier, Namespace::LOCAL, &asks), Err(StoreError::Other { .. })));
        must_ok(store.put(key, Namespace::LOCAL, TAG, b"value"), "put");
        must_ok(store.commit_with(&[]), "commit");
        assert!(matches!(store.fetch_missing(&mut source, &verifier, Namespace::LOCAL, &asks), Err(StoreError::TwoValues(_))));
    }

    fn fill_payload(n: u32, dst: &mut [u8]) {
        for (i, slot) in dst.iter_mut().enumerate() {
            *slot = n.to_le_bytes()[0].wrapping_mul(31).wrapping_add(i.to_le_bytes()[0]);
        }
    }

    struct PullSource {
        bytes: Vec<u8>,
        statement: Statement,
    }

    impl Source for PullSource {
        fn find(&mut self, _: Namespace, _: &[RecordRef], _: &mut [Option<Located>]) -> Result<(), StoreError> {
            panic!("a direct pull already knows its segment")
        }

        fn fetch_into(&mut self, segment: &SegmentRef, range: Range<u64>, out: &mut [u8]) -> Result<(), StoreError> {
            assert_eq!(segment.digest(), self.statement.segment);
            assert_eq!(range, 0..segment.size());
            out.copy_from_slice(&self.bytes);
            Ok(())
        }

        fn statement(&mut self, segment: &SegmentRef) -> Result<Statement, StoreError> {
            assert_eq!(segment.digest(), self.statement.segment);
            Ok(self.statement)
        }
    }

    struct ExpectedStatement(Statement);

    impl Verifier for ExpectedStatement {
        fn verify(&self, statement: &Statement, segment: &SegmentRef) -> Result<(), Refused> {
            assert_eq!(statement, &self.0);
            assert_eq!(statement.segment, segment.digest());
            assert_eq!(statement.len.get(), segment.size());
            Ok(())
        }
    }

    fn pull_fixture(bytes: Vec<u8>) -> (PullSource, SegmentRef) {
        let desc = must_ok(format::check_segment(&bytes), "valid fixture digest and layout");
        let len = must_ok(u64::try_from(bytes.len()), "fixture size");
        let segment = SegmentId(desc.digest);
        let want = must_ok(SegmentRef::new(segment, len, desc.index_at, desc.count), "reference");
        let statement = Statement {
            namespace: Namespace::PUBLIC,
            segment,
            len: must_ok(SegmentLen::new(len), "segment length"),
            records: desc.count,
            tier: blaze_keyed::kind::Tier::Top,
            toolchain: ContentId([7; 32]),
            issued: 1,
            signer: [3; 32],
            signature: [5; 64],
        };
        (PullSource { bytes, statement }, want)
    }

    #[test]
    fn pull_rejects_bad_record_crc_under_a_valid_digest() {
        let root = test_root();
        let mut cfg = make_cfg(1, 1, true, Liveness::Everything, u64::MAX, &root);
        cfg.reads.push(Namespace::PUBLIC);
        let mut store = must_ok(Driven::with(Sim::new(19, Faults::default()), Path::new("/sim"), cfg, &root), "open");
        let mut bytes = Vec::new_in(Global);
        let records = [(RecordRef { key: test_key(23).0, tag: TAG }, b"payload".as_slice())];
        must_ok(format::seal_segment(Namespace::PUBLIC, &records, &mut bytes), "seal fixture");
        bytes[HEADER] ^= 1;
        let end = bytes.len() - 32;
        let digest = ContentId::of(format::SEGMENT_DIGEST, &bytes[..end]);
        bytes[end..].copy_from_slice(&digest.0);
        let (mut source, want) = pull_fixture(bytes);
        let verifier = ExpectedStatement(source.statement);
        let before = must_ok(store.head_generation_on_disk(), "probe");
        assert!(matches!(store.pull(&mut source, &verifier, Namespace::PUBLIC, &[want]),
            Err(StoreError::Layout { what: "record CRC-32C mismatch", .. })));
        assert_eq!(must_ok(store.head_generation_on_disk(), "probe"), before);
        assert!(store.core().segment(format::segment_id(&digest)).is_none());
    }

    #[test]
    fn pull_survives_power_cut_and_preserves_a_sealed_local_file() {
        let key = test_key(23);
        let mut payload = [0u8; 4096];
        fill_payload(23, &mut payload);
        let mut bytes = Vec::new_in(Global);
        let records = [(RecordRef { key: key.0, tag: TAG }, payload.as_slice())];
        let desc = must_ok(format::seal_segment(Namespace::PUBLIC, &records, &mut bytes), "seal fixture");
        let id = format::segment_id(&desc.digest);
        let (mut source, want) = pull_fixture(bytes);
        let verifier = ExpectedStatement(source.statement);
        for seed in 1..=16 {
            let root = test_root();
            let open = |sim: Sim, boot: u64, durable: bool| {
                let mut cfg = make_cfg(boot, boot, durable, Liveness::Everything, u64::MAX, &root);
                cfg.reads.push(Namespace::PUBLIC);
                must_ok(Driven::with(sim, Path::new("/sim"), cfg, &root), "open pull store")
            };
            let durable = seed % 2 == 0 || !cfg!(unix);
            let mut store = open(Sim::new(seed, Faults::default()), 1, true);
            let file = store.core().segment_file(id);
            let sealed = if seed % 4 >= 2 {
                must_ok(store.pull(&mut source, &verifier, Namespace::PUBLIC, &[want]), "initial pull");
                assert!(must_ok(store.seal_foreground(), "seal fetched segment"));
                let local = must_some(store.core().segment(id), "sealed segment").0;
                assert!(local.sealed);
                store = open(store.into_driver(), 2, durable);
                Some((local, store.driver().stamp(&file)))
            } else {
                if !durable {
                    store.set_commit_durability(CommitDurability::Unsynced);
                }
                None
            };
            let ids = must_ok(store.pull(&mut source, &verifier, Namespace::PUBLIC, &[want]), "pull");
            assert_eq!(ids.as_slice(), &[id]);
            let row = must_some(store.core().segment(id), "adopted").0;
            assert!(row.local && row.published);
            if let Some((previous, stamp)) = sealed {
                assert_eq!(row, previous);
                assert_eq!(store.driver().stamp(&file), stamp, "pull replaced a sealed file");
            } else {
                assert!(!row.sealed);
            }
            let mut sim = store.into_driver();
            sim.crash();
            assert_eq!(sim.contents(&file), source.bytes, "seed {seed}");
            let mut reader = open(sim, 3, durable);
            assert_eq!(must_some(reader.core().segment(id), "recovered segment").0.sealed, row.sealed);
            let found = must_some(must_ok(reader.get(&key), "read after crash"), "adopted record");
            assert_eq!(reader.got(found).bytes, payload.as_slice());
        }
    }

    /// Coalesced small segments (`<= SMALL_SEGMENT_COALESCE_BYTES`) emit 1 single
    /// `Effect::WriteUnsynced` (0 `Truncate`, 0 `WriteAt` on `seg-*`) matching `seal_segment`
    /// byte-for-byte, and survive `sim.crash()` at every completion step across both durable and
    /// unsynced commits without ever serving partial or corrupt bytes (Rules 26, 43).
    #[test]
    fn coalesced_small_segment_single_write_unsynced_and_crash_recovery_dst() {
        let root = test_root();

        // 1. Effect-shape proof: small commit emits 1 WriteUnsynced, 0 Truncate, 0 WriteAt on seg-*.
        {
            let mut sim = Sim::new(9101, Faults::default());
            let mut plain = Plain::new(make_cfg(1, 1, true, Liveness::Everything, u64::MAX, &root), &root);
            plain.set_stream_commits(true);
            let mut effects = Default::default();
            let mut done = Default::default();
            plain.open_whole(&mut effects);
            loop {
                sim.submit(&mut effects);
                if sim.in_flight() == 0 {
                    break;
                }
                sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(60)));
                let wall = sim.wall_ns();
                for c in done.drain(..) {
                    plain.complete(c, wall, &mut effects);
                }
            }
            let mut buf0 = [0u8; 512];
            let mut buf1 = [0u8; 768];
            fill_payload(1, &mut buf0);
            fill_payload(2, &mut buf1);
            let k0 = test_key(1);
            let k1 = test_key(2);
            must_ok(plain.put(k0, Namespace::LOCAL, TAG, &buf0), "put 0");
            must_ok(plain.put(k1, Namespace::LOCAL, TAG, &buf1), "put 1");

            let wall = sim.wall_ns();
            must_ok(plain.commit_records(&[], &[], wall, &mut effects), "commit start");
            let mut seg_write_unsynced = 0u32;
            let mut seg_truncate = 0u32;
            let mut seg_write_at = 0u32;
            let mut written_seg_bytes: std::vec::Vec<u8> = std::vec::Vec::new();
            loop {
                for eff in &effects {
                    match eff {
                        Effect::WriteUnsynced { file, bytes, .. } if file.as_str().contains("/seg-") => {
                            seg_write_unsynced += 1;
                            written_seg_bytes.extend_from_slice(bytes);
                        }
                        Effect::Truncate { file, .. } if file.as_str().contains("/seg-") => seg_truncate += 1,
                        Effect::WriteAt { file, .. } if file.as_str().contains("/seg-") => seg_write_at += 1,
                        Effect::ReadAll { .. } | Effect::Read { .. } | Effect::ReadInto { .. } | Effect::ReadMany { .. }
                        | Effect::WriteFrom { .. } | Effect::ReadLink { .. } | Effect::Append { .. } | Effect::Sync { .. }
                        | Effect::Barrier { .. } | Effect::WriteBack { .. } | Effect::SyncDir { .. }
                        | Effect::Truncate { .. } | Effect::Write { .. } | Effect::WriteUnsynced { .. }
                        | Effect::List { .. } | Effect::WriteAt { .. } | Effect::Rename { .. }
                        | Effect::RenameUnsynced { .. } | Effect::Mode { .. } | Effect::Seal { .. }
                        | Effect::Private { .. } | Effect::Times { .. } | Effect::Clone { .. } | Effect::CopyData { .. }
                        | Effect::Prewarm { .. } | Effect::Link { .. } | Effect::Stat { .. } | Effect::Lstat { .. }
                        | Effect::Remove { .. } | Effect::Lock { .. } | Effect::Unlock { .. } | Effect::Watch { .. }
                        | Effect::Journal { .. } | Effect::Unwatch { .. } | Effect::Stamp { .. } | Effect::Entries { .. }
                        | Effect::Flush { .. } | Effect::Timer { .. } | Effect::Map { .. } | Effect::MapWrite { .. }
                        | Effect::Spawn { .. } | Effect::Kill { .. } | Effect::Listen { .. } | Effect::Unlisten { .. }
                        | Effect::Connect { .. } | Effect::Recv { .. } | Effect::Send { .. } | Effect::Hangup { .. }
                        | Effect::Pressure { .. } | Effect::Bind { .. } | Effect::SendTo { .. } | Effect::RecvFrom { .. }
                        | Effect::Unbind { .. } | Effect::Resolve { .. } | Effect::ReadStdin { .. }
                        | Effect::WriteOut { .. } | Effect::Now { .. } | Effect::Random { .. } | Effect::Roots { .. }
                        | Effect::MakeDir { .. } | Effect::RemoveDir { .. } | Effect::Ancestors { .. }
                        | Effect::Above { .. } | Effect::Allocate { .. } | Effect::Discard { .. }
                        | Effect::ReadAdvise { .. } | Effect::Swap { .. } | Effect::WriteMany { .. }
                        | Effect::TruncateExisting { .. } | Effect::SyncExisting { .. } => {}
                    }
                }
                sim.submit(&mut effects);
                if sim.in_flight() == 0 {
                    break;
                }
                sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(60)));
                let w = sim.wall_ns();
                for c in done.drain(..) {
                    plain.complete(c, w, &mut effects);
                }
            }
            assert_eq!(seg_write_unsynced, 1, "small segment must coalesce into 1 Effect::WriteUnsynced");
            assert_eq!(seg_truncate, 0, "coalesced small segment must not emit Effect::Truncate");
            assert_eq!(seg_write_at, 0, "coalesced small segment must not emit Effect::WriteAt");
            let committed = must_ok(must_some(plain.take_committed(), "settled"), "commit ok");
            assert_eq!(committed.segments.len(), 1);

            // Verify byte-for-byte equality against `format::seal_segment`.
            let refs = [
                (RecordRef { key: k0.0, tag: TAG }, &buf0[..]),
                (RecordRef { key: k1.0, tag: TAG }, &buf1[..]),
            ];
            let mut expected = Default::default();
            let described = must_ok(format::seal_segment(Namespace::LOCAL, &refs, &mut expected), "seal_segment");
            assert_eq!(described.count, 2);
            assert_eq!(written_seg_bytes.as_slice(), expected.as_slice(), "coalesced small segment must match seal_segment byte-for-byte");
            let mut check = must_ok(Driven::with(sim, Path::new("/sim"), make_cfg(2, 2, true, Liveness::Everything, u64::MAX, &root), &root), "reopen");
            assert!(must_ok(check.scrub(), "scrub").is_empty());
            let g0 = must_some(must_ok(check.get(&k0), "get 0"), "present 0");
            assert_eq!(check.got(g0).bytes, &buf0[..]);
            let g1 = must_some(must_ok(check.get(&k1), "get 1"), "present 1");
            assert_eq!(check.got(g1).bytes, &buf1[..]);
        }

        // 2. Crash-recovery DST: replay deterministically and crash (`sim.crash()`) at EVERY
        //    completion step of a coalesced small-segment commit across seeds 0..4 and both
        //    durable=true and durable=false.
        for durable in [true, false] {
            for seed in 0..4u64 {
                let mut seed_buf = [0u8; 256];
                fill_payload(100, &mut seed_buf);
                let seed_k = test_key(100);
                let seed_n = must_ok(u32::try_from(seed), "seed in 0..4");
                let mut payload_a = [0u8; 640];
                let mut payload_b = [0u8; 1024];
                fill_payload(200 + seed_n, &mut payload_a);
                fill_payload(300 + seed_n, &mut payload_b);
                let ka = test_key(200 + seed_n);
                let kb = test_key(300 + seed_n);

                let run_until = |stop_at: Option<u32>| -> (Sim, u32) {
                    let mut w0 = must_ok(Driven::with(
                        Sim::new(9200 + seed, Faults::default()),
                        Path::new("/sim"),
                        make_cfg(1, 1, true, Liveness::Everything, u64::MAX, &root),
                        &root,
                    ), "seed open");
                    must_ok(w0.put(seed_k, Namespace::LOCAL, TAG, &seed_buf), "seed put");
                    must_ok(w0.commit_with(&[]), "seed commit");
                    let mut sim = w0.into_driver();

                    let mut plain = Plain::new(make_cfg(2, 1, durable, Liveness::Everything, u64::MAX, &root), &root);
                    plain.set_stream_commits(true);
                    let mut effects = Default::default();
                    let mut done = Default::default();
                    plain.open_whole(&mut effects);
                    loop {
                        sim.submit(&mut effects);
                        if sim.in_flight() == 0 {
                            break;
                        }
                        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(60)));
                        let wall = sim.wall_ns();
                        for c in done.drain(..) {
                            plain.complete(c, wall, &mut effects);
                        }
                    }
                    must_ok(plain.put(ka, Namespace::LOCAL, TAG, &payload_a), "put a");
                    must_ok(plain.put(kb, Namespace::LOCAL, TAG, &payload_b), "put b");
                    must_ok(plain.commit_records(&[], &[], sim.wall_ns(), &mut effects), "commit");
                    let mut step = 0u32;
                    'drive: loop {
                        sim.submit(&mut effects);
                        if sim.in_flight() == 0 {
                            break;
                        }
                        sim.poll(&mut done, Deadline::after(sim.now(), Duration::from_secs(60)));
                        let wall = sim.wall_ns();
                        for c in done.drain(..) {
                            plain.complete(c, wall, &mut effects);
                            step += 1;
                            if stop_at == Some(step) {
                                break 'drive;
                            }
                        }
                    }
                    if stop_at.is_none() {
                        must_ok(must_some(plain.take_committed(), "settled"), "uncut commit");
                    }
                    (sim, step)
                };

                let (_, total_steps) = run_until(None);
                assert!(total_steps >= 2, "commit must execute multiple completion steps");
                for cut_step in 1..=total_steps {
                    let (mut crashed, _) = run_until(Some(cut_step));
                    crashed.crash();
                    let mut reopened = must_ok(Driven::with(
                        crashed,
                        Path::new("/sim"),
                        make_cfg(10 + u64::from(cut_step), 2, durable, Liveness::Everything, u64::MAX, &root),
                        &root,
                    ), "reopen after crash");
                    assert!(
                        must_ok(reopened.scrub(), "scrub after crash").is_empty(),
                        "seed {seed} step {cut_step}: corrupt record after crash"
                    );
                    let base_got = must_some(must_ok(reopened.get(&seed_k), "get seed"), "durable seed must survive crash");
                    assert_eq!(reopened.got(base_got).bytes, &seed_buf[..]);
                    let got_a = must_ok(reopened.get(&ka), "get a").map(|f| reopened.got(f).bytes == &payload_a[..]);
                    let got_b = must_ok(reopened.get(&kb), "get b").map(|f| reopened.got(f).bytes == &payload_b[..]);
                    assert_eq!(got_a, got_b, "seed {seed} step {cut_step}: coalesced segment commit must be atomic (all or none)");
                    if let Some(eq) = got_a {
                        assert!(eq, "seed {seed} step {cut_step}: recovered payload must match written bytes");
                    }
                }
            }
        }
    }

    /// `Liveness::Reached` root-edit commits map ONLY Ribbon-matching segments (leaving unrelated
    /// prior-boot segments unmapped and unhashed) while skipping unchanged page indexes and
    /// subtracting replaced prior-index keys before segment probes. `Plant::CommitMapsAll` control
    /// eagerly maps every segment, and resurrecting a dead key still marks its exact segment touched.
    #[test]
    fn reached_root_edit_commit_maps_targeted_without_map_all_and_tracks_resurrection() {
        let root = test_root();
        let mut payload = [0u8; 128];

        let build_store = || -> (Sim, [Key; 20], Key, Key, u64) {
            let mut buf = [0u8; 128];
            let mut w = must_ok(Driven::with(
                Sim::new(9301, Faults::default()),
                Path::new("/sim"),
                make_cfg(1, 1, false, Liveness::Reached, u64::MAX, &root),
                &root,
            ), "boot1 open");
            w.disable_auto_merge();

            // 18 unrelated committed segments (must stay unmapped on edit commit).
            for s in 0..18u32 {
                fill_payload(1_000 + s, &mut buf);
                must_ok(w.put(test_key(1_000 + s), Namespace::LOCAL, TAG, &buf), "put unrelated");
                must_ok(w.commit_with(&[]), "commit unrelated");
            }

            // 1 unrooted dead record in its own segment (for resurrection soundness check).
            let dead_k = test_key(50_001);
            fill_payload(50_001, &mut buf);
            must_ok(w.put(dead_k, Namespace::LOCAL, TAG, &buf), "put dead");
            let dead_commit = must_ok(w.commit_with(&[]), "commit dead");
            let dead_seg_id = dead_commit.segments[0];

            // 1 indexed reach root with 20 page indexes + answer root.
            let mut indexes = [test_key(0); 20];
            let mut kept_in_page0 = test_key(0);
            for i in 0..20usize {
                let n = must_ok(u32::try_from(i), "page index in 0..20");
                let ka = test_key(20_000 + n * 2);
                let kb = test_key(20_000 + n * 2 + 1);
                fill_payload(20_000 + n * 2, &mut buf);
                must_ok(w.put(ka, Namespace::LOCAL, TAG, &buf), "put ka");
                fill_payload(20_000 + n * 2 + 1, &mut buf);
                must_ok(w.put(kb, Namespace::LOCAL, TAG, &buf), "put kb");
                if i == 0 {
                    kept_in_page0 = ka;
                }
                indexes[i] = must_ok(w.index(&[ka, kb]), "index");
            }
            must_ok(w.root_through("ws.reach", &indexes, ROOT_LIFE_NS), "root reach");
            must_ok(w.root_for("ws.answer", &[kept_in_page0], ROOT_LIFE_NS), "root answer");
            must_ok(w.commit_with(&[]), "commit roots");
            must_ok(w.seal(), "seal boot1");
            (w.into_driver(), indexes, kept_in_page0, dead_k, dead_seg_id)
        };

        // 1. Targeted edit commit in boot 2 (Plant::None): replaces 1 of 20 page indexes.
        let (sim_boot1, mut indexes, kept_in_page0, dead_k, dead_seg_id) = build_store();
        let mut w2 = must_ok(Driven::planted(
            sim_boot1,
            Path::new("/sim"),
            make_cfg(2, 2, false, Liveness::Reached, u64::MAX, &root),
            &root,
            Plant::None,
        ), "boot2 open");
        w2.disable_auto_merge();
        assert_eq!(w2.mapped_of_named().0, 0, "lazy open maps 0 segments");

        let fresh_k = test_key(60_001);
        fill_payload(60_001, &mut payload);
        must_ok(w2.put(fresh_k, Namespace::LOCAL, TAG, &payload), "put fresh");
        indexes[0] = must_ok(w2.index(&[kept_in_page0, fresh_k]), "new page 0 index");
        must_ok(w2.root_through("ws.reach", &indexes, ROOT_LIFE_NS), "update reach");
        must_ok(w2.root_for("ws.answer", &[kept_in_page0, fresh_k], ROOT_LIFE_NS), "update answer");
        must_ok(w2.commit_with(&[]), "edit commit");

        let (mapped, named) = w2.mapped_of_named();
        assert!(!w2.core().whole(), "normal Liveness::Reached edit commit must not call map_all()");
        assert!(mapped <= 6 && mapped * 2 < named, "targeted root edit must leave unrelated segments unmapped (mapped={mapped}/{named})");
        assert!(w2.core().checks().full <= 6, "targeted root edit must not hash unrelated prior-boot segments (checks={})", w2.core().checks().full);

        // 2. Planted control (`Plant::CommitMapsAll`): forces eager `map_all()` over all segments.
        let (sim_planted, mut indexes_planted, kept_planted, _, _) = build_store();
        let mut w_planted = must_ok(Driven::planted(
            sim_planted,
            Path::new("/sim"),
            make_cfg(3, 2, false, Liveness::Reached, u64::MAX, &root),
            &root,
            Plant::CommitMapsAll,
        ), "planted open");
        w_planted.disable_auto_merge();
        must_ok(w_planted.put(fresh_k, Namespace::LOCAL, TAG, &payload), "put fresh planted");
        indexes_planted[0] = must_ok(w_planted.index(&[kept_planted, fresh_k]), "new idx planted");
        must_ok(w_planted.root_through("ws.reach", &indexes_planted, ROOT_LIFE_NS), "update reach planted");
        must_ok(w_planted.commit_with(&[]), "planted commit");
        assert!(w_planted.core().whole(), "Plant::CommitMapsAll control must call map_all()");
        assert_eq!(w_planted.mapped_of_named().0, w_planted.mapped_of_named().1, "CommitMapsAll maps every segment");

        // 3. Dead-key resurrection on a lazy reopen still marks the exact dead segment touched.
        let sim_after_edit = w2.into_driver();
        let mut w3 = must_ok(Driven::with(
            sim_after_edit,
            Path::new("/sim"),
            make_cfg(4, 2, false, Liveness::Reached, u64::MAX, &root),
            &root,
        ), "reopen for resurrection");
        w3.disable_auto_merge();
        let res_idx = must_ok(w3.index(&[kept_in_page0, dead_k]), "resurrect index");
        indexes[0] = res_idx;
        must_ok(w3.root_through("ws.reach", &indexes, ROOT_LIFE_NS), "resurrect reach");
        let res = must_ok(w3.commit_with(&[]), "resurrect commit");
        assert_eq!(
            w3.core().segment_touched(dead_seg_id),
            Some(res.generation),
            "resurrecting a dead key from a lazy commit must still mark its exact segment touched"
        );
    }

    /// `needs_bg_gc` gates unsealed-segment spawning behind `BG_GC_UNSEALED_SEGMENTS` /
    /// `BG_GC_UNSEALED_BYTES` while preserving immediate triggers for over-budget, expired roots,
    /// tier overflow (`> K`), and unlinkable retired files (and preserving `needs_housekeeping`
    /// returning true after 1 unsealed segment).
    #[test]
    fn needs_bg_gc_batches_unsealed_segments_and_keeps_urgent_triggers_immediate() {
        let root = test_root();
        let mut payload = [0u8; 128];
        let mut store = must_ok(Driven::with(
            Sim::new(9401, Faults::default()),
            Path::new("/sim"),
            make_cfg(1, 1, false, Liveness::Reached, 32 << 20, &root),
            &root,
        ), "open");
        store.disable_auto_merge();

        // Commits 1..=TIER_SEGMENTS_MOST (4) small unsealed segments: `needs_housekeeping` is true,
        // `needs_bg_gc` stays false (no background GC spawn on every edit).
        let mut keys = [test_key(0); TIER_SEGMENTS_MOST + 1];
        for i in 0..TIER_SEGMENTS_MOST {
            let n = must_ok(u32::try_from(i), "tier index fits u32");
            let k = test_key(70_000 + n);
            keys[i] = k;
            fill_payload(70_000 + n, &mut payload);
            must_ok(store.put(k, Namespace::LOCAL, TAG, &payload), "put");
            must_ok(store.root_for("keep", &keys[..=i], ROOT_LIFE_NS), "root");
            store.release_lease();
            must_ok(store.commit_with(&[]), "commit");
            let now = store.driver().wall_ns();
            assert!(store.needs_housekeeping(now), "needs_housekeeping keeps single-unsealed semantics");
            assert!(!store.needs_bg_gc(now), "needs_bg_gc must not spawn bg GC for {} small unsealed segments", i + 1);
        }

        // Urgent trigger 1: over budget fires immediately even below unsealed count threshold.
        let now = store.driver().wall_ns();
        store.core_mut().set_cap(1);
        assert!(store.needs_bg_gc(now), "over-budget must trigger bg GC immediately");
        store.core_mut().set_cap(32 << 20);
        assert!(!store.needs_bg_gc(now), "back under budget clears bg GC trigger");

        // Urgent trigger 2: expired root fires immediately.
        let expires = store.core().roots_expiring()[0].2;
        assert!(!store.needs_bg_gc(expires - 1), "unexpired root does not trigger bg GC");
        assert!(store.needs_bg_gc(expires), "expired root must trigger bg GC immediately");

        // Urgent trigger 3: tier overflow (> K = 4 in tier 0) fires immediately.
        let k_over = test_key(70_999);
        keys[TIER_SEGMENTS_MOST] = k_over;
        fill_payload(70_999, &mut payload);
        must_ok(store.put(k_over, Namespace::LOCAL, TAG, &payload), "put over K");
        must_ok(store.root_for("keep", &keys, ROOT_LIFE_NS), "root over K");
        store.release_lease();
        must_ok(store.commit_with(&[]), "commit over K");
        let now = store.driver().wall_ns();
        assert!(store.needs_bg_gc(now), "tier overflow (> K) must trigger bg GC immediately");
    }
}

#[cfg(test)]
mod par_commit_and_open_dst_tests {
    use super::{
        Batch, ContentId, Driven, FileName, Holder, Key, Liveness, Namespace, Par, Path,
        PlainConfig, Serial, StoreError, TAGS, Tag,
    };
    use crate::{must_ok, must_some};
    use super::super::{
        core::{LockStep, ROOT_LIFE_NS},
        par::ShuffledPar,
        test_root,
    };
    use blaze_core::sim::{Faults, Sim};
    use blaze_mem::Frame;

    const TAG: Tag = Tag(1);

    fn par_cfg<'a>(n: u64, boot: u64, liveness: Liveness, root: &'a Frame) -> PlainConfig<&'a Frame> {
        let mut writes = Vec::new_in(root);
        writes.push(Namespace::LOCAL);
        let mut reads = Vec::new_in(root);
        reads.push(Namespace::LOCAL);
        PlainConfig {
            dir: must_some(FileName::new("plain"), "dir"),
            tags: n * TAGS,
            cap_bytes: u64::MAX,
            boot,
            nonce: 17_000 + n,
            durable: true,
            machine: PlainConfig::empty_machine(root),
            writes,
            reads,
            liveness,
            lock_step: LockStep::Backoff,
        }
    }

    fn k(n: u32) -> Key {
        Key(ContentId::of("sota12 par dst key", &n.to_le_bytes()))
    }

    fn payload_bytes(seed: u32, len: usize, root: &Frame) -> Vec<u8, &Frame> {
        let mut out = Vec::with_capacity_in(len, root);
        for i in 0..len {
            let b = seed.to_le_bytes()[0].wrapping_mul(37).wrapping_add(i.to_le_bytes()[0].wrapping_mul(13));
            out.push(b);
        }
        out
    }

    /// Runs a multi-segment workload exercising EVERY parallel CAS seam:
    /// 1. Commit 1: 4200 x 64B (~268 KiB) via `Batch` -> triggers `seal_entries_par` (>= 128 KiB)
    ///    and builds its Ribbon filter from the sorted keys.
    /// 2. Commit 2: 40 new x 8 KiB (~320 KiB) + 24 already-committed duplicates + 8 intra-batch
    ///    duplicates via `Batch` + indexed reach root + direct root -> triggers `check_committed_par`
    ///    (>= 32 keys), `seal_entries_par`, and `reused_par`.
    /// 3. Crash/reboot (`boot: 1 -> 2`) without sealing + `Driven::with_par` + `map_all_par` ->
    ///    triggers `Verified::check_par` -> `format::check_segment_par` on both >= 128 KiB segments.
    ///
    /// Returns the reopened driver, committed segment IDs, and Ribbon bytes before the cut.
    fn run_workload<'a, P: Par>(
        sim_seed: u64,
        par: &P,
        root: &'a Frame,
    ) -> (Driven<Sim, &'a Frame>, Vec<u64, &'a Frame>, std::vec::Vec<u8>) {
        let mut store = must_ok(Driven::with_par(
            Sim::new(sim_seed, Faults::default()),
            Path::new("/sim"),
            par_cfg(1, 1, Liveness::Reached, root),
            root,
            par,
        ), "boot 1 open");
        store.disable_auto_merge();

        // Commit 1: 4200 records x 64 bytes = 268,800 bytes (> 128 KiB and >= 4096 keys).
        let mut batch1 = Batch::new(Namespace::LOCAL);
        let mut small = [0u8; 64];
        for i in 0..4200u32 {
            for (j, slot) in small.iter_mut().enumerate() {
                *slot = i.to_le_bytes()[0].wrapping_mul(29).wrapping_add(j.to_le_bytes()[0]);
            }
            must_ok(batch1.put(k(i), TAG, &small), "batch1 put");
        }
        let c1 = must_ok(store.commit_with_par(&[&batch1], par), "commit 1");
        assert_eq!(c1.segments.len(), 1);

        // Commit 2: 40 new records x 8 KiB (320 KiB) + 24 already-committed duplicates + 8
        // intra-batch duplicates (exercising parallel TwoValues + SkipSame + seal_entries_par).
        let mut batch2a = Batch::new(Namespace::LOCAL);
        let mut batch2b = Batch::new(Namespace::LOCAL);
        let mut root_keys: Vec<Key, &Frame> = Vec::with_capacity_in(64, root);
        for i in 0..40u32 {
            let key = k(10_000 + i);
            let buf = payload_bytes(10_000 + i, 8192, root);
            must_ok(batch2a.put(key, TAG, buf.as_slice()), "batch2a new");
            if i < 8 {
                must_ok(batch2b.put(key, TAG, buf.as_slice()), "batch2b intra-batch dup");
            }
            root_keys.push(key);
        }
        for i in 0..24u32 {
            for (j, slot) in small.iter_mut().enumerate() {
                *slot = i.to_le_bytes()[0].wrapping_mul(29).wrapping_add(j.to_le_bytes()[0]);
            }
            must_ok(batch2b.put(k(i), TAG, &small), "batch2b committed dup");
            root_keys.push(k(i));
        }
        let c2 = must_ok(store.commit_with_par(&[&batch2a, &batch2b], par), "commit 2");
        assert_eq!(c2.segments.len(), 1);

        // Commit 3: pin an indexed root and a direct root referencing both segments.
        let mut indexes = Vec::with_capacity_in(16, root);
        for keys in root_keys.chunks(4) {
            indexes.push(must_ok(store.index(keys), "index"));
        }
        must_ok(store.root_through("par.reach", &indexes, ROOT_LIFE_NS), "root_through");
        must_ok(store.root_for("par.answer", &[k(0), k(10_000)], ROOT_LIFE_NS), "root_for");
        let c3 = must_ok(store.commit_with_par(&[], par), "commit 3 roots");

        let mut seg_ids = Vec::with_capacity_in(3, root);
        seg_ids.extend_from_slice(&c1.segments);
        seg_ids.extend_from_slice(&c2.segments);
        seg_ids.extend_from_slice(&c3.segments);

        // Simulate crash / reboot (boot 1 -> boot 2, unsealed segments) and verify via check_segment_par.
        let mut sim = store.into_driver();
        let ribbon = sim.contents(&must_some(FileName::new("plain/ribbon"), "ribbon path"));
        assert!(!sim.exists(&must_some(FileName::new("plain/bloom"), "legacy path")));
        super::super::sidecar_tests::assert_indexed_root_filter(&ribbon);
        sim.crash();
        let mut reopened = must_ok(Driven::with_par(
            sim,
            Path::new("/sim"),
            par_cfg(2, 2, Liveness::Reached, root),
            root,
            par,
        ), "boot 2 reopen");
        must_ok(reopened.map_all_par_for_maintenance(par), "boot 2 map_all_par_for_maintenance");
        assert!(reopened.core().checks().full >= 2, "cold boot must verify unsealed segments");
        assert!(must_ok(reopened.scrub(), "scrub").is_empty(), "scrub must find zero corrupt records");

        // Spot-check payloads from both large segments.
        let g1 = must_some(must_ok(reopened.get(&k(4199)), "get k(4199)"), "present");
        assert_eq!(reopened.got(g1).bytes.len(), 64);
        let g2 = must_some(must_ok(reopened.get(&k(10_039)), "get k(10_039)"), "present");
        let want2 = payload_bytes(10_039, 8192, root);
        assert_eq!(reopened.got(g2).bytes, want2.as_slice());

        (reopened, seg_ids, ribbon)
    }

    #[test]
    fn shuffled_par_matches_serial_bit_for_bit_across_large_commits_ribbon_roots_and_cold_reopen() {
        let root = test_root();
        let (serial_store, serial_segs, serial_ribbon) = run_workload(4242, &Serial, &root);
        let serial_gen = serial_store.core().generation();
        let serial_roots = serial_store.core().roots();
        let serial_mapped_count = serial_store.core().mapped_count();
        let mut serial_indexes: Vec<Vec<u8, &Frame>, &Frame> = Vec::with_capacity_in(serial_mapped_count, &root);
        let mut serial_seg_bytes: Vec<Vec<u8, &Frame>, &Frame> = Vec::with_capacity_in(serial_mapped_count, &root);
        for i in 0..serial_mapped_count {
            let mapped = serial_store.core().mapped_at(i);
            let mut run_copy = Vec::with_capacity_in(mapped.run().len(), &root);
            run_copy.extend_from_slice(mapped.run());
            serial_indexes.push(run_copy);
            let mut bytes_copy = Vec::with_capacity_in(mapped.bytes().len(), &root);
            bytes_copy.extend_from_slice(mapped.bytes());
            serial_seg_bytes.push(bytes_copy);
        }
        let serial_sim = serial_store.into_driver();
        let ribbon_file = must_some(FileName::new("plain/ribbon"), "ribbon name");
        let legacy_file = must_some(FileName::new("plain/bloom"), "legacy name");
        let head_file = must_some(FileName::new("plain/head"), "head name");
        let serial_head = serial_sim.contents(&head_file);
        assert!(serial_ribbon.starts_with(b"BLPR"), "Ribbon sidecar must be written");
        assert!(!serial_sim.exists(&legacy_file));

        for shuffle_seed in 0..4u64 {
            let par = ShuffledPar::from_seed(8, 0x507a_1200 + shuffle_seed);
            let (par_store, par_segs, par_ribbon) = run_workload(4242, &par, &root);
            assert_eq!(par_segs.as_slice(), serial_segs.as_slice(), "seed {shuffle_seed}: segment IDs must match Serial");
            assert_eq!(par_store.core().generation(), serial_gen, "seed {shuffle_seed}: generation must match Serial");
            assert_eq!(par_store.core().roots(), serial_roots, "seed {shuffle_seed}: roots must match Serial");
            assert_eq!(par_store.core().mapped_count(), serial_mapped_count, "seed {shuffle_seed}: mapped count must match Serial");

            for i in 0..serial_mapped_count {
                let mapped = par_store.core().mapped_at(i);
                assert_eq!(mapped.run(), serial_indexes[i].as_slice(), "seed {shuffle_seed} seg {i}: index bytes must match Serial bit-for-bit");
                assert_eq!(mapped.bytes(), serial_seg_bytes[i].as_slice(), "seed {shuffle_seed} seg {i}: segment bytes must match Serial bit-for-bit");
            }

            let par_sim = par_store.into_driver();
            for &id in serial_segs.iter() {
                let seg_name = must_some(FileName::new(&format!("plain/seg-{id:016x}")), "seg name");
                assert_eq!(
                    par_sim.contents(&seg_name),
                    serial_sim.contents(&seg_name),
                    "seed {shuffle_seed}: on-disk segment {id:016x} must match Serial bit-for-bit",
                );
            }
            assert_eq!(
                par_ribbon,
                serial_ribbon,
                "seed {shuffle_seed}: Ribbon sidecar must match Serial bit-for-bit",
            );
            assert_eq!(par_sim.contents(&ribbon_file), serial_sim.contents(&ribbon_file));
            assert!(!par_sim.exists(&legacy_file));
            assert_eq!(
                par_sim.contents(&head_file),
                serial_head,
                "seed {shuffle_seed}: head file must match Serial bit-for-bit",
            );
        }
    }

    #[test]
    fn shuffled_par_two_values_collision_order_matches_serial_deterministically() {
        let root = test_root();

        let seed_base = |sim_seed: u64| -> Driven<Sim, &Frame> {
            let mut store = must_ok(Driven::with(
                Sim::new(sim_seed, Faults::default()),
                Path::new("/sim"),
                par_cfg(1, 1, Liveness::Everything, &root),
                &root,
            ), "open");
            let mut base = Batch::new(Namespace::LOCAL);
            for i in 0..64u32 {
                let buf = payload_bytes(i, 128, &root);
                must_ok(base.put(k(i), TAG, buf.as_slice()), "base put");
            }
            must_ok(store.commit_with(&[&base]), "base commit");
            store
        };

        // Case A: multiple Committed collisions + a later ThisProcess collision -> first sorted key wins.
        let build_case_a = || -> (Batch, Batch) {
            let mut sorted_keys: Vec<(Key, u32), &Frame> = Vec::with_capacity_in(48, &root);
            for i in 0..48u32 {
                sorted_keys.push((k(i), i));
            }
            sorted_keys.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
            let mut b1 = Batch::new(Namespace::LOCAL);
            let mut b2 = Batch::new(Namespace::LOCAL);
            for (pos, &(key, id)) in sorted_keys.iter().enumerate() {
                let mut buf = payload_bytes(id, 128, &root);
                if pos == 5 || pos == 22 || pos == 41 {
                    buf[pos % 128] ^= 0xff;
                }
                must_ok(b1.put(key, TAG, buf.as_slice()), "b1 put");
                if pos == 30 {
                    buf[7] ^= 0x5a;
                    must_ok(b2.put(key, TAG, buf.as_slice()), "b2 this-proc clash");
                }
            }
            (b1, b2)
        };

        let (ba1, ba2) = build_case_a();
        let serial_err_a = match seed_base(5101).commit_with_par(&[&ba1, &ba2], &Serial) {
            Err(StoreError::TwoValues(tv)) => tv,
            other => panic!("expected serial TwoValues in Case A, got {other:?}"),
        };
        assert_eq!(serial_err_a.held, Holder::Committed);

        for shuffle_seed in 0..8u64 {
            let par = ShuffledPar::from_seed(8, 0x7000 + shuffle_seed);
            let par_err_a = match seed_base(5101).commit_with_par(&[&ba1, &ba2], &par) {
                Err(StoreError::TwoValues(tv)) => tv,
                other => panic!("seed {shuffle_seed}: expected par TwoValues in Case A, got {other:?}"),
            };
            assert_eq!(par_err_a, serial_err_a, "seed {shuffle_seed}: Case A TwoValues must match Serial");
        }

        // Case B: ThisProcess collision at sorted index 3 BEFORE Committed collisions at 12 and 35.
        let build_case_b = || -> (Batch, Batch) {
            let mut sorted_keys: Vec<(Key, u32), &Frame> = Vec::with_capacity_in(48, &root);
            for i in 0..48u32 {
                sorted_keys.push((k(i), i));
            }
            sorted_keys.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
            let mut b1 = Batch::new(Namespace::LOCAL);
            let mut b2 = Batch::new(Namespace::LOCAL);
            for (pos, &(key, id)) in sorted_keys.iter().enumerate() {
                let mut buf = payload_bytes(id, 128, &root);
                if pos == 12 || pos == 35 {
                    buf[pos % 128] ^= 0xff;
                }
                must_ok(b1.put(key, TAG, buf.as_slice()), "b1 put");
                if pos == 3 {
                    buf[11] ^= 0xa5;
                    must_ok(b2.put(key, TAG, buf.as_slice()), "b2 early this-proc clash");
                }
            }
            (b1, b2)
        };

        let (bb1, bb2) = build_case_b();
        let serial_err_b = match seed_base(5102).commit_with_par(&[&bb1, &bb2], &Serial) {
            Err(StoreError::TwoValues(tv)) => tv,
            other => panic!("expected serial TwoValues in Case B, got {other:?}"),
        };
        assert_eq!(serial_err_b.held, Holder::ThisProcess);

        for shuffle_seed in 0..8u64 {
            let par = ShuffledPar::from_seed(8, 0x8000 + shuffle_seed);
            let par_err_b = match seed_base(5102).commit_with_par(&[&bb1, &bb2], &par) {
                Err(StoreError::TwoValues(tv)) => tv,
                other => panic!("seed {shuffle_seed}: expected par TwoValues in Case B, got {other:?}"),
            };
            assert_eq!(par_err_b, serial_err_b, "seed {shuffle_seed}: Case B TwoValues must match Serial");
        }
    }
}

#[cfg(all(test, target_os = "macos"))]
mod macos_backup_exclusion_tests {
    use std::os::fd::AsRawFd as _;
    use std::os::unix::fs::MetadataExt as _;

    use super::{ContentId, Driven, Global, Key, Namespace, Native, Settings, Tag};
    use crate::must_ok;
    use super::super::test_root;

    #[test]
    fn exclude_from_backup_sets_xattr_and_spotlight_marker_idempotently_and_store_scans_cleanly() {
        const NAME: &core::ffi::CStr = c"com.apple.metadata:com_apple_backup_excludeItem";
        const VALUE: &[u8] = b"bplist00_\x10\x11com.apple.backupd\x08\x00\x00\x00\x00\x00\x00\x01\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x1c";

        let base = std::env::temp_dir().join(format!(
            "blaze-cas-exclude-backup-{}-{}",
            std::process::id(),
            blaze_core::system_wall_ns()
        ));
        must_ok(std::fs::create_dir(&base), "create a fresh test directory");

        // First call sets the Time Machine xattr and creates the 0-byte Spotlight marker.
        must_ok(Driven::<Native, Global>::exclude_from_backup(&base), "first exclude_from_backup");

        let fd = must_ok(std::fs::File::open(&base), "open dir");
        let mut buf = [0u8; 128];
        let capacity = buf.len();
        // SAFETY: `fd` stays open and `NAME` is a static C string. The synchronous call has
        // exclusive access to all `capacity` bytes of `buf` and retains no pointer.
        let got = unsafe {
            blaze_sys::posix::proc::fgetxattr(fd.as_raw_fd(), NAME.as_ptr(), buf.as_mut_ptr().cast(), capacity, 0, 0)
        };
        assert_eq!(got, must_ok(isize::try_from(VALUE.len()), "value len"), "Time Machine xattr length must match");
        assert_eq!(&buf[..VALUE.len()], VALUE, "Time Machine xattr value must match tmutil binary plist");

        let marker = base.join(".metadata_never_index");
        let meta1 = must_ok(std::fs::symlink_metadata(&marker), "Spotlight marker must exist");
        assert!(meta1.is_file() && meta1.len() == 0, "Spotlight marker must be an empty regular file");
        let dir_meta1 = must_ok(std::fs::symlink_metadata(&base), "dir stat 1");
        let dir_ctime1 = (dir_meta1.ctime(), dir_meta1.ctime_nsec());
        let marker_ino1 = meta1.ino();

        // Second call is idempotent: succeeds without rewriting the xattr or recreating the marker.
        must_ok(Driven::<Native, Global>::exclude_from_backup(&base), "second exclude_from_backup");
        let meta2 = must_ok(std::fs::symlink_metadata(&marker), "Spotlight marker still exists");
        assert_eq!(meta2.ino(), marker_ino1, "idempotent call must not recreate .metadata_never_index");
        let dir_meta2 = must_ok(std::fs::symlink_metadata(&base), "dir stat 2");
        let dir_ctime2 = (dir_meta2.ctime(), dir_meta2.ctime_nsec());
        assert_eq!(dir_ctime2, dir_ctime1, "idempotent call must skip setxattr metadata write");

        // Opening and committing a real plain store in a directory with `.metadata_never_index`
        // scans and operates cleanly without tripping unknown-file handling.
        let root = test_root();
        let settings = Settings { durable: false, ..Settings::default() };
        let mut store = must_ok(Driven::open(&base, &settings, &root), "Driven::open with backup exclusion");
        let plain_marker = base.join("plain/.metadata_never_index");
        assert!(must_ok(std::fs::symlink_metadata(&plain_marker), "plain marker").is_file());
        let k = Key(ContentId::of("macos backup exclusion store test", b"k1"));
        match store.put(k, Namespace::LOCAL, Tag(1), b"hello-excluded-store") {
            Ok(_) => {}
            Err(why) => panic!("put failed: {why}"),
        }
        match store.commit(&[]) {
            Ok(_) => {}
            Err(why) => panic!("commit failed: {why}"),
        }
        match store.compact(1) {
            Ok(_) => {}
            Err(why) => panic!("compact failed: {why}"),
        }
        let found = match store.get(&k) {
            Ok(Some(found)) => found,
            Ok(None) => panic!("record missing after commit"),
            Err(why) => panic!("get failed: {why}"),
        };
        assert_eq!(store.got(found).bytes, b"hello-excluded-store");

        drop(store);
        must_ok(std::fs::remove_dir_all(&base), "remove the test directory");
    }
}
