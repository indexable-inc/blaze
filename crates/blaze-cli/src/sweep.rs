//! The sweep follows what was read; nothing walks the checkout (drive.md, "The system side").
//!
//! The leaf table (the pointer file's second part, seal.rs) holds exactly what the last answer
//! read, as rows ([`Leaf`]): each source file the walk opened (a crate root, or a `mod x;` slot,
//! whose `x/mod.rs` probe rides in its row), each manifest the workspace's layout read or found
//! absent, and each directory it listed, by the digest of the names it was handed. A repeat
//! ([`Follow`]) stats those paths and nothing else: its cost is in proportion to what the build
//! reads, and a path no row names (`.venv`, `target`, a symlinked `.claude`) is never touched. A
//! file is read and hashed only when its [`Stamp`] does not prove it unchanged: unknown,
//! different, or racy (changed within the clock's granularity of the sweep). A directory is
//! listed again only when its own stamp moved. A new file matters only if something probes for
//! it, which is Rust's rule: a `mod x;` probes `x.rs` and `x/mod.rs`, a manifest's layout probes
//! the manifests and lists the directories it names.
//!
//! A cold run (no table) has nothing to follow: the layout discovers forward from the root
//! manifest (units.rs), and the drive opens each file as a record names it (`Effect::Open`,
//! [`probe_slot`], [`opened`]); each read or probe becomes a row ([`Rows`]). Stamps come from a [`Stamps`]
//! strategy (rule 78): [`FromMeta`] in the binary, the simulation's own in the test.

use blaze_build_script::guarded::GuardedVec;
use blaze_drive::{WireError, WireWhy};
use blaze_ids::ContentId;
use blaze_own::{AllocFailure, Arena, BTreeMap, Vec, cap};
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, FsKind, Meta, ReadWrite};
use bstd::int::idx;
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;
use crate::home::{self, Older};
use crate::work::Unread;

/// Files in the runner's fact mount use absolute logical names. Checkout file observations
/// can only create relative names (engine_script_reads.rs `observed`). No part of a saved
/// question is ever opened as a host path.
pub(crate) const FACT_MOUNT: &str = "/blaze/facts/";
pub(crate) const REPLY_FILES: &str = "/blaze/facts/reply/";
pub(crate) const SHIM_FILE: &str = "/blaze/facts/bin/blaze-fact-shim";
pub(crate) const PINS_FILE: &str = "/blaze/facts/pins";
pub(crate) const EXECUTOR_FILE: &str = "/blaze/facts/executor";
const C_PROBE_RECORD_PREFIX: &[u8] = b"build-script/records/c-probe/";

/// The command reads the pins once, however many question files share them. These are the
/// same pins used by ScriptSetup::open before a script can receive a successful reply.
#[derive(Default)]
struct FactFiles<'a> {
    setting: Option<blaze_proc_macro::spawn_route::SpawnSetting>,
    exe_dir: Option<&'a str>,
    home: Option<(&'a Cx, &'a Dir<ReadWrite>)>,
    /// Host `$HOME` path string (for computing the Nix runtime closure identity on NixOS when a
    /// `cc-probe` leaf row is followed).
    home_path: Option<&'a str>,
    /// Lazy active SDK identity digest (`facts::sdk_id_digest`): resolved at most once when a
    /// `cc-probe` leaf row is actually followed (zero overhead on pure-Rust workspaces). Real
    /// SDK resolution failures propagate as `Err(CliError)` instead of substituting an empty SDK.
    sdk_digest: Option<&'a dyn Fn() -> Result<[u8; 32], CliError>>,
    cached_sdk: Option<[u8; 32]>,
    #[cfg(target_os = "linux")]
    root_reader: Option<bstd::procs::hermetic::RootReader>,
}

/// Reads a sealed `c-probe/<64-hex>` record from the command's `.blaze` home capability after
/// verifying the subject's `(answerer, clang, sdk)` against the active command's hermetic answerer
/// (including the Nix runtime closure on NixOS), `pins/clang.json` host pin, and active SDK
/// identity, capping on-disk size before allocating.
fn read_c_probe_reply(
    home: Option<(&Cx, &Dir<ReadWrite>)>,
    parsed: blaze_build_script::facts::CcProbeSubject,
    key_hex: &str,
    active_answerer: &ContentId,
    active_sdk: &[u8; 32],
    alloc: blaze_own::Alloc<'_>,
) -> Result<ContentId, CliError> {
    let Some(active_pin) = blaze_proc_macro::probe_clang::active_clang_pin(crate::graph::TRIPLE) else {
        return Ok(crate::engine_script_reads::NONE);
    };
    read_c_probe_reply_with(home, parsed, key_hex, active_answerer, &active_pin, active_sdk, alloc)
}

fn read_c_probe_reply_with(
    home: Option<(&Cx, &Dir<ReadWrite>)>,
    parsed: blaze_build_script::facts::CcProbeSubject,
    key_hex: &str,
    active_answerer: &ContentId,
    active_pin: &[u8; 32],
    active_sdk: &[u8; 32],
    alloc: blaze_own::Alloc<'_>,
) -> Result<ContentId, CliError> {
    if parsed.answerer != *active_answerer || parsed.clang != *active_pin || parsed.sdk != *active_sdk {
        return Ok(crate::engine_script_reads::NONE);
    }
    let Some((cx, dir)) = home else {
        return Ok(crate::engine_script_reads::NONE);
    };
    if key_hex.len() != 64 || !key_hex.is_ascii() {
        return Ok(crate::engine_script_reads::NONE);
    }
    let mut path_buf = [0u8; C_PROBE_RECORD_PREFIX.len() + 64];
    path_buf[..C_PROBE_RECORD_PREFIX.len()].copy_from_slice(C_PROBE_RECORD_PREFIX);
    path_buf[C_PROBE_RECORD_PREFIX.len()..].copy_from_slice(key_hex.as_bytes());
    let Ok(path_str) = core::str::from_utf8(&path_buf) else {
        return Ok(crate::engine_script_reads::NONE);
    };
    let Ok(rel) = Path::new(path_str) else {
        return Ok(crate::engine_script_reads::NONE);
    };
    let file = match dir.open_read(cx, &rel) {
        Ok(file) => file,
        Err(error) if error.kind == FsKind::NotFound => return Ok(crate::engine_script_reads::NONE),
        Err(error) => return Err(CliError::Fs(error)),
    };
    let len_u64 = match file.len(cx) {
        Ok(len) => len,
        Err(error) if error.kind == FsKind::NotFound => return Ok(crate::engine_script_reads::NONE),
        Err(error) => return Err(CliError::Fs(error)),
    };
    if len_u64 > blaze_proc_macro::probe_clang::MAX_RECORD_BYTES {
        return Ok(crate::engine_script_reads::NONE);
    }
    let Ok(len) = usize::try_from(len_u64) else {
        return Ok(crate::engine_script_reads::NONE);
    };
    let mut raw = with alloc = alloc {
        let mut raw = crate::guarded::Scratch::with_capacity(len);
        raw.resize(len, 0u8);
        raw
    };
    // Accumulate until `len` bytes or a zero-length read proves EOF so short positional reads on
    // FUSE/network filesystems never truncate a valid record and spuriously invalidate the fact.
    let mut filled = 0usize;
    while filled < len {
        let Ok(step_off) = u64::try_from(filled) else {
            return Ok(crate::engine_script_reads::NONE);
        };
        let Some(dst) = raw.as_mut_slice().get_mut(filled..) else {
            break;
        };
        let n = match file.read_into(dst, step_off).wait(cx) {
            Ok(n) => n,
            Err(error) if error.kind == FsKind::NotFound => return Ok(crate::engine_script_reads::NONE),
            Err(error) => return Err(CliError::Fs(error)),
        };
        if n == 0 {
            break;
        }
        filled += n;
    }
    raw.truncate(filled);
    let Some(body) = blaze_proc_macro::record::unseal_record(raw.as_slice()) else {
        return Ok(crate::engine_script_reads::NONE);
    };
    let Ok(answer) = blaze_build_script::c_tasks_probe::decode_answer(body, alloc) else {
        return Ok(crate::engine_script_reads::NONE);
    };
    Ok(blaze_build_script::c_tasks_probe::canonical_reply_digest(&answer))
}

impl<'a> FactFiles<'a> {
    fn active_sdk_digest(&mut self) -> Result<[u8; 32], CliError> {
        if let Some(cached) = self.cached_sdk {
            return Ok(cached);
        }
        let digest = match self.sdk_digest {
            Some(resolve) => resolve()?,
            None => blaze_build_script::facts::sdk_id_digest(""),
        };
        self.cached_sdk = Some(digest);
        Ok(digest)
    }

    fn active_answerer_id(&mut self, alloc: blaze_own::Alloc<'_>) -> Result<ContentId, CliError> {
        #[cfg(target_os = "linux")]
        {
            // Recompute live on every saved `cc-probe` leaf (matching `HermeticClangProbe::id`) so a
            // mid-sweep `/run/current-system` switch cannot let later leaves pass under the old closure,
            // while still reusing `self.root_reader` across leaves.
            let id = match (self.home, self.home_path) {
                (Some((cx, home_dir)), Some(home)) => {
                    if self.root_reader.as_ref().map_or(true, |r| r.is_stalled()) {
                        let created = bstd::procs::hermetic::RootReader::new(cx).map_err(|_| {
                            CliError::Text { what: "cannot open root reader for c-probe runtime closure identity" }
                        })?;
                        self.root_reader = Some(created);
                    }
                    let elf_dir = Path::new("build-script/records/elf-inodes-v1")
                        .ok()
                        .map(|rel| home_dir.subdir(&rel));
                    let computed = match self.root_reader.as_ref() {
                        Some(reader) => blaze_proc_macro::probe_clang::HermeticClangProbe::strategy_id_for_home_with(
                            reader,
                            elf_dir.as_ref(),
                            cx,
                            home,
                            crate::graph::TRIPLE,
                            alloc,
                        ),
                        None => blaze_proc_macro::probe_clang::HermeticClangProbe::strategy_id_for_home(
                            cx,
                            home,
                            crate::graph::TRIPLE,
                            alloc,
                        ),
                    };
                    computed
                        .map_err(|_| CliError::Text { what: "cannot compute active c-probe runtime closure identity" })?
                        .unwrap_or_else(blaze_proc_macro::probe_clang::HermeticClangProbe::strategy_id)
                }
                (None, _) | (Some(_), None) => blaze_proc_macro::probe_clang::HermeticClangProbe::strategy_id(),
            };
            Ok(id)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = alloc;
            Ok(blaze_proc_macro::probe_clang::default_answerer_strategy_id())
        }
    }

    fn read(&mut self, path: &str, alloc: blaze_own::Alloc<'_>) -> Result<ContentId, CliError> {
        if let Some(subject) = path.strip_prefix(REPLY_FILES) {
            if let Some(parsed) = blaze_build_script::facts::parse_cc_probe_subject(subject) {
                if let Some(key_hex) = subject.rsplit('\n').next() {
                    let active_sdk = self.active_sdk_digest()?;
                    let active_answerer = self.active_answerer_id(alloc)?;
                    return read_c_probe_reply(self.home, parsed, key_hex, &active_answerer, &active_sdk, alloc);
                }
            }
        }
        if path == SHIM_FILE {
            let installed = || {
                if let Some(dir) = self.exe_dir {
                    return Ok::<_, CliError>(std::path::Path::new(dir).join(blaze_build_script::fact_shim::SHIM_NAME));
                }
                let exe = std::env::current_exe().map_err(|_| CliError::Text { what: "cannot locate blaze to follow the native fact shim image" })?;
                let dir = exe.parent().ok_or_else(|| CliError::Text { what: "blaze has no parent folder for its native fact shim" })?;
                Ok::<_, CliError>(dir.join(blaze_build_script::fact_shim::SHIM_NAME))
            };
            #[cfg(test)]
            let shim = self.exe_dir.is_none().then(|| TEST_FACT_INPUTS.with_borrow(|inputs| inputs.as_ref().and_then(|(_, path)| path.clone()))).flatten().map_or_else(installed, Ok)?;
            #[cfg(not(test))]
            let shim = installed()?;
            return match blaze_proc_macro::native_facts::image_digest(&shim) {
                Ok(digest) => Ok(digest),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(crate::engine_script_reads::NONE),
                Err(error) => Err(CliError::FactShim { kind: error.kind() }),
            };
        }
        use blaze_proc_macro::fact_pins::{FactNow, command_spawn_setting, fact_now};
        let setting = if let Some(setting) = &mut self.setting {
            setting
        } else {
            let from_host = || command_spawn_setting(crate::graph::TRIPLE, alloc)
                .map_err(|_| CliError::Text { what: "cannot obtain the command's pinned userland and clang setting to replay a build-script fact" });
            #[cfg(test)]
            let read = TEST_FACT_INPUTS.with_borrow(|inputs| inputs.as_ref().map(|(pins, _)| blaze_proc_macro::spawn_route::SpawnSetting::facts_only(pins.clone())))
                .map_or_else(from_host, Ok)?;
            #[cfg(not(test))]
            let read = from_host()?;
            self.setting.insert(read)
        };
        if path == PINS_FILE {
            return Ok(blaze_proc_macro::native_facts::pins_digest(setting.pins.as_ref(), alloc));
        }
        if path == EXECUTOR_FILE {
            return Ok(setting.executor_id(alloc).unwrap_or(crate::engine_script_reads::NONE));
        }
        let subject = path.strip_prefix(REPLY_FILES).ok_or_else(|| CliError::Text { what: "unknown file in the saved build-script fact mount" })?;
        match fact_now(subject, setting.pins.as_ref(), alloc) {
            FactNow::Answer(Some(answer)) => Ok(answer),
            FactNow::Answer(None) | FactNow::NoPins => Ok(crate::engine_script_reads::NONE),
            FactNow::NotAFact => Err(CliError::Text { what: "saved build-script reply names no question in the pinned fact table" }),
        }
    }
}

#[cfg(test)]
type TestFactInputs = (blaze_proc_macro::spawn_route::FactPins, Option<std::path::PathBuf>);
#[cfg(test)]
std::thread_local! {
    static TEST_FACT_INPUTS: core::cell::RefCell<Option<TestFactInputs>> = const { core::cell::RefCell::new(None) };
}
#[cfg(test)]
pub(crate) fn with_fact_inputs<R>(pins: &blaze_proc_macro::spawn_route::FactPins, image: Option<&std::path::Path>, run: impl FnOnce() -> R) -> R {
    struct Restore(Option<TestFactInputs>);
    impl Drop for Restore {
        fn drop(&mut self) { TEST_FACT_INPUTS.set(self.0.take()); }
    }
    let _restore = Restore(TEST_FACT_INPUTS.replace(Some((pins.clone(), image.map(std::path::Path::to_owned)))));
    run()
}

/// What a stat says of a file, enough to prove it unchanged when every part is equal: git's
/// index fields less the mode and owner, which a content id does not depend on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stamp {
    pub len: u64,
    /// The last change of the content, and of the inode, in ns since the epoch.
    pub mtime_ns: u64,
    pub ctime_ns: u64,
    pub ino: u64,
    pub dev: u64,
}

impl Stamp {
    /// Bytes in a leaf row.
    const BYTES: usize = 40;

    /// The stamp proves the content only when its last change is more than `granularity` before
    /// the sweep began: a change after the stat, in the same tick, would leave the stamp equal.
    pub fn settled(self, swept_at_ns: u64, granularity_ns: u64) -> bool {
        self.mtime_ns.max(self.ctime_ns).saturating_add(granularity_ns) < swept_at_ns
    }

    fn put(self, out: &mut Vec<u8, &Frame>) {
        for part in [self.len, self.mtime_ns, self.ctime_ns, self.ino, self.dev] {
            out.extend_from_slice(&part.to_le_bytes());
        }
    }

    fn get(bytes: &[u8]) -> Option<Stamp> {
        let mut words = bytes.chunks_exact(8);
        let mut part = || {
            let [a, b, c, d, e, f, g, h] = *words.next()? else { return None };
            Some(u64::from_le_bytes([a, b, c, d, e, f, g, h]))
        };
        Some(Stamp { len: part()?, mtime_ns: part()?, ctime_ns: part()?, ino: part()?, dev: part()? })
    }
}

/// Where a sweep's stamps come from, and the clock they are on.
pub trait Stamps {
    /// The stamp of what is at `path`, whose stat gave `meta`; `None` when unknown.
    fn stamp(&self, path: &str, meta: &Meta) -> Option<Stamp>;
    /// When the sweep began, on the stamps' clock.
    fn swept_at_ns(&self) -> u64;
    /// The coarsest step of the stamps' clock.
    fn granularity_ns(&self) -> u64;
    /// Whether a batched look ([`bstd::fs::Look`]) of a path proves it the version `old` was
    /// stamped of: a file (`dir` false) or a directory. `false`, the default: a source whose
    /// stamps are not the system's (a test's model) proves nothing by a look, and every row is
    /// statted one by one as before ([`Stamps::proves_by_looks`]).
    fn look_proves(&self, _old: Stamp, _look: &bstd::fs::Look, _dir: bool) -> bool {
        false
    }
    /// Whether [`Stamps::look_proves`] can prove anything: else no look is asked.
    fn proves_by_looks(&self) -> bool {
        false
    }
}

/// The stamps bstd's `Meta` gives, set against the wall clock the program is handed
/// ([`Clock::wall`]: the file system's time base, virtual in the simulation), read once as the
/// sweep begins.
#[derive(Clone, Copy)]
pub struct FromMeta {
    pub swept_at_ns: u64,
}

impl FromMeta {
    pub fn now(clock: &Clock) -> FromMeta {
        FromMeta { swept_at_ns: clock.wall().as_ns() }
    }
}

impl Stamps for FromMeta {
    fn stamp(&self, _: &str, meta: &Meta) -> Option<Stamp> {
        let it = meta.stamp;
        // An inode of 0 is a file system that gives none: its stamps prove nothing.
        (it.ino != 0).then_some(Stamp { len: it.len, mtime_ns: it.modified_ns, ctime_ns: it.changed_ns, ino: it.ino, dev: it.dev })
    }

    fn swept_at_ns(&self) -> u64 {
        self.swept_at_ns
    }

    fn granularity_ns(&self) -> u64 {
        // Linux's file times step with the kernel's tick (`current_time`, up to 10 ms at
        // HZ=100); APFS's in ns. The coarser, until bstd says the file system's.
        10_000_000
    }

    /// What a stat proves, no more and no less: the kind, and every part of the stamp equal
    /// to the look's (the length, both times, the inode and the device: blaze-core's batched
    /// stamp says the device as its stat's `Meta` does), the stamp settled; an inode of 0
    /// proves nothing (as [`FromMeta::stamp`]).
    fn look_proves(&self, old: Stamp, look: &bstd::fs::Look, dir: bool) -> bool {
        let kind = if dir { bstd::fs::EntryKind::Dir } else { bstd::fs::EntryKind::File };
        look.kind == kind
            && look.ino != 0
            && old == Stamp { len: look.len, mtime_ns: look.modified_ns, ctime_ns: look.changed_ns, ino: look.ino, dev: look.dev }
            && old.settled(self.swept_at_ns, self.granularity_ns())
    }

    fn proves_by_looks(&self) -> bool {
        true
    }
}

/// A file's content id: re-exported from `blaze_zir::FILE_ITEMS_DOMAIN` (one digest of a file in
/// the tree, single canonical home per Rule 30).
pub const FILE_DOMAIN: &str = blaze_zir::FILE_ITEMS_DOMAIN;

/// One copy of a verified spelling, shared by the sweep and the request's outline.
#[derive(Clone)]
pub(crate) struct SourceSnapshot {
    pub(crate) digest: ContentId,
    pub(crate) text: blaze_own::ThinStr<std::alloc::Global>,
}

impl SourceSnapshot {
    fn new(digest: ContentId, text: &str) -> Self {
        Self { digest, text: blaze_own::ThinStr::from_str_in(text, std::alloc::Global) }
    }

    pub(crate) fn verified(path: &str, digest: ContentId, text: &str) -> Self {
        cached_source(path.as_bytes(), |id| id == digest).unwrap_or_else(|| Self::new(digest, text))
    }
}

// Region outlines consume the sweep's digest but do not retain the spelling. Bridge the
// interval to the first reader with a bounded cache. A path selects candidates only. Even
// concurrent checkouts at the same path must match the exact edition-bound source digest.
struct SourceBucket {
    bytes: usize,
    entries: Vec<(ContentId, SourceSnapshot), std::alloc::Global>,
}

const BUCKET_BYTES: usize = 1 << 20;
const BUCKET_ENTRIES: usize = 256;
static SOURCES: [blaze_core::lock::Lock<SourceBucket>; 256] = [const {
    blaze_core::lock::Lock::new("sweep source snapshots", SourceBucket {
        bytes: 0, entries: Vec::new_in(std::alloc::Global),
    })
}; 256];

fn remember_source(path: &str, digest: ContentId, data: &[u8]) {
    if !edition::is_source_path(path) || data.len() > BUCKET_BYTES {
        return;
    }
    let Ok(text) = core::str::from_utf8(data) else { return };
    let id = blaze_drive::Name::file(path.as_bytes()).subject;
    let Some(source_bucket) = SOURCES.get(usize::from(id.0[0])) else { return };
    let mut bucket = source_bucket.lock();
    if bucket.entries.iter().any(|(key, source)| *key == id && source.digest == digest) {
        return;
    }
    let mut expired = 0;
    let mut retained = bucket.bytes;
    for (_, source) in bucket.entries.iter() {
        if retained + text.len() <= BUCKET_BYTES && bucket.entries.len() - expired < BUCKET_ENTRIES {
            break;
        }
        retained -= source.text.as_str().len();
        expired += 1;
    }
    drop(bucket.entries.drain(..expired));
    bucket.bytes = retained + text.len();
    bucket.entries.push((id, SourceSnapshot::new(digest, text)));
}

fn cached_source(path: &[u8], matches: impl Fn(ContentId) -> bool) -> Option<SourceSnapshot> {
    let id = blaze_drive::Name::file(path).subject;
    let bucket = SOURCES.get(usize::from(id.0[0]))?.lock();
    bucket.entries.iter().rev().find_map(|(key, source)| {
        (*key == id && matches(source.digest)).then(|| source.clone())
    })
}

pub(crate) fn outlined_source(one: &crate::engine_tasks::Outlined<'_>) -> Option<SourceSnapshot> {
    cached_source(&one.path, |digest| crate::engine_tasks::edition_source(digest, one.edition) == one.source)
}

const LISTING_DOMAIN: &str = "blaze-cli listing 1";
pub(crate) const BOTH_DOMAIN: &str = "blaze-cli module at both 1";
const UNITS_SOURCE_DOMAIN: &str = "blaze-cli units source 2";

/// What a row is of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum LeafKind {
    /// A source file the walk opened, by the path its part names: a crate root, or a `mod x;`
    /// slot `x.rs` ([`MODULE`]).
    Slot = 0,
    /// A manifest the layout read or probed.
    Manifest = 1,
    /// A directory the layout listed: the digest of the names it was handed ([`list_dir`]).
    Listing = 2,
    /// A directory under blaze's folder in the home (`<home>/.blaze`), by its path there: the
    /// proc-macro module store's listing ([`crate::macros::MODULE_LISTING`]), whose names are
    /// the modules there by identity (each renamed into place whole). A fact the answer reads
    /// outside the checkout: in the units' source, so the certificate and the dependency
    /// graph's source move when a module comes or goes, and a `MacroModule` lookup that found
    /// none is a filed failure asked again only then ([`read_home_listing`]).
    HomeListing = 3,
    /// A workspace member proc-macro crate's folder, whole (macro_files.rs): its id is
    /// `blaze_proc_macro::module::files_digest` of every file under it, the digest its module
    /// key holds. In the units' source, so an edit of any of its files moves the dependency
    /// graph's source and each `MacroModule` part's. No stamp of its own: it stands while every
    /// [`LeafKind::MacroFile`] and [`LeafKind::MacroFolder`] row beneath it does
    /// (`macro_files::proven`), so an unchanged crate is read no byte.
    MacroFiles = 4,
    /// A file of a member proc-macro crate: its stamp and its id (`FILE_DOMAIN`), read with the
    /// crate's digest from one read; followed as a manifest is.
    MacroFile = 5,
    /// A folder of a member proc-macro crate: its stamp and the [`listing_id`] of the entries
    /// the files digest walks (`macro_files::walked`); followed as a listing is, so a file made
    /// or removed beneath the crate moves a row.
    MacroFolder = 6,
    /// A checkout file or a file of the runner's [`FACT_MOUNT`]: its id the answer the run saw,
    /// the file's bytes as the sandbox digests them (engine_script_reads.rs). The script reads
    /// its `Given` cell; nothing of the layout does, so it moves no layout.
    ScriptFile = 7,
    /// A checkout folder a member's build script listed (`dir:`): its id the sandbox's listing
    /// answer, every entry one level (engine_script_reads.rs).
    ScriptListing = 8,
    /// A checkout path a member's build script stat'd (`stat:`): its id its kind, and a file's
    /// size; a folder's does not depend on what is in it (engine_script_reads.rs).
    ScriptStat = 9,
    /// A git fact a member's build script asked (`git:`): its id the answer the run saw, as the
    /// sandbox digests it (engine_script_reads.rs `ReadKind::Git`). Read from `.git` files the
    /// journal may not see, so it is always followed (journal_sweep.rs).
    ScriptGit = 10,
    /// Active dependency build-script probe/pin identity (`DepProbeIdentity`, `POST_GRAPH_MACRO`
    /// flag), recorded ONLY when the workspace has at least one probe-dependent `MacroModule`.
    /// Always followed so certificate hits validate live derived-fact pins / SDK / Linux clang
    /// runtime closure AND populate `SharedCommandProbes` for start-time runners
    /// (`run`/`test`/`export`), while workspaces without probe-dependent `MacroModule`s emit no
    /// row and pay zero overhead.
    DepProbes = 11,
}

/// Virtual path name of the single `LeafKind::DepProbes` row in a pointer's leaf table.
pub(crate) const DEP_PROBES_LEAF: &str = "native-dep-probes";

/// Records the active dependency-probe identity leaf onto `rows` (`POST_GRAPH_MACRO` so it
/// invalidates certificates and ready wakes on drift without invalidating `Stood` graph read-back).
pub(crate) fn record_dep_probes(rows: &mut Rows<'_>, id: ContentId) {
    rows.push(LeafKind::DepProbes, POST_GRAPH_MACRO, DEP_PROBES_LEAF, None, id);
}

impl LeafKind {
    const fn tag(self) -> u8 {
        match self {
            Self::Slot => 0,
            Self::Manifest => 1,
            Self::Listing => 2,
            Self::HomeListing => 3,
            Self::MacroFiles => 4,
            Self::MacroFile => 5,
            Self::MacroFolder => 6,
            Self::ScriptFile => 7,
            Self::ScriptListing => 8,
            Self::ScriptStat => 9,
            Self::ScriptGit => 10,
            Self::DepProbes => 11,
        }
    }

    /// Exactly the observations served by SourceTree::follow_leaf. Native scripts
    /// read a separately projected, writable directory, even on GitHub runs.
    pub(crate) fn in_snapshot(self, path: &str) -> bool {
        matches!(self, Self::Slot | Self::Manifest | Self::MacroFile | Self::Listing)
            && !path.starts_with('/') && split_above(path).is_none()
    }

    /// A row a build script's read made: followed by engine_script_reads.rs `now`, read by a
    /// `Given` cell and never by the layout.
    pub fn by_script(self) -> bool {
        matches!(self, LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat | LeafKind::ScriptGit)
    }
}

/// A slot of `mod x;`: `x.rs` and `x/mod.rs` are both probed; the row's stamp and id are the one
/// found.
pub const MODULE: u8 = 1;
/// The slot was found at `x/mod.rs`.
pub const AT_MOD_RS: u8 = 2;
/// Nothing is there: a probe that came back absent. Its stamp is none and its id zeros.
pub const ABSENT: u8 = 4;
/// Both `x.rs` and `x/mod.rs` are there (rustc's E0761): a finding whatever they hold, so
/// neither is read; the id is of the slot's path, the stamp none.
pub const BOTH: u8 = 8;
/// Set on a `ScriptFile` / `ScriptStat` / `ScriptListing` row when every path component from
/// the checkout root to this path was verified not to be a symlink, so the journal's own reach
/// (`Index::reaches`) suffices instead of re-reading every script file on unrelated edits.
pub const DIRECT_PATH: u8 = 16;
/// Set on post-graph `MacroFiles` / `MacroFile` / `MacroFolder` rows emitted for `[patch.*]`
/// path closures reached by registry/git proc-macro crates (units.rs `emit_proc_macro_lock_files`).
/// Those rows are excluded from `units_source` and do not set `layout_moved`, so editing them
/// preserves `Stood` graph read-back while still appearing in `Followed::changed` so the
/// affected `MacroModule` task updates on the phase path.
pub const POST_GRAPH_MACRO: u8 = 32;
/// A library root (`src/lib.rs` or `src/lib.bl`) whose `LeafKind::Manifest` row hashes ONLY the
/// std-gate inner attribute marks ([`crate::units::root_marks_gate_id`]) instead of the whole file
/// bytes, so normal function-body edits inside `src/lib.rs` do not trip `layout_moved` while any
/// change to `#![no_std]` / `#![deny(blaze::std_use)]` / shipped hatches still triggers a sound re-lay.
pub const ROOT_MARKS: u8 = 64;
/// The `mod x;` slot was found at a `.bl` file (`x.bl`, or `x/mod.bl` when combined with [`AT_MOD_RS`]).
pub const AT_BL: u8 = 128;

/// One row: what was read (or probed) at a path, and how it was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Leaf {
    pub kind: LeafKind,
    pub flags: u8,
    /// The path's index in its table's names.
    pub path: u32,
    pub stamp: Option<Stamp>,
    pub id: ContentId,
}

impl Leaf {
    pub fn absent(&self) -> bool {
        self.flags & ABSENT != 0
    }

    /// Whether this row is a post-graph `MacroFiles` / `MacroFile` / `MacroFolder` row excluded
    /// from `units_source` and `layout_moved`.
    pub fn post_graph_macro(&self) -> bool {
        self.flags & POST_GRAPH_MACRO != 0
    }

    /// What a reader of the row sees: the flags that say where it was found, and the id.
    pub(crate) fn state(&self) -> (u8, ContentId) {
        (self.flags & (AT_MOD_RS | ABSENT | BOTH | AT_BL), self.id)
    }
}

/// A bug the sweep's test plants, to show the test catches it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// A racy stamp is trusted: a change in the tick of the last sweep is missed.
    RacyTrusted,
    /// A probe that came back absent is taken as still absent, unstatted: a file created at a
    /// probed path is missed.
    AbsentForgotten,
}

/// UTF-8 runs in one frame slab. Only the matching frame may grow either column.
/// The lifetime keeps both buffers inside that frame without storing an allocator.
pub struct CapTexts<'f> {
    bytes: cap::CompactVec<u8>,
    // Bound the count as well as each offset, even for a run of empty strings.
    ends: cap::CompactVec<u32>,
    frame: core::marker::PhantomData<blaze_own::Brand<'f>>,
}

impl Drop for CapTexts<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.bytes, cap::CompactVec::new()).drop_in_bump();
        blaze_own::replace_linear(&mut self.ends, cap::CompactVec::new()).drop_in_bump();
    }
}

impl<'f> CapTexts<'f> {
    pub(crate) fn new() -> Self {
        Self { bytes: cap::CompactVec::new(), ends: cap::CompactVec::new(), frame: core::marker::PhantomData }
    }

    pub(crate) fn len(&self) -> usize {
        self.ends.len()
    }

    pub(crate) fn try_push(&mut self, arena: &Arena<'f>, text: &str) -> Result<u32, AllocFailure> {
        let len = self.bytes.len();
        let overflow = AllocFailure::CapacityOverflow { what: "sweep UTF-8 bytes", len, additional: text.len() };
        let end = u32::try_from(len.checked_add(text.len()).ok_or(overflow)?).map_err(|_| overflow)?;
        let index = u32::try_from(self.len()).map_err(|_| AllocFailure::CapacityOverflow {
            what: "sweep text index", len: self.len(), additional: 1,
        })?;
        with alloc = arena.alloc() {
            self.ends.try_reserve(1)?;
            self.bytes.try_extend_from_slice(text.as_bytes())?;
            if let Err(refused) = self.ends.try_push(end) {
                self.bytes.truncate(len);
                return Err(refused.why);
            }
        }
        Ok(index)
    }

    pub(crate) fn push(&mut self, arena: &Arena<'f>, text: &str) -> u32 {
        match self.try_push(arena, text) {
            Ok(index) => index,
            Err(failure) => arena.fail(failure),
        }
    }

    pub(crate) fn get(&self, i: usize) -> Option<&str> {
        let end = idx(*self.ends.get(i)?);
        let start = if i == 0 { 0 } else { idx(*self.ends.get(i - 1)?) };
        let bytes = self.bytes.get(start..end)?;
        match core::str::from_utf8(bytes) {
            Ok(text) => Some(text),
            Err(_) => None,
        }
    }

    /// Only for indices returned by this table's push. Layout IDs use get.
    pub(crate) fn text(&self, index: usize) -> &str {
        match self.get(index) {
            Some(text) => text,
            None => unreachable!("invalid sweep text index {index}"),
        }
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = &str> {
        (0..self.len()).map(|i| self.text(i))
    }
}

/// Rows in a frame: the paths in one buffer.
pub struct Rows<'f> {
    pub names: CapTexts<'f>,
    pub rows: Vec<Leaf, &'f Frame>,
    /// The checkout's workspace, when this request read its lock's bytes (the layout's
    /// [`read_manifest`] of it, or the follow of its row when its stamp did not prove it): what
    /// the save keys the home's bases by (engine_answer.rs `BASES_ROOT`). `None` when the lock
    /// was not read, or names no path package.
    pub workspace: Option<crate::engine_answer::Workspace>,
}

/// The checkout's lock, at its root: the one manifest row whose bytes name the workspace.
const LOCK_ROW: &str = "Cargo.lock";

impl<'f> Rows<'f> {
    pub fn new_in(frame: &'f Frame) -> Rows<'f> {
        Rows { names: CapTexts::new(), rows: Vec::new_in(frame), workspace: None }
    }

    /// Whether `path` names the workspace's `Cargo.lock` (at root or under a widened/nested manifest dir).
    fn is_lock_row(path: &str) -> bool {
        path == LOCK_ROW || path.ends_with("/Cargo.lock")
    }

    /// The workspace of the lock read as `text`, when `path` is the checkout's lock.
    fn lock_read(&mut self, path: &str, text: &[u8], frame: &Frame) {
        if Self::is_lock_row(path) {
            self.workspace = crate::engine_answer::Workspace::of_lock(text, frame);
        }
    }

    /// The workspace of the members' own lock (graph.rs `members_lock`), for a layout that reads
    /// no `Cargo.lock` (nothing outside the workspace, units.rs `lay`).
    pub(crate) fn members_read(&mut self, members_lock: &[u8], frame: &Frame) {
        self.workspace = crate::engine_answer::Workspace::of_lock(members_lock, frame);
    }

    /// The id of the checkout's lock row, when there is one and a file was there.
    pub(crate) fn lock_id(&self) -> Option<ContentId> {
        self.rows
            .iter()
            .rev()
            .find(|leaf| leaf.kind == LeafKind::Manifest && Self::is_lock_row(self.path(leaf)) && !leaf.absent())
            .map(|leaf| leaf.id)
    }

    pub fn path(&self, leaf: &Leaf) -> &str {
        self.names.text(idx(leaf.path))
    }

    pub fn push(&mut self, kind: LeafKind, flags: u8, path: &str, stamp: Option<Stamp>, id: ContentId) {
        let arena = (*self.rows.allocator()).arena();
        let path = self.names.push(&arena, path);
        self.rows.push(Leaf { kind, flags, path, stamp, id });
    }

    /// The rows of `kind`, in (path) order.
    pub fn of(&self, kind: LeafKind) -> impl Iterator<Item = &Leaf> + '_ {
        self.rows.iter().filter(move |leaf| leaf.kind == kind)
    }

    /// Removes all [`LeafKind::HomeListing`] rows from `self` when no `MacroModule` lookup failed
    /// during the command, so newly self-compiled modules in shared `~/.blaze/*/modules` never
    /// invalidate certificates or `Stood` across workspaces.
    pub(crate) fn remove_home_listings(&mut self) {
        self.rows.retain(|leaf| leaf.kind != LeafKind::HomeListing);
    }
}

/// The units' source: every manifest and listing row (path, where found, id), in path order.
/// What the layout read: equal sources, equal layouts.
pub fn units_source<'r>(rows: impl Iterator<Item = (&'r str, &'r Leaf)>, frame: &Frame) -> ContentId {
    let mut sorted = GuardedVec::new_in(frame.arena().alloc());
    // A build script's read is a cell its script reads, and a post-graph macro closure row is
    // tracked per `MacroModule` task: neither enters the layout's source.
    sorted.extend_from_iter(rows.filter(|(_, leaf)| leaf.kind != LeafKind::Slot && !leaf.kind.by_script() && !leaf.post_graph_macro()));
    sorted.sort_unstable_by(|a, b| (a.1.kind, a.0).cmp(&(b.1.kind, b.0)));
    let mut h = blaze_ids::Hasher::new(UNITS_SOURCE_DOMAIN);
    for (path, leaf) in sorted.iter() {
        let (flags, id) = leaf.state();
        h.update(&[leaf.kind.tag(), flags]).part(path.as_bytes()).update(&id.0);
    }
    h.finish()
}

/// What is at `path`: the stamp (settled, else none) and the content id, reusing `old`'s id when
/// its stamp proves the file unchanged; `None` when no file is there (a directory is none).
/// The stat comes before the read: `bytes` holds what was read, whenever one was.
pub(crate) fn look(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    plant: Plant,
    path: &str,
    old: Option<(Stamp, ContentId)>,
    bytes: &mut Bytes<'_>,
) -> Result<Option<(Option<Stamp>, ContentId)>, CliError> {
    match file_meta(cx, root, path)? {
        None => Ok(None),
        Some(meta) => Ok(look_at(cx, root, stamps, plant, path, &meta, old, bytes)?),
    }
}

/// Splits a canonical checkout-relative path climbing above the checkout root
/// (`"../../far/code.rs"`) into `(up, tail)` = `(2, "far/code.rs")`.
/// Returns `None` for normal checkout paths, non-canonical paths (`"a/../b"`, `"./a"`),
/// absolute paths, paths with no tail (`"../.."`), or `up > u8::MAX`.
pub(crate) fn split_above(path: &str) -> Option<(u8, &str)> {
    if !path.starts_with("../") {
        return None;
    }
    let mut rest = path;
    let mut up: u8 = 0;
    while let Some(after) = rest.strip_prefix("../") {
        up = up.checked_add(1)?;
        rest = after;
    }
    if rest.is_empty() || rest == ".." || rest.starts_with('/') {
        return None;
    }
    if rest.split('/').any(|seg| matches!(seg, "" | "." | "..")) {
        return None;
    }
    Some((up, rest))
}

fn ancestor_err_to_fs(op: bstd::fs::FsOp, root: &Dir<ReadWrite>, err: bstd::fs::AncestorError) -> bstd::fs::FsError {
    use bstd::fs::AncestorKind;
    let kind = match err.kind {
        AncestorKind::NotFound | AncestorKind::Refused(blaze_core::AboveRefused::PastTop { .. }) => FsKind::NotFound,
        AncestorKind::IsADirectory => FsKind::IsADirectory,
        AncestorKind::NotADirectory => FsKind::NotADirectory,
        AncestorKind::Stopped(stopped) => FsKind::Stopped(stopped),
        AncestorKind::Driver(said) => FsKind::Driver(said),
        other @ (AncestorKind::Refused(blaze_core::AboveRefused::Root | blaze_core::AboveRefused::IntoStart { .. })
            | AncestorKind::Answered { .. } | AncestorKind::NotAPath { .. } | AncestorKind::OutOfMemory { .. }) => {
            FsKind::Driver(std::format!("{other:?}"))
        }
    };
    bstd::fs::FsError { op, path: root.name().clone(), kind }
}

enum AboveTarget {
    Dir { dir: Dir<ReadWrite>, path: Path },
    Ancestor { anc: bstd::fs::Ancestor, path: Path },
    Absent { is_dir: bool },
}

fn resolve_above(cx: &Cx, root: &Dir<ReadWrite>, op: bstd::fs::FsOp, up: u8, tail: &str) -> Result<AboveTarget, Unread> {
    let base = root.name().name().map_or("", |n| n.as_str());
    let depth = base.split('/').filter(|s| !s.is_empty()).count();
    let fs = root.world().need_fs().map_err(|_| {
        Unread::Fs(bstd::fs::FsError {
            op,
            path: root.name().clone(),
            kind: FsKind::Driver(std::string::String::from("the file system capability is not granted for this checkout root")),
        })
    })?;
    if usize::from(up) <= depth {
        let keep = depth - usize::from(up);
        let mut joined = blaze_own::String::new_in(cx.frame());
        for seg in base.split('/').filter(|s| !s.is_empty()).take(keep) {
            if !joined.is_empty() {
                joined.push('/');
            }
            joined.push_str(seg);
        }
        if !joined.is_empty() {
            joined.push('/');
        }
        joined.push_str(tail);
        return Ok(AboveTarget::Dir { dir: fs.root(), path: Path::new(joined.as_str())? });
    }
    let mut cur_up = up - u8::try_from(depth).map_err(|_| Unread::Text("checkout depth exceeds ancestor range"))?;
    let mut cur_tail = tail;
    loop {
        if cur_up == 0 {
            if cur_tail.is_empty() {
                return Ok(AboveTarget::Absent { is_dir: true });
            }
            return Ok(AboveTarget::Dir { dir: fs.root(), path: Path::new(cur_tail)? });
        }
        let anc = match fs.ancestor(cx, cur_up) {
            Ok(anc) => anc,
            Err(err) if matches!(err.kind, bstd::fs::AncestorKind::Refused(blaze_core::AboveRefused::PastTop { .. }) | bstd::fs::AncestorKind::NotFound) => {
                return Ok(AboveTarget::Absent { is_dir: false });
            }
            Err(err) => return Err(Unread::Fs(ancestor_err_to_fs(op, root, err))),
        };
        let toward = anc.toward();
        if cur_tail == toward {
            return Ok(AboveTarget::Absent { is_dir: true });
        }
        if let Some(rest) = cur_tail.strip_prefix(toward).and_then(|r| r.strip_prefix('/')) {
            cur_up -= 1;
            cur_tail = rest;
            continue;
        }
        return Ok(AboveTarget::Ancestor { anc, path: Path::new(cur_tail)? });
    }
}

/// Stats a checkout-relative path or canonical above-checkout path (`"../../far/code.rs"`).
/// Returns `Ok(None)` when absent or past the filesystem top.
pub(crate) fn stat_checkout_entry(cx: &Cx, root: &Dir<ReadWrite>, path: &str) -> Result<Option<Meta>, Unread> {
    if let Some(tree) = crate::source_tree::active_source_tree() {
        if let crate::source_tree::Lookup::Hit(meta) = tree.stat(path) {
            return Ok(meta);
        }
    }
    let Some((up, tail)) = split_above(path) else {
        return Ok(root.stat(cx, &Path::new(path)?)?);
    };
    match resolve_above(cx, root, bstd::fs::FsOp::Stat, up, tail)? {
        AboveTarget::Dir { dir, path } => Ok(dir.stat(cx, &path)?),
        AboveTarget::Ancestor { anc, path } => match anc.stat(cx, &path) {
            Ok(meta) => Ok(meta),
            Err(err) if matches!(err.kind, bstd::fs::AncestorKind::NotFound | bstd::fs::AncestorKind::NotADirectory) => Ok(None),
            Err(err) => Err(Unread::Fs(ancestor_err_to_fs(bstd::fs::FsOp::Stat, root, err))),
        },
        AboveTarget::Absent { is_dir: true } => Ok(Some(Meta {
            dir: true,
            len: 0,
            stamp: bstd::fs::Stamp { len: 0, modified_ns: 0, changed_ns: 0, ino: 0, dev: 0 },
        })),
        AboveTarget::Absent { is_dir: false } => Ok(None),
    }
}

/// Only `Ok(None)` permits a disk read. Absence in a complete tree is authoritative.
pub(crate) fn read_active_tree(root: &blaze_core::DirName, path: &str, into: &mut Bytes<'_>) -> Result<Option<usize>, Unread> {
    use crate::source_tree::Lookup;
    let Some(tree) = crate::source_tree::active_source_tree() else { return Ok(None) };
    let error = |kind| Unread::Fs(bstd::fs::FsError {
        op: bstd::fs::FsOp::Read,
        path: root.clone(),
        kind,
    });
    match tree.read_file(path, into).map_err(|why| error(FsKind::Stopped(why)))? {
        Lookup::Hit(Some(n)) => Ok(Some(n)),
        Lookup::Hit(None) => Err(error(FsKind::NotFound)),
        Lookup::Miss => Ok(None),
    }
}

/// Reads all bytes of a checkout-relative path or canonical above-checkout path
/// (`"../../far/code.rs"`) into `into`.
pub(crate) fn read_checkout_file(cx: &Cx, root: &Dir<ReadWrite>, path: &str, into: &mut Bytes<'_>) -> Result<usize, Unread> {
    if let Some(n) = read_active_tree(root.name(), path, into)? {
        return Ok(n);
    }
    let Some((up, tail)) = split_above(path) else {
        let file = Path::new(path)?;
        if edition::is_source_path(path) {
            if let Some(inputs) = crate::multi_target::active() {
                return Ok(inputs.read_source(cx, root, &file, into)?);
            }
        }
        return Ok(root.read_all(cx, &file, into)?);
    };
    match resolve_above(cx, root, bstd::fs::FsOp::Read, up, tail)? {
        AboveTarget::Dir { dir, path } => Ok(dir.read_all(cx, &path, into)?),
        AboveTarget::Ancestor { anc, path } => anc.read_all(cx, &path, into).map_err(|err| Unread::Fs(ancestor_err_to_fs(bstd::fs::FsOp::Read, root, err))),
        AboveTarget::Absent { is_dir } => Err(Unread::Fs(bstd::fs::FsError {
            op: bstd::fs::FsOp::Read,
            path: root.name().clone(),
            kind: if is_dir { FsKind::IsADirectory } else { FsKind::NotFound },
        })),
    }
}

/// The stat of the file at `path`; `None` when no file is there (a directory is none). Its
/// errors, and [`look_at`]'s and [`slot_now`]'s, are [`Unread`]: `Send`, so a pool worker
/// opens a slot.
fn file_meta(cx: &Cx, root: &Dir<ReadWrite>, path: &str) -> Result<Option<Meta>, Unread> {
    Ok(stat_checkout_entry(cx, root, path)?.filter(|meta| !meta.dir))
}

/// [`look`], its stat `meta` taken.
fn look_at(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    plant: Plant,
    path: &str,
    meta: &Meta,
    old: Option<(Stamp, ContentId)>,
    bytes: &mut Bytes<'_>,
) -> Result<Option<(Option<Stamp>, ContentId)>, Unread> {
    if split_above(path).is_none() {
        let _ = Path::new(path)?;
    }
    let seen = stamps.stamp(path, meta);
    let stamp = match plant {
        Plant::RacyTrusted => seen,
        Plant::None | Plant::AbsentForgotten => seen.filter(|it| it.settled(stamps.swept_at_ns(), stamps.granularity_ns())),
    };
    if let (Some(now), Some((was, id))) = (stamp, old) {
        if now == was {
            return Ok(Some((stamp, id)));
        }
    }
    bytes.truncate(0);
    match read_checkout_file(cx, root, path, bytes) {
        Ok(_) => {
            let digest = ContentId::of(FILE_DOMAIN, bytes.as_slice());
            remember_source(path, digest, bytes.as_slice());
            Ok(Some((stamp, digest)))
        }
        // A symbolic link to a directory: no file.
        Err(Unread::Fs(error)) if error.kind == FsKind::IsADirectory || error.kind == FsKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

/// Alternative files in sweep variant order (1, 2, 3).
pub(crate) fn alternate_paths<'f>(slot: &str, frame: &'f Frame) -> [&'f str; 3] {
    [
        real_path(slot, AT_MOD_RS, frame),
        real_path(slot, AT_BL, frame),
        real_path(slot, AT_MOD_RS | AT_BL, frame),
    ]
}

/// If `real` is an alternate physical path for a canonical `x.rs` module slot
/// (`x/mod.rs`, `x/mod.bl`, or `x.bl`), returns the stem `x` so the caller can form `x.rs`.
pub fn module_slot_stem(real: &str) -> Option<&str> {
    if let Some(stem) = real.strip_suffix("/mod.rs") {
        Some(stem)
    } else if let Some(stem) = real.strip_suffix("/mod.bl") {
        Some(stem)
    } else {
        real.strip_suffix(".bl")
    }
}

/// Content id of a [`BOTH`] module-slot conflict covering which candidate files exist
/// (`bit 0 = x.rs`, `bit 1 = x/mod.rs`, `bit 2 = x.bl`, `bit 3 = x/mod.bl`).
/// Keeps `ContentId::of(BOTH_DOMAIN, slot.as_bytes())` for the pure-Rust `x.rs` + `x/mod.rs`
/// pair (`0b0011`) while giving every `.bl`-involving conflict mask its own digest so replacing
/// one conflicting file with another invalidates cached diagnostics.
pub(crate) fn both_id(slot: &str, presence_mask: u8) -> ContentId {
    if presence_mask == 0b0011 {
        ContentId::of(BOTH_DOMAIN, slot.as_bytes())
    } else {
        let mut h = blaze_ids::Hasher::new(BOTH_DOMAIN);
        h.part(slot.as_bytes()).update(&[presence_mask]);
        h.finish()
    }
}

/// The two conflicting candidate files currently present on disk for a [`BOTH`] module slot.
/// Falls back to `(slot, x/mod.rs)` if disk state changed between sweep and outline.
pub fn both_paths<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    slot: &str,
    frame: &'f Frame,
) -> Result<(&'f str, &'f str), Unread> {
    let slot_in: &str = frame.alloc_str(slot);
    let [mod_rs, bl, mod_bl] = alternate_paths(slot, frame);
    let mut first = None;
    for candidate in [bl, slot_in, mod_bl, mod_rs] {
        if file_meta(cx, root, candidate)?.is_some() {
            if let Some(previous) = first {
                return Ok((previous, candidate));
            }
            first = Some(candidate);
        }
    }
    Ok((slot_in, mod_rs))
}

/// The file a slot was found at: `x.rs`, `x/mod.rs` ([`AT_MOD_RS`]), `x.bl` ([`AT_BL`]),
/// or `x/mod.bl` ([`AT_MOD_RS`] | [`AT_BL`]).
pub(crate) fn real_path<'f>(slot: &str, flags: u8, frame: &'f Frame) -> &'f str {
    let (stem, suffix) = real_path_parts(slot, flags);
    let mut out = blaze_own::String::with_capacity_in(stem.len() + suffix.len(), frame);
    out.push_str(stem);
    out.push_str(suffix);
    out.into_bump_str()
}

/// The same spellings feed both frame paths and shared outline records.
pub(crate) fn real_path_parts(slot: &str, flags: u8) -> (&str, &'static str) {
    let suffix = match (flags & AT_MOD_RS != 0, flags & AT_BL != 0) {
        (false, false) => return (slot, ""),
        (true, false) => "/mod.rs",
        (false, true) => ".bl",
        (true, true) => "/mod.bl",
    };
    (edition::strip_source_ext(slot).map_or(slot, |(stem, _)| stem), suffix)
}

/// Where a slot is today: its flags and stamp and id, or absent. `old` is its last row.
fn slot_now(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    plant: Plant,
    slot: &str,
    module: bool,
    old: Option<&Leaf>,
    bytes: &mut Bytes<'_>,
    frame: &Frame,
) -> Result<(u8, Option<Stamp>, ContentId), Unread> {
    let was = |at_mod_rs: bool, at_bl: bool| {
        old.filter(|leaf| {
            !leaf.absent()
                && leaf.flags & BOTH == 0
                && (leaf.flags & AT_MOD_RS != 0) == at_mod_rs
                && (leaf.flags & AT_BL != 0) == at_bl
        })
        .and_then(|leaf| leaf.stamp.map(|stamp| (stamp, leaf.id)))
    };
    let base = if module { MODULE } else { 0 };
    let absent = (base | ABSENT, None, ContentId([0; 32]));
    let rs = file_meta(cx, root, slot)?;
    if !module {
        return Ok(match rs {
            Some(meta) => match look_at(cx, root, stamps, plant, slot, &meta, was(false, false), bytes)? {
                Some((stamp, id)) => (base, stamp, id),
                None => absent,
            },
            None => absent,
        });
    }
    // The planted bug: a probe absent last time is not looked at again.
    let forgotten = plant == Plant::AbsentForgotten && old.map_or(false, |leaf| leaf.flags & (AT_MOD_RS | AT_BL | BOTH) == 0);
    let [mod_rs, bl, mod_bl] = alternate_paths(slot, frame);
    let (at_mod_rs, at_bl, at_mod_bl) = match forgotten {
        true => (None, None, None),
        false => (file_meta(cx, root, mod_rs)?, file_meta(cx, root, bl)?, file_meta(cx, root, mod_bl)?),
    };
    // Each probe stats; only the one file found is read (and only when its stamp does not
    // prove it). Two or more found is the finding whatever they hold: none is read.
    let mut hit: Option<(&str, Meta, bool, bool)> = None;
    let mut hits = 0u8;
    let mut mask = 0u8;
    for (bit, (path, meta, is_mod, is_bl)) in [
        (slot, rs, false, false),
        (mod_rs, at_mod_rs, true, false),
        (bl, at_bl, false, true),
        (mod_bl, at_mod_bl, true, true),
    ]
    .into_iter()
    .enumerate()
    {
        if let Some(meta) = meta {
            mask |= 1u8 << bit;
            hits += 1;
            if hits == 1 {
                hit = Some((path, meta, is_mod, is_bl));
            }
        }
    }
    if hits >= 2 {
        return Ok((base | BOTH, None, both_id(slot, mask)));
    }
    let found = match hit {
        Some((path, meta, is_mod, is_bl)) => {
            let extra = (if is_mod { AT_MOD_RS } else { 0 }) | (if is_bl { AT_BL } else { 0 });
            look_at(cx, root, stamps, plant, path, &meta, was(is_mod, is_bl), bytes)?
                .map(|(stamp, id)| (base | extra, stamp, id))
        }
        None => None,
    };
    Ok(found.unwrap_or(absent))
}

/// What a slot the drive asks for (`Effect::Open`) holds: its flags, stamp and id, read in
/// `frame` (a pool worker's: the opens of a round run together, `work::open_all`).
pub fn probe_slot(cx: &Cx, root: &Dir<ReadWrite>, stamps: &impl Stamps, slot: &str, module: bool, frame: &Frame) -> Result<Probed, Unread> {
    let mut bytes = Bytes::new_in(frame, "a file the walk opened");
    slot_now(cx, root, stamps, Plant::None, slot, module, None, &mut bytes, frame)
}

/// A slot's flags, stamp and id, as [`slot_now`] found them.
pub type Probed = (u8, Option<Stamp>, ContentId);

/// A probed slot's row, pushed onto `rows`; its id, or none when nothing is there.
pub fn opened(slot: &str, (flags, stamp, id): Probed, rows: &mut Rows<'_>) -> Option<ContentId> {
    rows.push(LeafKind::Slot, flags, slot, stamp, id);
    (flags & ABSENT == 0).then_some(id)
}

/// The manifest at `path` for the layout: its text into `text` and its row onto `rows`; `false`
/// when none is there.
pub fn read_manifest(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    path: &str,
    rows: &mut Rows<'_>,
    text: &mut Bytes<'_>,
) -> Result<bool, CliError> {
    match look(cx, root, stamps, Plant::None, path, None, text)? {
        Some((stamp, id)) => {
            rows.push(LeafKind::Manifest, 0, path, stamp, id);
            // No `old` was given: the bytes were read, so `text` holds them.
            rows.lock_read(path, text.as_slice(), cx.frame());
            Ok(true)
        }
        None => {
            rows.push(LeafKind::Manifest, ABSENT, path, None, ContentId([0; 32]));
            Ok(false)
        }
    }
}

/// Reads a library root (`src/lib.rs`) solely for the std-gate root marks in [`crate::units::lay`]:
/// fills `text` and pushes a `LeafKind::Manifest` row tagged with [`ROOT_MARKS`] whose id is
/// [`crate::units::root_marks_gate_id`] rather than the full file hash.
pub fn read_root_marks(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    path: &str,
    rows: &mut Rows<'_>,
    text: &mut Bytes<'_>,
) -> Result<bool, CliError> {
    match look(cx, root, stamps, Plant::None, path, None, text)? {
        Some((stamp, _whole_id)) => {
            let gate_id = crate::units::root_marks_gate_id(text.as_slice());
            rows.push(LeafKind::Manifest, ROOT_MARKS, path, stamp, gate_id);
            Ok(true)
        }
        None => {
            rows.push(LeafKind::Manifest, ABSENT | ROOT_MARKS, path, None, ContentId([0; 32]));
            Ok(false)
        }
    }
}

/// The names in directory `dir` the layout may read: each subdirectory, `lib.rs` and `main.rs`,
/// and in a directory named `bin` each `.rs` file; in a directory named `src`, only `lib.rs`,
/// `main.rs` and `bin`. What blaze-manifest's layout reads of a listing (member globs match
/// directories; targets are `src/lib.rs`, `src/main.rs`, `src/bin/*.rs`, `src/bin/*/main.rs`),
/// and all it is handed: a file that is none of these never reaches it, so adding one moves
/// nothing. `None` when no directory is there.
///
/// One level, from bstd's `Dir::entries` (sorted by name bytes): the folder's own entries and
/// nothing beneath them. A symbolic link counts as a file and is not followed; a FIFO, a
/// socket, a device or an entry gone since the listing is no name the layout reads.
/// blaze's home in the checkout's root (`.blaze/...`): not listed. The rule's one home is
/// blaze_build_script::served.
pub const HOME: &str = blaze_build_script::served::BLAZE_FOLDER;
/// The ignore file of blaze's folder in the checkout's root, made by the first command (print.rs
/// `ensure_checkout_ignore`) so its state stays out of the checkout's git status.
pub const HOME_IGNORE: &str = blaze_paths::checkout::GITIGNORE;
/// Its bytes: every name beneath blaze's folder ignored (journal_sweep.rs
/// `CheckoutChanges::ignored_whole` stands on exactly these).
pub const HOME_IGNORE_TEXT: &[u8] = b"*\n";
/// git's entry in the checkout's root: a directory in a clone, a file (`gitdir: ...`) in a
/// worktree or a submodule. Not listed, whichever it is.
pub(crate) const GIT: &str = ".git";
/// The tag cargo writes in its build directory in the checkout's root
/// (`Workspace::default_target_dir`, the root joined with `target`): a `target` holding it whose
/// first bytes are the Cache Directory Tagging signature is cargo's, no package's, and not
/// listed; any other `target` is a package's folder (blaze_build_script::served, rule 4).
pub(crate) const TARGET_TAG: &str = "target/CACHEDIR.TAG";

/// Whether the root's `target` is cargo's build directory: the first bytes of
/// [`TARGET_TAG`], as many as the signature has (blaze_build_script::served::tagged). Read inside
/// the root's listing, so the listing's row moves when the tag comes or goes. No tag (or no
/// `target`): `false`.
pub(crate) fn cargo_target_tagged(cx: &Cx, root: &Dir<ReadWrite>, frame: &Frame) -> Result<bool, CliError> {
    use blaze_build_script::served::{CACHEDIR_SIGNATURE, tagged};
    let file = match root.open_read(cx, &Path::new(TARGET_TAG)?) {
        Ok(file) => file,
        Err(error) if matches!(error.kind, FsKind::NotFound | FsKind::NotADirectory) => return Ok(false),
        Err(error) => return Err(error.into()),
    };
    let mut head = Bytes::new_in(frame, "cargo's CACHEDIR.TAG");
    file.read_at(cx, 0, CACHEDIR_SIGNATURE.len(), &mut head)?;
    Ok(tagged(Some(head.as_slice())))
}

pub fn list_dir<'f>(cx: &Cx, root: &Dir<ReadWrite>, dir: &str, frame: &'f Frame) -> Result<Option<Listing<'f>>, CliError> {
    let arena = frame.arena();
    let mut listing = Listing::new(&arena);
    if let Some(tree) = crate::source_tree::active_source_tree() {
        if let crate::source_tree::Lookup::Hit(entries_opt) = tree.list_dir(dir) {
            let Some(entries) = entries_opt else {
                return Ok(None);
            };
            let last = dir.rsplit('/').next().unwrap_or(dir);
            for (name, is_dir) in entries {
                if wanted(last, &name, is_dir, false) {
                    listing.try_push(&arena, &name, is_dir)?;
                }
            }
            return Ok(Some(listing));
        }
    }
    // The checkout's root is the `Dir` itself: always there (the command opened it).
    let listed = match dir.is_empty() {
        true => root.own_entries(cx)?,
        false => match root.entries(cx, &Path::new(dir)?)? {
            Some(listed) => listed,
            None => return Ok(None),
        },
    };
    // Only the root's listing asks: only there is a `target` cargo's.
    let target_tagged = dir.is_empty() && cargo_target_tagged(cx, root, frame)?;
    let last = dir.rsplit('/').next().unwrap_or(dir);
    for i in 0..listed.len() {
        let first = listed.name(i);
        let is_dir = match listed.kind(i) {
            bstd::fs::EntryKind::Dir => true,
            bstd::fs::EntryKind::File | bstd::fs::EntryKind::Link | bstd::fs::EntryKind::Unknown => false,
            bstd::fs::EntryKind::Other | bstd::fs::EntryKind::Gone => continue,
        };
        if wanted(last, first, is_dir, target_tagged) {
            listing.try_push(&arena, first, is_dir)?;
        }
    }
    Ok(Some(listing))
}

/// Whether `name`, in the checkout's root, is blaze's, git's or cargo's folder (`target` only
/// when `target_tagged`, [`cargo_target_tagged`]): no row is under it, and the journal's names
/// there move none (journal_sweep.rs).
pub(crate) fn not_the_checkouts(name: &str, target_tagged: bool) -> bool {
    use blaze_build_script::served::{CACHEDIR_SIGNATURE, served_at_root};
    name == GIT || !served_at_root(name.as_bytes(), target_tagged.then_some(CACHEDIR_SIGNATURE))
}

/// Whether the layout reads entry `name` of the folder whose last component is `last` (`""`
/// for the checkout's root); `target_tagged`: the root's `target` is cargo's
/// ([`cargo_target_tagged`]).
pub(crate) fn wanted(last: &str, name: &str, is_dir: bool, target_tagged: bool) -> bool {
    match (last, is_dir) {
        // blaze's own home is derived data, never the checkout's: a first command makes it,
        // and a listing that held it would move the layout under the second (a certificate
        // missed after every cold run, the probe's "sometimes", 2026-11-16). The same for what
        // git and cargo keep in the root: the listing is in the units' source
        // (`units_source`), so a worktree (whose `.git` is a file, a clone's a directory) or a
        // checkout where cargo made `target/` laid out its units again (`Units` and
        // `UnitGraph` rerun on a second checkout's first check, 2026-11-17). No manifest is
        // under either: a member glob that matched one named a missing manifest. A `target`
        // without cargo's tag is a package's folder and listed (rule 4).
        ("", _) if not_the_checkouts(name, target_tagged) => false,
        ("src", true) => name == "bin",
        ("src", false) => edition::is_root_file_name(name),
        ("bin", false) => edition::is_source_path(name),
        // A member's test, example and bench targets are found by their files
        // (blaze-manifest layout/extra.rs `inferred`).
        ("tests" | "examples" | "benches", false) => edition::is_source_path(name),
        (_, true) => true,
        // A package's directory: `build.rs` is its build script when `package.build` is not
        // written (blaze-manifest layout `RawBuild::Auto`). Left out, a member's script was
        // never seen and its `rustc-cfg` never applied (tests/build_scripts.rs, 2026-11-17).
        (_, false) => edition::is_root_file_name(name) || name == "build.rs",
    }
}

/// A directory's entries as the layout is handed them, in name order.
pub struct Listing<'f> {
    names: CapTexts<'f>,
    /// Whether entry `i` is a directory.
    dirs: crate::guarded::Scratch<'f, bool>,
}

impl<'f> Listing<'f> {
    pub(crate) fn new(arena: &Arena<'f>) -> Self {
        Self { names: CapTexts::new(), dirs: with alloc = arena.alloc() { crate::guarded::Scratch::new() } }
    }

    pub(crate) fn try_push(&mut self, arena: &Arena<'f>, name: &str, is_dir: bool) -> Result<(), CliError> {
        with alloc = arena.alloc() {
            self.dirs.try_reserve(1).map_err(|_| CliError::Text { what: "cannot reserve directory entry flags" })?;
            self.names.try_push(arena, name).map_err(|_| CliError::Text { what: "cannot store directory entry names in the 32-bit text slab" })?;
            self.dirs.push(is_dir);
        }
        Ok(())
    }

    pub(crate) fn len(&self) -> usize {
        self.names.len()
    }

    pub fn entries(&self) -> impl Iterator<Item = (&str, bool)> + '_ {
        self.names.iter().zip(self.dirs.iter().copied())
    }
}

/// The digest of a listing as handed to the layout: (name, is a directory), in name order.
pub fn listing_id<'e>(entries: Option<impl Iterator<Item = (&'e str, bool)>>) -> (u8, ContentId) {
    let Some(entries) = entries else { return (ABSENT, ContentId([0; 32])) };
    let mut h = blaze_ids::Hasher::new(LISTING_DOMAIN);
    for (name, is_dir) in entries {
        h.part(name.as_bytes()).update(&[u8::from(is_dir)]);
    }
    (0, h.finish())
}

/// The stamp of directory `dir` (its entries' last change), settled, or none.
pub(crate) fn dir_stamp(cx: &Cx, root: &Dir<ReadWrite>, stamps: &impl Stamps, plant: Plant, dir: &str) -> Result<Option<Option<Stamp>>, CliError> {
    if dir.is_empty() {
        // The checkout's root: its stamp is not asked (a listing of it is listed again).
        return Ok(Some(None));
    }
    let meta = match crate::source_tree::active_source_tree().map(|tree| tree.stat(dir)) {
        Some(crate::source_tree::Lookup::Hit(hit)) => hit,
        Some(crate::source_tree::Lookup::Miss) | None => root.stat(cx, &Path::new(dir)?)?,
    };
    Ok(match meta {
        Some(meta) if meta.dir => Some(match plant {
            Plant::RacyTrusted => stamps.stamp(dir, &meta),
            Plant::None | Plant::AbsentForgotten => {
                stamps.stamp(dir, &meta).filter(|it| it.settled(stamps.swept_at_ns(), stamps.granularity_ns()))
            }
        }),
        None | Some(_) => None,
    })
}

/// A listing for the layout: its entries, and its row onto `rows`.
pub fn read_listing<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    dir: &str,
    rows: &mut Rows<'_>,
    frame: &'f Frame,
) -> Result<Option<Listing<'f>>, CliError> {
    let stamp = dir_stamp(cx, root, stamps, Plant::None, dir)?.flatten();
    let entries = list_dir(cx, root, dir, frame)?;
    let (flags, id) = listing_id(entries.as_ref().map(Listing::entries));
    rows.push(LeafKind::Listing, flags, dir, if entries.is_some() { stamp } else { None }, id);
    Ok(entries)
}

/// The row of `dir` under blaze's folder in the home (`home`; none with no home, or no such
/// folder: an absent row), onto `rows`: a [`LeafKind::HomeListing`]. Read once per layout; the
/// sweep follows it as it follows a listing in the checkout.
pub fn read_home_listing(cx: &Cx, home: Option<&Dir<ReadWrite>>, stamps: &impl Stamps, dir: &str, rows: &mut Rows<'_>, frame: &Frame) -> Result<(), CliError> {
    let (flags, stamp, id) = home_listing_now(cx, home, stamps, Plant::None, dir, None, frame)?;
    rows.push(LeafKind::HomeListing, flags, dir, stamp, id);
    Ok(())
}

/// A home listing's row today: `old`'s id kept when its stamp proves the folder unchanged.
fn home_listing_now(
    cx: &Cx,
    home: Option<&Dir<ReadWrite>>,
    stamps: &impl Stamps,
    plant: Plant,
    dir: &str,
    old: Option<&Leaf>,
    frame: &Frame,
) -> Result<(u8, Option<Stamp>, ContentId), CliError> {
    let Some(home) = home else { return Ok((ABSENT, None, ContentId([0; 32]))) };
    // The virtual checkout cannot answer questions about the user's module store.
    let _checkout = crate::source_tree::ActiveSourceTreeGuard::enter(None);
    Ok(match (dir_stamp(cx, home, stamps, plant, dir)?, old) {
        (None, _) => (ABSENT, None, ContentId([0; 32])),
        (Some(Some(stamp)), Some(old)) if old.stamp == Some(stamp) && !old.absent() => (0, Some(stamp), old.id),
        (Some(stamp), _) => {
            let entries = list_dir(cx, home, dir, frame)?;
            let (flags, id) = listing_id(entries.as_ref().map(Listing::entries));
            (flags, stamp.filter(|_| flags & ABSENT == 0), id)
        }
    })
}

// ---- The batched looks (thoughts2 1.1): the follow's stats in one call a folder ----
//
// Until 2026-11-21 the follow statted each row it looked at with its own `Dir::stat`: one trip
// through the effect layer a path (a kqueue file thread and back on macOS), in a serial loop,
// so a sweep after a restart (no journal: every row looked at) cost the SUM of its paths'
// trips (tempo, 2026-11-16: 8.8 ms on one worker for its rows, the trip not the call). Now,
// before the loop, every path the loop would stat for a slot, a module slot's two probes, a
// manifest, a macro crate's file or a listing's folder is asked at once ([`Looked::of`], bstd
// `Dir::facts_of`): grouped by folder, a folder with 8 or more asked names listed whole by one
// `getattrlistbulk` on macOS, every other path in ONE `Effect::Stamp` (io_uring: one
// submission of `statx`es, 64 a chunk, blaze-core uring.rs `STAMP_CHUNK`; kqueue: `fstatat`s
// relative to the root on a file thread, blaze-core threads/inline.rs), every effect handed
// to the driver before the first is waited for. A row whose look proves it the version its
// stamp was of ([`Stamps::look_proves`]), or a row absent last time whose paths are all gone,
// stands as the table has it with nothing more asked; every other row (moved, unstamped, a
// symbolic link, a look the system said nothing of) takes the loop's path as before: its stat,
// and its read where the stamp does not prove it.
//
// THE FLOOR (rule 67): one batched call a folder (a listing on macOS, a stamp chunk on Linux),
// the wall time bounded by the slowest folder, not the sum of the paths; the row decisions are
// a merge over sorted columns in the request's frame. The counts say how near ([`LookCounts`],
// the `sweep:` line).
//
// THE SEAM (rule 78): [`Walk`], `Batched` the default, `Serial` the control (each row statted
// one by one), tested equal on a simulated world whose completions are shuffled
// (tests/sweep_looks_tests.rs). A home listing, a macro crate's folder and a script's read stay
// serial: a handful of rows, each in another directory or the scripts' own reader.

/// How the follow asks the system for its rows' stamps: the one seam (rule 78).
pub trait Walk {
    /// Every path asked in batched looks before the loop ([`Looked::of`]).
    const BATCHED: bool;
    /// The bug the looks' test plants in the walk; [`LookPlant::None`] for every real one.
    const PLANT: LookPlant = LookPlant::None;
}

/// A bug the looks' test (tests/sweep_looks_tests.rs) plants in a batched walk, to show it is
/// caught.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LookPlant {
    None,
    /// A file's look proves it by its length alone: its times, inode and device unread.
    #[cfg(test)]
    TimesIgnored,
    /// A look proves a row with its device unread: a file replaced by one on another mount
    /// with the same inode number, length and times is missed.
    #[cfg(test)]
    DevIgnored,
}

/// The batched looks: the default.
pub enum Batched {}

impl Walk for Batched {
    const BATCHED: bool = true;
}

/// Each row statted one by one, as before 2026-11-21: the control.
#[cfg(test)]
pub enum Serial {}

#[cfg(test)]
impl Walk for Serial {
    const BATCHED: bool = false;
}

/// [`Batched`] with [`LookPlant::TimesIgnored`].
#[cfg(test)]
pub(crate) enum TimesIgnored {}

#[cfg(test)]
impl Walk for TimesIgnored {
    const BATCHED: bool = true;
    const PLANT: LookPlant = LookPlant::TimesIgnored;
}

/// [`Batched`] with [`LookPlant::DevIgnored`].
#[cfg(test)]
pub(crate) enum DevIgnored {}

#[cfg(test)]
impl Walk for DevIgnored {
    const BATCHED: bool = true;
    const PLANT: LookPlant = LookPlant::DevIgnored;
}

/// What the follow's batched looks did: the `sweep:` line's `looks:` part.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct LookCounts {
    /// Paths asked, each once.
    pub asked: u32,
    /// Asks of `facts_of` (one a `STAMP_MOST` paths).
    pub batches: u32,
    /// Folders listed whole (macOS `getattrlistbulk`), and names stamped in the batches' stamp
    /// effects (bstd `Facts::listed`, `Facts::stamped`).
    pub listed: u32,
    pub stamped: u32,
    /// Rows the looks proved: nothing more asked of them.
    pub proved: u32,
}

/// The looks of the rows' paths ([`Looked::of`]): per row, the index of its path's look (for a
/// module slot: 0 = `x.rs`, 1 = `x/mod.rs`, 2 = `x.bl`, 3 = `x/mod.bl`), [`NO_LOOK`] where none
/// was asked.
struct Looked<'f> {
    at: GuardedVec<'f, [u32; 4]>,
    looks: GuardedVec<'f, bstd::fs::Look>,
    counts: LookCounts,
}

const NO_LOOK: u32 = u32::MAX;

/// Minimum deduplicated paths before [`Looked::of_with_workers`] shards by parent directory across
/// pool workers (below this threshold a single `facts_of` call runs in < 1 ms inline).
const PAR_SWEEP_MIN_PATHS: usize = 64;

/// Worker frame size for parallel parent-directory-sharded `facts_of` calls (large enough for
/// 2-worker sweeps over multi-thousand-file workspaces without exhausting the worker frame).
const PAR_SWEEP_FRAME: usize = 4 << 20;

/// Error returned by a parallel directory-shard worker in [`Looked::of_with_workers`].
enum ShardFactsError {
    Task(bstd::task::TaskError),
    Facts(bstd::fs::FactsError),
    PathIndex,
}

impl From<bstd::task::TaskError> for ShardFactsError {
    fn from(error: bstd::task::TaskError) -> Self {
        ShardFactsError::Task(error)
    }
}

fn parent_dir(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

impl<'f> Looked<'f> {
    fn none(frame: &'f Frame) -> Looked<'f> {
        let alloc = frame.arena().alloc();
        Looked { at: GuardedVec::new_in(alloc), looks: GuardedVec::new_in(alloc), counts: LookCounts::default() }
    }

    /// Every path of the rows to be looked at (`asked(i)`), sorted and each once, in batches
    /// of at most `STAMP_MOST` (blaze-core): the module's doc. When `workers` is `Some` with
    /// more than 1 worker (e.g. Linux `JournalUse::NoneOnThisOs` or `JournalUse::Refused` full
    /// sweeps), shards paths by parent directory and runs `facts_of` in parallel across workers.
    fn of_with_workers(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        last: &Leaves<'_>,
        asked: impl Fn(usize) -> bool,
        workers: Option<core::num::NonZeroU32>,
        frame: &'f Frame,
    ) -> Result<Looked<'f>, CliError> {
        let cx = cx.span("sweep: the rows' paths looked at in one batch a folder (bstd facts_of)");
        let alloc = frame.arena().alloc();
        let mut at = GuardedVec::with_capacity_in(last.len(), alloc);
        // (path, row, which): 0 = slot (`x.rs`), 1 = `x/mod.rs`, 2 = `x.bl`, 3 = `x/mod.bl`.
        let mut wanted: GuardedVec<'_, (&str, u32, u8)> = GuardedVec::new_in(alloc);
        for i in 0..last.len() {
            at.push([NO_LOOK; 4]);
            if !asked(i) {
                continue;
            }
            let old = last.row(i);
            let path = last.path(i);
            let row = u32::try_from(i).map_err(|_| CliError::Text { what: "sweep.rs looks: a leaf table past 2^32 rows" })?;
            match old.kind {
                LeafKind::Slot if split_above(path).is_none() => {
                    wanted.push((path, row, 0));
                    if old.flags & MODULE != 0 {
                        let [mod_rs, bl, mod_bl] = alternate_paths(path, frame);
                        wanted.push((mod_rs, row, 1));
                        wanted.push((bl, row, 2));
                        wanted.push((mod_bl, row, 3));
                    }
                }
                LeafKind::Manifest | LeafKind::MacroFile if split_above(path).is_none() => wanted.push((path, row, 0)),
                // The checkout's root is listed again whatever its stamp (`dir_stamp`).
                LeafKind::Listing | LeafKind::MacroFolder if !path.is_empty() => wanted.push((path, row, 0)),
                LeafKind::ScriptFile
                    if old.flags & DIRECT_PATH != 0
                        && !path.is_empty()
                        && !path.starts_with(FACT_MOUNT)
                        && crate::engine_script_reads::relative(path) =>
                {
                    wanted.push((path, row, 0));
                }
                LeafKind::ScriptListing | LeafKind::ScriptStat
                    if old.flags & DIRECT_PATH != 0
                        && !path.is_empty()
                        && crate::engine_script_reads::relative(path) =>
                {
                    wanted.push((path, row, 0));
                }
                LeafKind::Slot | LeafKind::Manifest | LeafKind::Listing | LeafKind::HomeListing
                | LeafKind::MacroFiles | LeafKind::MacroFile | LeafKind::MacroFolder
                | LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat
                | LeafKind::ScriptGit | LeafKind::DepProbes => {}
            }
        }
        wanted.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let mut paths = GuardedVec::new_in(alloc);
        for (text, row, which) in wanted.iter() {
            if paths.last().map_or(true, |last: &Path| last.as_str() != *text) {
                paths.push(Path::new(text)?);
            }
            let index = u32::try_from(paths.len() - 1).map_err(|_| CliError::Text { what: "sweep.rs looks: past 2^32 paths" })?;
            if index == NO_LOOK {
                return Err(CliError::Text { what: "sweep path index collides with the missing look marker" });
            }
            *at.get_mut(idx(*row)).and_then(|slots| slots.get_mut(usize::from(*which)))
                .ok_or(CliError::Text { what: "invalid sweep row or path variant" })? = index;
        }
        let mut counts = LookCounts { asked: u32::try_from(paths.len()).unwrap_or(u32::MAX), ..LookCounts::default() };
        if let Some(workers) = workers.filter(|workers| {
            workers.get() > 1 && paths.len() >= PAR_SWEEP_MIN_PATHS && !cx.is_simulated()
        }) {
            // Shard by parent directory so every directory's entries stay together for dcache
            // locality and bulk stat batching while independent directories stat concurrently.
            let mut dir_order = GuardedVec::with_capacity_in(paths.len(), alloc);
            for idx in 0..paths.len() {
                dir_order.push(u32::try_from(idx).map_err(|_| CliError::Text { what: "sweep.rs looks: past 2^32 paths" })?);
            }
            let directory = |index: u32| paths.get(idx(index)).map(|path| parent_dir(path.as_str()));
            dir_order.sort_unstable_by_key(|&idx| (directory(idx), idx));
            let worker_count = usize::try_from(workers.get()).map_err(|_| CliError::Text { what: "sweep worker count exceeds address space" })?;
            let shards = worker_count.saturating_mul(2);
            let target_shard = (paths.len() / shards + usize::from(paths.len() % shards != 0))
                .clamp(32, blaze_core::STAMP_MOST);
            let mut bounds = GuardedVec::new_in(alloc);
            let mut shard_start = 0usize;
            let mut cursor = 0usize;
            while let Some(&idx) = dir_order.get(cursor) {
                let dir = directory(idx).ok_or(CliError::Text { what: "invalid sweep directory index" })?;
                let mut dir_end = cursor + 1;
                while dir_order.get(dir_end).and_then(|&i| directory(i)) == Some(dir) {
                    dir_end += 1;
                }
                let dir_len = dir_end - cursor;
                if cursor > shard_start && (dir_end - shard_start) > target_shard {
                    bounds.push((shard_start, cursor));
                    shard_start = cursor;
                }
                if dir_len > blaze_core::STAMP_MOST {
                    // Single directory larger than `STAMP_MOST`: cut into `STAMP_MOST` slices.
                    let mut pos = cursor;
                    while pos < dir_end {
                        let next = (pos + blaze_core::STAMP_MOST).min(dir_end);
                        bounds.push((pos, next));
                        pos = next;
                    }
                    shard_start = dir_end;
                }
                cursor = dir_end;
            }
            if shard_start < dir_order.len() {
                bounds.push((shard_start, dir_order.len()));
            }
            if bounds.len() >= 2 {
                // Sort each shard's original indices ascending so each shard's `Path` slice is
                // strictly byte-sorted and unique for `Dir::facts_of`.
                for &(start, end) in bounds.iter() {
                    dir_order.get_mut(start..end).ok_or(CliError::Text { what: "invalid sweep shard bounds" })?.sort_unstable();
                }
                struct DirShard<'a> {
                    indices: &'a [u32],
                    out: &'a mut [Option<bstd::fs::Look>],
                    listed: u32,
                    stamped: u32,
                }
                let mut flat_looks = GuardedVec::with_capacity_in(paths.len(), alloc);
                flat_looks.resize(paths.len(), None);
                let mut shards = GuardedVec::with_capacity_in(bounds.len(), alloc);
                let mut rest = flat_looks.as_mut_slice();
                for &(start, end) in bounds.iter() {
                    let indices = dir_order.get(start..end).ok_or(CliError::Text { what: "invalid sweep shard bounds" })?;
                    if indices.len() > rest.len() {
                        return Err(CliError::Text { what: "sweep shard exceeds the look buffer" });
                    }
                    let (slot, tail) = rest.split_at_mut(indices.len());
                    rest = tail;
                    shards.push(DirShard { indices, out: slot, listed: 0, stamped: 0 });
                }
                let paths_slice = paths.as_slice();
                let grain = crate::par_split::balanced_grain(shards.len(), workers, 1);
                let ran = crate::par_split::for_each_mut::<DirShard<'_>, ShardFactsError, _>(
                    &cx,
                    workers,
                    shards.as_mut_slice(),
                    grain,
                    "sweep: dir-sharded facts_of",
                    PAR_SWEEP_FRAME,
                    |wcx, _base, slice| {
                        let wframe = wcx.frame();
                        for shard in slice.iter_mut() {
                            let mut batch = GuardedVec::with_capacity_in(shard.indices.len(), wframe.arena().alloc());
                            for &orig in shard.indices.iter() {
                                batch.push(paths_slice.get(idx(orig)).ok_or(ShardFactsError::PathIndex)?.clone());
                            }
                            let facts = root.facts_of(wcx, &batch, wframe).map_err(ShardFactsError::Facts)?;
                            shard.listed = facts.listed();
                            shard.stamped = facts.stamped();
                            for (dst, look) in shard.out.iter_mut().zip(facts.iter()) {
                                *dst = Some(look);
                            }
                        }
                        Ok(())
                    },
                );
                match ran {
                    Ok(()) => {}
                    Err(ShardFactsError::Task(error)) => return Err(CliError::Pool(error)),
                    Err(ShardFactsError::Facts(error)) => return Err(facts_error(error)),
                    Err(ShardFactsError::PathIndex) => return Err(CliError::Text { what: "invalid sweep shard path index" }),
                }
                for shard in shards.iter() {
                    counts.batches = counts.batches.saturating_add(1);
                    counts.listed = counts.listed.saturating_add(shard.listed);
                    counts.stamped = counts.stamped.saturating_add(shard.stamped);
                }
                let gone = bstd::fs::Look {
                    kind: bstd::fs::EntryKind::Gone,
                    len: 0,
                    modified_ns: 0,
                    changed_ns: 0,
                    ino: 0,
                    dev: 0,
                };
                drop(shards);
                let mut looks = GuardedVec::with_capacity_in(paths.len(), alloc);
                looks.resize(paths.len(), gone);
                for (&orig, slot) in dir_order.iter().zip(flat_looks.iter()) {
                    *looks.get_mut(idx(orig)).ok_or(CliError::Text { what: "invalid sweep look index" })? =
                        (*slot).ok_or(CliError::Text { what: "sweep shard omitted a look" })?;
                }
                return Ok(Looked { at, looks, counts });
            }
        }
        let mut looks = GuardedVec::with_capacity_in(paths.len(), alloc);
        for batch in paths.chunks(blaze_core::STAMP_MOST) {
            let facts = root.facts_of(&cx, batch, frame).map_err(facts_error)?;
            counts.batches = counts.batches.saturating_add(1);
            counts.listed = counts.listed.saturating_add(facts.listed());
            counts.stamped = counts.stamped.saturating_add(facts.stamped());
            looks.extend_from_iter(facts.iter());
        }
        Ok(Looked { at, looks, counts })
    }

    /// Row `i`'s look of its path (`which` 0) or of a module slot's `x/mod.rs` (1).
    fn look(&self, i: usize, which: usize) -> Option<&bstd::fs::Look> {
        let index = *self.at.get(i)?.get(which)?;
        (index != NO_LOOK).then(|| self.looks.get(idx(index))).flatten()
    }

    /// Settled [`Stamp`] extracted directly from row `i`'s batched `Look` (zero extra stat
    /// syscall) when the look saw a plain file or directory (`EntryKind::File | EntryKind::Dir`)
    /// with a non-zero inode and `stamps.look_proves` accepts it.
    fn settled_stamp(&self, stamps: &impl Stamps, i: usize) -> Option<Stamp> {
        let look = self.look(i, 0)?;
        let dir = match look.kind {
            bstd::fs::EntryKind::File => false,
            bstd::fs::EntryKind::Dir => true,
            bstd::fs::EntryKind::Link | bstd::fs::EntryKind::Other
            | bstd::fs::EntryKind::Gone | bstd::fs::EntryKind::Unknown => return None,
        };
        if look.ino == 0 {
            return None;
        }
        let stamp = Stamp {
            len: look.len,
            mtime_ns: look.modified_ns,
            ctime_ns: look.changed_ns,
            ino: look.ino,
            dev: look.dev,
        };
        stamps.look_proves(stamp, look, dir).then_some(stamp)
    }

    /// Row `old`'s (at `i`) state as the table has it, when its looks prove it stands; `None`:
    /// the loop's own path decides it.
    fn proves<W: Walk>(&self, stamps: &impl Stamps, i: usize, old: &Leaf) -> Option<(u8, Option<Stamp>, ContentId)> {
        let gone = |which: usize| self.look(i, which).map_or(false, |look| look.kind == bstd::fs::EntryKind::Gone);
        let proved = |which: usize, dir: bool| match (old.stamp, self.look(i, which)) {
            (Some(stamp), Some(look)) => match W::PLANT {
                LookPlant::None => stamps.look_proves(stamp, look, dir),
                #[cfg(test)]
                LookPlant::TimesIgnored => if dir {
                    stamps.look_proves(stamp, look, dir)
                } else {
                    look.kind == bstd::fs::EntryKind::File && look.len == stamp.len
                },
                #[cfg(test)]
                LookPlant::DevIgnored => stamps.look_proves(stamp, &bstd::fs::Look { dev: stamp.dev, ..*look }, dir),
            },
            (None, _) | (Some(_), None) => false,
        };
        let module = old.flags & MODULE != 0;
        let stands = match old.kind {
            LeafKind::Slot if old.flags & BOTH != 0 => false,
            LeafKind::Slot if old.absent() => gone(0) && (!module || (gone(1) && gone(2) && gone(3))),
            LeafKind::Slot if old.flags & AT_MOD_RS != 0 && old.flags & AT_BL != 0 => {
                module && gone(0) && gone(1) && gone(2) && proved(3, false)
            }
            LeafKind::Slot if old.flags & AT_BL != 0 => {
                module && gone(0) && gone(1) && proved(2, false) && gone(3)
            }
            LeafKind::Slot if old.flags & AT_MOD_RS != 0 => {
                module && gone(0) && proved(1, false) && gone(2) && gone(3)
            }
            LeafKind::Slot => proved(0, false) && (!module || (gone(1) && gone(2) && gone(3))),
            LeafKind::Manifest | LeafKind::MacroFile if old.absent() => gone(0),
            LeafKind::Manifest | LeafKind::MacroFile => proved(0, false),
            LeafKind::Listing | LeafKind::MacroFolder if old.absent() => gone(0),
            LeafKind::Listing | LeafKind::MacroFolder => proved(0, true),
            LeafKind::ScriptFile
                if old.flags & DIRECT_PATH != 0
                    && old.id != crate::engine_script_reads::NONE
                    && old.id != crate::engine_script_reads::DENIED =>
            {
                let is_dir = old.id == crate::engine_script_reads::NOT_A_FILE;
                proved(0, is_dir)
            }
            LeafKind::ScriptListing
                if old.flags & DIRECT_PATH != 0
                    && old.id != crate::engine_script_reads::NONE
                    && old.id != crate::engine_script_reads::DENIED =>
            {
                let is_dir = old.id != crate::engine_script_reads::NOT_A_FOLDER;
                proved(0, is_dir)
            }
            LeafKind::ScriptStat
                if old.flags & DIRECT_PATH != 0
                    && old.id != crate::engine_script_reads::NONE
                    && old.id != crate::engine_script_reads::DENIED =>
            {
                proved(0, false) || proved(0, true)
            }
            LeafKind::HomeListing | LeafKind::MacroFiles | LeafKind::ScriptFile | LeafKind::ScriptListing
            | LeafKind::ScriptStat | LeafKind::ScriptGit | LeafKind::DepProbes => false,
        };
        stands.then_some((old.flags, old.stamp, old.id))
    }
}

/// A batched look's refusal as the command's error. Unsorted and too many cannot be (the paths
/// are sorted, each once, and cut at the cap above): named, never quietly passed.
fn facts_error(error: bstd::fs::FactsError) -> CliError {
    match error {
        bstd::fs::FactsError::Fs(error) => CliError::Fs(error),
        bstd::fs::FactsError::OutOfMemory(_) => CliError::Text { what: "sweep.rs looks: a column of the batched looks had no room in the request's frame" },
        bstd::fs::FactsError::Unsorted { .. } => CliError::Text { what: "sweep.rs looks: the paths asked were not sorted (a bug of `Looked::of`)" },
        bstd::fs::FactsError::TooMany { .. } => CliError::Text { what: "sweep.rs looks: more paths than one batch takes (a bug of `Looked::of`)" },
    }
}

/// A repeat of the last answer's reads: each row looked at again.
pub struct Follow<S> {
    pub stamps: S,
    pub plant: Plant,
}

/// The last answer's reads as they are today.
pub struct Followed<'f> {
    /// Today's rows, one per row of the table, in its order.
    pub now: Rows<'f>,
    /// Each row's state in the table: what changed is what differs.
    pub was: GuardedVec<'f, (u8, ContentId)>,
    /// A manifest or a listing moved: the layout is read again.
    pub layout_moved: bool,
    /// What the batched looks did ([`Walk`]); all zero under the serial control.
    pub looks: LookCounts,
}

impl Followed<'_> {
    /// Row `i` changed since the table.
    pub fn changed(&self, i: usize) -> bool {
        self.now.rows.get(i).zip(self.was.get(i)).map_or(true, |(row, old)| row.state() != *old)
    }
}

impl<S: Stamps> Follow<S> {
    /// The rows' paths in batched looks first ([`Batched`], the module's "batched looks"; on
    /// the bstd pool, each stat a task, it was slower: tempo, 2026-11-16, 8.8 ms on one worker,
    /// 11.9 to 12.3 ms on 18, the cost being each stat's trip through the effect layer, not
    /// the call). `home`: blaze's folder in the home, where a [`LeafKind::HomeListing`] row is
    /// (none: such a row is absent today).
    pub fn follow<'f>(&self, cx: &Cx, root: &Dir<ReadWrite>, home: Option<&Dir<ReadWrite>>, last: &Leaves<'_>, frame: &'f Frame) -> Result<Followed<'f>, CliError> {
        self.follow_marked(cx, root, home, last, None, frame).map(|(followed, _)| followed)
    }

    /// [`Follow::follow`] of the rows `marked` (one mark a row of `last`; `None`: all) and the
    /// rows looked at: an unmarked row is today's row as the table has it, nothing asked of
    /// it (journal_sweep.rs says why that is sound: the journal named no change to it since
    /// its read). A [`LeafKind::MacroFiles`] row is decided by its files' and folders' rows
    /// either way, and not counted.
    pub fn follow_marked<'f>(&self, cx: &Cx, root: &Dir<ReadWrite>, home: Option<&Dir<ReadWrite>>, last: &Leaves<'_>, marked: Option<&[bool]>, frame: &'f Frame) -> Result<(Followed<'f>, u32), CliError> {
        self.follow_served(cx, root, home, last, marked, None, frame)
    }

    /// [`Follow::follow_marked`] by the walk `W` ([`Batched`] or the control [`Serial`]).
    #[cfg(test)]
    pub(crate) fn follow_marked_by<'f, W: Walk>(&self, cx: &Cx, root: &Dir<ReadWrite>, home: Option<&Dir<ReadWrite>>, last: &Leaves<'_>, marked: Option<&[bool]>, frame: &'f Frame) -> Result<(Followed<'f>, u32), CliError> {
        self.follow_served_by_with_sdk::<W>(cx, root, home, None, last, marked, None, None, None, None, frame)
    }

    /// Follow the script's served tree with batched looks.
    pub(crate) fn follow_served<'f>(
        &self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        home: Option<&Dir<ReadWrite>>,
        last: &Leaves<'_>,
        marked: Option<&[bool]>,
        served: Option<&mut crate::engine_script_reads::CheckoutSweep<'_, '_>>,
        frame: &'f Frame,
    ) -> Result<(Followed<'f>, u32), CliError> {
        self.follow_served_with_sdk(cx, root, home, None, last, marked, served, None, None, frame)
    }

    /// [`Follow::follow_served`] carrying lazy active SDK identity and dependency-probe resolvers
    /// (each invoked at most once, only if `last` contains a `cc-probe` or `DepProbes` leaf).
    #[expect(clippy::too_many_arguments, reason = "sweep follow: each input one capability or proof")]
    pub(crate) fn follow_served_with_sdk<'f>(
        &self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        home: Option<&Dir<ReadWrite>>,
        home_path: Option<&str>,
        last: &Leaves<'_>,
        marked: Option<&[bool]>,
        served: Option<&mut crate::engine_script_reads::CheckoutSweep<'_, '_>>,
        sdk_digest: Option<&dyn Fn() -> Result<[u8; 32], CliError>>,
        dep_probes: Option<&dyn Fn() -> Result<ContentId, CliError>>,
        frame: &'f Frame,
    ) -> Result<(Followed<'f>, u32), CliError> {
        self.follow_served_by_with_sdk::<Batched>(cx, root, home, home_path, last, marked, served, sdk_digest, dep_probes, None, frame)
    }

    /// [`Follow::follow_served_with_sdk`] with optional worker parallelism for full-checkout
    /// sweeps (`JournalUse::NoneOnThisOs` / `JournalUse::Refused`): shards `last` by parent
    /// directory across `workers` using [`crate::par_split`].
    #[expect(clippy::too_many_arguments, reason = "sweep follow: each input one capability or proof")]
    pub(crate) fn follow_served_with_sdk_parallel<'f>(
        &self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        home: Option<&Dir<ReadWrite>>,
        home_path: Option<&str>,
        last: &Leaves<'_>,
        marked: Option<&[bool]>,
        served: Option<&mut crate::engine_script_reads::CheckoutSweep<'_, '_>>,
        sdk_digest: Option<&dyn Fn() -> Result<[u8; 32], CliError>>,
        dep_probes: Option<&dyn Fn() -> Result<ContentId, CliError>>,
        workers: Option<core::num::NonZeroU32>,
        frame: &'f Frame,
    ) -> Result<(Followed<'f>, u32), CliError> {
        self.follow_served_by_with_sdk::<Batched>(cx, root, home, home_path, last, marked, served, sdk_digest, dep_probes, workers, frame)
    }

    /// A served script observation can depend on paths beyond its recorded name, including
    /// symlink targets and, for a git fact, every tracked file: whether the journal reaches it
    /// is journal_sweep.rs `ServedReach`'s, folded into `marked`, so an unmarked row is kept
    /// here as any other. Each served row's ask is bracketed by two events in a span naming its
    /// kind, so the profile says what the served reads cost.
    #[expect(clippy::too_many_arguments, reason = "sweep follow: each input one capability or proof")]
    fn follow_served_by_with_sdk<'f, W: Walk>(
        &self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        home: Option<&Dir<ReadWrite>>,
        home_path: Option<&str>,
        last: &Leaves<'_>,
        marked: Option<&[bool]>,
        mut served: Option<&mut crate::engine_script_reads::CheckoutSweep<'_, '_>>,
        sdk_digest: Option<&dyn Fn() -> Result<[u8; 32], CliError>>,
        dep_probes: Option<&dyn Fn() -> Result<ContentId, CliError>>,
        workers: Option<core::num::NonZeroU32>,
        frame: &'f Frame,
    ) -> Result<(Followed<'f>, u32), CliError> {
        let cx = cx.span("sweep: stat each path the last answer read, and read only what its stamp does not prove");
        let mut statted = 0u32;
        let mut now = Rows::new_in(frame);
        let mut was = GuardedVec::with_capacity_in(last.len(), frame.arena().alloc());
        let mut bytes = Bytes::new_in(frame, "a file the last answer read");
        let mut layout_moved = false;
        let erased = blaze_own::Erased::new(frame);
        let mut fact_files = FactFiles {
            setting: None,
            exe_dir: None,
            home: home.map(|dir| (&cx, dir)),
            home_path,
            sdk_digest,
            cached_sdk: None,
            #[cfg(target_os = "linux")]
            root_reader: None,
        };
        // The `MacroFiles` rows, decided after the loop: their files' and folders' rows come
        // after them in the table's (kind, path) order.
        let mut crates = GuardedVec::new_in(frame.arena().alloc());
        if marked.map_or(false, |marks| marks.len() != last.len()) {
            return Err(CliError::Text { what: "sweep journal marks do not match the leaf table length" });
        }
        let unmarked = |i: usize| marked.and_then(|marks| marks.get(i)) == Some(&false);
        let active_source_tree = crate::source_tree::active_source_tree();
        let snapshot = active_source_tree.as_deref().filter(|tree| !tree.has_disk_backing());
        let initial_root = snapshot.map(crate::source_tree::SourceTree::workspace_lthash);
        let same_tree = self.plant == Plant::None && initial_root.as_ref().map_or(false, |root| last.matches_root(root));
        let from_virtual = last.has_snapshot();
        // A clean journal needs no per-row look index. On a virtual checkout
        // batch only native script paths, never the PACK-backed sources.
        let needs_look = |i| !unmarked(i) && (snapshot.is_none()
            || (served.is_some() && last.row(i).kind.by_script()));
        // The rows' paths in one batch a folder, first (the module's "batched looks").
        let mut looked = match W::BATCHED && self.plant == Plant::None && self.stamps.proves_by_looks()
            && (0..last.len()).any(needs_look) {
            true => Looked::of_with_workers(&cx, root, last, needs_look, workers, frame)?,
            false => Looked::none(frame),
        };
        for i in 0..last.len() {
            let mut old = last.row(i);
            let path = last.path(i);
            let old_state = old.state();
            let fact_file = old.kind == LeafKind::ScriptFile && path.starts_with(FACT_MOUNT);
            let covered = old.kind.in_snapshot(path);
            let script_path = matches!(old.kind, LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat) && !fact_file;
            let virtual_rows = snapshot.is_some() || from_virtual;
            if virtual_rows && !same_tree && (covered || script_path) && unmarked(i) {
                // dirty_rows only visits marked slots. Never report success
                // for an edit it would omit after a concurrent root change.
                return Err(CliError::Text { what: "source tree changed after journal marking, retry the sweep" });
            }
            if from_virtual && snapshot.is_none() && (covered || old.kind == LeafKind::MacroFolder) {
                // A synthetic stamp (or a supplied overlay stamp) proves nothing on disk.
                old.stamp = None;
            }
            if virtual_rows && !same_tree && script_path {
                old.stamp = None;
            }
            let reuse = if virtual_rows && covered {
                same_tree
            } else {
                unmarked(i) && !fact_file && !matches!(old.kind, LeafKind::MacroFiles | LeafKind::DepProbes)
            };
            if reuse {
                now.push(old.kind, old.flags, path, old.stamp, old.id);
                was.push(old_state);
                continue;
            }
            if old.kind != LeafKind::MacroFiles {
                statted = statted.saturating_add(1);
            }
            if let Some(tree) = snapshot.filter(|_| self.plant == Plant::None) {
                if let crate::source_tree::Lookup::Hit((flags, stamp, id)) = tree.follow_leaf(old.kind, old.flags, path, frame) {
                    now.push(old.kind, flags, path, stamp, id);
                    was.push(old_state);
                    if old.kind != LeafKind::Slot
                        && !old.kind.by_script()
                        && !old.post_graph_macro()
                        && now.rows.get(i).map_or(false, |r| r.state() != old_state)
                    {
                        layout_moved = true;
                    }
                    continue;
                }
            }
            if let Some((flags, stamp, id)) = looked.proves::<W>(&self.stamps, i, &old) {
                looked.counts.proved = looked.counts.proved.saturating_add(1);
                now.push(old.kind, flags, path, stamp, id);
                was.push(old_state);
                continue;
            }
            let (flags, stamp, id) = match old.kind {
                LeafKind::Slot => slot_now(&cx, root, &self.stamps, self.plant, path, old.flags & MODULE != 0, Some(&old), &mut bytes, frame)?,
                LeafKind::Manifest if old.absent() && self.plant == Plant::AbsentForgotten => (ABSENT, None, old.id),
                LeafKind::Manifest | LeafKind::MacroFile => {
                    let post_graph = old.flags & POST_GRAPH_MACRO;
                    let root_marks = old.flags & ROOT_MARKS;
                    let reuse = old.stamp.filter(|_| !old.absent()).map(|stamp| (stamp, old.id));
                    // Emptied first: after the look, bytes are there only when it read them.
                    bytes.truncate(0);
                    match look(&cx, root, &self.stamps, self.plant, path, reuse, &mut bytes)? {
                        Some((stamp, id)) => {
                            let id = if root_marks != 0 && !bytes.as_slice().is_empty() {
                                crate::units::root_marks_gate_id(bytes.as_slice())
                            } else {
                                id
                            };
                            if old.kind == LeafKind::Manifest && root_marks == 0 && !bytes.as_slice().is_empty() {
                                now.lock_read(path, bytes.as_slice(), frame);
                            }
                            (post_graph | root_marks, stamp, id)
                        }
                        None => (ABSENT | post_graph | root_marks, None, ContentId([0; 32])),
                    }
                }
                LeafKind::Listing if old.absent() && self.plant == Plant::AbsentForgotten => (ABSENT, None, old.id),
                LeafKind::Listing => match dir_stamp(&cx, root, &self.stamps, self.plant, path)? {
                    None => (ABSENT, None, ContentId([0; 32])),
                    Some(Some(stamp)) if old.stamp == Some(stamp) && !old.absent() => (0, Some(stamp), old.id),
                    Some(stamp) => {
                        let entries = list_dir(&cx, root, path, frame)?;
                        let (flags, id) = listing_id(entries.as_ref().map(Listing::entries));
                        (flags, stamp.filter(|_| flags & ABSENT == 0), id)
                    }
                },
                LeafKind::HomeListing => home_listing_now(&cx, home, &self.stamps, self.plant, path, Some(&old), frame)?,
                // Kept here and decided below, when its files' and folders' rows are followed.
                LeafKind::MacroFiles => {
                    crates.push(i);
                    (old.flags, None, old.id)
                }
                LeafKind::MacroFolder => {
                    // A crate's own folder is the one its `MacroFiles` row names: those rows
                    // come first in the table's (kind, path) order, so all are in `crates` here.
                    let post_graph = old.flags & POST_GRAPH_MACRO;
                    let own = crates.binary_search_by(|&at| last.path(at).cmp(path)).is_ok();
                    let place = if own { blaze_build_script::served::InPackage::Root } else { blaze_build_script::served::InPackage::Beneath };
                    // A virtual directory's synthetic inode hashes only its
                    // path, so it cannot vouch for the package listing.
                    let prior = snapshot.is_none().then_some(&old);
                    let (flags, stamp, id) = crate::macro_files::folder_now(&cx, root, &self.stamps, self.plant, path, place, prior, frame)?;
                    (flags | post_graph, stamp, id)
                }
                LeafKind::DepProbes => {
                    let id = match dep_probes {
                        Some(resolve) => resolve()?,
                        None => ContentId([0; 32]),
                    };
                    (old.flags, None, id)
                }
                LeafKind::ScriptFile if fact_file => (0, None, fact_files.read(path, erased.handle())?),
                LeafKind::ScriptFile if split_above(path).is_some() => {
                    crate::engine_script_reads::now(&cx, root, &self.stamps, self.plant, crate::engine_script_reads::ReadKind::File, path, Some((old.stamp, old.id)), frame)?
                }
                LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat | LeafKind::ScriptGit => {
                    let kind = crate::engine_script_reads::ReadKind::of_leaf(old.kind).ok_or_else(|| CliError::Text { what: "a script read's leaf row has no read kind (sweep.rs `follow_served`)" })?;
                    match (served.as_deref_mut(), snapshot, kind) {
                        (Some(checkout), _, _) => {
                            // The served tree's reads go around the effect layer (std paths,
                            // a git status's walk): timed by the two events, not by a wait.
                            let asked = cx.span(match kind {
                                crate::engine_script_reads::ReadKind::Git => "sweep: a build script's git fact asked again of its served tree",
                                crate::engine_script_reads::ReadKind::Listing => "sweep: a build script's listing asked again of its served tree",
                                crate::engine_script_reads::ReadKind::Stat => "sweep: a build script's stat asked again of its served tree",
                                crate::engine_script_reads::ReadKind::File => "sweep: a build script's file asked again of its served tree",
                            });
                            let before_stamp = match kind {
                                crate::engine_script_reads::ReadKind::File | crate::engine_script_reads::ReadKind::Listing => {
                                    // Reuse the already-completed batched `facts_of` look when
                                    // available (zero extra serial `stat`), falling back to a
                                    // direct stat only when no look was fetched (serial walk or
                                    // non-`DIRECT_PATH` row).
                                    if looked.look(i, 0).is_some() {
                                        looked.settled_stamp(&self.stamps, i)
                                    } else {
                                        crate::engine_script_reads::settled_path_stamp(&cx, root, &self.stamps, self.plant, path)
                                    }
                                }
                                crate::engine_script_reads::ReadKind::Stat | crate::engine_script_reads::ReadKind::Git => None,
                            };
                            if old.flags & DIRECT_PATH != 0
                                && matches!(kind, crate::engine_script_reads::ReadKind::File | crate::engine_script_reads::ReadKind::Listing)
                                && before_stamp.is_some()
                                && before_stamp == old.stamp
                                && old.id != crate::engine_script_reads::NONE
                                && old.id != crate::engine_script_reads::DENIED
                                && old.id != crate::engine_script_reads::NOT_A_FILE
                                && old.id != crate::engine_script_reads::NOT_A_FOLDER
                            {
                                (old.flags, old.stamp, old.id)
                            } else {
                                asked.event("asked");
                                let (flags, _, id) = checkout.row(kind, path)?;
                                asked.event("answered");
                                let meta_only = match kind {
                                    crate::engine_script_reads::ReadKind::Stat => true,
                                    crate::engine_script_reads::ReadKind::File => id == crate::engine_script_reads::NOT_A_FILE,
                                    crate::engine_script_reads::ReadKind::Listing => id == crate::engine_script_reads::NOT_A_FOLDER,
                                    crate::engine_script_reads::ReadKind::Git => false,
                                };
                                let stamp = if meta_only {
                                    crate::engine_script_reads::settled_meta_stamp(&cx, root, &self.stamps, self.plant, kind, path, id)
                                } else if matches!(kind, crate::engine_script_reads::ReadKind::File | crate::engine_script_reads::ReadKind::Listing)
                                    && before_stamp.is_some()
                                    && id != crate::engine_script_reads::NONE
                                    && id != crate::engine_script_reads::DENIED
                                {
                                    let after_stamp = crate::engine_script_reads::settled_meta_stamp(&cx, root, &self.stamps, self.plant, kind, path, id);
                                    (after_stamp == before_stamp).then_some(before_stamp).flatten()
                                } else {
                                    None
                                };
                                (flags, stamp, id)
                            }
                        }
                        (None, Some(tree), crate::engine_script_reads::ReadKind::Listing) if split_above(path).is_none() =>
                        {
                            // The simulated reader lists the disk directory,
                            // which may be an empty anchor for this checkout.
                            let id = match tree.list_dir(path) {
                                crate::source_tree::Lookup::Hit(Some(entries)) =>
                                    blaze_proc_macro::script_sandbox::listing_answer(entries.iter().map(|(name, dir)| (name.as_bytes(), *dir))),
                                crate::source_tree::Lookup::Hit(None) => {
                                    if stat_checkout_entry(&cx, root, path)?.is_some() {
                                        crate::engine_script_reads::NOT_A_FOLDER
                                    } else {
                                        crate::engine_script_reads::NONE
                                    }
                                }
                                crate::source_tree::Lookup::Miss => return Err(CliError::Text { what: "virtual checkout missed a script directory" }),
                            };
                            (0, None, id)
                        }
                        (None, _, _) => {
                            // A simulated read may consult the live overlay. Its
                            // directory inode is path-derived, not a listing proof.
                            let prior = (snapshot.is_none() && !from_virtual).then_some((old.stamp, old.id));
                            crate::engine_script_reads::now(&cx, root, &self.stamps, self.plant, kind, path, prior, frame)?
                        }
                    }
                }
            };
            now.push(old.kind, flags, path, stamp, id);
            was.push(old_state);
            if old.kind != LeafKind::Slot && !old.kind.by_script() && !old.post_graph_macro() && now.rows.get(i).map_or(false, |r| r.state() != old_state) {
                layout_moved = true;
            }
        }
        // A member macro crate's digest stands, no file of it read, while every row of its files
        // and folders does; else the layout reads the crate whole once (macro_files.rs
        // `read_row`: the digest and the files' ids from one read), and the row reads as moved
        // (zeros) until then. Post-graph macro closure rows (`POST_GRAPH_MACRO`) are excluded
        // from `units_source` and therefore do not set `layout_moved` so `Stood` graph read-back
        // still succeeds and only the affected `MacroModule` task updates.
        // The singleton check is linear. With multiple (possibly nested)
        // crates, index changed paths once instead of rescanning every row
        // for each crate. The table orders folders by path within their kind.
        let macro_rows = if crates.len() > 1 {
            now.rows.iter()
                .filter(|leaf| matches!(leaf.kind, LeafKind::MacroFolder | LeafKind::MacroFile))
                .count()
        } else {
            0
        };
        let mut changed = GuardedVec::with_capacity_in(macro_rows, frame.arena().alloc());
        let mut folders = GuardedVec::with_capacity_in(macro_rows, frame.arena().alloc());
        if macro_rows != 0 {
            for (i, leaf) in now.rows.iter().enumerate() {
                if leaf.kind == LeafKind::MacroFolder {
                    folders.push(last.path(i));
                }
                if matches!(leaf.kind, LeafKind::MacroFolder | LeafKind::MacroFile) && Some(&leaf.state()) != was.get(i) {
                    changed.push(last.path(i));
                }
            }
            changed.sort_unstable();
        }
        for &i in crates.iter() {
            let dir = last.path(i);
            let stands = if crates.len() == 1 {
                crate::macro_files::proven(&now, &was, dir)
            } else {
                // Search for "dir/" separately: "dir-other" sorts between
                // the directory itself and its first descendant.
                let prefix = dir.bytes().chain(core::iter::once(b'/'));
                let at = changed.partition_point(|path| path.bytes().lt(prefix.clone()));
                let beneath = changed.get(at).map_or(false, |path| path.strip_prefix(dir).map_or(false, |tail| tail.starts_with('/')));
                let moved = if dir.is_empty() { !changed.is_empty() } else { changed.binary_search(&dir).is_ok() || beneath };
                folders.binary_search(&dir).is_ok() && !moved
            };
            if !stands {
                if let Some(row) = now.rows.get_mut(i) {
                    let post_graph = row.flags & POST_GRAPH_MACRO;
                    row.flags = post_graph;
                    row.id = ContentId([0; 32]);
                    if post_graph == 0 {
                        layout_moved = true;
                    }
                }
            }
        }
        if let (Some(tree), Some(root)) = (snapshot, initial_root) {
            if tree.workspace_lthash() != root {
                return Err(CliError::Text { what: "source tree changed during the sweep, retry the sweep" });
            }
        }
        Ok((Followed { now, was, layout_moved, looks: looked.counts }, statted))
    }
}

/// What an [`Older`] leaf table is named as: it is the pointer file's second part (seal.rs).
const LEAVES_PREFIX: &str = "a pointer in ";
const LEAVES_SUFFIX: &str = " (its leaf table)";
const LEAVES_LEN: usize = LEAVES_PREFIX.len() + blaze_paths::checkout::AT.len() + LEAVES_SUFFIX.len();
const LEAVES_BUF: &[u8; LEAVES_LEN] = &{
    let prefix = LEAVES_PREFIX.as_bytes();
    let at = blaze_paths::checkout::AT.as_bytes();
    let suffix = LEAVES_SUFFIX.as_bytes();
    let mut buf = [0u8; LEAVES_LEN];
    let mut i = 0;
    while i < prefix.len() {
        buf[i] = prefix[i];
        i += 1;
    }
    let mut j = 0;
    while j < at.len() {
        buf[prefix.len() + j] = at[j];
        j += 1;
    }
    let mut k = 0;
    while k < suffix.len() {
        buf[prefix.len() + at.len() + k] = suffix[k];
        k += 1;
    }
    buf
};
/// What the last answer read, as rows read in place:
///
/// ```text
/// "BCL8" | rows u32 | name bytes u32 | snapshot u32 (0 disk, 1 proven, 2 unproven virtual)
/// names: the paths' bytes, then rows x end u32
/// rows:  rows x (kind u8, flags u8, 0 u16, stamp [40], digest [32])   sorted by (kind, path)
/// snapshot: workspace LtHash checksum [32] if proven, zeros [32] if unproven, absent on disk
/// ```
///
/// A stamp of zeros is none (an inode of 0 proves nothing). BCL7 had no snapshot
/// proof. BCL6 had no `ScriptFile`,
/// `ScriptListing` and `ScriptStat` kinds (a member build script's reads of the checkout,
/// engine_script_reads.rs). BCL5 had no `MacroFile` and
/// `MacroFolder` kinds (member-macro-stamp-1: a member proc-macro crate's files and folders, each
/// with its stamp). BCL4 had no `MacroFiles` kind
/// (member-macro-module-2: a member proc-macro crate's files, whole). BCL3 was the whole checkout's tree
/// (directories and files), the walk this replaces; BCL2 a row a file with its whole path; BCL1
/// had no stamp: each an older form, reported and rebuilt.
pub(crate) const LEAVES_MAGIC: &[u8; 4] = b"BCL8";

// A sealed virtual table adds the checksum of the verified workspace root
// after the rows. The trailer deliberately fails
// engine_answer::encode_leaves_fast's fixed-length check:
// a patched table must be certified again, never inherit the old root.
const SNAPSHOT_BYTES: usize = 32;

const HEADER: usize = 16;
const ROW: usize = 4 + Stamp::BYTES + 32;

/// The last answer's reads, read in place from the leaf table's bytes.
pub struct Leaves<'f> {
    bytes: &'f [u8],
    rows: u32,
    names: &'f str,
    ends: usize,
    row_at: usize,
}

fn word(bytes: &[u8], at: usize) -> Option<u32> {
    let [a, b, c, d, ..] = *bytes.get(at..)? else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

impl<'f> Leaves<'f> {
    pub const EMPTY: Leaves<'static> = Leaves { bytes: &[], rows: 0, names: "", ends: 0, row_at: 0 };

    /// The table in `bytes`, the pointer file's (seal.rs): none when there are none, empty with
    /// an [`Older`] when they are another form's.
    pub fn of(bytes: &'f [u8]) -> Result<(Leaves<'f>, Option<Older>), CliError> {
        if bytes.is_empty() {
            return Ok((Leaves::EMPTY, None));
        }
        let label = core::str::from_utf8(LEAVES_BUF).map_err(|_| CliError::Text { what: "invalid UTF-8 in the leaf table label" })?;
        if let Err(older) = home::current(label, bytes, LEAVES_MAGIC) {
            return Ok((Leaves::EMPTY, Some(older)));
        }
        Leaves::parse(bytes).map(|leaves| (leaves, None))
    }

    /// Bytes of this form, checked once: every count, end, kind, flag and order (rule 74).
    fn parse(bytes: &'f [u8]) -> Result<Leaves<'f>, CliError> {
        let refuse = |at: usize, why| CliError::Leaves(WireError { what: "leaf table", at: u32::try_from(at).unwrap_or(u32::MAX), why });
        if bytes.len() < HEADER {
            return Err(refuse(bytes.len(), WireWhy::Short));
        }
        let read = |at| word(bytes, at).ok_or_else(|| refuse(at, WireWhy::Short));
        let (rows, name_bytes) = (read(4)?, idx(read(8)?));
        let count = idx(rows);
        let names = HEADER;
        // Bound both columns before multiplying or adding untrusted counts,
        // including on 32-bit readers.
        if name_bytes > bytes.len() - names || count > (bytes.len() - names - name_bytes) / (4 + ROW) {
            return Err(refuse(bytes.len(), WireWhy::Short));
        }
        let ends = names + name_bytes;
        let row_at = ends + 4 * count;
        let end = row_at + ROW * count;
        // A missing or torn optional proof is a full follow. The rows
        // themselves must still be present and well formed.
        let trailer = match read(12)? {
            0 => 0,
            1 | 2 => SNAPSHOT_BYTES,
            bad => return Err(refuse(12, WireWhy::Count(bad))),
        };
        if bytes.len() - end > trailer {
            return Err(refuse(end, WireWhy::Trailing));
        }
        let text = core::str::from_utf8(bytes.get(names..ends).ok_or_else(|| refuse(names, WireWhy::Short))?)
            .map_err(|error| refuse(names + error.valid_up_to(), WireWhy::Utf8))?;
        let leaves = Leaves { bytes, rows, names: text, ends, row_at };
        let mut start = 0;
        let mut previous = None;
        for k in 0..count {
            let raw_end = read(ends + 4 * k)?;
            let end = idx(raw_end);
            if end < start || end > name_bytes {
                return Err(refuse(ends + 4 * k, WireWhy::Count(raw_end)));
            }
            let path = text.get(start..end).ok_or_else(|| refuse(names + start, WireWhy::Utf8))?;
            start = end;
            let at = row_at + ROW * k;
            let Some(&[tag, flags, pad0, pad1, ..]) = bytes.get(at..) else {
                return Err(refuse(at, WireWhy::Short));
            };
            if tag > LeafKind::DepProbes.tag() {
                return Err(refuse(at, WireWhy::Tag(tag)));
            }
            // All eight bits are in use across the table, but never on one
            // kind. In particular a slot must not masquerade as a script read.
            let allowed = match leaves.row(k).kind {
                LeafKind::Slot => MODULE | AT_MOD_RS | AT_BL | ABSENT | BOTH,
                LeafKind::Manifest => ABSENT | ROOT_MARKS,
                LeafKind::Listing | LeafKind::HomeListing => ABSENT,
                LeafKind::MacroFiles | LeafKind::MacroFile | LeafKind::MacroFolder => ABSENT | POST_GRAPH_MACRO,
                LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat | LeafKind::ScriptGit => DIRECT_PATH,
                LeafKind::DepProbes => POST_GRAPH_MACRO,
            };
            if flags & !allowed != 0 {
                return Err(refuse(at + 1, WireWhy::Tag(flags)));
            }
            if [pad0, pad1] != [0, 0] {
                return Err(refuse(at + 2, WireWhy::Pad));
            }
            if previous.map_or(false, |key| key >= (tag, path)) {
                return Err(refuse(at, WireWhy::Unsorted));
            }
            previous = Some((tag, path));
        }
        if start != name_bytes {
            return Err(refuse(names + start, WireWhy::Trailing));
        }
        Ok(leaves)
    }

    pub fn len(&self) -> usize {
        idx(self.rows)
    }

    pub(crate) fn has_snapshot(&self) -> bool {
        matches!(word(self.bytes, 12), Some(1 | 2))
    }

    pub(crate) fn matches_tree(&self, tree: &crate::source_tree::SourceTree) -> bool {
        !tree.has_disk_backing() && self.matches_root(&tree.workspace_lthash())
    }

    fn matches_root(&self, root: &crate::source_tree::LtHash) -> bool {
        word(self.bytes, 12) == Some(1)
            && self.bytes.get(self.row_at + self.len() * ROW..) == Some(root.checksum().as_slice())
    }

    /// Row `k`'s path: checked UTF-8 by [`Leaves::parse`].
    pub fn path(&self, k: usize) -> &'f str {
        if k >= self.len() {
            return "";
        }
        let end = |i| word(self.bytes, self.ends + 4 * i).map(idx);
        let start = k.checked_sub(1).and_then(end).unwrap_or(0);
        end(k).and_then(|stop| self.names.get(start..stop)).unwrap_or_default()
    }

    /// Row `k`, its `path` the row's own index.
    pub fn row(&self, k: usize) -> Leaf {
        let path = u32::try_from(k).unwrap_or(u32::MAX);
        let absent = Leaf { kind: LeafKind::Slot, flags: ABSENT, path, stamp: None, id: ContentId([0; 32]) };
        if k >= self.len() {
            return absent;
        }
        let at = self.row_at + ROW * k;
        let Some(row) = self.bytes.get(at..at + ROW) else { return absent };
        let kind = match row[0] {
            0 => LeafKind::Slot,
            1 => LeafKind::Manifest,
            2 => LeafKind::Listing,
            3 => LeafKind::HomeListing,
            4 => LeafKind::MacroFiles,
            5 => LeafKind::MacroFile,
            6 => LeafKind::MacroFolder,
            7 => LeafKind::ScriptFile,
            8 => LeafKind::ScriptListing,
            9 => LeafKind::ScriptStat,
            10 => LeafKind::ScriptGit,
            _ => LeafKind::DepProbes,
        };
        let stamp = Stamp::get(&row[4..4 + Stamp::BYTES]).filter(|stamp| stamp.ino != 0);
        let mut id = [0; 32];
        id.copy_from_slice(&row[4 + Stamp::BYTES..]);
        Leaf { kind, flags: row[1], path, stamp, id: ContentId(id) }
    }

    /// The table of `rows`: sorted by (kind, path), one row a path of a kind (the last pushed).
    pub fn bytes_in<'g>(rows: &Rows<'_>, frame: &'g Frame) -> Result<Vec<u8, &'g Frame>, CliError> {
        let too_big = |_| CliError::Text { what: "a leaf table past 4 GiB" };
        u32::try_from(rows.rows.len()).map_err(too_big)?;
        let mut order = GuardedVec::with_capacity_in(rows.rows.len(), frame.arena().alloc());
        order.extend_from_iter(rows.rows.iter().rev());
        // Stable, from the last pushed: the dedup below keeps a path's newest row.
        order.sort_by(|a, b| {
            (a.kind, rows.path(a)).cmp(&(b.kind, rows.path(b)))
        });
        order.dedup_by(|a, b| {
            (a.kind, rows.path(a)) == (b.kind, rows.path(b))
        });
        let name_bytes = order.iter().try_fold(0usize, |size, leaf| {
            size.checked_add(rows.path(leaf).len())
        }).ok_or_else(|| CliError::Text { what: "leaf name column size overflow" })?;
        let name_count = u32::try_from(name_bytes).map_err(too_big)?;
        // Rows may come from another answer or precede an overlay edit. Certify
        // each covered observation at seal time, including absent alternatives.
        // The root commits to paths and contents, never the anchor's spelling.
        let snapshot = crate::source_tree::active_source_tree().filter(|tree| !tree.has_disk_backing());
        let marker = snapshot.as_ref().and_then(|tree| {
            let root = tree.workspace_lthash();
            for &leaf in order.iter() {
                let path = rows.path(leaf);
                if !leaf.kind.in_snapshot(path) {
                    continue;
                }
                match tree.follow_leaf(leaf.kind, leaf.flags, path, frame) {
                    crate::source_tree::Lookup::Hit((flags, _, id)) if flags == leaf.flags && id == leaf.id => {}
                    crate::source_tree::Lookup::Hit(_) | crate::source_tree::Lookup::Miss => return None,
                }
            }
            (root == tree.workspace_lthash()).then(|| root.checksum())
        });
        // An unproven virtual table still cannot be vouched for by a quiet
        // disk journal after a checkout switch. Retain its provenance.
        let tag = if marker.is_some() { 1u32 } else if snapshot.is_some() { 2 } else { 0 };
        let trailer = if snapshot.is_some() { SNAPSHOT_BYTES } else { 0 };
        let size = order.len().checked_mul(4 + ROW)
            .and_then(|n| n.checked_add(HEADER + trailer))
            .and_then(|n| n.checked_add(name_bytes))
            .ok_or_else(|| CliError::Text { what: "leaf table size overflow" })?;
        let mut bytes = Vec::with_capacity_in(size, frame);
        bytes.extend_from_slice(LEAVES_MAGIC);
        bytes.extend_from_slice(&u32::try_from(order.len()).map_err(too_big)?.to_le_bytes());
        bytes.extend_from_slice(&name_count.to_le_bytes());
        bytes.extend_from_slice(&tag.to_le_bytes());
        for r in order.iter() {
            bytes.extend_from_slice(rows.path(r).as_bytes());
        }
        let mut end = 0u32;
        for r in order.iter() {
            end = end.checked_add(u32::try_from(rows.path(r).len()).map_err(too_big)?)
                .ok_or(CliError::Text { what: "leaf name offset overflow" })?;
            bytes.extend_from_slice(&end.to_le_bytes());
        }
        for &leaf in order.iter() {
            bytes.extend_from_slice(&[leaf.kind.tag(), leaf.flags, 0, 0]);
            leaf.stamp.unwrap_or(Stamp { len: 0, mtime_ns: 0, ctime_ns: 0, ino: 0, dev: 0 }).put(&mut bytes);
            bytes.extend_from_slice(&leaf.id.0);
        }
        if snapshot.is_some() {
            bytes.extend_from_slice(&marker.unwrap_or([0; SNAPSHOT_BYTES]));
        }
        Ok(bytes)
    }
}

/// The slots found at `x/mod.rs` or at both, by their file name's subject: where a slot's file
/// is read and printed from.
pub struct Found<'f> {
    flags: BTreeMap<ContentId, u8, &'f Frame>,
}

impl<'f> Found<'f> {
    pub fn new_in(frame: &'f Frame) -> Found<'f> {
        Found { flags: BTreeMap::new_in(frame) }
    }

    pub fn note(&mut self, slot: &str, flags: u8) {
        if flags & (MODULE | AT_MOD_RS | BOTH | AT_BL) != 0 {
            self.flags.insert(blaze_drive::Name::file(slot.as_bytes()).subject, flags);
        }
    }

    /// The slot's flags: 0 for a file that is no `mod x;` slot (a crate root, a `#[path]` file).
    pub fn flags(&self, slot: &[u8]) -> u8 {
        self.flags.get(&blaze_drive::Name::file(slot).subject).copied().unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    //! The sweep on bstd's simulated file system, its stamps from a model of the file times: a
    //! crate whose root has a `mod a;` (`src/a.rs`, `src/a/mod.rs` probed absent), a manifest
    //! probed absent (`m/Cargo.toml`) and a listing (`src`), beside files nothing reads. Each
    //! round edits the read files at their length, writes files nothing reads, or creates a file
    //! at a probed-absent path, as the clock moves under, about or past a tick. Oracle: every
    //! row's id is today's; a round that touched only unread files changes no row and, once the
    //! stamps settled, reads no byte; a file created at a probed path changes exactly its
    //! prober's row. Planted: [`Plant::RacyTrusted`] (a change in the tick of the last sweep
    //! missed) and [`Plant::AbsentForgotten`] (a probe absent last time not looked at again).

    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap as StdMap;
    use std::string::{String, ToString};

    use blaze_sim::{Broke, Config, Tape, check, control};
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::{
        ABSENT, AT_MOD_RS, BOTH, BOTH_DOMAIN, Bytes, CapTexts, CliError, ContentId, DIRECT_PATH,
        Dir, FILE_DOMAIN, Follow, FromMeta, FsKind, LEAVES_MAGIC, LeafKind, Leaves, MODULE, Meta,
        Path, Plant, ReadWrite, Rows, SNAPSHOT_BYTES, Stamp, Stamps, TARGET_TAG, Unread, WireError,
        idx, list_dir, listing_id, opened, probe_slot, read_c_probe_reply_with, read_checkout_file,
        read_home_listing, read_listing, read_manifest, split_above, stat_checkout_entry, units_source,
    };

    const TICK: u64 = 1_000;

    #[test]
    fn dense_text_runs_keep_empty_and_multibyte_entries() {
        let io = Io::simulated(SimWorld::new(8, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
        let arena = cx.frame().arena();
        let mut texts = CapTexts::new();
        assert_eq!(texts.len(), 0);
        let runs = ["", "café", "", "日", ""];
        for (i, run) in runs.iter().enumerate() {
            assert_eq!(idx(texts.try_push(&arena, run).expect("text")), i);
        }
        assert_eq!(texts.ends.as_slice(), &[0, 5, 5, 8, 8]);
        assert_eq!(texts.bytes.as_slice(), "café日".as_bytes());
        assert!(texts.iter().eq(runs));
        assert_eq!(texts.get(runs.len()), None);
    }

    #[test]
    fn only_a_matching_snapshot_skips_every_source_probe() {
        use crate::source_tree::{ActiveSourceTreeGuard, SourceTree};
        use blaze_git::ObjectKind;
        use blaze_git::pack_write::{PackWriteOpts, write_pack_from_store_planted};
        use blaze_git::storage::{MemStore, ObjectStore, Signature, TreeBuildEntry, encode_commit_into, encode_tree_into};
        let io = Io::simulated(SimWorld::new(8, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
        let frame = cx.frame();
        let root = io.need_fs().expect("fs").root();
        let clock = io.need_clock().expect("clock");
        let follow = Follow { stamps: FromMeta::now(&clock), plant: Plant::None };
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut store = MemStore::new(alloc);
        let path = "main.rs";
        let original = b"fn main() {}";
        let blob = store.write_object(ObjectKind::Blob, original).expect("blob");
        let mut scratch = with alloc = alloc { crate::guarded::Scratch::new() };
        let entries = [TreeBuildEntry { mode: 0o100644, name: path.as_bytes(), oid: blob }];
        with alloc = alloc { encode_tree_into(&entries, &mut scratch) }.expect("tree");
        let oid = store.write_object(ObjectKind::Tree, scratch.as_slice()).expect("root");
        let author = Signature { name: "Blaze", email: "blaze@ix.dev", timestamp: 1, tz: "+0000" };
        with alloc = alloc { encode_commit_into(oid, &[], author, author, "demo", &mut scratch); }
        let sha = store.write_object(ObjectKind::Commit, scratch.as_slice()).expect("commit");
        let mut pack = with alloc = alloc { crate::guarded::Scratch::new() };
        write_pack_from_store_planted(&store, &[sha, oid, blob], PackWriteOpts::FAST, alloc, &mut pack, blaze_own::planted::NoPlant).expect("pack");
        let imported = SourceTree::open_or_import_remote_pack(sha, pack.as_slice(), heap).expect("import");
        let record = imported.encode_verified().expect("encode verified tree");
        let tree = std::sync::Arc::new(SourceTree::open_verified(sha, &record, heap).expect("verify"));
        let guard = ActiveSourceTreeGuard::enter(Some(tree.clone()));
        let mut rows = Rows::new_in(frame);
        rows.push(LeafKind::Slot, 0, path, None, ContentId::of(FILE_DOMAIN, original));
        rows.push(LeafKind::Slot, MODULE | ABSENT, "src/missing.rs", None, ContentId([0; 32]));
        let bytes = Leaves::bytes_in(&rows, frame).expect("seal");
        let (last, _) = Leaves::of(&bytes).expect("open");
        let journal = crate::journal_sweep::Taken::direct_sweep(&clock, frame);
        let marked = journal.marked(&last, frame).expect("marks");
        assert_eq!(marked.as_slice(), &[false, false]);
        let Err(error) = follow.follow_marked(&cx, &root, None, &last, Some(&[false]), frame) else {
            panic!("accepted invalid marks");
        };
        assert!(matches!(&error, CliError::Text { .. }));
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        let before = tree.stats_snapshot();
        let (warm, count) = follow.follow_marked(&cx, &root, None, &last, None, frame).expect("warm");
        assert_eq!((count, warm.looks.asked), (0, 0));
        assert_eq!(tree.stats_snapshot(), before, "even in-memory per-file probes were skipped");

        let mut damaged = bytes.to_vec();
        *damaged.last_mut().expect("marker") ^= 1;
        for raw in [&bytes[..bytes.len() - SNAPSHOT_BYTES], &bytes[..bytes.len() - 1], damaged.as_slice()] {
            let (unproved, _) = Leaves::of(raw).expect("intact rows");
            let (_, count) = follow.follow_marked(&cx, &root, None, &unproved, None, frame).expect("verify");
            assert_eq!(count, 2);
        }
        assert!(tree.stats_snapshot().stat_calls_avoided > before.stat_calls_avoided);
        tree.apply_workspace_edit(path, b"fn main(){ }", None).expect("edit");
        let Err(error) = follow.follow_marked(&cx, &root, None, &last, Some(marked.as_slice()), frame) else {
            panic!("accepted invalid marks");
        };
        assert!(matches!(&error, CliError::Text { .. }));
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        let dirty = journal.marked(&last, frame).expect("updated marks");
        assert_eq!(dirty.as_slice(), &[true, true]);
        let (edited, count) = follow.follow_marked(&cx, &root, None, &last, Some(dirty.as_slice()), frame).expect("changed");
        assert_eq!(count, 2);
        assert!(edited.changed(0));
        let stale = Leaves::bytes_in(&rows, frame).expect("reseal");
        let (unproven, _) = Leaves::of(&stale).expect("stale rows");
        assert!(unproven.has_snapshot());
        assert!(!unproven.matches_tree(&tree));

        drop(guard);
        let (disk, count) = follow.follow_marked(&cx, &root, None, &last, None, frame).expect("disk");
        assert_eq!(count, 2);
        assert!(disk.changed(0), "an empty disk checkout cannot inherit a snapshot");
    }

    #[test]
    fn macro_folder_changes_reach_nested_owners_but_not_similar_prefixes() {
        use crate::source_tree::{ActiveSourceTreeGuard, SourceTree};
        use blaze_build_script::served::InPackage;
        let io = Io::simulated(SimWorld::new(10, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
        let frame = cx.frame();
        let root = io.need_fs().expect("fs").root();
        let tree = std::sync::Arc::new(SourceTree::new_virtual(blaze_own::testing::heap()));
        let _guard = ActiveSourceTreeGuard::enter(Some(tree.clone()));
        for path in ["a/b/data", "a-other/data"] {
            tree.apply_workspace_edit(path, b"old", None).expect("populate");
        }
        let follow = Follow { stamps: FromMeta { swept_at_ns: u64::MAX }, plant: Plant::None };
        let mut rows = Rows::new_in(frame);
        for dir in ["a", "a-other", "a/b"] {
            rows.push(LeafKind::MacroFiles, 0, dir, None, ContentId([1; 32]));
            let (flags, stamp, id) = crate::macro_files::folder_now(
                &cx, &root, &follow.stamps, Plant::None, dir, InPackage::Root, None, frame,
            ).expect("folder");
            rows.push(LeafKind::MacroFolder, flags, dir, stamp, id);
        }
        let listing = blaze_proc_macro::script_sandbox::listing_answer([(b"data".as_slice(), false)]);
        rows.push(LeafKind::ScriptListing, 0, "a/b", None, listing);
        let bytes = Leaves::bytes_in(&rows, frame).expect("seal");
        let (last, _) = Leaves::of(&bytes).expect("open");
        let clean = follow.follow(&cx, &root, None, &last, frame).expect("virtual listing");
        assert!(!clean.changed(last.len() - 1));
        tree.apply_workspace_edit("a/b/new", b"new", None).expect("add");
        let edited = follow.follow(&cx, &root, None, &last, frame).expect("follow");
        assert!(edited.changed(last.len() - 1));
        for i in 0..3 {
            assert_eq!(edited.changed(i), last.path(i) != "a-other");
            assert_eq!(!edited.changed(i), crate::macro_files::proven(&edited.now, &edited.was, last.path(i)));
        }
    }

    #[test]
    fn mutable_same_tick_edits_with_identical_stamps_are_rehashed() {
        let io = Io::simulated(SimWorld::new(9, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
        let root = io.need_fs().expect("fs").root();
        let frame = cx.frame();
        let path = "main.rs";
        let model = Model { now: Cell::new(2 * TICK), mtimes: RefCell::new(StdMap::from([(path.to_string(), TICK)])) };
        let stamp = Stamp { len: 1, mtime_ns: TICK, ctime_ns: TICK, ino: 7, dev: 1 };
        let mut rows = Rows::new_in(frame);
        rows.push(LeafKind::Slot, 0, path, Some(stamp), ContentId::of(FILE_DOMAIN, b"a"));
        let follow = Follow { stamps: &model, plant: Plant::None };
        for text in [b"b", b"c"] {
            root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text), Durable::No).expect("write");
            let bytes = Leaves::bytes_in(&rows, frame).expect("seal");
            let (last, _) = Leaves::of(&bytes).expect("open");
            let (edited, count) = follow.follow_marked(&cx, &root, None, &last, None, frame).expect("disk sweep");
            assert_eq!(count, 1);
            assert!(edited.changed(0));
            assert_eq!(edited.now.rows[0].id, ContentId::of(FILE_DOMAIN, text));
            assert_eq!(edited.now.rows[0].stamp, None);
            rows = edited.now;
        }
    }

    /// Files the build reads, and files nothing reads (one inside the listed `src`).
    const READ: [&str; 3] = ["Cargo.toml", "src/main.rs", "src/a.rs"];
    const UNREAD: [&str; 4] = ["notes.txt", ".venv/bin/node", "target/debug/x", "src/notes.md"];
    /// Probed absent: the second half of `mod a;`, and a manifest the layout asked for.
    const PROBED: [&str; 2] = ["src/a/mod.rs", "m/Cargo.toml"];

    struct Model {
        now: Cell<u64>,
        mtimes: RefCell<StdMap<String, u64>>,
    }

    impl Stamps for &Model {
        fn stamp(&self, path: &str, meta: &Meta) -> Option<Stamp> {
            let mtime_ns = match meta.dir {
                // A directory's time is its newest entry's (its own entries' last change).
                true => {
                    let prefix = std::format!("{path}/");
                    self.mtimes.borrow().iter().filter(|(p, _)| p.starts_with(&prefix)).map(|(_, t)| *t).max()?
                }
                false => *self.mtimes.borrow().get(path)?,
            };
            Some(Stamp { len: meta.len, mtime_ns, ctime_ns: mtime_ns, ino: 7, dev: 1 })
        }

        fn swept_at_ns(&self) -> u64 {
            self.now.get()
        }

        fn granularity_ns(&self) -> u64 {
            TICK
        }
    }

    fn harness<E: core::fmt::Display>(what: &str) -> impl Fn(E) -> Broke + '_ {
        move |error| Broke::Harness(format!("{what}: {error}"))
    }

    fn rounds(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let io = Io::simulated(SimWorld::new(tape.next_u64("sim seed"), Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).map_err(harness("a root context"))?;
        let fs = io.need_fs().map_err(harness("the file system"))?;
        let root = fs.open_dir(&cx, &Path::new("data").map_err(harness("a path"))?).map_err(harness("open"))?;
        let model = Model { now: Cell::new(10 * TICK), mtimes: RefCell::new(StdMap::new()) };
        let content: RefCell<StdMap<&str, std::vec::Vec<u8>>> = RefCell::new(StdMap::new());
        let write = |path: &'static str, bytes: &[u8]| -> Result<(), Broke> {
            let at = Path::new(path).map_err(harness("a path"))?;
            root.publish(&cx, &at, Content::bytes(bytes), Durable::No).map_err(harness("a write"))?;
            let now = model.now.get();
            model.mtimes.borrow_mut().insert(path.to_string(), now - now % TICK);
            content.borrow_mut().insert(path, bytes.to_vec());
            Ok(())
        };
        for path in READ.iter().chain(UNREAD.iter()) {
            write(path, &tape.bytes(1..=16, "a file's content"))?;
        }
        // The first answer's reads, as the cli makes them: the layout's, then the walk's opens.
        let frame = cx.frame();
        let mut first = Rows::new_in(frame);
        let mut text = Bytes::new_in(frame, "a manifest");
        read_manifest(&cx, &root, &&model, "Cargo.toml", &mut first, &mut text).map_err(harness("a manifest"))?;
        read_manifest(&cx, &root, &&model, "m/Cargo.toml", &mut first, &mut text).map_err(harness("a manifest"))?;
        read_listing(&cx, &root, &&model, "src", &mut first, frame).map_err(harness("a listing"))?;
        for (slot, module) in [("src/main.rs", false), ("src/a.rs", true)] {
            let probed = probe_slot(&cx, &root, &&model, slot, module, frame).map_err(CliError::from).map_err(harness("an open"))?;
            opened(slot, probed, &mut first);
        }
        let table: RefCell<std::vec::Vec<u8>> = RefCell::new(Leaves::bytes_in(&first, frame).map_err(harness("the table"))?.to_vec());
        // Today's id of a row, from the content model: the oracle.
        let expected = |kind: LeafKind, path: &str| -> (u8, ContentId) {
            let content = content.borrow();
            let id = |p: &str| content.get(p).map(|bytes| ContentId::of(FILE_DOMAIN, bytes));
            match kind {
                LeafKind::Slot if path == "src/a.rs" => match (id("src/a.rs"), id("src/a/mod.rs")) {
                    (Some(a), None) => (0, a),
                    (None, Some(b)) => (AT_MOD_RS, b),
                    (Some(_), Some(_)) => (BOTH, ContentId::of(BOTH_DOMAIN, b"src/a.rs")),
                    (None, None) => (ABSENT, ContentId([0; 32])),
                },
                LeafKind::Slot | LeafKind::Manifest => id(path).map_or((ABSENT, ContentId([0; 32])), |id| (0, id)),
                LeafKind::Listing => {
                    let mut names: std::vec::Vec<(&str, bool)> = std::vec::Vec::new();
                    for p in content.keys().filter_map(|p| p.strip_prefix("src/")) {
                        let (first, is_dir) = p.split_once('/').map_or((p, false), |(f, _)| (f, true));
                        let wanted = if is_dir { first == "bin" } else { first == "lib.rs" || first == "main.rs" };
                        if wanted && names.last().map(|l| l.0) != Some(first) {
                            names.push((first, is_dir));
                        }
                    }
                    listing_id(Some(names.into_iter()))
                }
                // No home is given to this sweep: a home row is absent.
                LeafKind::HomeListing => (ABSENT, ContentId([0; 32])),
                // No member proc-macro crate in this sweep's workspace: no such row is made.
                LeafKind::MacroFiles | LeafKind::MacroFile | LeafKind::MacroFolder => (ABSENT, ContentId([0; 32])),
                // No build script in this sweep's workspace: no such row is made.
                LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat | LeafKind::ScriptGit | LeafKind::DepProbes => (ABSENT, ContentId([0; 32])),
            }
        };
        let sweep = |round: &str| -> Result<(std::vec::Vec<(LeafKind, String)>, u64), Broke> {
            let frame = cx.frame();
            let kept = table.borrow().clone();
            let (last, _) = Leaves::of(&kept).map_err(harness("the leaf table"))?;
            let reads = || io.disk().map(|disk| disk.read).ok_or(Broke::Harness("the world is not simulated".to_string()));
            let before = reads()?;
            let followed = Follow { stamps: &model, plant }.follow(&cx, &root, None, &last, frame).map_err(harness("the sweep"))?;
            let read = reads()? - before;
            let mut changed = std::vec::Vec::new();
            for (i, leaf) in followed.now.rows.iter().enumerate() {
                let path = followed.now.path(leaf);
                let want = expected(leaf.kind, path);
                if leaf.state().1 != want.1 || leaf.flags & (AT_MOD_RS | ABSENT | BOTH) != want.0 {
                    return Err(Broke::Oracle(format!("{round}: {path} swept with a stale digest (flags {:x}, want {:x})", leaf.flags, want.0)));
                }
                if followed.changed(i) {
                    changed.push((leaf.kind, path.to_string()));
                }
            }
            let moved = changed.iter().any(|(kind, _)| *kind != LeafKind::Slot);
            if moved != followed.layout_moved {
                return Err(Broke::Oracle(format!("{round}: layout moved {} with {changed:?} changed", followed.layout_moved)));
            }
            *table.borrow_mut() = Leaves::bytes_in(&followed.now, frame).map_err(harness("the table's write"))?.to_vec();
            Ok((changed, read))
        };
        sweep("the first repeat")?;
        for _ in 0..1 + tape.index(3, "rounds") {
            let step = [0, TICK / 2, 3 * TICK][tape.index(3, "the clock's step")];
            model.now.set(model.now.get() + step);
            match tape.index(3, "what the round touches") {
                // Files nothing reads: no row moves.
                0 => {
                    for path in UNREAD {
                        if tape.bool("write this unread file") {
                            write(path, &tape.bytes(1..=16, "its content"))?;
                        }
                    }
                    let settle = 3 * TICK;
                    model.now.set(model.now.get() + settle);
                    let (changed, _) = sweep("a round of unread files")?;
                    if !changed.is_empty() {
                        return Err(Broke::Oracle(format!("unread files changed {changed:?}")));
                    }
                    model.now.set(model.now.get() + settle);
                    let (_, read) = sweep("the settled repeat")?;
                    if read != 0 {
                        return Err(Broke::Oracle(format!("a settled repeat after unread files read {read} bytes")));
                    }
                }
                // A file at a probed-absent path: exactly its prober's row moves.
                1 => {
                    let k = tape.index(PROBED.len(), "which probed path");
                    let path = PROBED[k];
                    if content.borrow().contains_key(path) {
                        continue;
                    }
                    write(path, &tape.bytes(1..=16, "its content"))?;
                    let (changed, _) = sweep("a probed path created")?;
                    let prober = [(LeafKind::Slot, "src/a.rs"), (LeafKind::Manifest, "m/Cargo.toml")][k];
                    if changed != [(prober.0, prober.1.to_string())] {
                        return Err(Broke::Oracle(format!("{path} created, and {changed:?} changed, not its prober {prober:?}")));
                    }
                }
                // The read files edited at their length.
                _ => {
                    for path in READ {
                        if tape.bool("edit this file") {
                            let len = content.borrow()[path].len();
                            let mut bytes = tape.bytes(len..=len, "its new content");
                            bytes.resize(len, 0);
                            write(path, &bytes)?;
                        }
                    }
                    sweep("an edit round")?;
                }
            }
        }
        Ok(())
    }

    /// The invariant: the sweep checks every file, manifest, absent probe, and directory listing recorded in the leaf table without trusting racy timestamps.
    #[test]
    fn the_sweep_follows_what_was_read_and_nothing_else() {
        check(Config::cases(300), |tape| rounds(tape, Plant::None));
    }

    #[test]
    fn the_oracle_catches_a_racy_stamp_trusted() {
        control(Config::cases(2000), Plant::None, Plant::RacyTrusted, "stale digest", rounds);
    }

    #[test]
    fn the_oracle_catches_a_forgotten_absent_probe() {
        control(Config::cases(2000), Plant::None, Plant::AbsentForgotten, "stale digest", rounds);
    }

    /// An old home's leaf table (form BCL3) is reported and read as empty; a torn table of this
    /// form is refused by name; a table round-trips its rows.
    #[test]
    fn an_older_table_is_rebuilt_a_torn_one_refused_and_a_table_round_trips() {
        let io = Io::simulated(SimWorld::new(5, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let mut old = b"BCL3".to_vec();
        old.extend_from_slice(&3u32.to_le_bytes());
        let (leaves, older) = Leaves::of(&old).expect("an older form is not an error");
        assert_eq!((older.map(|it| it.found), leaves.len()), (Some(*b"BCL3"), 0));
        let mut rows = Rows::new_in(frame);
        let stamp = Stamp { len: 1, mtime_ns: 2, ctime_ns: 3, ino: 4, dev: 5 };
        rows.push(LeafKind::Listing, 0, "src", None, ContentId([3; 32]));
        rows.push(LeafKind::Slot, MODULE | AT_MOD_RS, "src/a.rs", Some(stamp), ContentId([1; 32]));
        rows.push(LeafKind::Manifest, ABSENT, "m/Cargo.toml", None, ContentId([0; 32]));
        rows.push(LeafKind::Slot, MODULE, "src/a.rs", Some(stamp), ContentId([2; 32]));
        let bytes = Leaves::bytes_in(&rows, frame).expect("written");
        let mut prior = bytes.to_vec();
        prior[..4].copy_from_slice(b"BCL7");
        assert!(Leaves::of(&prior).expect("previous format").1.is_some());
        let mut malformed = bytes.to_vec();
        malformed[12..16].copy_from_slice(&257u32.to_le_bytes());
        let Err(error) = Leaves::of(&malformed) else { panic!("accepted malformed leaves") };
        assert!(matches!(&error, CliError::Leaves(WireError { at: 12, .. })));
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        let (leaves, older) = Leaves::of(&bytes).expect("read back");
        assert!(older.is_none());
        for (offset, value) in [(1, DIRECT_PATH), (2, 1), (3, 1)] {
            let mut bad = bytes.to_vec();
            bad[leaves.row_at + offset] = value;
            let Err(error) = Leaves::of(&bad) else { panic!("accepted invalid leaves") };
            assert!(matches!(&error, CliError::Leaves(_)));
            bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        }
        let read: std::vec::Vec<(LeafKind, &str, u8, ContentId)> =
            (0..leaves.len()).map(|k| (leaves.row(k).kind, leaves.path(k), leaves.row(k).flags, leaves.row(k).id)).collect();
        assert_eq!(read, [
            (LeafKind::Slot, "src/a.rs", MODULE, ContentId([2; 32])),
            (LeafKind::Manifest, "m/Cargo.toml", ABSENT, ContentId([0; 32])),
            (LeafKind::Listing, "src", 0, ContentId([3; 32])),
        ], "sorted by kind and path, a path's newest row kept");
        assert_eq!(leaves.row(0).stamp, Some(stamp));
        let mut torn = LEAVES_MAGIC.to_vec();
        torn.extend_from_slice(&9u32.to_le_bytes());
        torn.extend_from_slice(b"a.r");
        match Leaves::of(&torn) {
            Err(CliError::Leaves(WireError { what: "leaf table", .. })) => {}
            Err(other) => panic!("a malformed table of this form is refused as a leaf table, not: {other}"),
            Ok(_) => panic!("a malformed table of this form is refused"),
        }
    }

    /// A stamp with no inode is none: such a file system's stamps prove nothing.
    #[test]
    fn a_stamp_with_no_inode_is_none() {
        let stamps = FromMeta { swept_at_ns: 0 };
        let stamp = bstd::fs::Stamp { len: 3, modified_ns: 1, changed_ns: 1, ino: 9, dev: 1 };
        let meta = Meta { len: 3, dir: false, stamp };
        assert!(stamps.stamp("src/main.rs", &meta).is_some());
        let none = Meta { stamp: bstd::fs::Stamp { ino: 0, ..stamp }, ..meta };
        assert_eq!(stamps.stamp("src/main.rs", &none), None);
    }

    /// The home a first command writes is not in the root's listing: the listing a cold run read
    /// is the next run's, and the layout stands (the certificate missed after each cold run).
    /// Its control: another directory made at the root moves the listing.
    #[test]
    fn the_home_a_command_writes_does_not_move_the_root_listing() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        let write = |path: &str| {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(b"x"), Durable::No).expect("write");
        };
        let id = || {
            let listing = list_dir(&cx, &root, "", frame).expect("listed");
            listing_id(listing.as_ref().map(|listing| listing.entries())).1
        };
        write("Cargo.toml");
        write("crates/a/Cargo.toml");
        let before = id();
        write(blaze_paths::checkout::LAST);
        assert_eq!(id(), before, "the home moved the root's listing");
        write("crates2/b/Cargo.toml");
        assert_ne!(id(), before, "control: a new directory at the root moves its listing");
    }

    /// Two checkouts of one tree, a clone (`.git` a directory) where cargo has run (`target/`)
    /// and a worktree (`.git` a file), give the layout the same root listing, so the same units'
    /// source: the worktree's first check lays out nothing. Its controls: a `src/` or a member
    /// folder made at the root, and a manifest read, move the source. Without the filter the
    /// first assertion fails: the clone's listing holds `.git` and `target` as directories.
    #[test]
    fn git_and_cargo_entries_leave_the_units_source_equal() {
        let io = Io::simulated(SimWorld::new(4, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let fs = io.need_fs().expect("files");
        let stamps = FromMeta { swept_at_ns: 0 };
        let open = |at: &str| fs.open_dir(&cx, &Path::new(at).expect("a path")).expect("open");
        let put = |dir: &Dir<ReadWrite>, path: &str| {
            dir.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(b"x"), Durable::No).expect("write");
        };
        let source = |dir: &Dir<ReadWrite>, manifests: &[&str]| {
            let mut rows = Rows::new_in(frame);
            let mut text = Bytes::new_in(frame, "a manifest");
            for manifest in manifests {
                read_manifest(&cx, dir, &stamps, manifest, &mut rows, &mut text).expect("the manifest");
            }
            read_listing(&cx, dir, &stamps, "", &mut rows, frame).expect("the root's listing");
            units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame)
        };
        let (clone, worktree) = (open("clone"), open("worktree"));
        for dir in [&clone, &worktree] {
            put(dir, "Cargo.toml");
            put(dir, "crates/a/Cargo.toml");
        }
        put(&clone, ".git/HEAD");
        put(&clone, "target/debug/.cargo-lock");
        put(&worktree, ".git");
        let base = source(&worktree, &["Cargo.toml"]);
        // cargo's `target/` is the one holding its tag; without it, it is a package's folder.
        assert_ne!(source(&clone, &["Cargo.toml"]), base, "control: an untagged `target/` is listed");
        clone.publish(&cx, &Path::new(TARGET_TAG).expect("a path"), Content::bytes(b"Signature: 8a477f597d28d172789f06886806bc55\n# cargo\n"), Durable::No).expect("the tag");
        assert_eq!(source(&clone, &["Cargo.toml"]), base, "a clone's `.git` folder and cargo's `target/` moved the units' source");
        clone.publish(&cx, &Path::new(TARGET_TAG).expect("a path"), Content::bytes(b"Signature: not cargo's\n"), Durable::No).expect("the tag");
        assert_ne!(source(&clone, &["Cargo.toml"]), base, "control: a tag without the signature lists `target/` again");
        clone.publish(&cx, &Path::new(TARGET_TAG).expect("a path"), Content::bytes(b"Signature: 8a477f597d28d172789f06886806bc55\n"), Durable::No).expect("the tag");
        assert_ne!(source(&worktree, &["Cargo.toml", "crates/b/Cargo.toml"]), base, "control: a manifest probed absent is in the source");
        put(&worktree, "src/main.rs");
        let with_src = source(&worktree, &["Cargo.toml"]);
        assert_ne!(with_src, base, "control: a `src/` made at the root moves the source");
        put(&worktree, "crates2/b/Cargo.toml");
        assert_ne!(source(&worktree, &["Cargo.toml"]), with_src, "control: a member folder made at the root moves the source");
    }

    /// The proc-macro module store's listing under the home is a fact the answer reads: the
    /// sweep follows its `HomeListing` row, so a module renamed into the store moves the layout
    /// and the units' source (the certificate, the graph's source, each `MacroModule` part's
    /// key), and a sweep with the store unchanged moves neither: a lookup that found no module
    /// is then a filed failure, never asked again before the store moves (macros.rs). Expected:
    /// passes. Without the row (`read_home_listing` not called, the sweep blind to the home),
    /// the second assertion fails: "a module put in the store moved nothing".
    #[test]
    fn a_module_put_in_the_home_store_moves_the_units_source_and_nothing_else_does() {
        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let fs = io.need_fs().expect("files");
        let root = fs.open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        let home = fs.open_dir(&cx, &Path::new("home/.blaze").expect("a path")).expect("open");
        let tree = std::sync::Arc::new(crate::source_tree::SourceTree::new_virtual(blaze_own::testing::heap()));
        let _guard = crate::source_tree::ActiveSourceTreeGuard::enter(Some(tree));
        let put = |dir: &Dir<ReadWrite>, path: &str| {
            dir.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(b"x"), Durable::No).expect("write");
        };
        put(&root, "Cargo.toml");
        put(&home, "proc-macro/modules/aaaa/wasm-sha256");
        let model = Model { now: Cell::new(10 * TICK), mtimes: RefCell::new(StdMap::new()) };
        let mut rows = Rows::new_in(frame);
        read_home_listing(&cx, Some(&home), &&model, crate::macros::MODULE_LISTING, &mut rows, frame).expect("the home's listing");
        let source = |rows: &Rows<'_>| units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
        let table = Leaves::bytes_in(&rows, frame).expect("a table");
        let (last, _) = Leaves::of(&table).expect("the table reads");
        let follow = || Follow { stamps: &model, plant: Plant::None }.follow(&cx, &root, Some(&home), &last, frame).expect("the sweep");
        let same = follow();
        assert!(!same.layout_moved && source(&same.now) == source(&rows), "an unchanged store moved the layout");
        put(&home, "proc-macro/modules/bbbb/wasm-sha256");
        let moved = follow();
        assert!(moved.layout_moved && source(&moved.now) != source(&rows), "a module put in the store moved nothing");
    }

    /// A member's `examples/mm.rs` (and `tests/`, `benches/` files) reaches the layout: without
    /// it a written `[[example]] name = "mm"` with no `path` is refused "no file
    /// `examples/mm.rs`" though the file is there (DRIVER runner 11's repro, 2026-11-16).
    #[test]
    fn target_folders_list_their_rust_files() {
        for folder in ["tests", "examples", "benches"] {
            assert!(super::wanted(folder, "mm.rs", false, false), "{folder}/mm.rs is not listed");
            assert!(!super::wanted(folder, "notes.txt", false, false), "control: {folder}/notes.txt is listed");
        }
        assert!(!super::wanted("m", "mm.rs", false, false), "control: a package folder lists only lib.rs, main.rs and build.rs");
        // A member's build script is found by its file (layout `RawBuild::Auto`); the root
        // package's folder too.
        assert!(super::wanted("app", "build.rs", false, false), "a member's build.rs is not listed");
        assert!(super::wanted("", "build.rs", false, false), "the root package's build.rs is not listed");
        // The root's `target`: cargo's only with its tag; `.blaze` and `.git` never listed.
        assert!(super::wanted("", "target", true, false) && !super::wanted("", "target", true, true), "a `target` is listed exactly when untagged");
        assert!(!super::wanted("", ".blaze", true, false) && !super::wanted("", ".git", true, false));
        assert!(super::wanted("crates", "target", true, true), "control: only the root's `target` can be cargo's");
    }

    /// Rule 23 selective invalidation in `sweep.rs`: each `cc-probe\n<64-hex>` reply row is
    /// validated through the `.blaze` home capability against `v2/build-script/records/c-probe/<hex>`.
    /// Changing one cached probe record moves ONLY that probe's row, leaving unrelated probes' rows
    /// unchanged.
    #[test]
    fn sweep_c_probe_reply_validates_selectively_through_home_dir() {
        use blaze_build_script::c_tasks_probe::{ProbeAnswer, ProbeKey, canonical_reply_digest, encode_answer};
        use blaze_build_script::facts::cc_probe_subject;
        use blaze_build_script::guarded::GuardedString;

        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        let fs = io.need_fs().expect("files");
        let root = fs.open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        let home = fs.open_dir(&cx, &Path::new("home/.blaze").expect("a path")).expect("open");
        let dir_store = blaze_proc_macro::record::DirStore::build_scripts(io.spawner(), None, &home);

        let key_a = ProbeKey(ContentId([0x11; 32]));
        let key_b = ProbeKey(ContentId([0x22; 32]));
        let ans_a = ProbeAnswer { code: 0, stdout: GuardedString::new_in(alloc), stderr: GuardedString::new_in(alloc) };
        let ans_b = ProbeAnswer { code: 0, stdout: GuardedString::from_str_in("ok", alloc), stderr: GuardedString::new_in(alloc) };
        let mut enc_a = with alloc = alloc { crate::guarded::Scratch::new() };
        with alloc = alloc { encode_answer(&ans_a, &mut enc_a); }
        let mut enc_b = with alloc = alloc { crate::guarded::Scratch::new() };
        with alloc = alloc { encode_answer(&ans_b, &mut enc_b); }
        blaze_proc_macro::probe_clang::CProbeStore::put(&dir_store, &key_a, enc_a.as_slice()).expect("put A");
        blaze_proc_macro::probe_clang::CProbeStore::put(&dir_store, &key_b, enc_b.as_slice()).expect("put B");

        let active_answerer = blaze_proc_macro::probe_clang::default_answerer_strategy_id();
        let active_pin = blaze_proc_macro::probe_clang::active_clang_pin(crate::graph::TRIPLE).unwrap_or([0x55u8; 32]);
        let active_sdk = blaze_build_script::facts::sdk_id_digest("");
        let stale_sdk = blaze_build_script::facts::sdk_id_digest("macos-sdk-14.5");
        let subj_a = with alloc = alloc { cc_probe_subject(&active_answerer, &active_pin, &active_sdk, &key_a) };
        let subj_b = with alloc = alloc { cc_probe_subject(&active_answerer, &active_pin, &active_sdk, &key_b) };
        let stale_pin = [0x99u8; 32];
        let subj_stale = with alloc = alloc { cc_probe_subject(&active_answerer, &stale_pin, &active_sdk, &key_b) };
        let subj_stale_sdk = with alloc = alloc { cc_probe_subject(&active_answerer, &active_pin, &stale_sdk, &key_b) };
        let key_a_hex = subj_a.as_str().rsplit('\n').next().unwrap();
        let key_b_hex = subj_b.as_str().rsplit('\n').next().unwrap();
        let dig_a = canonical_reply_digest(&ans_a);
        let dig_b = canonical_reply_digest(&ans_b);

        // Direct validation (runs on every platform, including hosts without a clang.json pin).
        let parsed_a = blaze_build_script::facts::parse_cc_probe_subject(subj_a.as_str()).unwrap();
        let parsed_b = blaze_build_script::facts::parse_cc_probe_subject(subj_b.as_str()).unwrap();
        let parsed_stale = blaze_build_script::facts::parse_cc_probe_subject(subj_stale.as_str()).unwrap();
        let parsed_stale_sdk = blaze_build_script::facts::parse_cc_probe_subject(subj_stale_sdk.as_str()).unwrap();
        assert_eq!(read_c_probe_reply_with(Some((&cx, &home)), parsed_a, key_a_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(), dig_a);
        assert_eq!(read_c_probe_reply_with(Some((&cx, &home)), parsed_b, key_b_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(), dig_b);
        assert_eq!(
            read_c_probe_reply_with(Some((&cx, &home)), parsed_stale, key_b_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(),
            crate::engine_script_reads::NONE,
            "stale clang pin must invalidate"
        );
        assert_eq!(
            read_c_probe_reply_with(Some((&cx, &home)), parsed_stale_sdk, key_b_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(),
            crate::engine_script_reads::NONE,
            "stale SDK identity must invalidate"
        );

        let path_a = std::format!("{REPLY_FILES}{}", subj_a.as_str());
        let path_b = std::format!("{REPLY_FILES}{}", subj_b.as_str());
        let path_stale = std::format!("{REPLY_FILES}{}", subj_stale.as_str());
        let mut rows = Rows::new_in(frame);
        rows.push(LeafKind::ScriptFile, 0, &path_a, None, dig_a);
        rows.push(LeafKind::ScriptFile, 0, &path_b, None, dig_b);
        rows.push(LeafKind::ScriptFile, 0, &path_stale, None, dig_b);
        let table = Leaves::bytes_in(&rows, frame).expect("table");
        let (last, _) = Leaves::of(&table).expect("leaves");
        let model = Model { now: Cell::new(10 * TICK), mtimes: RefCell::new(StdMap::new()) };

        if blaze_proc_macro::probe_clang::active_clang_pin(crate::graph::TRIPLE).is_some() {
            let followed = Follow { stamps: &model, plant: Plant::None }.follow(&cx, &root, Some(&home), &last, frame).expect("follow 1");
            let id_of = |p: &str| followed.now.rows.iter().find(|r| followed.now.path(r) == p).expect("row").id;
            assert_eq!(id_of(&path_a), dig_a, "probe A stands");
            assert_eq!(id_of(&path_b), dig_b, "probe B stands");
            assert_eq!(id_of(&path_stale), crate::engine_script_reads::NONE, "stale clang pin must invalidate");

            // SDK resolution errors must propagate through sweep rather than substituting the
            // empty SDK digest and falsely accepting stale no-SDK probe records.
            let failing_sdk = || Err(CliError::Text { what: "simulated SDK resolution I/O failure" });
            // Matched by variant: the closure's error comes back through `?` unchanged.
            let follow = Follow { stamps: &model, plant: Plant::None };
            match follow.follow_served_with_sdk(&cx, &root, Some(&home), None, &last, None, None, Some(&failing_sdk), None, frame) {
                Err(CliError::Text { what: "simulated SDK resolution I/O failure" }) => {}
                Err(other) => panic!("unexpected SDK sweep error: {other}"),
                Ok(_) => panic!("SDK resolution failure must propagate during c-probe sweep"),
            }
        }

        // Replace ONLY probe A's sealed file with a different answer; probe B stays valid.
        let ans_a2 = ProbeAnswer { code: 1, stdout: GuardedString::new_in(alloc), stderr: GuardedString::from_str_in("bad flag", alloc) };
        let mut enc_a2 = with alloc = alloc { crate::guarded::Scratch::new() };
        with alloc = alloc { encode_answer(&ans_a2, &mut enc_a2); }
        let mut sealed = std::vec::Vec::with_capacity(enc_a2.len() + 32);
        sealed.extend_from_slice(enc_a2.as_slice());
        sealed.extend_from_slice(&ContentId::of("blaze expansion record seal 1", enc_a2.as_slice()).0);
        let rel_a = std::format!("build-script/records/c-probe/{key_a_hex}");
        home.publish(&cx, &Path::new(&rel_a).expect("rel_a"), Content::bytes(&sealed), Durable::No).expect("overwrite A");

        assert_eq!(
            read_c_probe_reply_with(Some((&cx, &home)), parsed_a, key_a_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(),
            canonical_reply_digest(&ans_a2),
            "probe A reflects new answer"
        );
        assert_eq!(
            read_c_probe_reply_with(Some((&cx, &home)), parsed_b, key_b_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(),
            dig_b,
            "probe B untouched"
        );

        // Oversized corrupted record (> MAX_RECORD_BYTES) is rejected as NONE before allocating in
        // BOTH sweep and primary DirStore::get_c_probe readers.
        let oversized = std::vec![0u8; usize::try_from(blaze_proc_macro::probe_clang::MAX_RECORD_BYTES).expect("record size") + 1];
        home.publish(&cx, &Path::new(&rel_a).expect("rel_a"), Content::bytes(&oversized), Durable::No).expect("oversized A");
        assert_eq!(
            read_c_probe_reply_with(Some((&cx, &home)), parsed_a, key_a_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(),
            crate::engine_script_reads::NONE,
            "oversized c-probe record must return NONE in sweep"
        );
        assert!(
            blaze_proc_macro::probe_clang::CProbeStore::get(&dir_store, &key_a, alloc).unwrap().is_none(),
            "oversized c-probe record must return None in DirStore::get_c_probe"
        );
        // Re-putting a valid answer over the oversized corrupted record succeeds cleanly without
        // invoking the unbounded reader, and subsequent reads return the new answer.
        blaze_proc_macro::probe_clang::CProbeStore::put(&dir_store, &key_a, enc_a2.as_slice())
            .expect("put_c_probe must replace oversized corrupted record");
        assert_eq!(
            blaze_proc_macro::probe_clang::CProbeStore::get(&dir_store, &key_a, alloc).unwrap().as_deref(),
            Some(enc_a2.as_slice()),
            "replaced oversized c-probe record is readable"
        );
        assert_eq!(
            read_c_probe_reply_with(Some((&cx, &home)), parsed_b, key_b_hex, &active_answerer, &active_pin, &active_sdk, alloc).unwrap(),
            dig_b,
            "probe B still untouched"
        );
    }

    #[test]
    fn split_above_and_above_checkout_io_cover_subdir_ancestor_into_start_and_past_top() {
        use bstd::fs::{Content, Durable};
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        assert_eq!(split_above("src/main.rs"), None);
        assert_eq!(split_above("../far/code.rs"), Some((1, "far/code.rs")));
        assert_eq!(split_above("../../far/code.rs"), Some((2, "far/code.rs")));
        assert_eq!(split_above("../.."), None);
        assert_eq!(split_above("../../"), None);
        assert_eq!(split_above("../a/../b.rs"), None);
        assert_eq!(split_above("/etc/passwd"), None);

        let mut world = SimWorld::new(1638, Limits::USUAL);
        world.above = std::vec![
            blaze_core::sim::SimAbove {
                toward: std::sync::Arc::from("ws"),
                files: std::vec![(blaze_core::FileName::new("sibling/a.rs").unwrap(), b"pub fn a() -> u32 { 1 }".to_vec())],
            },
            blaze_core::sim::SimAbove {
                toward: std::sync::Arc::from("parent"),
                files: std::vec![(blaze_core::FileName::new("far/code.rs").unwrap(), b"pub fn far() -> u32 { 42 }".to_vec())],
            },
        ];
        let io = Io::simulated(world);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        root.publish(&cx, &Path::new("sub/ws/src/main.rs").unwrap(), Content::bytes(b"fn main() {}"), Durable::No).unwrap();
        root.publish(&cx, &Path::new("far_under/code.rs").unwrap(), Content::bytes(b"pub fn under() -> u32 { 7 }"), Durable::No).unwrap();

        // 1. Subdir checkout (`sub/ws`): `../../far_under/code.rs` stays under `fs.root()`.
        let sub_ws = fs.open_dir(&cx, &Path::new("sub/ws").unwrap()).unwrap();
        assert!(stat_checkout_entry(&cx, &sub_ws, "../../far_under/code.rs").ok().flatten().is_some());
        let mut buf = Bytes::new_in(cx.frame(), "test");
        assert!(read_checkout_file(&cx, &sub_ws, "../../far_under/code.rs", &mut buf).is_ok());
        assert_eq!(buf.as_slice(), b"pub fn under() -> u32 { 7 }");

        // 2. Root checkout (`fs.root()`): `../../far/code.rs` reads via `fs.ancestor(cx, 2)`.
        assert!(stat_checkout_entry(&cx, &root, "../../far/code.rs").ok().flatten().is_some());
        buf.truncate(0);
        assert!(read_checkout_file(&cx, &root, "../../far/code.rs", &mut buf).is_ok());
        assert_eq!(buf.as_slice(), b"pub fn far() -> u32 { 42 }");

        // 3. `IntoStart` normalization: `../../parent/sibling/a.rs` steps up 2 then down into
        //    `toward` (`"parent"`), resolving cleanly to ancestor 1 `sibling/a.rs`.
        assert!(stat_checkout_entry(&cx, &root, "../../parent/sibling/a.rs").ok().flatten().is_some());
        buf.truncate(0);
        assert!(read_checkout_file(&cx, &root, "../../parent/sibling/a.rs", &mut buf).is_ok());
        assert_eq!(buf.as_slice(), b"pub fn a() -> u32 { 1 }");

        // 4. `PastTop`: climbing above granted top returns absent cleanly (no crash/driver error).
        assert!(stat_checkout_entry(&cx, &root, "../../../../nope.rs").ok().is_some_and(|m| m.is_none()));
        let missing = read_checkout_file(&cx, &root, "../../../../nope.rs", &mut buf);
        assert!(matches!(missing, Err(Unread::Fs(ref e)) if e.kind == FsKind::NotFound));
    }

    /// Causal regression test (Rule 23):
    /// 1. `settled_meta_stamp` stamps settled regular `ReadKind::File` and `ReadKind::Listing`
    ///    reads (and returns `None` for racy/unsettled, kind-mismatched, `NONE`, or `DENIED` reads).
    /// 2. Batched `Follow::follow_served` proves unchanged `DIRECT_PATH` `ScriptFile` and
    ///    `ScriptListing` rows via `Looked::proves` (`looks.proved == 2`) without touching
    ///    `CheckoutSweep::row` (verified causally by giving `Tree::Mem` canary bytes that are NOT
    ///    read while the stamp holds).
    /// 3. When the file's stamp changes, `Looked::proves` rejects it (`looks.proved == 1`),
    ///    `CheckoutSweep::row` re-hashes the new bytes, and `followed.changed` reports the edit.
    #[test]
    fn served_script_file_and_listing_rows_validate_by_batched_stamp_and_rehash_on_edit() {
        use core::time::Duration;
        use crate::engine_script_reads::{CheckoutSweep, DENIED, NONE, NOT_A_FILE, NOT_A_FOLDER, ReadKind, settled_meta_stamp};
        use blaze_proc_macro::script_sandbox::{self, Tree};

        let io = Io::simulated(SimWorld::new(1101, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let root = fs.open_dir(&cx, &Path::new("ws").expect("ws")).expect("open ws");

        let v1_bytes = b"version-one-payload\n";
        let v2_bytes = b"version-two-edited-payload!\n";
        root.publish(&cx, &Path::new("crates/pkg/data.txt").expect("data"), Content::bytes(v1_bytes), Durable::No).expect("write v1");

        // Racy (unsettled) stamp right after write must return `None` (zero TOCTOU).
        let racy_stamps = FromMeta::now(&clock);
        let v1_digest = script_sandbox::file_answer(v1_bytes);
        let dir_digest = script_sandbox::listing_answer([(b"data.txt".as_slice(), false)].into_iter());
        assert_eq!(settled_meta_stamp(&cx, &root, &racy_stamps, Plant::None, ReadKind::File, "crates/pkg/data.txt", v1_digest), None, "racy file must not be stamped");
        assert_eq!(settled_meta_stamp(&cx, &root, &racy_stamps, Plant::None, ReadKind::Listing, "crates/pkg", dir_digest), None, "racy dir must not be stamped");

        // Advance past clock granularity so stamps settle.
        clock.sleep(&cx, Duration::from_millis(50)).expect("tick 1");
        let settled_stamps = FromMeta::now(&clock);
        let file_stamp = settled_meta_stamp(&cx, &root, &settled_stamps, Plant::None, ReadKind::File, "crates/pkg/data.txt", v1_digest)
            .expect("settled regular ScriptFile must receive a Stamp");
        let dir_stamp = settled_meta_stamp(&cx, &root, &settled_stamps, Plant::None, ReadKind::Listing, "crates/pkg", dir_digest)
            .expect("settled ScriptListing dir must receive a Stamp");

        // Kind mismatches, NONE, and DENIED must return `None`.
        assert_eq!(settled_meta_stamp(&cx, &root, &settled_stamps, Plant::None, ReadKind::File, "crates/pkg/data.txt", NOT_A_FILE), None);
        assert_eq!(settled_meta_stamp(&cx, &root, &settled_stamps, Plant::None, ReadKind::Listing, "crates/pkg", NOT_A_FOLDER), None);
        assert_eq!(settled_meta_stamp(&cx, &root, &settled_stamps, Plant::None, ReadKind::File, "crates/pkg/data.txt", NONE), None);
        assert_eq!(settled_meta_stamp(&cx, &root, &settled_stamps, Plant::None, ReadKind::File, "crates/pkg/data.txt", DENIED), None);

        let frame = cx.frame();
        let mut initial = Rows::new_in(frame);
        initial.push(LeafKind::ScriptFile, DIRECT_PATH, "crates/pkg/data.txt", Some(file_stamp), v1_digest);
        initial.push(LeafKind::ScriptListing, DIRECT_PATH, "crates/pkg", Some(dir_stamp), dir_digest);
        let table_bytes = Leaves::bytes_in(&initial, frame).expect("encode leaves");
        let (leaves, _) = Leaves::of(&table_bytes).expect("parse leaves");

        // Causal canary: `Tree::Mem` holds DIFFERENT bytes (`canary`). Because both rows have
        // settled matching stamps, `Looked::proves` must prove both (`looks.proved == 2`) and
        // NEVER invoke `CheckoutSweep::row` (keeping `v1_digest`, not `canary`).
        let canary_tree = Tree::Mem {
            files: std::sync::Arc::new(std::vec![(std::string::String::from("crates/pkg/data.txt"), b"CANARY-MUST-NOT-BE-READ".to_vec())]),
            submodules: std::sync::Arc::from([]),
            git: None,
        };
        let mut canary_sweep = CheckoutSweep::new(canary_tree, blaze_own::testing::heap().alloc(), frame);
        let follow = Follow { stamps: settled_stamps, plant: Plant::None };
        let (unchanged, _) = follow.follow_served(&cx, &root, None, &leaves, None, Some(&mut canary_sweep), frame).expect("follow unchanged");
        assert_eq!(unchanged.looks.proved, 2, "both ScriptFile and ScriptListing must be proved by batched facts_of without re-hashing");
        assert!(!unchanged.changed(0) && !unchanged.changed(1), "unchanged rows must not move");
        assert_eq!(unchanged.now.rows[0].id, v1_digest, "batched stamp proof must skip served-tree re-hash");

        // Now edit `crates/pkg/data.txt` so its stamp moves; `Looked::proves` must reject it and
        // `CheckoutSweep::row` must re-hash the new bytes (`v2_bytes`), while the untouched
        // `ScriptListing` row still validates via `Looked::proves`.
        root.publish(&cx, &Path::new("crates/pkg/data.txt").expect("data"), Content::bytes(v2_bytes), Durable::No).expect("write v2");
        clock.sleep(&cx, Duration::from_millis(50)).expect("tick 2");
        let v2_digest = script_sandbox::file_answer(v2_bytes);
        let edited_tree = Tree::Mem {
            files: std::sync::Arc::new(std::vec![(std::string::String::from("crates/pkg/data.txt"), v2_bytes.to_vec())]),
            submodules: std::sync::Arc::from([]),
            git: None,
        };
        let mut edited_sweep = CheckoutSweep::new(edited_tree, blaze_own::testing::heap().alloc(), frame);
        let follow2 = Follow { stamps: FromMeta::now(&clock), plant: Plant::None };
        let (edited, _) = follow2.follow_served(&cx, &root, None, &leaves, None, Some(&mut edited_sweep), frame).expect("follow edited");
        assert_eq!(edited.looks.proved, 1, "only the untouched ScriptListing proves; edited ScriptFile must miss and re-hash");
        assert!(edited.changed(0), "edited ScriptFile must be marked changed");
        assert_eq!(edited.now.rows[0].id, v2_digest, "edited ScriptFile must re-hash new bytes");
        assert!(edited.now.rows[0].stamp.is_some(), "re-hashed settled ScriptFile must capture new stamp");
        assert!(!edited.changed(1), "untouched ScriptListing must stay unchanged");
    }
}

#[cfg(test)]
#[path = "tests/sweep_looks_tests.rs"]
mod sweep_looks_tests;
