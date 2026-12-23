//! `ShelfClang`: the C compiler strategy of blaze-build-script `c_tasks` (rule 78; c.md D174,
//! design A) that runs the shelf's pinned clang (`<shelf>/bin/clang-23`, tools/pins/clang.json) on
//! ONE object of a script's recorded requests, confined by bstd's hermetic run at
//! `Level::Inputs` (D177: the one way blaze runs a program confined) with the grant a native
//! build script gets (native_script.rs `run_script`), narrowed to one compile:
//!
//! - the program: `bin/clang-23` of the shelf, run with `-fintegrated-cc1 -c` and
//!   `--no-default-config`, so it starts no helper (no `helpers`: it may exec nothing) and reads
//!   no `clang.cfg`; the driver keeps a job in its own process only when it has one, so a `.S`
//!   on Linux (preprocess, then assemble) is issued as two runs of one job each ([`Jobs`]);
//! - reads: the package's folder, the script's `OUT_DIR` as its record laid, each dependency's
//!   laid `OUT_DIR` (`DEP_*_INCLUDE`), the SDK, the shelf: each a tree root named by its
//!   digest ([`Laid`]); nothing else but macOS's loader reads;
//! - writes: one task folder for the object and its depfile (the output root, emptied first);
//!   no network, no channel;
//! - environment: `SOURCE_DATE_EPOCH=0` alone (`ClockSpec::Fixed { unix_secs: 0 }`: clang takes
//!   `__DATE__`, `__TIME__` and `__TIMESTAMP__` from it), no `PATH`, no `TMPDIR`
//!   (`-fintegrated-cc1 -c` writes the object to `-o` and no temporary file);
//! - the budget `NATIVE_BUDGET.of(deadline)`, the deadline the caller's for each compile;
//! - the read list: clang's own depfile (`-MD -MF`), parsed by [`Depfile`] and checked by the
//!   hermetic run against the roots: a read outside them fails the task by name.
//!
//! The process is started only by the passed-in [`Hermetic`] (its spawner and clock are the
//! command's: rule 75).
//!
//! The argv is the unit's cooked (guest) argv with each guest root's spelling replaced by its
//! host folder, then `-ffile-prefix-map=<host>=<guest>` for every root and the task folder
//! (`__FILE__`, the debug info's file names and its compilation folder, which is the task
//! folder, the run's cwd, shown as the guest `OUT_DIR`), so two checkouts at different folders
//! write equal bytes (rule 25). The depfile names host paths; it is never in the object, and
//! its reads are made guest paths before any key sees them.

use core::time::Duration;
use std::io::{Read as _, Write as _};

use blaze_build_script::c_tasks::{Area, CCompiler, Compile, CompilerKind, Compiled, ERROR_LINES, FactError, FileRef, GuestRoots, Lang, Refused, StoreFailed, Today};
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_build_script::outputs::{FileLimits, Outputs};
use blaze_build_script::toolchain::{self, Sysroot};
use blaze_core::lock::Lock;
use blaze_core::wait::Deadline;
use blaze_ids::ContentId;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::Alloc;

use crate::guarded::{Guarded, Scratch, guard};
use blaze_roots::{Digest, Mount, RelPath, Root, RootId, RootKind, Roots, Seen};
use bstd::procs::{
    Exit,
    hermetic::{
        Capture, ClockSpec, Fault, FilesError, FilesOp, Hermetic, HermeticOpts, HermeticSpec, HermeticStreams, Level, Program, ReportError,
        ReportParser, ReportSpec, RootFiles,
    },
};

use crate::include_reads::{open_artifact, verify_unchanged};
use crate::native_script::{NATIVE_BUDGET, OutDir, list_files, store_out_dir};
use crate::record::subdir_for_abs;

/// The longest host path a fact is asked of: macOS's `PATH_MAX`. A longer one is refused by
/// name ([`TOO_LONG`]), never cut.
const PATH_MOST: usize = 1024;

/// [`FactError::code`]s that are no OS error: a guest path under no laid root.
pub const NOT_LAID: u16 = u16::MAX;
/// The facts' memo was not had within [`LOCK_MOST`] (rule 18).
pub const BUSY: u16 = u16::MAX - 1;
/// A folder's names were not in byte order.
pub const UNSORTED: u16 = u16::MAX - 2;
/// A host path longer than [`PATH_MOST`].
pub const TOO_LONG: u16 = u16::MAX - 3;
/// A search tree or compiler report could not be read completely.
pub const INCOMPLETE: u16 = u16::MAX - 4;

/// How long a fact's memo is waited for.
const LOCK_MOST: Duration = Duration::from_secs(10);

/// The depfile's name in the task's folder.
const DEPFILE: &str = ".c-task.d";

/// Standard output and error kept of one compile.
const MOST_STREAM: u32 = 1 << 20;

/// One guest root laid at a host folder.
#[derive(Clone, Copy, Debug)]
pub struct Laid<'l> {
    /// The guest spelling (`/package`, the script's `OUT_DIR`, a dependency's `OUT_DIR`, the
    /// guest sysroot, the shelf's).
    pub guest: &'l str,
    /// The resolved host folder (Seatbelt matches resolved paths), canonical.
    pub host: &'l str,
    /// What names its tree root: the package tree's digest, the script record's key, the SDK's
    /// identity, the shelf's digest. Nothing beneath it changes while this is the same.
    pub digest: [u8; 32],
    /// The root's name in errors and in the roots' identity, never a host path.
    pub name: &'l str,
}

/// `parts` joined into `buf`, or `None` past [`PATH_MOST`].
fn join<'b>(buf: &'b mut [u8; PATH_MOST], parts: &[&str]) -> Option<&'b str> {
    let mut len = 0;
    for part in parts {
        let end = len + part.len();
        buf.get_mut(len..end)?.copy_from_slice(part.as_bytes());
        len = end;
    }
    core::str::from_utf8(buf.get(..len)?).ok()
}

/// The laid root `guest` is under and the rest of it (empty, or starting with `/`).
fn laid_of<'l, 'g>(laid: impl IntoIterator<Item = Laid<'l>>, guest: &'g str) -> Option<(Laid<'l>, &'g str)> {
    if guest.contains('\\') || guest.split('/').any(|part| part == "..") {
        return None;
    }
    laid.into_iter()
        .filter_map(|l| guest.strip_prefix(l.guest).filter(|rest| rest.is_empty() || rest.starts_with('/')).map(|rest| (l, rest)))
        .min_by_key(|(_, rest)| rest.len())
}

// ---------------------------------------------------------------------------------------------
// Today's facts of the host's files

/// Today's facts of host files: the digest (BLAKE3) and length of a file, the digest of a
/// folder's names and kinds. A shared header is hashed once in each snapshot.
pub trait HostFacts {
    fn file(&self, host: &str) -> Result<Option<(Digest, u64)>, u16>;
    /// Every relative name and kind under `host`, every depth, in byte order.
    /// `None` when there is no folder.
    fn listing(&self, host: &str) -> Result<Option<Digest>, u16>;
}

#[derive(Clone, Copy, Debug)]
enum Fact {
    File(Option<(Digest, u64)>),
    Listing(Option<Digest>),
}

/// [`HostFacts`] read from disk, memoized for one phase. Admission starts a fresh
/// snapshot after compilation so the lookup memo cannot mask changed inputs.
pub struct DiskFacts<'a> {
    fs_root: &'a bstd::fs::Dir<bstd::fs::ReadWrite>,
    memo: Lock<Guarded<'a, CapVec<(ContentId, Fact)>>>,
}

impl<'a> DiskFacts<'a> {
    pub fn new(fs_root: &'a bstd::fs::Dir<bstd::fs::ReadWrite>, alloc: Alloc<'a>) -> DiskFacts<'a> {
        DiskFacts { fs_root, memo: Lock::new("native_c.facts", guard(CapVec::new(), alloc)) }
    }

    fn held(&self, key: ContentId) -> Result<(Option<Fact>, Alloc<'a>), u16> {
        let memo = self.memo.try_lock_for(LOCK_MOST).ok_or(BUSY)?;
        let found = memo.0.binary_search_by(|(k, _)| k.0.cmp(&key.0)).ok().and_then(|at| memo.0.get(at)).map(|entry| entry.1);
        Ok((found, memo.1))
    }

    fn keep(&self, key: ContentId, fact: Fact) -> Result<(), u16> {
        let mut memo = self.memo.try_lock_for(LOCK_MOST).ok_or(BUSY)?;
        if let Err(at) = memo.0.binary_search_by(|(k, _)| k.0.cmp(&key.0)) {
            let alloc = memo.1;
            with alloc = alloc {
                memo.0.insert_shift(at, (key, fact));
            }
        }
        Ok(())
    }
}

fn os_code(error: &std::io::Error) -> u16 {
    error.raw_os_error().and_then(|code| u16::try_from(code).ok()).unwrap_or(0)
}

impl HostFacts for DiskFacts<'_> {
    fn file(&self, host: &str) -> Result<Option<(Digest, u64)>, u16> {
        let key = ContentId::of("native_c host file", host.as_bytes());
        if let (Some(Fact::File(fact)), _) = self.held(key)? {
            return Ok(fact);
        }
        let fact = match open_artifact(host.as_ref()) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => return Err(os_code(&error)),
            Ok((file, meta)) => {
                let mut opened = file.take(meta.len().saturating_add(1));
                let mut hasher = bstd::digest::Blake3::new();
                let mut buf = [0u8; 64 << 10];
                loop {
                    let n = opened.read(&mut buf).map_err(|e| os_code(&e))?;
                    if n == 0 {
                        break;
                    }
                    hasher.update(buf.get(..n).ok_or(INCOMPLETE)?);
                }
                verify_unchanged(&opened, &meta).map_err(|e| os_code(&e))?;
                Some((Digest(hasher.finalize()), meta.len()))
            }
        };
        self.keep(key, Fact::File(fact))?;
        Ok(fact)
    }

    fn listing(&self, host: &str) -> Result<Option<Digest>, u16> {
        let key = ContentId::of("native_c host listing", host.as_bytes());
        let (held, alloc) = self.held(key)?;
        if let Some(Fact::Listing(fact)) = held {
            return Ok(fact);
        }
        let fact = match std::fs::symlink_metadata(host) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => return Err(os_code(&error)),
            Ok(meta) if meta.is_symlink() => return Err(INCOMPLETE),
            Ok(meta) if !meta.is_dir() => None,
            Ok(_) => {
                let host_dir = subdir_for_abs(self.fs_root, host).map_err(|_| 0u16)?;
                // Clang can probe any subtree, including target/ and hidden directories.
                // A directory becoming a header changes search even if its name stays put.
                use bstd::fs::EntryKind;
                let listed = list_files(&host_dir, host, true, alloc, |_| true).map_err(|_| INCOMPLETE)?;
                let mut hash = blaze_ids::Hasher::new("native_c search tree 2");
                let mut previous = None;
                for entry in &listed {
                    let name = entry.name.as_str();
                    if previous.map_or(false, |before| before >= name) {
                        return Err(UNSORTED);
                    }
                    previous = Some(name);
                    let kind = match entry.kind {
                        EntryKind::File => 0,
                        EntryKind::Dir => 1,
                        EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => return Err(INCOMPLETE),
                    };
                    hash.part(name.as_bytes()).update(&[kind]);
                }
                Some(Digest(hash.finish().0))
            }
        };
        self.keep(key, Fact::Listing(fact))?;
        Ok(fact)
    }
}

/// c_tasks' [`Today`] over [`HostFacts`]: each guest path at its laid host folder.
pub struct GuestToday<'t> {
    pub laid: &'t [Laid<'t>],
    pub facts: &'t dyn HostFacts,
}

impl GuestToday<'_> {
    fn host<'b>(&self, guest: &str, buf: &'b mut [u8; PATH_MOST]) -> Result<&'b str, FactError> {
        let (laid, rest) = laid_of(self.laid.iter().copied(), guest).ok_or(FactError { code: NOT_LAID })?;
        join(buf, &[laid.host, rest]).ok_or(FactError { code: TOO_LONG })
    }
}

impl Today for GuestToday<'_> {
    fn file(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
        let mut buf = [0u8; PATH_MOST];
        let host = self.host(path, &mut buf)?;
        Ok(self.facts.file(host).map_err(|code| FactError { code })?.map(|(digest, _)| digest.0))
    }

    fn listing(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
        let mut buf = [0u8; PATH_MOST];
        let host = self.host(path, &mut buf)?;
        Ok(self.facts.listing(host).map_err(|code| FactError { code })?.map(|digest| digest.0))
    }
}

// ---------------------------------------------------------------------------------------------
// The file area

/// The home's file area (`<area>/<sha256 hex>`, scripts.rs `file_area`) as c_tasks' [`Area`]:
/// an archive's bytes written beside the area and renamed in; read back by name.
pub struct FileArea<'f> {
    /// Canonical, existing.
    pub folder: &'f str,
}

impl FileArea<'_> {
    fn open(&self, file: FileRef) -> Result<std::fs::File, StoreFailed> {
        let root = crate::include_reads::open_root(self.folder.as_ref()).map_err(|_| StoreFailed)?;
        let mut digits = [0u8; 64];
        let name = blaze_hex::encode_into(&file.sha256, &mut digits).map_err(|_| StoreFailed)?;
        let opened = crate::include_reads::open_relative(&root, name).map_err(|_| StoreFailed)?.ok_or(StoreFailed)?;
        if opened.metadata().map_err(|_| StoreFailed)?.len() != file.len {
            return Err(StoreFailed);
        }
        Ok(opened)
    }
}

impl Area for FileArea<'_> {
    fn put(&mut self, bytes: &[u8]) -> Result<FileRef, StoreFailed> {
        let file = FileRef { sha256: blaze_sha256::digest(bytes), len: crate::wire_len(bytes.len()) };
        if self.has(file) {
            return Ok(file);
        }
        let root = crate::include_reads::open_root(self.folder.as_ref()).map_err(|_| StoreFailed)?;
        crate::include_reads::stage_file(&root, std::convert::identity, |temp| {
            temp.write_all(bytes)?;
            Ok((Some(blaze_hex::Hex(&file.sha256).to_string()), ()))
        }).map_err(|_| StoreFailed)?;
        Ok(file)
    }

    fn read(&self, file: FileRef, into: &mut CapVec<u8>) -> Result<(), StoreFailed> using alloc: Alloc<'_> {
        // Stored files can be larger, but an archive member is materialized in memory.
        if file.len > FileLimits::DEFAULT.bytes {
            return Err(StoreFailed);
        }
        let mut opened = self.open(file)?;
        let len = usize::try_from(file.len).map_err(|_| StoreFailed)?;
        into.clear();
        into.try_resize(len, 0).map_err(|_| StoreFailed)?;
        opened.read_exact(into).map_err(|_| StoreFailed)?;
        // One byte more would be a file other than the one named.
        if opened.read(&mut [0u8; 1]).map_err(|_| StoreFailed)? != 0 || blaze_sha256::digest(into.as_slice()) != file.sha256 {
            return Err(StoreFailed);
        }
        Ok(())
    }

    fn has(&self, file: FileRef) -> bool {
        let Ok(mut opened) = self.open(file) else { return false };
        let mut hash = blaze_sha256::Sha256::new();
        let mut buf = [0u8; 16384];
        let mut left = file.len;
        while left > 0 {
            let Ok(n) = opened.read(&mut buf) else { return false };
            let Ok(read) = u64::try_from(n) else { return false };
            if read == 0 || read > left {
                return false;
            }
            left -= read;
            let Some(chunk) = buf.get(..n) else { return false };
            hash.update(chunk);
        }
        matches!(opened.read(&mut [0u8; 1]), Ok(0)) && hash.finish() == file.sha256
    }
}

// ---------------------------------------------------------------------------------------------
// The run's files and report

/// clang's `-MD` depfile as the hermetic run's read report: every word after the first `: `,
/// line continuations skipped. blaze-build-script toolchain.rs `depfile_reads` owns its words
/// with escapes undone; the report gives borrowed words, so a word holding an escape (`\ `,
/// `\#`) or a `$$` is refused here by its byte (`ReportError::Malformed`): no pinned crate's
/// paths hold a space, `#` or `$`.
pub struct Depfile;

impl ReportParser for Depfile {
    fn paths<'t>(&self, text: &'t [u8], each: &mut dyn FnMut(&'t [u8]) -> Result<(), Fault>) -> Result<(), Fault> {
        // No depfile written (CFiles `read_output`): no reads; `compile` refuses an exit 0 so.
        if text.is_empty() {
            return Ok(());
        }
        let Some(colon) = text.windows(2).position(|w| w == b": ") else {
            return Err(Fault::Report(ReportError::Malformed { at: 0 }));
        };
        let malformed = |at| Fault::Report(ReportError::Malformed { at });
        let mut rest = text.get(colon + 1..).ok_or_else(|| malformed(0))?;
        while !rest.is_empty() {
            match rest {
                [b' ' | b'\t' | b'\n' | b'\r', tail @ ..] | [b'\\', b'\n' | b'\r', tail @ ..] => rest = tail,
                _ => {
                    let len = rest.iter().position(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\r')).unwrap_or(rest.len());
                    let (word, tail) = rest.split_at(len);
                    if let Some(bad) = word.iter().position(|b| matches!(b, b'\\' | b'$')) {
                        let at = u32::try_from(text.len() - rest.len() + bad).unwrap_or(u32::MAX);
                        return Err(malformed(at));
                    }
                    each(word)?;
                    rest = tail;
                }
            }
        }
        Ok(())
    }
}

/// The run's files: each tree root's facts from [`HostFacts`], the depfile read from the task
/// folder, the task folder listed and cleared as native_script.rs's `OUT_DIR` is.
struct CFiles<'f> {
    /// Each tree root's host folder, by its [`RootId`].
    folders: &'f [&'f str],
    out: OutDir<'f>,
    facts: &'f dyn HostFacts,
}

impl RootFiles for CFiles<'_> {
    fn package_files(&self, root: RootId, _: &mut dyn FnMut(RelPath<'_>, Digest, u64) -> Result<(), Fault>) -> Result<(), Fault> {
        Err(Fault::Files(FilesError { op: FilesOp::PackageFiles, root, code: 0 }))
    }

    fn seen(&self, root: RootId, path: RelPath<'_>) -> Result<Seen, Fault> {
        let refused = |code: u16| Fault::Files(FilesError { op: FilesOp::Seen, root, code });
        let folder = self.folders.get(root.index()).copied().ok_or(refused(NOT_LAID))?;
        let mut buf = [0u8; PATH_MOST];
        let host = join(&mut buf, &[folder, "/", path.as_str()]).ok_or(refused(TOO_LONG))?;
        Ok(match self.facts.file(host).map_err(refused)? {
            Some((digest, len)) => Seen::File { digest, len },
            None => Seen::Absent,
        })
    }

    fn read_output(&self, path: RelPath<'_>, most: u32, into: &mut CapVec<u8>) -> Result<(), Fault> using alloc: Alloc<'_> {
        let refused = |code: u16| Fault::Files(FilesError { op: FilesOp::ReadOutput, root: self.out.root, code });
        let mut buf = [0u8; PATH_MOST];
        let host = join(&mut buf, &[self.out.folder, "/", path.as_str()]).ok_or(refused(TOO_LONG))?;
        // The run reads the report on every exit; a clang that stopped before its depfile (an
        // output it could not open, an argument it refused) left none. An absent depfile is an
        // empty report, so the run ends and clang's own error is what the compile says
        // (`Compiled::Failed`); an exit 0 with no read is refused by name in `compile`.
        let (opened, meta) = match open_artifact(host.as_ref()) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound && path.as_str() == DEPFILE => {
                into.clear();
                return Ok(());
            }
            opened => opened.map_err(|e| refused(os_code(&e)))?,
        };
        let len = meta.len();
        if len > u64::from(most) {
            return Err(refused(0));
        }
        into.clear();
        let size = usize::try_from(len).map_err(|_| refused(TOO_LONG))?;
        into.try_resize(size, 0).map_err(|_| Fault::OutOfMemory)?;
        let mut input = opened.take(len + 1);
        input.read_exact(into).map_err(|e| refused(os_code(&e)))?;
        if input.read(&mut [0; 1]).map_err(|e| refused(os_code(&e)))? != 0 {
            return Err(refused(INCOMPLETE));
        }
        verify_unchanged(&input, &meta).map_err(|e| refused(os_code(&e)))
    }

    fn list_output(&self, each: &mut dyn FnMut(RelPath<'_>, Digest, u64) -> Result<(), Fault>) -> Result<(), Fault> {
        self.out.list_output(each)
    }

    fn clear_output(&self) -> Result<(), Fault> {
        self.out.clear_output()
    }
}

// ---------------------------------------------------------------------------------------------
// The compiler

/// What every compile of one crate runs against. One per worker: `task_out` is its own.
pub struct ShelfClang<'s> {
    pub hermetic: &'s Hermetic,
    pub cx: &'s bstd::cx::Cx,
    /// The command's clock: each compile's deadline starts at its start.
    pub clock: &'s bstd::clock::Clock,
    /// `<shelf>/bin/clang-23`, canonical.
    pub clang: &'s str,
    /// The shelf (its digest is the compiler's identity in every object's key) and the SDK:
    /// read, never in a read list (the toolchain's identity covers them).
    pub shelf: Laid<'s>,
    pub sdk: Laid<'s>,
    /// Optional extra read-only root for split Linux kernel headers (NixOS `linux-headers`).
    pub sdk_extra: Option<Laid<'s>>,
    /// Sysroot model for clang (`-isysroot <sdk>` on macOS, `--sysroot=/` or
    /// `--sysroot=<sdk> -idirafter <sdk>/include` + `-resource-dir` on Linux,
    /// `--sysroot <sdk> --target=<target>` + `-mmacosx-version-min=13.0` for Darwin on `Pinned`).
    pub sysroot: Sysroot,
    /// Target triple for C/C++/asm compilation (e.g. `"aarch64-apple-darwin"`,
    /// `"aarch64-unknown-linux-gnu"`, `"x86_64-unknown-linux-gnu"`).
    pub target: &'s str,
    /// The package, the script's `OUT_DIR` as its record laid, each dependency's laid
    /// `OUT_DIR`: the roots a read list names.
    pub sources: &'s [Laid<'s>],
    pub roots: GuestRoots<'s>,
    /// This worker's task folder, canonical, emptied before each compile.
    pub task_out: &'s str,
    /// The home's file area, canonical, on the task folder's volume.
    pub area: &'s str,
    pub facts: &'s dyn HostFacts,
    /// Reusable filesystem-root capability shared with the command (Rule 75).
    pub fs_root: &'s bstd::fs::Dir<bstd::fs::ReadWrite>,
    /// Each compile's deadline (rule 18).
    pub deadline: Duration,
}

/// The dependency-file flags of a unit's argv: the run passes its own.
const DEPFILE_FLAGS: &[&str] = &["-MD", "-MMD", "-MP"];
const DEPFILE_VALUED: &[&str] = &["-MF", "-MT", "-MQ"];

/// The prefix-map flags: only the folder before the `=` is a path the compiler reads.
const PREFIX_MAPS: &[&str] = &["-ffile-prefix-map=", "-fdebug-prefix-map=", "-fmacro-prefix-map=", "-fcoverage-prefix-map="];

/// Flags whose joined value is a path.
const JOINED: &[&str] = &["-isystem", "-iquote", "-idirafter", "-include", "-imacros", "-isysroot", "-I"];

impl<'s> ShelfClang<'s> {
    /// Every laid root, in [`RootId`] order: the sources, then the SDK, the shelf, and any split
    /// kernel-headers root.
    fn laid(&self) -> impl Iterator<Item = Laid<'s>> + '_ {
        self.sources.iter().copied().chain([self.sdk, self.shelf]).chain(self.sdk_extra)
    }

    /// The guest path `guest` at its host folder.
    fn host<'a>(&self, guest: &str) -> Result<Guarded<'a, CapString>, Refused<'a>> using alloc: Alloc<'a> {
        let Some((laid, rest)) = laid_of(self.laid(), guest) else {
            return Err(refused(alloc, &["a path under no laid root: ", guest]));
        };
        let mut out = guard(CapString::from_str(laid.host), alloc);
        out.0.push_str(rest);
        Ok(out)
    }

    /// One argument with its guest paths made host paths.
    fn host_arg<'a>(&self, arg: &str) -> Result<Guarded<'a, CapString>, Refused<'a>> using alloc: Alloc<'a> {
        if arg.starts_with('/') {
            return self.host(arg);
        }
        if let Some((flag, value)) = PREFIX_MAPS.iter().find_map(|&flag| arg.strip_prefix(flag).map(|value| (flag, value))) {
            let (from, to) = value.split_once('=').unwrap_or((value, ""));
            let mut out = guard(CapString::from_str(flag), alloc);
            if from.starts_with('/') {
                let host = self.host(from)?;
                out.0.push_str(host.0.as_str());
            } else {
                out.0.push_str(from);
            }
            out.0.push('=');
            out.0.push_str(to);
            return Ok(out);
        }
        if arg.contains('=') {
            let mut out = guard(CapString::new(), alloc);
            for (at, part) in arg.split('=').enumerate() {
                if at > 0 {
                    out.0.push('=');
                }
                match part.starts_with('/') {
                    true => out.0.push_str(self.host(part)?.0.as_str()),
                    false => out.0.push_str(part),
                }
            }
            return Ok(out);
        }
        if let Some((flag, path)) = JOINED.iter().find_map(|&flag| arg.strip_prefix(flag).filter(|path| path.starts_with('/')).map(|path| (flag, path))) {
            let mut out = guard(CapString::from_str(flag), alloc);
            out.0.push_str(self.host(path)?.0.as_str());
            return Ok(out);
        }
        Ok(guard(CapString::from_str(arg), alloc))
    }

    /// `text` with each laid host folder (and the task folder) shown as its guest spelling.
    fn shown<'a>(&self, text: &str) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
        let mut shown = guard(CapString::from_str(text), alloc);
        for laid in self.laid() {
            shown = replace_all(shown.0.as_str(), laid.host, laid.guest);
        }
        replace_all(shown.0.as_str(), self.task_out, self.roots.out)
    }
}

/// The flags a source's language adds to every compile of it (see `compile`): `.S` keeps its
/// preprocessed text in the task folder, never in a temporary folder the grant does not give.
fn lang_flags(lang: Lang) -> &'static [&'static str] {
    match lang {
        Lang::AsmCpp => &["-save-temps=obj"],
        Lang::C | Lang::Cxx | Lang::Asm => &[],
    }
}

pub(super) fn refused<'a>(alloc: Alloc<'a>, parts: &[&str]) -> Refused<'a> {
    let mut words = GuardedString::new_in(alloc);
    for part in parts {
        words.push_str(part);
    }
    Refused { words }
}

/// Canonical Clang `--target=` flag prefix (also sliced to `--target` for flag detection).
const CLANG_TARGET_EQ: &str = "--target=";
/// Canonical Clang `--sysroot=` flag prefix (also sliced to `--sysroot` for flag detection/emission).
const CLANG_SYSROOT_EQ: &str = "--sysroot=";

/// Appends Clang sysroot and system-include flags for a Linux host sysroot whose read root is
/// `sdk_host`:
/// - Standard FHS roots ending in `"/usr"` (`"/usr"` -> `"--sysroot=/"`,
///   `"/tmp/root/usr"` -> `"--sysroot=/tmp/root"`) emit `--sysroot=<prefix>` so Clang searches
///   `<prefix>/usr/include` and multiarch subdirectories.
/// - Flat roots not ending in `"/usr"` (e.g. NixOS `"/nix/store/<hash>-glibc-<ver>-dev"`, whose
///   headers live at `<sdk_host>/include/features.h`) emit `--sysroot=<sdk_host>` (preventing
///   ambient `/usr/include` and `/usr/local/include` lookups) plus `-idirafter <sdk_host>/include`
///   so Clang's `-resource-dir/include` builtin headers are searched before glibc headers.
fn push_linux_sysroot_flags<'a>(
    sdk_host: &str,
    out: &mut CapVec<Guarded<'a, CapString>>,
) using alloc: Alloc<'a> {
    match sdk_host.strip_suffix("/usr") {
        Some("") => out.push(guard(CapString::from_str("--sysroot=/"), alloc)),
        Some(parent) => {
            let mut flag = guard(CapString::from_str(CLANG_SYSROOT_EQ), alloc);
            flag.0.push_str(parent);
            out.push(flag);
        }
        None => {
            let mut sysroot = guard(CapString::from_str(CLANG_SYSROOT_EQ), alloc);
            sysroot.0.push_str(sdk_host);
            out.push(sysroot);
            out.push(guard(CapString::from_str("-idirafter"), alloc));
            let mut inc = guard(CapString::from_str(sdk_host), alloc);
            inc.0.push_str("/include");
            out.push(inc);
        }
    }
}

/// Appends Clang cross-compilation flags for a [`Sysroot::Pinned`] sysroot targeting `target`:
/// `--target=<target>` (when not already in `existing_args`), `--sysroot <sdk_host>` (when no
/// `-isysroot` / `--sysroot` is already present), and `-mmacosx-version-min=13.0` for Darwin
/// targets (when not already present). Sans-IO.
pub(crate) fn push_pinned_sysroot_flags<'a>(
    target: &str,
    sdk_host: &str,
    existing_args: &[&str],
    out: &mut CapVec<Guarded<'a, CapString>>,
) using alloc: Alloc<'a> {
    let target_flag = CLANG_TARGET_EQ.trim_end_matches('=');
    let sysroot_flag = CLANG_SYSROOT_EQ.trim_end_matches('=');
    let has_target = existing_args
        .iter()
        .any(|arg| *arg == target_flag || arg.starts_with(CLANG_TARGET_EQ) || *arg == "-target");
    if !has_target && !target.is_empty() {
        let mut flag = guard(CapString::from_str(CLANG_TARGET_EQ), alloc);
        flag.0.push_str(target);
        out.push(flag);
    }
    let has_sysroot = existing_args
        .iter()
        .any(|arg| arg.starts_with("-isysroot") || arg.starts_with(sysroot_flag));
    if !has_sysroot {
        out.push(guard(CapString::from_str(sysroot_flag), alloc));
        out.push(guard(CapString::from_str(sdk_host), alloc));
        if target.contains("-linux-") {
            out.push(guard(CapString::from_str("-idirafter"), alloc));
            let mut inc = guard(CapString::from_str(sdk_host.trim_end_matches('/')), alloc);
            inc.0.push_str("/include");
            out.push(inc);
        }
    }
    if target.contains("-apple-darwin") {
        let has_min = existing_args
            .iter()
            .any(|arg| arg.starts_with("-mmacosx-version-min"));
        if !has_min {
            let mut flag = guard(CapString::from_str("-mmacosx-version-min="), alloc);
            flag.0.push_str(toolchain::DARWIN_CROSS_MIN);
            out.push(flag);
        }
    }
}

impl CCompiler for ShelfClang<'_> {
    const KIND: CompilerKind = CompilerKind::ShelfClang;

    fn compile<'a>(&mut self, unit: &Compile<'_, '_>, alloc: Alloc<'a>) -> Result<Compiled<'a>, Refused<'a>> {
        with alloc = alloc { self.compile_in(unit) }
    }
}

impl ShelfClang<'_> {
    fn compile_in<'a>(&mut self, unit: &Compile<'_, '_>) -> Result<Compiled<'a>, Refused<'a>> using alloc: Alloc<'a> {
        let object_name = unit.output.rsplit('/').next().unwrap_or(unit.output);
        let mut held = Scratch::new();
        let text = |parts: &[&str]| {
            with alloc = alloc {
                let mut out = guard(CapString::new(), alloc);
                for part in parts {
                    out.0.push_str(part);
                }
                out
            }
        };
        if self.sysroot != Sysroot::MacosSdk {
            if matches!(unit.lang, Lang::Cxx) {
                held.push(text(&["--driver-mode=g++"]));
            }
            held.push(text(&["-fintegrated-cc1"]));
            held.push(text(&["--no-default-config"]));
            // Under Linux Landlock `/proc/self/exe` is outside the roots, so pin Clang's builtin
            // resource directory explicitly to the shelf.
            let major = toolchain::clang_major(blaze_pins::CLANG_JSON)
                .map_err(|error| refused(alloc, &["invalid clang toolchain pin: ", &format!("{error:?}")]))?;
            held.push(text(&["-resource-dir"]));
            held.push(text(&[self.shelf.host, "/lib/clang/", major]));
        } else {
            held.push(text(&["-fintegrated-cc1"]));
            held.push(text(&["--no-default-config"]));
        }
        let mut skip_value = false;
        let mut has_sysroot = false;
        for arg in unit.args.iter().copied() {
            if core::mem::take(&mut skip_value) {
                continue;
            }
            if DEPFILE_FLAGS.contains(&arg) {
                continue;
            }
            if DEPFILE_VALUED.contains(&arg) {
                skip_value = true;
                continue;
            }
            if DEPFILE_VALUED.iter().any(|flag| arg.starts_with(flag)) {
                continue;
            }
            has_sysroot |= arg.starts_with("-isysroot") || arg.starts_with(CLANG_SYSROOT_EQ.trim_end_matches('='));
            held.push(self.host_arg(arg)?);
        }
        if skip_value {
            return Err(refused(alloc, &["missing value for a clang dependency flag"]));
        }
        match self.sysroot {
            Sysroot::MacosSdk => {
                if !has_sysroot {
                    held.push(text(&["-isysroot"]));
                    held.push(text(&[self.sdk.host]));
                }
            }
            Sysroot::LinuxHost => {
                if !has_sysroot {
                    push_linux_sysroot_flags(self.sdk.host, &mut held);
                }
            }
            Sysroot::Pinned { .. } => {
                push_pinned_sysroot_flags(self.target, self.sdk.host, unit.args.as_slice(), &mut held);
            }
        }
        // The maps last: a later map wins where two match (clang applies them last first).
        for laid in self.laid() {
            held.push(text(&["-ffile-prefix-map=", laid.host, "=", laid.guest]));
        }
        held.push(text(&["-ffile-prefix-map=", self.task_out, "=", self.roots.out]));
        // Flat in the task folder: cc-rs's objects are in a folder of `OUT_DIR` the run does not
        // make; the object's path in the archive is its file name alone.
        let object = text(&[self.task_out, "/", object_name]);
        let source = self.host(unit.source)?;
        let depfile = text(&[self.task_out, "/", DEPFILE]);
        // The preprocessor's text, when the compile is two runs (assigned in that arm alone).
        let text_at;
        // What every run of this compile shares (the flags above), then each run's own tail.
        let mut first = Scratch::with_capacity(held.len() + 8);
        first.extend_from_iter(held.iter().map(|a| a.0.as_str()));
        let mut second = Scratch::new();
        first.extend_from_iter(["-MD", "-MF", depfile.0.as_str()]);
        match jobs_of(unit.lang, self.sysroot) {
            // Assembly through the preprocessor (`.S`: aws-lc's, ring's) is two jobs in one
            // clang: the preprocessor writes its text to a TEMPORARY file, which the assembler
            // reads. With no `TMPDIR` that file is under the user's temporary folder, which the
            // grant does not let it write, so the preprocessor failed and wrote no depfile (the
            // run's ReadOutput of `.c-task.d`, ENOENT). `-save-temps=obj` names it `<task>/<source
            // stem>.s` instead: in the folder it may write, under a name of the source's (a random
            // temporary name would be in the object's debug info: rule 25), mapped to the guest
            // `OUT_DIR` by the prefix map below; it is not stored (only the object is). macOS:
            // Seatbelt lets the program exec itself, so the driver's two jobs run as it starts them.
            Jobs::One => {
                first.extend_from_iter(lang_flags(unit.lang).iter().copied());
                first.extend_from_iter(["-c", source.0.as_str(), "-o", object.0.as_str()]);
            }
            // Linux: the driver runs `-fintegrated-cc1` in its own process only when it has ONE
            // job; with two (preprocess, then `-cc1as`) it `posix_spawn`s itself for each, and
            // the confinement refuses the child (blaze-sys linux/confine.rs `Filter { processes:
            // false }`: a `clone` without `CLONE_THREAD` is EPERM; CI run 46051980331, 493 lines
            // "posix_spawn failed: Operation not permitted" for psm, ring and corosensei). So the
            // compile is issued as the two jobs, each a run of its own with one job and no child,
            // and the sandbox stays as narrow as for C: the preprocessor writes `<task>/<source
            // stem>.s` (the name `-save-temps=obj` gave it, so the object's debug info names the
            // same file) and the depfile, then the assembler reads that text from the task folder.
            // Neither run can start a program (`helpers` empty), as for C.
            Jobs::PreprocessThenAssemble => {
                let stem = preprocessed_stem(unit.source).ok_or_else(|| refused(alloc, &["a source with no file name: ", unit.source]))?;
                text_at = text(&[self.task_out, "/", stem, ".s"]);
                first.extend_from_iter(["-E", source.0.as_str(), "-o", text_at.0.as_str()]);
                second.extend_from_iter(held.iter().map(|a| a.0.as_str()));
                // The flags only the preprocessor reads (`-D`, `-std=`, warnings) are unused by
                // the assembler's run; the driver would say so on each, and `-Werror` would fail it.
                second.extend_from_iter(["-Wno-unused-command-line-argument", "-x", "assembler", "-c", text_at.0.as_str(), "-o", object.0.as_str()]);
            }
        }

        // The roots: each laid folder a tree root by its digest; the task folder the output.
        let mut roots = Scratch::new();
        let mut mounts = Scratch::new();
        let mut folders = Scratch::new();
        for laid in self.laid() {
            let id = RootId::from_index(roots.len()).map_err(|e| refused(alloc, &["too many folders laid: ", &format!("{e:?}")]))?;
            roots.push(Root { name: laid.name, kind: RootKind::Tree { tree: Digest(laid.digest) } });
            mounts.push(Mount { spelling: laid.host.as_bytes(), root: id });
            folders.push(laid.host);
        }
        let output = RootId::from_index(roots.len()).map_err(|e| refused(alloc, &["too many folders laid: ", &format!("{e:?}")]))?;
        roots.push(Root { name: "a C task's folder", kind: RootKind::Output });
        mounts.push(Mount { spelling: self.task_out.as_bytes(), root: output });
        let roots = Roots::new(&roots).map_err(|e| refused(alloc, &["the roots of a C task were refused: ", &format!("{e:?}")]))?;

        let task_out_dir = subdir_for_abs(self.fs_root, self.task_out)
            .map_err(|e| refused(alloc, &["the task folder is invalid: ", crate::record::home_why_str(&e.why)]))?;
        let files = CFiles { folders: &folders, out: OutDir { alloc, root: output, folder: self.task_out, dir: blaze_own::Share::share(&task_out_dir), package_root: None }, facts: self.facts };
        files.clear_output().map_err(|fault| refused(alloc, &["the task folder could not be emptied: ", self.task_out, ": ", &format!("{fault:?}")]))?;
        let report = RelPath::new(DEPFILE, blaze_roots::Limits::SHIPPED.most_path).map_err(|e| refused(alloc, &["the depfile's name: ", &format!("{e:?}")]))?;
        // The first run's depfile is the compile's read list (the preprocessor's, when two).
        let reads = match self.run_clang(&first, roots, &mounts, &files, ReportSpec::Program { file: report, parser: &Depfile })? {
            Ok(reads) => reads,
            Err(failed) => return Ok(failed),
        };
        // A compile reads its source at least: none read is a clang that wrote no depfile and
        // still exited 0, whose object no read list could find again (rule 3).
        if reads.is_empty() {
            return Err(refused(alloc, &["clang exited 0 but wrote no depfile naming its reads: ", unit.source]));
        }
        // The assembler's run reads the preprocessor's text in the task folder alone (the output
        // root; no package root, so the whole-roots report names nothing).
        if !second.is_empty() {
            if let Err(failed) = self.run_clang(&second, roots, &mounts, &files, ReportSpec::WholeRoots)? {
                return Ok(failed);
            }
        }
        // The depfile was the report; the object alone goes to the file area, renamed in.
        std::fs::remove_file(depfile.0.as_str()).map_err(|e| refused(alloc, &["the depfile could not be removed: ", depfile.0.as_str(), ": ", &e.to_string()]))?;
        let mut listed = list_files(&task_out_dir, self.task_out, false, alloc, |_| true)
            .map_err(|e| refused(alloc, &["the task folder could not be listed: ", &e.to_string()]))?;
        // The object alone: the preprocessed text (`-save-temps=obj`'s, or the first of two
        // runs') is the compile's own step.
        listed.retain(|entry| entry.name.as_str() == object_name);
        let mut stored = Outputs::new_in(self.roots.out, alloc);
        store_out_dir(self.fs_root, self.task_out, self.area, &listed, &mut stored, FileLimits { bytes: u64::MAX, files: 1 }, alloc)
            .map_err(|e| refused(alloc, &["the object could not be stored: ", &e.to_string()]))?;
        let Some(object) = stored.stored.iter().find(|file| file.name.as_str() == object_name) else {
            return Err(refused(alloc, &["the compile left no object named ", object_name]));
        };
        Ok(Compiled::Made { object: FileRef { sha256: object.sha256, len: object.len }, reads })
    }
}

impl ShelfClang<'_> {
    /// One confined run of the shelf's clang on `args` (the guest paths of its argv already
    /// host paths) under this compile's `roots`: `Ok(Err(failed))` when clang said no (its
    /// status and first lines), else the guest paths `report` named (none for
    /// `ReportSpec::WholeRoots`). The spec starts no program (`helpers` empty): each run is ONE
    /// driver job, run in clang's own process ([`jobs_of`]).
    fn run_clang<'a>(&self, args: &[&str], roots: Roots<'_>, mounts: &[Mount<'_>], files: &CFiles<'_>, report: ReportSpec<'_>) -> Result<Result<GuardedVec<'a, GuardedString<'a>>, Compiled<'a>>, Refused<'a>> using alloc: Alloc<'a> {
        let env = blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV;
        let spec = HermeticSpec::new(HermeticOpts {
            program: Program::Stored { name: "clang", digest: Digest(self.shelf.digest), path: self.clang },
            args,
            env: &env,
            roots,
            mounts,
            cwd: self.task_out,
            helpers: &[],
            helper_folders: &[],
            channels: &[],
            clock: ClockSpec::Fixed { unix_secs: 0 },
            seed: 0,
            budget: NATIVE_BUDGET.of(self.deadline),
            deadline: Deadline::after(self.clock.now().since_start(), self.deadline),
            streams: HermeticStreams { stdout: Capture::Keep { most: MOST_STREAM }, stderr: Capture::Keep { most: MOST_STREAM } },
            level: Level::Inputs,
            report,
        })
        .map_err(|error| {
            let mut words = GuardedString::from_str_in("the C task's spec was refused: ", alloc);
            _ = core::fmt::Write::write_fmt(&mut words, format_args!("{:?} ({:?})", error.fault, error.rule));
            Refused { words }
        })?;
        let ran = self.hermetic.run(self.cx, &spec, files, alloc).map_err(|error| {
            let mut words = GuardedString::from_str_in("the compile was stopped or refused: ", alloc);
            _ = core::fmt::Write::write_fmt(&mut words, format_args!("{:?} ({:?})", error.fault, error.rule));
            Refused { words }
        })?;
        let held = guard(ran, alloc);
        let ran = &held.0;
        if ran.exit != Exit::Exited(0) {
            let status = match ran.exit {
                Exit::Exited(code) => code,
                Exit::Signaled(signal) => -signal,
            };
            let stderr = std::string::String::from_utf8_lossy(&ran.stderr);
            let mut first_lines = GuardedString::new();
            for line in stderr.lines().take(ERROR_LINES) {
                let shown = self.shown(line);
                first_lines.push_str(shown.0.as_str());
                first_lines.push('\n');
            }
            return Ok(Err(Compiled::Failed { status, first_lines }));
        }
        // The reads as guest paths; the SDK's and the shelf's are covered by the toolchain's
        // identity in the pre key.
        let mut reads = GuardedVec::new_in(alloc);
        for entry in ran.reads.checked().entries() {
            let Some(laid) = self.sources.get(entry.root.index()) else { continue };
            let mut read = GuardedString::from_str_in(laid.guest, alloc);
            read.push('/');
            read.push_str(entry.path.as_str());
            reads.push(read);
        }
        Ok(Ok(reads))
    }
}

/// How a compile of `lang` is issued to the driver: one run, or two runs of one job each.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Jobs {
    /// `-c` of the source: one driver job (`-cc1`, or `-cc1as` for `.s`), in clang's process.
    One,
    /// `.S` on Linux: `-E` into the task folder, then `-x assembler -c` of that text. The
    /// driver runs its jobs in its own process only when there is ONE (clang's Driver.cpp: more
    /// than one job turns `InProcess` off), and the Linux confinement refuses a child; macOS's
    /// Seatbelt lets the program exec itself, so its `.S` stays one run.
    PreprocessThenAssemble,
}

fn jobs_of(lang: Lang, sysroot: Sysroot) -> Jobs {
    match (lang, sysroot) {
        (Lang::AsmCpp, Sysroot::LinuxHost | Sysroot::Pinned { .. }) => Jobs::PreprocessThenAssemble,
        (Lang::AsmCpp, Sysroot::MacosSdk)
        | (Lang::C | Lang::Cxx | Lang::Asm, Sysroot::MacosSdk | Sysroot::LinuxHost | Sysroot::Pinned { .. }) => Jobs::One,
    }
}

/// The stem of the preprocessed text's file name for `source` (the file is `<stem>.s`, as
/// `-save-temps=obj` names it): `None` for a source with no file name.
fn preprocessed_stem(source: &str) -> Option<&str> {
    let file = source.rsplit('/').next().filter(|f| !f.is_empty())?;
    let stem = file.rsplit_once('.').map_or(file, |(stem, _)| stem);
    (!stem.is_empty()).then_some(stem)
}

pub(super) fn replace_all<'a>(text: &str, from: &str, to: &str) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    if from.is_empty() {
        return guard(CapString::from_str(text), alloc);
    }
    let mut out = guard(CapString::new(), alloc);
    let mut rest = text;
    while let Some((before, after)) = rest.split_once(from) {
        out.0.push_str(before);
        out.0.push_str(to);
        rest = after;
    }
    out.0.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use crate::TestValue as _;
    use super::{Depfile, Jobs, Laid, PATH_MOST, join, jobs_of, laid_of, lang_flags, preprocessed_stem, push_linux_sysroot_flags};
    use blaze_build_script::c_tasks::Lang;
    use blaze_build_script::toolchain::Sysroot;
    use bstd::procs::hermetic::ReportParser;

    #[test]
    fn area_rejects_mutations_and_links_and_removes_failed_stages() {
        use blaze_build_script::c_tasks::Area;
        use std::fs;

        let root = std::env::temp_dir().join(format!("blaze-c-area-{}", std::process::id()));
        fs::create_dir(&root).required("create area");
        let root = root.canonicalize().required("canonical area");
        let mut area = super::FileArea { folder: root.to_str().required("UTF-8 area") };
        let file = area.put(b"object").required("store object");
        let path = &root.join(blaze_hex::Hex(&file.sha256).to_string());
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = super::guard(super::CapVec::new(), alloc);
        with alloc = alloc {
            area.read(file, &mut bytes.0).required("read object");
            assert_eq!(bytes.0.as_slice(), b"object");
            fs::write(path, b"broken").required("corrupt object");
            assert!(!area.has(file));
            assert!(area.read(file, &mut bytes.0).is_err());
            assert_eq!(area.put(b"object").required("repair object"), file);
            assert!(area.has(file));
            fs::remove_file(path).required("remove object");
            #[cfg(unix)]
            {
                let target = root.join("target");
                fs::write(&target, b"object").required("write link target");
                std::os::unix::fs::symlink(&target, path).required("link object");
                assert!(!area.has(file));
                assert!(area.read(file, &mut bytes.0).is_err());
                fs::remove_file(path).required("remove link");
                fs::remove_file(target).required("remove target");
            }
        }
        fs::create_dir(path).required("create conflicting directory");
        assert!(area.put(b"object").is_err());
        fs::remove_dir(path).required("remove conflicting directory");
        fs::remove_dir(root).required("rename failure must not leak a .part file");
    }

    #[test]
    fn search_facts_cover_nested_hidden_names_empty_folders_and_kind_changes() {
        use super::{DiskFacts, HostFacts};
        use std::fs;

        let root = std::env::temp_dir().join(format!("blaze-c-search-{}", std::process::id()));
        fs::create_dir(&root).required("create search root");
        let root = root.canonicalize().required("canonical search root");
        let host = root.to_str().required("UTF-8 root");
        let (_io, fs_root) = crate::record::native_fs_root_for_test(&root).required("native filesystem root");
        let alloc = blaze_own::testing::heap().alloc();
        let listing = || DiskFacts::new(&fs_root, alloc).listing(host).required("read listing").required("directory exists");
        let empty = listing();
        let header = root.join("target/.git/.blaze/.blaze-tmp/.file.h");
        fs::create_dir_all(header.parent().required("header parent")).required("create header directories");
        let folders = listing();
        assert_ne!(empty, folders);
        fs::write(&header, b"old").required("write header");
        let named = listing();
        assert_ne!(named, folders);
        let file = || DiskFacts::new(&fs_root, alloc).file(header.to_str().required("UTF-8 header path"));
        let old = file().required("read header").required("header exists");
        fs::write(&header, b"new").required("rewrite header");
        assert_eq!(named, listing());
        assert_ne!(old, file().required("read header").required("header exists"));
        fs::remove_file(&header).required("remove header");
        fs::create_dir(&header).required("create directory");
        assert_ne!(named, listing());
        #[cfg(unix)]
        {
            fs::remove_dir(&header).required("remove directory");
            std::os::unix::fs::symlink(&root, &header).required("link root");
            assert!(file().is_err());
            assert!(DiskFacts::new(&fs_root, alloc).listing(host).is_err());
        }
        fs::remove_dir_all(root).required("remove test tree");
    }

    /// CI run 46051980331: on Linux a `.S` (psm's `.s` under `-xassembler-with-cpp`, ring's,
    /// corosensei's) was one clang run of two driver jobs, which clang starts as children, and
    /// the confinement refused the child (`posix_spawn failed: Operation not permitted`). It is
    /// two runs of one job each; C, C++ and plain `.s` stay one run, and macOS (whose Seatbelt
    /// lets the program exec itself) keeps its one run.
    #[test]
    fn preprocessed_assembly_on_linux_is_two_runs_of_one_job() {
        assert_eq!(jobs_of(Lang::AsmCpp, Sysroot::LinuxHost), Jobs::PreprocessThenAssemble);
        assert_eq!(jobs_of(Lang::AsmCpp, Sysroot::Pinned { sha256: [0; 32] }), Jobs::PreprocessThenAssemble);
        assert_eq!(jobs_of(Lang::AsmCpp, Sysroot::MacosSdk), Jobs::One);
        for lang in [Lang::C, Lang::Cxx, Lang::Asm] {
            assert_eq!(jobs_of(lang, Sysroot::LinuxHost), Jobs::One, "{lang:?}");
            assert_eq!(jobs_of(lang, Sysroot::MacosSdk), Jobs::One, "{lang:?}");
        }
        assert_eq!(preprocessed_stem("/package/src/arch/aarch_aapcs64.s"), Some("aarch_aapcs64"));
        assert_eq!(preprocessed_stem("/package/pregenerated/chacha-armv8-linux64.S"), Some("chacha-armv8-linux64"));
        assert_eq!(preprocessed_stem("/package/src/"), None);
    }

    /// aws-lc's and ring's `.S`: clang's preprocessor writes a temporary file the assembler reads;
    /// in the grant's world only the task folder may be written, so `.S` names it there. Twin:
    /// a C source makes no temporary and adds nothing (its argv, and so its object, unchanged).
    #[test]
    fn preprocessed_assembly_keeps_its_temporary_in_the_task_folder() {
        assert_eq!(lang_flags(Lang::AsmCpp), ["-save-temps=obj"]);
        assert!(lang_flags(Lang::C).is_empty() && lang_flags(Lang::Cxx).is_empty() && lang_flags(Lang::Asm).is_empty());
        // A clang that stopped before its depfile: an empty report, so its own error is said.
        assert!(Depfile.paths(b"", &mut |_| panic!("no read")).is_ok());
    }

    #[test]
    fn a_depfile_gives_each_path() {
        let text = b"/t/a.o: /p/src/a.c /p/include/h.h \\\n  /sdk/usr/include/stdio.h\n";
        let mut seen = std::vec::Vec::new();
        Depfile.paths(text, &mut |word| {
            seen.push(core::str::from_utf8(word).required("text").to_owned());
            Ok(())
        })
        .required("parses");
        assert_eq!(seen, ["/p/src/a.c", "/p/include/h.h", "/sdk/usr/include/stdio.h"]);
        // An escaped space is refused by its byte, never split or guessed.
        assert!(Depfile.paths(b"/t/a.o: /p/a\\ b.h\n", &mut |_| Ok(())).is_err());
    }

    #[test]
    fn a_guest_path_finds_its_laid_root() {
        let laid = [
            Laid { guest: "/package", host: "/Users/a/tempo/x", digest: [1; 32], name: "package" },
            Laid { guest: "/target/debug/build/x-1/out", host: "/w/out/k", digest: [2; 32], name: "OUT_DIR" },
        ];
        let at = |guest: &'static str| laid_of(laid, guest).map(|(l, rest)| (l.name, rest));
        assert_eq!(at("/package/src/a.c"), Some(("package", "/src/a.c")));
        assert_eq!(at("/packages/a.c"), None);
        assert_eq!(at("/target/debug/build/x-1/out"), Some(("OUT_DIR", "")));
        let mut buf = [0u8; PATH_MOST];
        assert_eq!(join(&mut buf, &["/w", "/a"]), Some("/w/a"));
        let long = "x".repeat(PATH_MOST);
        assert_eq!(join(&mut buf, &["/", &long]), None);
    }

    #[test]
    fn linux_sysroot_flags_handle_fhs_and_nixos_flat_sysroots() {
        let alloc = blaze_own::testing::heap().alloc();
        let flags = |sdk_host: &str| {
            let out = with alloc = alloc {
                let mut out = crate::guarded::Scratch::new();
                push_linux_sysroot_flags(sdk_host, &mut out);
                out
            };
            out.iter().map(|s| s.0.as_str().to_owned()).collect::<std::vec::Vec<_>>()
        };
        assert_eq!(flags("/usr"), ["--sysroot=/"]);
        assert_eq!(flags("/tmp/fake/usr"), ["--sysroot=/tmp/fake"]);
        assert_eq!(
            flags("/nix/store/abc-glibc-2.44-dev"),
            [
                "--sysroot=/nix/store/abc-glibc-2.44-dev",
                "-idirafter",
                "/nix/store/abc-glibc-2.44-dev/include",
            ]
        );
        assert_eq!(
            flags("/opt/sysroot"),
            ["--sysroot=/opt/sysroot", "-idirafter", "/opt/sysroot/include"]
        );
    }
}
