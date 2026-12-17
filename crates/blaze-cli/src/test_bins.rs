//! Workspace binary launcher stubs (`CARGO_BIN_EXE_<name>`) for `blaze test` (`test.md` piece 17).
//!
//! No executable binary is compiled or written to disk (bottom.md section 11). For each workspace
//! `[[bin]]` exposed via `CARGO_BIN_EXE_<name>` to any selected integration-test/benchmark suite,
//! `blaze test`:
//! 1. Creates a short, user-private (`0o700`) socket directory `/tmp/bzb-<nonce>` (independent of
//!    `$HOME` length, always well within `sockaddr_un::sun_path`'s 104/108-byte limit), binds a
//!    non-blocking `AF_UNIX` listener at `<sock_dir>/s`, and authenticates every accepted peer's
//!    effective UID (`SO_PEERCRED` / `getpeereid`).
//! 2. Places ONE shared self-describing launcher stub per workspace binary under
//!    `/tmp/bzb-<nonce>-s/<bin_id>` (patching `blaze-launcher`'s `EMBEDDED_STUB_SLOT` and updating
//!    its Mach-O `LC_CODE_SIGNATURE` ONCE per binary instead of once per test row), then for each
//!    test row hardlinks that single signed inode into
//!    `/tmp/bzb-<nonce>-r<suite>-<row>/<package>/<bin_name>` beside a tiny per-row sidecar
//!    `<bin_name>.blaze-program` carrying `owner=<suite>:<row>` and optional `BZEX01` warm-boot
//!    image coordinates (`image_hex=...`, `image_gen=<u32>`). Stubs remain runnable even if a test
//!    copies `CARGO_BIN_EXE_<name>` to another path without copying the sidecar.
//! 3. After the first cold spawn of a helper binary completes (or immediately at startup from CAS
//!    on warm repeat runs), builds and content-addresses a relocatable `BZEX01` warm-boot slab
//!    (`boot_image.rs`) paired with its `BZBF01` stubbed-slot walk frontier so every subsequent
//!    spawn mmaps the entire warm slab via `BLAZE_LAUNCH_IMAGE` in <1 ms with ~0 RPCs.
//! 4. On Linux, bind-mounts `<mine>/b` read-only at `/target/debug/bin` inside the sandbox's
//!    private mount namespace (`pivot_root`) so `/target/debug/bin/<package>/<bin_name>` is a real
//!    kernel-visible executable file (`File::open`, `std::fs::read`, `/bin/sh -c`, `Command::new`
//!    all work natively) and sets runtime `CARGO_BIN_EXE_<bin_name>` to that exact path. On macOS,
//!    sets runtime `CARGO_BIN_EXE_<bin_name>=<host_stub>`, installs `BLAZE_LAUNCH_BIN_MAP` for
//!    compile-time literal remapping inside `LauncherOwn`, and grants explicit read-only Seatbelt
//!    access to any attached `BZEX01` warm-boot image.
//! 5. Multiplexes all concurrent child binary connections through a sans-I/O protocol state machine
//!    ([`BinProtocol`], capped at [`MAX_CONNS`] peers and [`max_inbox`]/[`MAX_OUTBOX`] wire
//!    buffers) driven by non-blocking `poll` inside [`BinServer::pump`], propagating host-side
//!    serving failures with their `(suite, row)` owner and joining each binary's entered functions
//!    and purity back to its spawning test row.

use core::cell::{Cell, RefCell};
use core::ffi::CStr;
use core::fmt;
use core::time::Duration;

use blaze_engine::code_pool::Child;
use blaze_engine::code_pool::relay::Reply;
use blaze_ladder::code_records::Builder;
use blaze_ladder::run::make_one::{MakeWatch, NamesRecords};
use blaze_ladder::run::special::{Roots, run_roots};
use blaze_ladder::{Covariant, format_covariant};
use blaze_own::Alloc;
use blaze_own::cap::{Box, String, Vec};
use blaze_run::plan::NotKept;
use blaze_screen::Watch;
#[cfg(unix)]
use blaze_sys::posix::io::{PollEvents, PollFd, poll};
use blaze_sys::{Errno, Timespec};
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, FsError, ReadWrite};
use bstd::mem::Frame;
use bstd::path::{Path, PathError};

use crate::code_pool::{MultiSuiteError, MultiSuitePool, PoolClock, SuiteAsker, SuiteFront};
use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::guarded::{Scratch, dedup_sorted};
use crate::run_ids::ReadableRunIds;
use crate::run_parent::{Codes, Needs, ParentError, Tally, WireOut, wire_out};
use crate::store::CommandLent;
use crate::test_cache::EnteredFn;
use crate::test_drive::DriveError;
use crate::test_drive::suite_cache::{
    ChildAnswer, ChildResolver, ChildSent, CrossSuiteVerdict, NeedCode, RetryDecision, SuiteCache,
};
use crate::test_loop::SuiteId;

/// Maximum non-blocking poll/serve bursts per `BinServer::pump` tick so active binaries stream
/// without starving test child turns or delaying `OneEach`'s injected-clock deadline checks.
const PUMP_BURSTS: usize = 64;

/// Maximum bytes read from one binary connection per burst.
const READ_CHUNK: usize = 16 * 1024;

/// Maximum concurrent connected workspace binary peers (rule 18: bounded parent memory).
pub(crate) const MAX_CONNS: usize = 64;

/// Maximum unread/unparsed bytes buffered per peer (one max wire frame plus read headroom).
fn max_inbox() -> usize {
    usize::try_from(blaze_launch::wire::LONGEST_FRAME)
        .unwrap_or(64 * 1024)
        .saturating_add(64 * 1024)
}

/// Maximum queued outbound wire bytes buffered per peer.
const MAX_OUTBOX: usize = 64 * 1024 * 1024;

/// Compaction threshold for already-written outbound prefix bytes.
const OUTBOX_COMPACT_AT: usize = 64 * 1024;

/// Fixed handshake sent by `blaze-launcher` `mode=run`:
/// `[bin_id: u32, suite: u32, row: u32, image_gen: u32]` LE (`image_gen == 0` means no `BZEX01`
/// warm-boot slab was mapped; `image_gen >= 1` names the 1-based `BinBootImage` generation).
const HANDSHAKE_LEN: usize = 16;

/// Maximum `BZEX01` warm-boot slab builds per workspace binary during one `blaze test` command
/// (1st build after the first cold peer finishes + at most 1 richer upgrade, Rule 18).
const MAX_BOOT_IMAGE_REBUILDS: usize = 2;

/// Minimum newly warmed functions before upgrading an already-built `BZEX01` slab mid-run.
const BOOT_IMAGE_UPGRADE_MIN_DELTA: usize = 256;

use crate::launcher_stub::{
    ReadFileError, STUB_SLOT_SIZE, find_stub_slot, patch_stub_slot, read_file_bytes,
    resign_macho_after_patch,
};
#[cfg(test)]
use crate::launcher_stub::{
    STUB_SLOT_HEADER, STUB_SLOT_MAGIC, STUB_SLOT_PATCHED, STUB_SLOT_UNPATCHED, read_be32, read_le32,
};

/// Cached copy of `blaze-launcher` + the unique file offset of its `EMBEDDED_STUB_SLOT`.
/// Reused and patched in-place across test rows so creating self-describing stubs allocates once.
struct LauncherTemplate<'a> {
    bytes: Scratch<'a, u8>,
    slot_offset: usize,
}

/// A workspace binary target ready to be served to tests via a `CARGO_BIN_EXE_<name>` stub.
pub(crate) struct BinSuite<'s, 'h> {
    pub package: &'s str,
    pub bin_name: &'s str,
    pub key: blaze_id::CrateItemKey,
    pub names: NamesRecords<'h>,
    /// Read-only crate handles shared with `code_pool` workers under `Codes::Pooled`.
    pub crates: crate::run_names::RunCrates<'h>,
    pub builder: Builder,
    pub native: Option<crate::engine_native::NativeSend<'s>>,
}

/// Shared `code_pool` multi-suite worker pool handle attached to [`BinServer`] when
/// `blaze test` runs with pooled workers (`Codes::Pooled`).
#[derive(Clone, Copy)]
pub(crate) struct BinPool<'p, 's, 'n> {
    pub pool: &'p MultiSuitePool<'s, 'n>,
    /// First `SuiteId` assigned to helper binaries in `pool` (`suites.len()`).
    pub suite_base: u32,
    /// First `Child` id assigned to helper binary peers in `pool` (`test_children`).
    pub child_base: usize,
    pub shared_alloc: blaze_own::SharedAlloc<'static>,
}

impl BinPool<'_, '_, '_> {
    #[inline]
    fn suite_id(&self, bin_id: usize) -> SuiteId {
        SuiteId(self.suite_base.saturating_add(u32::try_from(bin_id).unwrap_or(u32::MAX)))
    }

    #[inline]
    fn child_of(&self, slot: usize) -> Child {
        Child(self.child_base.saturating_add(slot))
    }
}

/// Why binary launcher stubs could not be prepared before running tests.
pub(crate) enum BinStubError {
    Roots { package: Covariant<'static, String>, bin: Covariant<'static, String>, why: blaze_ladder::run::special::RootsError },
    Parent { package: Covariant<'static, String>, bin: Covariant<'static, String>, why: ParentError },
    Cache(Covariant<'static, Box<DriveError>>),
    Path(PathError),
    Fs(FsError),
    Home(bstd::fs::HomeError),
    Socket { path: Covariant<'static, String>, errno: Errno },
    Stub { path: Covariant<'static, String>, errno: Errno },
    StubSlot { path: Covariant<'static, String>, why: &'static str },
    MachoSignature { path: Covariant<'static, String>, why: &'static str },
    PathInvalid { path: Covariant<'static, String> },
    BootImage { package: Covariant<'static, String>, bin: Covariant<'static, String>, why: crate::boot_image::BootImageError },
}

/// Typed host-side failure while serving code to a spawned workspace binary during `blaze test`.
#[derive(Debug)]
pub(crate) struct BinServeError {
    /// Owning `(suite, row)` from the completed 12-byte handshake, or `None` if the failure
    /// occurred before a valid owner handshake completed.
    pub owner: Option<(u32, u32)>,
    pub package: Covariant<'static, String>,
    pub bin: Covariant<'static, String>,
    pub why: BinServeWhy,
}

#[derive(Debug)]
pub(crate) enum BinServeWhy {
    Parent(ParentError),
    Protocol(&'static str),
    ListenerPoll(Errno),
    Pool(MultiSuiteError),
    CodeLate { waited: u64 },
    /// The binary's code could not be made for an earlier test ([`BinServeWhy::spoils_binary`]):
    /// this peer is refused at its handshake, and nothing is made for it again (no retry, rule 3).
    Unservable,
    /// Building, loading, or materializing a `BZEX01` warm-boot image failed (rule 3: no fallback).
    BootImage(Covariant<'static, String>),
}

impl BinServeWhy {
    /// Whose the failure is (blaze-ladder scope.rs's rule): a refusal of the binary's code or a
    /// bound one peer passed is the spawning test's NOT RUN (rule 20); the listener's kernel
    /// error and a fault of the store, the wire or the parent's invariants stop the suite.
    pub(crate) fn scope(&self) -> blaze_ladder::scope::Scope {
        use blaze_ladder::scope::Scope;
        match self {
            BinServeWhy::Parent(err) => err.scope(),
            BinServeWhy::Protocol(_) | BinServeWhy::Unservable => Scope::One,
            BinServeWhy::ListenerPoll(_)
            | BinServeWhy::Pool(_)
            | BinServeWhy::CodeLate { .. }
            | BinServeWhy::BootImage(_) => Scope::Suite,
        }
    }

    /// Whether the binary's own code could not be made: every later peer of the same binary is
    /// refused ([`BinServeWhy::Unservable`]) rather than made again. A bound one peer passed
    /// (`Protocol`) spoils that peer only.
    pub(crate) fn spoils_binary(&self) -> bool {
        matches!(self, BinServeWhy::Parent(err) if err.scope() == blaze_ladder::scope::Scope::One)
    }
}

impl BinServeError {
    /// The spawning test's NOT RUN, not the suite's stop: an owner is named and the failure is
    /// one test's ([`BinServeWhy::scope`]).
    pub(crate) fn is_tests(&self) -> bool {
        self.owner.is_some() && self.why.scope() == blaze_ladder::scope::Scope::One
    }
}

impl fmt::Display for BinServeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.why {
            BinServeWhy::Parent(err) => write!(f, "binary `{}/{}` code serving failed: {err}", self.package, self.bin),
            BinServeWhy::Protocol(msg) => write!(f, "binary `{}/{}` protocol limit exceeded: {msg}", self.package, self.bin),
            BinServeWhy::ListenerPoll(errno) => write!(f, "binary server listener poll failed: {errno}"),
            BinServeWhy::Pool(err) => write!(f, "binary `{}/{}` code_pool failed: {err}", self.package, self.bin),
            BinServeWhy::CodeLate { waited } => write!(
                f,
                "binary `{}/{}` code worker did not answer within {}.{} s (rule 18)",
                self.package,
                self.bin,
                waited / 1_000_000_000,
                waited % 1_000_000_000 / 100_000_000
            ),
            BinServeWhy::Unservable => write!(
                f,
                "binary `{}/{}` could not be served: its code could not be made for an earlier test, whose NOT RUN line says why; it is not made again",
                self.package, self.bin
            ),
            BinServeWhy::BootImage(why) => write!(
                f,
                "binary `{}/{}` warm-boot image (BZEX01) failed: {why}",
                self.package, self.bin
            ),
        }
    }
}

fn owned_text(s: &str, alloc: Alloc<'static>) -> Covariant<'static, String> {
    with alloc = alloc { Covariant::new(String::from_str(s), alloc) }
}

fn owned_boot_err(why: crate::boot_image::BootImageError, alloc: Alloc<'static>) -> Covariant<'static, String> {
    let s = format_covariant(alloc, format_args!("{why}"));
    bstd::error::ignored(why, Ignore::BootImageReported);
    s
}

impl fmt::Debug for BinStubError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for BinStubError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BinStubError::Roots { package, bin, why } => {
                write!(f, "CARGO_BIN_EXE stub for `{package}/{bin}`: computing program roots: {why}")
            }
            BinStubError::Parent { package, bin, why } => {
                write!(f, "CARGO_BIN_EXE stub for `{package}/{bin}`: {why}")
            }
            BinStubError::Cache(why) => write!(f, "CARGO_BIN_EXE stub verified cache: {}", &***why),
            BinStubError::Path(why) => write!(f, "CARGO_BIN_EXE stub path: {why}"),
            BinStubError::Fs(why) => write!(f, "CARGO_BIN_EXE stub folder/file: {why}"),
            BinStubError::Home(why) => write!(f, "CARGO_BIN_EXE stub folder: {why}"),
            BinStubError::Socket { path, errno } => {
                write!(f, "CARGO_BIN_EXE binary server socket `{path}`: {errno}")
            }
            BinStubError::Stub { path, errno } => {
                write!(f, "CARGO_BIN_EXE launcher stub `{path}`: {errno}")
            }
            BinStubError::StubSlot { path, why } => {
                write!(f, "CARGO_BIN_EXE launcher stub `{path}` embedded slot: {why}")
            }
            BinStubError::MachoSignature { path, why } => {
                write!(f, "CARGO_BIN_EXE launcher stub `{path}` Mach-O code signature: {why}")
            }
            BinStubError::PathInvalid { path } => {
                write!(f, "CARGO_BIN_EXE path `{path}` is too long or contains a NUL byte")
            }
            BinStubError::BootImage { package, bin, why } => {
                write!(f, "CARGO_BIN_EXE warm-boot image for `{package}/{bin}`: {why}")
            }
        }
    }
}

/// RAII cleanup for the private `/tmp/bzb-<nonce>` socket directory so partial setup failures
/// and normal drops never leave stale directories or sockets behind.
#[cfg(unix)]
struct PrivateSocketDir {
    dir: Covariant<'static, String>,
    socket: Covariant<'static, String>,
    tables: Alloc<'static>,
}

#[cfg(unix)]
impl Drop for PrivateSocketDir {
    fn drop(&mut self) {
        use blaze_sys::posix::proc::Unlink;
        remove_in_cleanup(self.socket.as_str(), Unlink::File, self.tables);
        remove_in_cleanup(self.dir.as_str(), Unlink::Dir, self.tables);
    }
}

/// Why test_bins.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A private `/tmp/bzb-<nonce>` path held by a cleanup guard could not be made a C string:
    /// the guard's drop has no caller to give it to, and the path was made by this file and
    /// opened through the same conversion, so it cannot fail here unless it already failed there.
    CleanupPath,
    CleanupUnlink,
    /// A `BootImageError` whose full formatted display message was captured into
    /// `BinServeWhy::BootImage` for propagation to the caller.
    BootImageReported,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupUnlink => "cleanup-unlink: a drop guard could not unlink its nonce-specific path",
            Ignore::CleanupPath => "cleanup-path: a cleanup guard's own /tmp/bzb path could not be made a C string in its drop, which has no caller; the same conversion made the path",
            Ignore::BootImageReported => "boot-image-reported: BootImageError was formatted into BinServeWhy::BootImage and propagated to the caller",
        }
    }
}

/// Removes `path` (a file or an empty directory, `how`) from a cleanup guard's drop: best effort,
/// as a drop has no caller to give a failure to. The kernel's refusal is lost the same way: a
/// stale `/tmp/bzb-<nonce>` entry is named by its nonce and harms no later run.
#[cfg(unix)]
fn remove_in_cleanup(path: &str, how: blaze_sys::posix::proc::Unlink, tables: Alloc<'static>) {
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::unlink_at;
    let removed = with_cstr(path, tables, |c| {
        if let Err(errno) = unlink_at(CWD, blaze_sys::Path::new(c), how) {
            bstd::error::ignored(errno, Ignore::CleanupUnlink);
        }
        Ok(())
    });
    match removed {
        Ok(()) => {}
        Err(why) => bstd::error::ignored(why, Ignore::CleanupPath),
    }
}

/// RAII cleanup for the private, shell-token-safe `/tmp/bzb-<nonce>-b` stub directory (contains
/// strictly `[a-zA-Z0-9/_.-]`, independent of `$HOME`, so unquoted/quoted shell invocations on
/// macOS never split or interpret spaces/metacharacters from `$HOME`, and Linux mounts it strictly
/// read-only at `/target/debug/bin` separately from the socket directory).
#[cfg_attr(not(unix), expect(dead_code, reason = "constructed only by Unix BinServer::prepare_row_stubs"))]
pub(crate) struct PrivateBinsDir {
    dir: Covariant<'static, String>,
    pkg_dirs: Scratch<'static, Covariant<'static, String>>,
    files: Scratch<'static, Covariant<'static, String>>,
    tables: Alloc<'static>,
}

impl PrivateBinsDir {
    pub(crate) fn dir_str(&self) -> &str {
        self.dir.as_str()
    }
}

#[cfg(unix)]
impl Drop for PrivateBinsDir {
    fn drop(&mut self) {
        use blaze_sys::posix::proc::Unlink;
        for file in self.files.iter().rev() {
            remove_in_cleanup(file.as_str(), Unlink::File, self.tables);
        }
        for pkg in self.pkg_dirs.iter().rev() {
            remove_in_cleanup(pkg.as_str(), Unlink::Dir, self.tables);
        }
        remove_in_cleanup(self.dir.as_str(), Unlink::Dir, self.tables);
    }
}

/// RAII cleanup for the private `/tmp/bzb-<nonce>-s` shared signed-stub directory holding at most
/// ONE patched and Mach-O-signed `blaze-launcher` binary per workspace binary (`bin_id`).
#[cfg(unix)]
struct PrivateSharedStubsDir {
    dir: Covariant<'static, String>,
    files: Scratch<'static, Covariant<'static, String>>,
    tables: Alloc<'static>,
}

#[cfg(unix)]
impl Drop for PrivateSharedStubsDir {
    fn drop(&mut self) {
        use blaze_sys::posix::proc::Unlink;
        for file in self.files.iter().rev() {
            remove_in_cleanup(file.as_str(), Unlink::File, self.tables);
        }
        remove_in_cleanup(self.dir.as_str(), Unlink::Dir, self.tables);
    }
}

/// Lazily materialized pool of ONE shared signed launcher binary per `bin_id`, hardlinked into
/// each test row directory without copying, patching, or Mach-O re-signing per row.
#[cfg(unix)]
struct SharedStubsPool<'a> {
    dir_guard: Option<PrivateSharedStubsDir>,
    dir_handle: Option<Dir<ReadWrite>>,
    stubs: Scratch<'a, Option<Covariant<'a, String>>>,
    signed_count: usize,
}

#[cfg(unix)]
impl<'a> SharedStubsPool<'a> {
    fn new(bin_count: usize, alloc: Alloc<'a>) -> Self {
        let mut stubs = with alloc = alloc { Scratch::with_capacity(bin_count) };
        for _ in 0..bin_count {
            with alloc = alloc {
                stubs.push(None);
            }
        }
        Self {
            dir_guard: None,
            dir_handle: None,
            stubs,
            signed_count: 0,
        }
    }
}

/// Per-test-row materialized launcher stubs (hardlinked to the shared signed binary) + tiny
/// per-row sidecars (`owner=<suite>:<row>` + optional `BZEX01` coordinates), cleaned up
/// automatically when the test row finishes.
pub(crate) struct RowStubs<'f> {
    pub guard: PrivateBinsDir,
    pub env_pairs: Scratch<'f, (&'f str, &'f str)>,
    pub bin_map: Option<Covariant<'f, String>>,
    /// Materialized `BZEX01` warm-boot image paths referenced by this row's sidecars so macOS
    /// Seatbelt grants explicit read-only access to each image path.
    pub boot_images: Scratch<'f, &'f str>,
}

/// One materialized `BZEX01` warm-boot slab generation attached to a [`BinRuntime`].
struct BinBootImage<'a> {
    generation: u32,
    path: Covariant<'a, String>,
    path_hex: Covariant<'a, String>,
    rec_key: blaze_cas::Key,
    warm_count: usize,
}

struct BinRuntime<'a, 'h, 'm> {
    package: &'a str,
    bin_name: &'a str,
    cache_id: blaze_ids::ContentId,
    env_name: Covariant<'a, String>,
    guest_path: Covariant<'a, String>,
    entry_line: Covariant<'a, String>,
    roots: Roots<'static>,
    entry_sym: [u8; 32],
    native: Option<crate::engine_native::NativeSend<'a>>,
    suite_cache: RefCell<SuiteCache<'h>>,
    /// One command-lifetime `HomeCodeStore` per helper binary: keeps all observed code entries and
    /// pointers pinned across frames/spawns and flushes `ensure_persisted()` + `record_code_keys()`
    /// ONCE in [`BinServer::save_verified`] instead of per `Up::Need` frame (avoids O(frames)
    /// `stat`+`pread` head generation probes).
    codes: RefCell<HomeCodeStore<'m, bstd::io::LentDriver>>,
    boot_key: Option<crate::boot_image::ImageKey>,
    boot_geom: Option<crate::boot_image::Geometry>,
    boot_images: RefCell<Scratch<'a, BinBootImage<'a>>>,
    boot_root: RefCell<Option<crate::boot_image::WarmRoot>>,
    boot_from_cas: bool,
    boot_rebuilds: Cell<usize>,
}

#[derive(Clone, Copy)]
struct BinParked {
    since: Duration,
    symbol: [u8; 32],
    row: usize,
    epoch: u64,
    peer: bool,
    private_retry: bool,
}

enum BinCame {
    Made,
    RetrySuitePrivate,
    Failed(ParentError),
    Late { waited: u64 },
}

struct RealSession<'a, 'p, 's, 'n> {
    slot: usize,
    needs: Needs<'a>,
    child_sent: ChildSent<'a>,
    tally: Tally,
    parked: Option<BinParked>,
    /// RAII child-lifetime guard withdrawing this peer's `Child` slot from `MultiSuitePool`
    /// whenever the peer is reaped or `BinServer` drops.
    _asker: Option<SuiteAsker<'p, 's, 'n>>,
}

/// Sans-I/O backend seam driven by [`BinProtocol`] (production: [`RealBackend`] over
/// [`SuiteCache`] + `Needs`; DST: deterministic simulated backend with fault injection).
trait BinBackend<'a> {
    type Session;

    fn bin_count(&self) -> usize;
    fn bin_names(&self, bin_id: usize) -> (&str, &str);

    /// Initializes per-peer state once the 16-byte handshake completes, writing initial frames
    /// (`Down::Native`, `Down::Personality`, bounded warm prepublish) into `outbox` — or syncing
    /// directly with the peer's mapped `BZEX01` warm-boot slab when `image_gen > 0`.
    #[expect(clippy::too_many_arguments, reason = "pure protocol handshake step over one peer's slot and buffers")]
    fn on_handshake(
        &mut self,
        slot: usize,
        bin_id: usize,
        owner: Option<(u32, u32)>,
        image_gen: u32,
        keep: &mut Result<(), NotKept>,
        keep_detail: &mut Option<Covariant<'static, String>>,
        outbox: &mut WireOut<Alloc<'a>>,
        out_at: usize,
        max_outbox: usize,
    ) -> Result<Self::Session, BinServeError>;

    /// Serves one complete frame from `inbox` into `outbox`, returning `(bytes_consumed, stop_loop)`.
    /// Returns `(0, true)` when `inbox` holds an incomplete frame waiting for more bytes.
    #[expect(clippy::too_many_arguments, reason = "pure protocol step over one peer's buffers and evidence")]
    fn serve_frame(
        &mut self,
        bin_id: usize,
        owner: Option<(u32, u32)>,
        session: &mut Self::Session,
        inbox: &[u8],
        outbox: &mut WireOut<Alloc<'a>>,
        out_at: usize,
        max_outbox: usize,
        keep: &mut Result<(), NotKept>,
        keep_detail: &mut Option<Covariant<'static, String>>,
        entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
    ) -> Result<(usize, bool), BinServeError>;
}

struct PeerConn<'a, S, T> {
    id: u64,
    slot: usize,
    transport: T,
    bin_id: Option<usize>,
    owner: Option<(u32, u32)>,
    handshake: [u8; HANDSHAKE_LEN],
    handshake_len: usize,
    session: Option<S>,
    inbox: WireOut<Alloc<'a>>,
    outbox: WireOut<Alloc<'a>>,
    out_at: usize,
    keep: Result<(), NotKept>,
    keep_detail: Option<Covariant<'static, String>>,
    entered_fns: Scratch<'a, EnteredFn<'a>>,
    eof: bool,
    dead: bool,
}

struct OwnerEvidence<'a> {
    suite: u32,
    row: u32,
    keep: Result<(), NotKept>,
    keep_detail: Option<Covariant<'static, String>>,
    entered_fns: Scratch<'a, EnteredFn<'a>>,
}

/// Result of non-blockingly checking the binary server's listening socket before finalizing a
/// finishing test row's cache decision.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ListenerPoll {
    /// No peer is queued on the listener.
    Idle,
    /// At least one unaccepted peer is queued on the listener.
    Queued,
    /// Polling the listener failed with a kernel error (`Errno`) or error revents (`ERR`/`NVAL`).
    Err(Errno),
}

/// Sans-I/O interpretation of a non-blocking `poll` result on the listening socket.
#[cfg(unix)]
fn interpret_listener_poll(
    res: Result<usize, Errno>,
    found: blaze_sys::posix::io::PollEvents,
) -> ListenerPoll {
    use blaze_sys::posix::io::PollEvents;
    match res {
        Err(errno) => ListenerPoll::Err(errno),
        Ok(_) if found.contains(PollEvents::ERR) || found.contains(PollEvents::NVAL) => {
            ListenerPoll::Err(Errno::BadF)
        }
        Ok(ready) if ready > 0 && found.contains(PollEvents::IN) => ListenerPoll::Queued,
        Ok(_) => ListenerPoll::Idle,
    }
}

/// Sans-I/O multi-peer binary stub protocol state machine (rule 14: sans-io-cores).
///
/// Owns peer admission (`same_uid` + `max_conns`), incremental 12-byte handshake assembly,
/// bounded per-peer inbox/outbox buffers, outbound flush compaction, connection reaping, and
/// per-owner `(suite, row)` evidence joining (marking any row with a still-live helper connection
/// unkeepable so post-exit helper work can never be silently omitted from a cached test).
struct BinProtocol<'a, S, T> {
    next_id: u64,
    max_conns: usize,
    max_inbox: usize,
    max_outbox: usize,
    conns: Scratch<'a, PeerConn<'a, S, T>>,
    /// Active and free relay slots together cover a dense prefix. Swap-removing a peer
    /// changes its replacement's index, never the replacement's relay slot.
    free_slots: Scratch<'a, usize>,
    evidence: Scratch<'a, OwnerEvidence<'a>>,
    /// The binaries whose code could not be made ([`BinServeWhy::spoils_binary`]), each once:
    /// a later peer of one is refused at its handshake, never served again (no retry).
    unservable: Covariant<'a, blaze_hash::cap::Set<usize>>,
    tables: Alloc<'static>,
    alloc: Alloc<'a>,
}

impl<'a, S, T> BinProtocol<'a, S, T> {
    fn new(
        max_conns: usize,
        max_inbox: usize,
        max_outbox: usize,
        tables: Alloc<'static>,
        alloc: Alloc<'a>,
    ) -> Self {
        BinProtocol {
            next_id: 1,
            max_conns,
            max_inbox,
            max_outbox,
            conns: with alloc = alloc { Scratch::new() },
            free_slots: with alloc = alloc { Scratch::new() },
            evidence: with alloc = alloc { Scratch::new() },
            unservable: Covariant::new(blaze_hash::cap::Set::new(), alloc),
            tables,
            alloc,
        }
    }

    fn conns(&self) -> &[PeerConn<'a, S, T>] {
        self.conns.as_slice()
    }

    fn conns_mut(&mut self) -> &mut [PeerConn<'a, S, T>] {
        self.conns.as_mut_slice()
    }

    fn conn(&self, idx: usize) -> Option<&PeerConn<'a, S, T>> {
        self.conns.get(idx)
    }

    fn conn_mut(&mut self, idx: usize) -> Option<&mut PeerConn<'a, S, T>> {
        self.conns.get_mut(idx)
    }

    fn mark_unservable(&mut self, bin_id: usize) {
        with alloc = self.alloc {
            self.unservable.insert(bin_id);
        }
    }

    fn is_unservable(&self, bin_id: usize) -> bool {
        self.unservable.contains(&bin_id)
    }

    /// Admits a newly accepted peer iff `same_uid` holds and active connections are below
    /// `max_conns` (rule 18). Returns the monotonic peer id when accepted, or `None` after
    /// dropping `transport`.
    fn accept(&mut self, same_uid: bool, transport: T) -> Option<u64> {
        if !same_uid || self.conns.len() >= self.max_conns {
            drop(transport);
            return None;
        }
        let slot = self.free_slots.pop().unwrap_or(self.conns.len());
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        with alloc = self.alloc {
            self.conns.push(PeerConn {
                id,
                slot,
                transport,
                bin_id: None,
                owner: None,
                handshake: [0u8; HANDSHAKE_LEN],
                handshake_len: 0,
                session: None,
                inbox: wire_out(self.alloc),
                outbox: wire_out(self.alloc),
                out_at: 0,
                keep: Ok(()),
                keep_detail: None,
                entered_fns: Scratch::new(),
                eof: false,
                dead: false,
            });
        }
        Some(id)
    }

    fn pending_out(&self, idx: usize) -> &[u8] {
        self.conns
            .get(idx)
            .and_then(|c| c.outbox.get(c.out_at..))
            .unwrap_or(&[])
    }

    fn inbox_room(&self, idx: usize) -> usize {
        let Some(conn) = self.conns.get(idx) else { return 0 };
        if conn.bin_id.is_none() {
            // Allow reading the remaining handshake bytes plus up to `max_inbox + 1` so an
            // immediate overflow after the handshake is detected cleanly on the next `feed_bytes`.
            let hs_left = HANDSHAKE_LEN.saturating_sub(conn.handshake_len);
            hs_left.saturating_add(self.max_inbox).saturating_add(1)
        } else {
            self.max_inbox.saturating_sub(conn.inbox.len()).saturating_add(1)
        }
    }

    fn ack_out(&mut self, idx: usize, wrote: usize) -> bool {
        let Some(conn) = self.conns.get_mut(idx) else { return false };
        if wrote == 0 {
            return false;
        }
        conn.out_at = conn.out_at.saturating_add(wrote).min(conn.outbox.len());
        if conn.out_at >= conn.outbox.len() {
            conn.outbox.clear();
            conn.out_at = 0;
        } else if conn.out_at > OUTBOX_COMPACT_AT {
            let left = conn.outbox.len() - conn.out_at;
            conn.outbox.copy_within(conn.out_at.., 0);
            conn.outbox.truncate(left);
            conn.out_at = 0;
        }
        if conn.eof && conn.out_at >= conn.outbox.len() {
            conn.dead = true;
        }
        true
    }

    fn on_eof(&mut self, idx: usize) {
        if let Some(conn) = self.conns.get_mut(idx) {
            conn.eof = true;
            if conn.out_at >= conn.outbox.len() {
                conn.dead = true;
            }
        }
    }

    fn on_io_error(&mut self, idx: usize) {
        if let Some(conn) = self.conns.get_mut(idx) {
            conn.dead = true;
        }
    }

    /// Feeds `chunk` bytes received from peer `idx` through handshake assembly, bounded inbox
    /// buffering, and backend frame serving. Marks the peer dead on unknown `bin_id` or any
    /// `BinServeError`.
    fn feed_bytes<B: BinBackend<'a, Session = S>>(
        &mut self,
        idx: usize,
        chunk: &[u8],
        backend: &mut B,
    ) -> Result<bool, BinServeError> {
        let max_inbox = self.max_inbox;
        let max_outbox = self.max_outbox;
        let tables = self.tables;
        let Some(conn) = self.conns.get_mut(idx) else { return Ok(false) };
        if conn.dead {
            return Ok(false);
        }
        let mut rest = chunk;
        let mut progress = false;

        // 1. Complete 16-byte LE `[bin_id, owner_suite, owner_row, image_gen]` handshake.
        if conn.bin_id.is_none() && !rest.is_empty() {
            let need = HANDSHAKE_LEN.saturating_sub(conn.handshake_len);
            let take = need.min(rest.len());
            if let (Some(dst), Some(src)) = (
                conn.handshake.get_mut(conn.handshake_len..conn.handshake_len + take),
                rest.get(..take),
            ) {
                dst.copy_from_slice(src);
                conn.handshake_len += take;
                rest = rest.get(take..).unwrap_or(&[]);
                progress = true;
            }
            if conn.handshake_len == HANDSHAKE_LEN {
                let [b0, b1, b2, b3, s0, s1, s2, s3, r0, r1, r2, r3, g0, g1, g2, g3] = conn.handshake;
                let id = usize::try_from(u32::from_le_bytes([b0, b1, b2, b3])).unwrap_or(usize::MAX);
                let owner_suite = u32::from_le_bytes([s0, s1, s2, s3]);
                let owner_row = u32::from_le_bytes([r0, r1, r2, r3]);
                let image_gen = u32::from_le_bytes([g0, g1, g2, g3]);
                if id >= backend.bin_count() {
                    conn.dead = true;
                    return Ok(progress);
                }
                conn.bin_id = Some(id);
                if owner_suite != u32::MAX && owner_row != u32::MAX {
                    conn.owner = Some((owner_suite, owner_row));
                }
                if self.unservable.contains(&id) {
                    conn.dead = true;
                    let (pkg, bin) = backend.bin_names(id);
                    return Err(BinServeError {
                        owner: conn.owner,
                        package: owned_text(pkg, tables),
                        bin: owned_text(bin, tables),
                        why: BinServeWhy::Unservable,
                    });
                }
                let session = match backend.on_handshake(
                    conn.slot,
                    id,
                    conn.owner,
                    image_gen,
                    &mut conn.keep,
                    &mut conn.keep_detail,
                    &mut conn.outbox,
                    conn.out_at,
                    max_outbox,
                ) {
                    Ok(s) => s,
                    Err(err) => {
                        conn.dead = true;
                        if err.why.spoils_binary() {
                            self.mark_unservable(id);
                        }
                        return Err(err);
                    }
                };
                conn.session = Some(session);
                if conn.outbox.len().saturating_sub(conn.out_at) > max_outbox {
                    conn.dead = true;
                    let (pkg, bin) = backend.bin_names(id);
                    return Err(BinServeError {
                        owner: conn.owner,
                        package: owned_text(pkg, tables),
                        bin: owned_text(bin, tables),
                        why: BinServeWhy::Protocol("peer outbox exceeded MAX_OUTBOX"),
                    });
                }
            }
        }

        // 2. Append remaining payload bytes into the bounded per-peer inbox.
        if !rest.is_empty() && !conn.dead {
            if conn.inbox.len().saturating_add(rest.len()) > max_inbox {
                conn.dead = true;
                let (pkg, bin) = conn
                    .bin_id
                    .filter(|&id| id < backend.bin_count())
                    .map_or(("<unknown>", "<unknown>"), |id| backend.bin_names(id));
                return Err(BinServeError {
                    owner: conn.owner,
                    package: owned_text(pkg, tables),
                    bin: owned_text(bin, tables),
                    why: BinServeWhy::Protocol("peer inbox exceeded MAX_INBOX"),
                });
            }
            conn.inbox.extend_from_slice(rest);
            progress = true;
        }

        // 3. Serve complete frames from `inbox`.
        if let (false, false, Some(bin_id), Some(session)) = (conn.dead, conn.inbox.is_empty(), conn.bin_id, conn.session.as_mut()) {
            // A peer that shook hands before its binary's code failed for another test is not
            // served again either: the binary is diagnosed once, never made again (rule 3).
            if self.unservable.contains(&bin_id) {
                conn.dead = true;
                let (pkg, bin) = backend.bin_names(bin_id);
                return Err(BinServeError {
                    owner: conn.owner,
                    package: owned_text(pkg, tables),
                    bin: owned_text(bin, tables),
                    why: BinServeWhy::Unservable,
                });
            }
            loop {
                match backend.serve_frame(
                    bin_id,
                    conn.owner,
                    session,
                    conn.inbox.as_slice(),
                    &mut conn.outbox,
                    conn.out_at,
                    max_outbox,
                    &mut conn.keep,
                    &mut conn.keep_detail,
                    &mut conn.entered_fns,
                ) {
                    Ok((0, _)) => break,
                    Ok((taken, stop)) => {
                        let Some(left) = conn.inbox.len().checked_sub(taken) else {
                            conn.dead = true;
                            let (pkg, bin) = backend.bin_names(bin_id);
                            return Err(BinServeError {
                                owner: conn.owner,
                                package: owned_text(pkg, tables),
                                bin: owned_text(bin, tables),
                                why: BinServeWhy::Protocol("peer consumed more bytes than its inbox held"),
                            });
                        };
                        conn.inbox.copy_within(taken.., 0);
                        conn.inbox.truncate(left);
                        progress = true;
                        if conn.outbox.len().saturating_sub(conn.out_at) > max_outbox {
                            conn.dead = true;
                            let (pkg, bin) = backend.bin_names(bin_id);
                            return Err(BinServeError {
                                owner: conn.owner,
                                package: owned_text(pkg, tables),
                                bin: owned_text(bin, tables),
                                why: BinServeWhy::Protocol("peer outbox exceeded MAX_OUTBOX"),
                            });
                        }
                        if stop || conn.inbox.is_empty() {
                            break;
                        }
                    }
                    Err(err) => {
                        conn.dead = true;
                        if err.why.spoils_binary() {
                            self.mark_unservable(bin_id);
                        }
                        return Err(err);
                    }
                }
            }
        }
        Ok(progress)
    }

    /// Reaps every dead peer, moving its accumulated `(suite, row)` evidence into `self.evidence`
    /// and invoking `on_reap` with its `(bin_id, session)` before dropping the peer.
    fn reap_dead_with(&mut self, mut on_reap: impl FnMut(Option<usize>, &mut S)) {
        let mut i = 0;
        while i < self.conns.len() {
            if self.conns.get(i).map_or(false, |c| c.dead) {
                let mut dead = self.conns.remove_swap(i);
                if let Some(session) = dead.session.as_mut() {
                    on_reap(dead.bin_id, session);
                }
                with alloc = self.alloc {
                    self.free_slots.push(dead.slot);
                }
                if let Some((suite, row)) = dead.owner {
                    with alloc = self.alloc {
                        self.evidence.push(OwnerEvidence {
                            suite,
                            row,
                            keep: dead.keep,
                            keep_detail: dead.keep_detail,
                            entered_fns: dead.entered_fns,
                        });
                    }
                }
            } else {
                i += 1;
            }
        }
    }

    /// Reaps every dead peer, moving its accumulated `(suite, row)` evidence into `self.evidence`.
    #[cfg(test)]
    fn reap_dead(&mut self) {
        self.reap_dead_with(|_, _| {});
    }

    /// Joins entered functions and purity recorded by workspace binaries spawned under
    /// `(suite, row)` into the spawning test's `entered_fns` and `keep` verdict.
    ///
    /// Propagates any listener readiness check failure as a typed [`BinServeError`] (rule 3).
    /// Conservatively marks the row unkeepable (`Err(NotKept::Untraced)` unless already impure)
    /// whenever ANY helper connection might still produce post-exit work for this row:
    /// - a live connection owned by `(suite, row)` (`!conn.dead && conn.owner == Some((suite, row))`),
    /// - a live connection whose 12-byte handshake has not completed yet (`!conn.dead && conn.bin_id.is_none()`), or
    /// - an unaccepted peer queued on the listening socket (`ListenerPoll::Queued`).
    /// (Any test process that actually calls `posix_spawn`/`fork`/`clone` is also already marked
    /// `Err(NotKept::Foreign)` at the syscall boundary before this join runs.)
    fn drain_owner_evidence(
        &mut self,
        suite: u32,
        row: u32,
        listener: ListenerPoll,
        entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
        keep: &mut Result<(), NotKept>,
        keep_detail: &mut Option<Covariant<'static, String>>,
    ) -> Result<(), BinServeError> {
        match listener {
            ListenerPoll::Err(errno) => {
                return Err(BinServeError {
                    owner: Some((suite, row)),
                    package: owned_text("<listener>", self.tables),
                    bin: owned_text("<listener>", self.tables),
                    why: BinServeWhy::ListenerPoll(errno),
                });
            }
            ListenerPoll::Queued => {
                if keep.is_ok() {
                    *keep = Err(NotKept::Untraced);
                }
            }
            ListenerPoll::Idle => {}
        }
        for conn in self.conns.iter_mut() {
            if !conn.dead && conn.bin_id.is_none() {
                if keep.is_ok() {
                    *keep = Err(NotKept::Untraced);
                }
            } else if conn.owner == Some((suite, row)) {
                if !conn.dead {
                    if keep.is_ok() {
                        *keep = Err(conn.keep.err().unwrap_or(NotKept::Untraced));
                        if let Some(detail) = conn.keep_detail.as_ref() {
                            *keep_detail = Some(owned_text(detail.as_str(), self.tables));
                        }
                    }
                } else if let (Err(why), true) = (conn.keep, keep.is_ok()) {
                    *keep = Err(why);
                    if let Some(detail) = conn.keep_detail.as_ref() {
                        *keep_detail = Some(owned_text(detail.as_str(), self.tables));
                    }
                }
                while let Some(entry) = conn.entered_fns.pop() {
                    with alloc = self.alloc {
                        entered_fns.push(entry);
                    }
                }
            }
        }
        let mut i = 0;
        while i < self.evidence.len() {
            let matches = self.evidence.get(i).map_or(false, |ev| ev.suite == suite && ev.row == row);
            if matches {
                let mut ev = self.evidence.remove_swap(i);
                if let (Err(why), true) = (ev.keep, keep.is_ok()) {
                    *keep = Err(why);
                    if keep_detail.is_none() {
                        *keep_detail = ev.keep_detail.take();
                    }
                }
                while let Some(entry) = ev.entered_fns.pop() {
                    with alloc = self.alloc {
                        entered_fns.push(entry);
                    }
                }
            } else {
                i += 1;
            }
        }
        Ok(())
    }
}

fn release_session_parked(
    bins: &[BinRuntime<'_, '_, '_>],
    bin_id: Option<usize>,
    session: &mut RealSession<'_, '_, '_, '_>,
) {
    let (Some(bin_id), Some(park)) = (bin_id, session.parked.take()) else { return };
    if park.peer {
        return;
    }
    let Some(bin) = bins.get(bin_id) else { return };
    if let Ok(mut sc) = bin.suite_cache.try_borrow_mut() {
        sc.release_in_flight(park.row, park.epoch, park.private_retry);
    }
}

struct RealBackend<'r, 'a, 'h, 'm, 'p, 's, 'n> {
    bins: &'r [BinRuntime<'a, 'h, 'm>],
    cx: &'r Cx,
    lent: &'m CommandLent,
    clock: PoolClock<'r>,
    ids: &'r ReadableRunIds<'h>,
    watch: &'r dyn Watch,
    pool: Option<BinPool<'p, 's, 'n>>,
    tables: Alloc<'static>,
    alloc: Alloc<'a>,
}

impl<'a, 'h, 'm, 'p, 's, 'n> BinBackend<'a> for RealBackend<'_, 'a, 'h, 'm, 'p, 's, 'n> {
    type Session = RealSession<'a, 'p, 's, 'n>;

    fn bin_count(&self) -> usize {
        self.bins.len()
    }

    fn bin_names(&self, bin_id: usize) -> (&str, &str) {
        self.bins
            .get(bin_id)
            .map_or(("<unknown>", "<unknown>"), |b| (b.package, b.bin_name))
    }

    fn on_handshake(
        &mut self,
        slot: usize,
        bin_id: usize,
        owner: Option<(u32, u32)>,
        image_gen: u32,
        keep: &mut Result<(), NotKept>,
        keep_detail: &mut Option<Covariant<'static, String>>,
        outbox: &mut WireOut<Alloc<'a>>,
        out_at: usize,
        max_outbox: usize,
    ) -> Result<Self::Session, BinServeError> {
        let Some(bin) = self.bins.get(bin_id) else {
            return Err(BinServeError {
                owner,
                package: owned_text("<unknown>", self.tables),
                bin: owned_text("<unknown>", self.tables),
                why: BinServeWhy::Protocol("invalid binary id"),
            });
        };
        let asker = match self.pool {
            Some(bp) => Some(bp.pool.asker(bp.child_of(slot)).map_err(|err| BinServeError {
                owner,
                package: owned_text(bin.package, self.tables),
                bin: owned_text(bin.bin_name, self.tables),
                why: BinServeWhy::Pool(err),
            })?),
            None => None,
        };
        let mut session = RealSession {
            slot,
            needs: Needs::new(self.alloc),
            child_sent: ChildSent::new(self.alloc),
            tally: Tally::default(),
            parked: None,
            _asker: asker,
        };
        let eager_native = bin
            .native
            .map_or(false, |send| send.load_mode == crate::engine_native::NativeLoadMode::Eager);
        if eager_native {
            let detail = format_covariant(self.tables, format_args!("{}: eager native image", bin.bin_name));
            *keep_detail = Some(detail);
        }
        let head = bin.roots.head();
        let make_err = |why| BinServeError {
            owner,
            package: owned_text(bin.package, self.tables),
            bin: owned_text(bin.bin_name, self.tables),
            why: BinServeWhy::Parent(why),
        };
        if image_gen > 0 {
            let boot_info = {
                let imgs = bin.boot_images.borrow();
                usize::try_from(image_gen - 1)
                    .ok()
                    .and_then(|i| imgs.get(i))
                    .map(|img| (img.rec_key, img.warm_count))
            };
            let Some((rec_key, warm_count)) = boot_info else {
                return Err(BinServeError {
                    owner,
                    package: owned_text(bin.package, self.tables),
                    bin: owned_text(bin.bin_name, self.tables),
                    why: BinServeWhy::Protocol("unknown BZEX01 boot image generation"),
                });
            };
            let image_error = |why| BinServeError {
                owner,
                package: owned_text(bin.package, self.tables),
                bin: owned_text(bin.bin_name, self.tables),
                why: BinServeWhy::BootImage(owned_boot_err(why, self.tables)),
            };
            let held = self.lent.get(&rec_key)
                .map_err(|why| image_error(crate::boot_image::BootImageError::Cas(why)))?
                .ok_or_else(|| BinServeError {
                    owner,
                    package: owned_text(bin.package, self.tables),
                    bin: owned_text(bin.bin_name, self.tables),
                    why: BinServeWhy::BootImage(owned_text(
                        "BZEX01 record disappeared from CAS during run",
                        self.tables,
                    )),
                })?;
            if held.tag != blaze_keyed::kind::ReservedTag::Image.tag() {
                return Err(image_error(crate::boot_image::BootImageError::BadSection {
                    what: "binary boot record tag",
                }));
            }
            let view = crate::boot_image::ImageView::verify_record(held.bytes, rec_key).map_err(image_error)?;
            session.needs.load_boot_image_head(&view).map_err(make_err)?;
            let warm_cursor = if bin.boot_from_cas { 0 } else { warm_count };
            session.child_sent.mark_boot_image(&view, warm_cursor);
            // A slab-booted helper skips per-function `Up::Need` RPCs for pre-placed code, so
            // individual `entered_fns` inside the slab are unobserved; mark conservatively unkept.
            *keep = if eager_native { Err(NotKept::Foreign) } else { Err(NotKept::Untraced) };
            if let Some(send) = bin.native {
                if eager_native {
                    session.needs.tell_native_lazy(send.library, send.words, outbox).map_err(make_err)?;
                } else {
                    session.needs.arm_lazy_native(send.library, send.words);
                }
            }
            return Ok(session);
        }

        *keep = if eager_native { Err(NotKept::Foreign) } else { Ok(()) };
        if let Some(send) = bin.native {
            if eager_native {
                session.needs.tell_native(send.library, send.words, outbox).map_err(make_err)?;
            } else {
                session.needs.arm_lazy_native(send.library, send.words);
            }
        }
        session.needs.name_personality(head.personality, outbox).map_err(make_err)?;
        // Pre-publish warm functions already compiled by earlier spawns ONLY when this binary is
        // already impure (native image linked); bounded strictly by `max_outbox` (rule 18).
        if keep.is_err() {
            let cap = out_at.saturating_add(max_outbox);
            bin.suite_cache
                .borrow()
                .prepublish_warm_bounded(
                    bin.entry_sym,
                    head,
                    &mut session.child_sent,
                    &mut session.needs,
                    outbox,
                    &mut session.tally,
                    cap,
                    self.alloc,
                )
                .map_err(make_err)?;
        }
        Ok(session)
    }

    fn serve_frame(
        &mut self,
        bin_id: usize,
        owner: Option<(u32, u32)>,
        session: &mut Self::Session,
        inbox: &[u8],
        outbox: &mut WireOut<Alloc<'a>>,
        out_at: usize,
        max_outbox: usize,
        keep: &mut Result<(), NotKept>,
        keep_detail: &mut Option<Covariant<'static, String>>,
        entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
    ) -> Result<(usize, bool), BinServeError> {
        if session.parked.is_some() {
            return Ok((0, true));
        }
        let Some(bin) = self.bins.get(bin_id) else {
            return Ok((0, true));
        };
        let make_err = |why| BinServeError {
            owner,
            package: owned_text(bin.package, self.tables),
            bin: owned_text(bin.bin_name, self.tables),
            why: BinServeWhy::Parent(why),
        };
        let code_mode = if self.pool.is_some() { Codes::Pooled } else { Codes::Serial };
        let was_keep_ok = keep.is_ok();
        let (served, answer) = {
            let mut codes = bin.codes.borrow_mut();
            let mut resolver = ChildResolver::new(
                &bin.suite_cache,
                &mut session.child_sent,
                &bin.roots,
                bin.entry_sym,
                code_mode,
                self.ids,
                &mut *codes,
                self.cx,
                self.watch,
                &mut session.tally,
                keep,
                keep_detail,
                entered_fns,
                self.alloc,
                self.alloc,
            );
            let served = session.needs.serve(&mut resolver, inbox, outbox);
            let answer = resolver.requested.take();
            (served, answer)
        };
        if let (true, true, Some(raw)) = (was_keep_ok, keep.is_err(), keep_detail.as_ref()) {
            let prefixed = format_covariant(self.tables, format_args!("{}: {}", bin.bin_name, raw.as_str()));
            *keep_detail = Some(prefixed);
        }
        match served {
            Ok(taken) => {
                match answer {
                    Some(ChildAnswer::Unresolved(_)) => return Ok((taken, true)),
                    Some(ChildAnswer::Waiting(need)) => {
                        let Some(bin_pool) = self.pool else {
                            let sym = match need {
                                NeedCode::Ask(ask) => ask.symbol,
                                NeedCode::WaitPeer { symbol, .. } => symbol,
                            };
                            return Err(make_err(ParentError::NotReady { symbol: sym }));
                        };
                        match need {
                            NeedCode::Ask(ask) => {
                                let suite_id = bin_pool.suite_id(bin_id);
                                let job = bin.suite_cache.borrow().job_for(suite_id, &ask, bin_pool.shared_alloc);
                                if let Err(err) = bin_pool.pool.ask(bin_pool.child_of(session.slot), ask.key, job) {
                                    bin.suite_cache.borrow_mut().release_in_flight(ask.row, ask.epoch, false);
                                    return Err(BinServeError {
                                        owner,
                                        package: owned_text(bin.package, self.tables),
                                        bin: owned_text(bin.bin_name, self.tables),
                                        why: BinServeWhy::Pool(err),
                                    });
                                }
                                session.parked = Some(BinParked {
                                    since: self.clock.since_start(),
                                    symbol: ask.symbol,
                                    row: ask.row,
                                    epoch: ask.epoch,
                                    peer: false,
                                    private_retry: false,
                                });
                            }
                            NeedCode::WaitPeer { row, epoch, symbol } => {
                                session.parked = Some(BinParked {
                                    since: self.clock.since_start(),
                                    symbol,
                                    row,
                                    epoch,
                                    peer: true,
                                    private_retry: false,
                                });
                            }
                        }
                        return Ok((taken, true));
                    }
                    Some(ChildAnswer::Ready { .. }) | None => {
                        if taken == 0 {
                            return Ok((0, true));
                        }
                    }
                }
                let warm_len = bin.suite_cache.borrow().warm_len();
                if keep.is_err()
                    && session.child_sent.warm_cursor < warm_len
                    && (was_keep_ok || warm_len.saturating_sub(session.child_sent.warm_cursor) >= 256)
                {
                    session.needs.flush_pending_native(outbox).map_err(make_err)?;
                    let cap = out_at.saturating_add(max_outbox);
                    bin.suite_cache
                        .borrow()
                        .prepublish_warm_bounded(
                            bin.entry_sym,
                            bin.roots.head(),
                            &mut session.child_sent,
                            &mut session.needs,
                            outbox,
                            &mut session.tally,
                            cap,
                            self.alloc,
                        )
                        .map_err(make_err)?;
                }
                Ok((taken, false))
            }
            Err(why) => Err(make_err(why)),
        }
    }
}

/// Active binary stub server owned by `run_dirty` for the duration of one `blaze test` command.
#[cfg(unix)]
pub(crate) struct BinServer<'a, 'h, 'm, 'p, 's, 'n> {
    fs: &'a bstd::fs::Fs,
    records_dir: Dir<ReadWrite>,
    sock_nonce: u64,
    launcher_abs: Covariant<'a, String>,
    store_dir: Covariant<'a, String>,
    store_hex: Covariant<'a, String>,
    cached_launcher: RefCell<Option<LauncherTemplate<'a>>>,
    shared_stubs: RefCell<SharedStubsPool<'a>>,
    sock_dir_guard: PrivateSocketDir,
    listener: blaze_sys::posix::io::OwnedFd,
    bins: Scratch<'a, BinRuntime<'a, 'h, 'm>>,
    pool: Option<BinPool<'p, 's, 'n>>,
    #[cfg(target_os = "macos")]
    natives: Scratch<'a, crate::engine_native::NativeSend<'a>>,
    proto: BinProtocol<'a, RealSession<'a, 'p, 's, 'n>, blaze_sys::posix::io::OwnedFd>,
    pollfds: Scratch<'a, blaze_sys::posix::io::PollFd>,
    /// Failures [`BinServer::pump`] met that are one test's ([`BinServeError::is_tests`]), in the
    /// order met: each peer is already dead; the caller drains them ([`BinServer::not_served`])
    /// and gives each owner its NOT RUN while every other peer goes on being served.
    not_served: Covariant<'a, Vec<BinServeError>>,
    lent: &'m CommandLent,
    tables: Alloc<'static>,
    alloc: Alloc<'a>,
}

#[cfg(unix)]
impl Drop for BinServer<'_, '_, '_, '_, '_, '_> {
    fn drop(&mut self) {
        let bins_ref = self.bins.as_slice();
        for conn in self.proto.conns_mut() {
            if let Some(session) = conn.session.as_mut() {
                release_session_parked(bins_ref, conn.bin_id, session);
            }
        }
    }
}

#[cfg(unix)]
impl<'a, 'h, 'm, 'p, 's, 'n> BinServer<'a, 'h, 'm, 'p, 's, 'n> {
    /// Creates a short private (`0o700`) `/tmp/bzb-<nonce>` socket dir and binds `<sock_dir>/s`
    /// (`0o600`), then initializes per-binary `SuiteCache`s (and loads any cached `BZEX01`
    /// warm-boot slabs from CAS under today's certificate). Per-test-row hardlinks to the single
    /// shared signed launcher stub + tiny per-row sidecars (`owner=<suite>:<row>` + optional
    /// `BZEX01` coordinates) are materialized on demand by [`Self::prepare_row_stubs`].
    #[expect(clippy::too_many_arguments, reason = "prepares the command's binary stub server from run_dirty's capabilities")]
    pub(crate) fn start(
        cx: &Cx,
        fs: &'a bstd::fs::Fs,
        home_root: crate::store::HomeRoot<'_>,
        sock_nonce: u64,
        launcher: &str,
        store: &str,
        bins: &[BinSuite<'a, 'h>],
        bin_fronts: &[SuiteFront],
        pool: Option<BinPool<'p, 's, 'n>>,
        lent: &'m CommandLent,
        certificate: &crate::start_list::Certificate,
        typed: crate::engine_body_record::TypedFrom<'h>,
        tables: Alloc<'static>,
        make_watch: MakeWatch<'static>,
        backing_heads: Option<&blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
        shared_alloc: blaze_own::SharedAlloc<'static>,
        frame: &Frame,
        alloc: Alloc<'a>,
    ) -> Result<BinServer<'a, 'h, 'm, 'p, 's, 'n>, BinStubError> {
        let records_dir = home_root
            .open_subpath(cx, fs, blaze_paths::home::EXTENTS, frame)
            .map_err(BinStubError::Home)?;
        let extents_path = home_root.format_subpath(blaze_paths::home::EXTENTS, frame);
        let extent_dir = with alloc = alloc { Covariant::new(String::from_str(extents_path.as_str()), alloc) };
        let sock_dir_guard = create_private_socket_dir(sock_nonce, tables)?;
        let listener = blaze_sys::posix::net::listen_unix(sock_dir_guard.socket.as_bytes(), 128).map_err(|errno| {
            BinStubError::Socket { path: owned_text(sock_dir_guard.socket.as_str(), tables), errno }
        })?;
        // Lock the socket node itself to owner read/write only (`0o600`) inside the `0o700` dir:
        // a refused chmod stops the suite, named, never serves on a wider socket.
        chmod_path(sock_dir_guard.socket.as_str(), 0o600, tables).map_err(|err| match err {
            BinStubError::Stub { path, errno } => BinStubError::Socket { path, errno },
            other => other,
        })?;

        let mut store_hex = with alloc = alloc { Covariant::new(String::with_capacity(store.len().saturating_mul(2)), alloc) };
        blaze_own::text::format_into(&mut store_hex, format_args!("{}", blaze_hex::Hex(store.as_bytes())));

        let boot_geom = if cfg!(target_arch = "aarch64") {
            Some(crate::boot_image::Geometry::for_host().map_err(|why| BinStubError::BootImage {
                package: owned_text("<host>", tables),
                bin: owned_text("<host>", tables),
                why,
            })?)
        } else {
            None
        };

        let mut runtimes = with alloc = alloc { Scratch::with_capacity(bins.len()) };
        #[cfg(target_os = "macos")]
        let mut natives = with alloc = alloc { Scratch::new() };
        let share_front = pool.is_some() || backing_heads.is_some();

        for (idx, bin) in bins.iter().enumerate() {
            let exports = bin.native.map_or(&[][..], |send| send.items);
            let roots = run_roots(
                bin.names.records,
                bin.names.lang_crates,
                bin.builder.settings.panic,
                exports,
                bin.names.frame,
                tables,
                tables,
            )
            .map_err(|why| BinStubError::Roots {
                package: owned_text(bin.package, tables),
                bin: owned_text(bin.bin_name, tables),
                why,
            })?;
            let head = roots.head();
            let cache_id = crate::test_cache::bin_cache_id(bin.package, bin.bin_name, bin.key, &bin.builder);
            let bin_front = share_front.then(|| {
                bin_fronts.get(idx).map(SuiteFront::handle).unwrap_or_else(|| {
                    std::sync::Arc::new_in(
                        blaze_ladder::front2::program::lazy::SharedLazyFront::new_in(shared_alloc)
                            .with_backing_heads(backing_heads.cloned()),
                        shared_alloc,
                    )
                })
            });
            let mut sc = SuiteCache::new(bin.names, bin.builder, typed, tables, make_watch, bin_front);
            let (closed_set, ws_set) = sc.verified_sets_mut();
            crate::test_cache::load_verified_by_id(lent, cache_id, certificate, closed_set, ws_set)
                .map_err(|why| with alloc = tables {
                    BinStubError::Cache(Covariant::new(Box::new(why), tables))
                })?;
            let entry_sym = sc.root_test(&roots).map_err(|why| BinStubError::Parent {
                package: owned_text(bin.package, tables),
                bin: owned_text(bin.bin_name, tables),
                why,
            })?;

            let boot_key = boot_geom
                .filter(|_| head.line.form != blaze_ladder::run::special::EntryForm::Comptime)
                .map(|geom| {
                    crate::boot_image::ImageKey::for_bin(
                        certificate,
                        cache_id,
                        head,
                        geom,
                        bin.builder.isa,
                        bin.native.map(|send| send.library.0),
                    )
                });
            let mut boot_images = with alloc = alloc { Scratch::new() };
            let mut boot_root = None;
            let mut boot_from_cas = false;
            if let (Some(key), Some(geom)) = (boot_key, boot_geom) {
                match load_cached_bin_boot_image(
                    cx,
                    &records_dir,
                    lent,
                    key,
                    head,
                    geom,
                    extent_dir.as_str(),
                    alloc,
                ) {
                    Ok(Some((img, root, frontier))) => {
                        let seeded = sc.seed_boot_frontier(frontier, alloc).map_err(|why| BinStubError::Parent {
                            package: owned_text(bin.package, tables),
                            bin: owned_text(bin.bin_name, tables),
                            why,
                        })?;
                        if !seeded {
                            return Err(BinStubError::BootImage {
                                package: owned_text(bin.package, tables),
                                bin: owned_text(bin.bin_name, tables),
                                why: crate::boot_image::BootImageError::BadSection { what: "invalid BZBF01 binary frontier" },
                            });
                        }
                        with alloc = alloc {
                            boot_images.push(img);
                        }
                        boot_root = Some(root);
                        boot_from_cas = true;
                    }
                    Ok(None) => {}
                    Err(why) => {
                        return Err(BinStubError::BootImage {
                            package: owned_text(bin.package, tables),
                            bin: owned_text(bin.bin_name, tables),
                            why,
                        });
                    }
                }
            }

            #[cfg(target_os = "macos")]
            if let Some(send) = bin.native.filter(|send| {
                !natives.iter().any(|existing: &crate::engine_native::NativeSend<'_>| existing.hex == send.hex)
            }) {
                with alloc = alloc {
                    natives.push(send);
                }
            }

            let env_name = format_covariant(alloc, format_args!("CARGO_BIN_EXE_{}", bin.bin_name));
            let guest_path = format_covariant(
                alloc,
                format_args!("{}{}/{}", blaze_scope::crate_env::BIN_EXE_ROOT, bin.package, bin.bin_name),
            );
            let entry_line = format_covariant(alloc, format_args!("{}", head.line));
            with alloc = alloc {
                runtimes.push(BinRuntime {
                    package: bin.package,
                    bin_name: bin.bin_name,
                    cache_id,
                    env_name,
                    guest_path,
                    entry_line,
                    roots,
                    entry_sym,
                    native: bin.native,
                    suite_cache: RefCell::new(sc),
                    codes: RefCell::new(HomeCodeStore::new(lent)),
                    boot_key,
                    boot_geom,
                    boot_images: RefCell::new(boot_images),
                    boot_root: RefCell::new(boot_root),
                    boot_from_cas,
                    boot_rebuilds: Cell::new(0),
                });
            }
        }

        let bin_count = runtimes.len();
        Ok(BinServer {
            fs,
            records_dir,
            sock_nonce,
            launcher_abs: with alloc = alloc { Covariant::new(String::from_str(launcher), alloc) },
            store_dir: extent_dir,
            store_hex,
            cached_launcher: RefCell::new(None),
            shared_stubs: RefCell::new(SharedStubsPool::new(bin_count, alloc)),
            sock_dir_guard,
            listener,
            bins: runtimes,
            pool,
            #[cfg(target_os = "macos")]
            natives,
            proto: BinProtocol::new(MAX_CONNS, max_inbox(), MAX_OUTBOX, tables, alloc),
            pollfds: with alloc = alloc { Scratch::new() },
            not_served: Covariant::new(Vec::new(), alloc),
            lent,
            tables,
            alloc,
        })
    }

    /// The failures the pumps since the last call met that are one test's, each once, drained.
    pub(crate) fn not_served(&mut self) -> impl Iterator<Item = BinServeError> + '_ {
        let empty = Covariant::new(Vec::new(), self.alloc);
        core::mem::replace(&mut self.not_served, empty).into_items()
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn sock_dir(&self) -> &str {
        self.sock_dir_guard.dir.as_str()
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn extent_dir(&self) -> &str {
        self.store_dir.as_str()
    }

    /// Persists any newly verified `(instance_key, content_key)` pairs (`BZTV`) and pins any
    /// `BZEX01` warm-boot slabs (+ `BZBF01` frontiers) for each binary served during this command
    /// under today's `certificate`.
    pub(crate) fn save_verified(
        &self,
        lent: &CommandLent,
        certificate: &crate::start_list::Certificate,
    ) -> Result<(), DriveError> {
        let mut toolchain_keys = with alloc = self.alloc { Scratch::new() };
        let mut toolchain_id = None;
        for bin in self.bins.iter() {
            {
                let mut codes = bin.codes.borrow_mut();
                if codes.has_activity() {
                    codes.ensure_persisted().map_err(|why| {
                        DriveError::One(crate::test_drive::OneError::Parent(ParentError::Store {
                            symbol: bin.entry_sym, why,
                        }))
                    })?;
                    let reached = codes.reached();
                    let toolchain_made = codes.toolchain_made();
                    bin.suite_cache
                        .borrow_mut()
                        .record_code_keys(reached.as_slice(), toolchain_made.as_slice());
                }
            }
            let sc = bin.suite_cache.borrow();
            if sc.verified_dirty() || sc.code_keys_dirty() {
                crate::test_cache::save_verified_by_id(
                    lent,
                    bin.cache_id,
                    certificate,
                    sc.verified_closed_pairs(),
                    sc.verified_workspace_pairs(),
                    sc.reached_code_keys(),
                    self.alloc,
                )?;
                toolchain_id = Some(sc.toolchain());
                for key in sc.toolchain_code_keys() {
                    with alloc = self.alloc {
                        toolchain_keys.push(key);
                    }
                }
            }
            if let Some(root) = *bin.boot_root.borrow() {
                crate::store::roots::keep_warm_boot_image(lent, &root.root_id, &root.keys).map_err(|e| {
                    DriveError::CacheStore {
                        what: "pinning binary stub BZEX01 warm-boot image root",
                        why: crate::test_cache::CacheError::Root(e),
                    }
                })?;
            }
        }
        if !toolchain_keys.is_empty() {
            let tc = toolchain_id.ok_or_else(|| DriveError::CacheStore {
                what: "pinning binary stub toolchain code root",
                why: crate::test_cache::CacheError::Corrupt("toolchain code keys have no toolchain identity"),
            })?;
            toolchain_keys.sort_unstable();
            dedup_sorted(&mut toolchain_keys);
            crate::store::roots::keep_toolchain(lent, tc, toolchain_keys.as_slice(), &[]).map_err(|e| {
                DriveError::CacheStore {
                    what: "pinning binary stub toolchain code root",
                    why: crate::test_cache::CacheError::Root(e),
                }
            })?;
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn socket_path(&self) -> &str {
        self.sock_dir_guard.socket.as_str()
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn bin_natives(&self) -> &[crate::engine_native::NativeSend<'a>] {
        self.natives.as_slice()
    }

    /// Materializes per-test-row hardlinks to ONE shared signed launcher stub per binary + tiny
    /// per-row sidecars (`owner=<suite>:<row>` + optional `BZEX01` warm-boot image coordinates)
    /// under `/tmp/bzb-<nonce>-r<suite>-<row>` so:
    /// - each binary is copied, patched, and Mach-O-signed ONCE per `blaze test` instead of once
    ///   per test row (sharing one signed inode and macOS `cs_blob` validation across all rows),
    /// - ZERO launcher-private metadata leaks into the guest test's environment (`std::env::vars`),
    /// - attribution survives `Command::env_clear()` and Linux read-only bind-mounts, and
    /// - every stub path contains strictly `[a-zA-Z0-9/_.-]` (shell-token safe regardless of `$HOME`).
    pub(crate) fn prepare_row_stubs<'f>(
        &self,
        cx: &Cx,
        package: &str,
        suite: u32,
        row: u32,
        frame: &'f Frame,
        row_alloc: Alloc<'f>,
    ) -> Result<Option<RowStubs<'f>>, BinStubError> {
        if !self.bins.iter().any(|b| b.package == package) {
            return Ok(None);
        }
        let rel_name = blaze_own::text::format(frame, core::format_args!("bzb-{:016x}-r{suite}-{row}", self.sock_nonce));
        let mut guard = create_private_bins_dir(rel_name.as_str(), self.tables)?;
        let mut env_pairs: Scratch<'f, (&'f str, &'f str)> = with alloc = row_alloc { Scratch::new() };
        let mut boot_images: Scratch<'f, &'f str> = with alloc = row_alloc { Scratch::new() };
        #[cfg(not(target_os = "linux"))]
        let mut bin_map = Covariant::new(String::new(), row_alloc);
        let mut cached_launcher = self.cached_launcher.borrow_mut();
        let mut shared_stubs = self.shared_stubs.borrow_mut();

        for (id, bin) in self.bins.iter().enumerate() {
            if bin.package != package {
                continue;
            }
            let mut base_config = format_covariant(self.alloc, format_args!(
                "mode=run\nsocket={}\nbin={id}\nstore_hex={}\nentry={}\n",
                self.sock_dir_guard.socket.as_str(), self.store_hex.as_str(), bin.entry_line.as_str(),
            ));
            if let Some(send) = bin.native {
                let prefix = match send.load_mode {
                    crate::engine_native::NativeLoadMode::Eager => "native=",
                    crate::engine_native::NativeLoadMode::Lazy => "native=lazy:",
                };
                with alloc = self.alloc {
                    base_config.push_str(prefix);
                    base_config.push_str(send.hex);
                    base_config.push('\n');
                }
            }
            let active_boot = {
                let imgs = bin.boot_images.borrow();
                imgs.last().map(|img| {
                    let p = crate::work::held_str(img.path.as_str(), frame);
                    let h = crate::work::held_str(img.path_hex.as_str(), frame);
                    let d = blaze_own::text::format(frame, core::format_args!("{}", blaze_hex::Hex(&img.rec_key.0.0)));
                    let d = crate::work::held_str(d.as_str(), frame);
                    (p, h, d, img.generation)
                })
            };
            if let Some((img_path, _, _, _)) = active_boot.filter(|(path, _, _, _)| !boot_images.contains(path)) {
                with alloc = row_alloc {
                    boot_images.push(img_path);
                }
            }
            let host_path = prepare_shared_row_stub_files(
                cx,
                self.fs,
                self.sock_nonce,
                self.launcher_abs.as_str(),
                id,
                bin.package,
                bin.bin_name,
                suite,
                row,
                base_config.as_bytes(),
                active_boot.map(|(_, hex, digest, generation)| (hex, digest, generation)),
                &mut cached_launcher,
                &mut shared_stubs,
                &mut guard,
                frame,
                row_alloc,
                self.tables,
                self.alloc,
            )?;

            let env_k = crate::work::held_str(bin.env_name.as_str(), frame);
            #[cfg(target_os = "linux")]
            {
                let env_v = crate::work::held_str(bin.guest_path.as_str(), frame);
                with alloc = row_alloc {
                    env_pairs.push((env_k, env_v));
                }
            }
            #[cfg(not(target_os = "linux"))]
            {
                let env_v = crate::work::held_str(host_path.as_str(), frame);
                with alloc = row_alloc {
                    env_pairs.push((env_k, env_v));
                }
                blaze_own::text::format_into(&mut bin_map, format_args!("{}\t{}\n", bin.guest_path.as_str(), host_path.as_str()));
            }
            #[cfg(target_os = "linux")]
            let _ = host_path;
        }
        #[cfg(target_os = "linux")]
        return Ok(Some(RowStubs { guard, env_pairs, bin_map: None, boot_images }));
        #[cfg(not(target_os = "linux"))]
        return Ok(Some(RowStubs { guard, env_pairs, bin_map: Some(bin_map), boot_images }));
    }

    /// Builds and persists a `BZEX01` warm-boot slab (+ `BZBF01` walk frontier) for `bin_id` once
    /// its first cold spawn finishes (or upgrades at most once if `warm_len` later grows by >= 256
    /// and >= 50%), so every subsequent spawn mmaps the warm slab in <1 ms with ~0 RPCs.
    fn maybe_build_boot_image(
        &self,
        cx: &Cx,
        bin_id: usize,
        lent: &CommandLent,
    ) -> Result<(), BinServeError> {
        let Some(bin) = self.bins.get(bin_id) else {
            return Ok(());
        };
        if bin.boot_from_cas || bin.boot_rebuilds.get() >= MAX_BOOT_IMAGE_REBUILDS {
            return Ok(());
        }
        let (Some(boot_key), Some(geom)) = (bin.boot_key, bin.boot_geom) else {
            return Ok(());
        };
        let warm_len = bin.suite_cache.borrow().warm_len();
        let prev_warm = bin.boot_images.borrow().last().map_or(0, |img| img.warm_count);
        if !should_build_warm_boot_image(warm_len, prev_warm) {
            return Ok(());
        }
        let head = bin.roots.head();
        let mut img_buf = with alloc = self.alloc { Scratch::new() };
        let mut frontier_buf = with alloc = self.alloc { Scratch::new() };
        let make_err = |why: crate::boot_image::BootImageError| BinServeError {
            owner: None,
            package: owned_text(bin.package, self.tables),
            bin: owned_text(bin.bin_name, self.tables),
            why: BinServeWhy::BootImage(owned_boot_err(why, self.tables)),
        };
        let bound_count = bin
            .suite_cache
            .borrow()
            .build_warm_boot_image(head, geom, None, self.alloc, &mut img_buf, &mut frontier_buf)
            .map_err(make_err)?;
        if bound_count == 0 {
            return Ok(());
        }
        let (rec, root) = crate::boot_image::save_warm_image(
            cx, &self.records_dir, lent, boot_key, img_buf.as_slice(), frontier_buf.as_slice(),
        ).map_err(make_err)?;
        let name_buf = crate::boot_image::record_file_name(rec);
        let file_name = core::str::from_utf8(&name_buf).map_err(|_| {
            make_err(crate::boot_image::BootImageError::BadSection { what: "BZEX01 file name not UTF-8" })
        })?;
        let path = format_covariant(self.alloc, format_args!("{}/{}", self.store_dir.as_str(), file_name));
        let path_hex = format_covariant(self.alloc, format_args!("{}", blaze_hex::Hex(path.as_bytes())));

        let mut imgs = bin.boot_images.borrow_mut();
        let generation = u32::try_from(imgs.len().saturating_add(1)).unwrap_or(u32::MAX);
        with alloc = self.alloc {
            imgs.push(BinBootImage {
                generation,
                path,
                path_hex,
                rec_key: rec,
                warm_count: warm_len,
            });
        }
        *bin.boot_root.borrow_mut() = Some(root);
        bin.boot_rebuilds.set(bin.boot_rebuilds.get().saturating_add(1));
        Ok(())
    }

    /// Joins entered functions and purity recorded by workspace binaries spawned under
    /// `(suite, row)` into the spawning test's `entered_fns` and `keep` verdict.
    pub(crate) fn drain_owner_evidence(
        &mut self,
        suite: u32,
        row: u32,
        entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
        keep: &mut Result<(), NotKept>,
        keep_detail: &mut Option<Covariant<'static, String>>,
    ) -> Result<(), BinServeError> {
        use blaze_sys::posix::io::{PollEvents, PollFd, poll};

        // Check non-blockingly whether any peer is already queued on the listening socket waiting
        // to be accepted; retry transient `EINTR` up to a small bound and propagate any real
        // kernel error via `interpret_listener_poll` (rule 3, rule 18).
        let zero = Some(Timespec { sec: 0, nsec: 0 });
        let mut pfd = PollFd::new(self.listener.fd(), PollEvents::IN);
        let result = bstd::safety::eintr_retry(
            8,
            || poll(core::slice::from_mut(&mut pfd), zero),
            |errno| *errno == Errno::Intr,
        );
        let listener = interpret_listener_poll(result, pfd.found());
        self.proto.drain_owner_evidence(suite, row, listener, entered_fns, keep, keep_detail)
    }

    /// Pumps the shared `code_pool` [`MultiSuitePool`] and advances any connected helper binary
    /// peers parked on cold compilation misses, resuming their buffered `inbox` frames and
    /// flushing replies back over their Unix sockets without blocking the coordinator thread.
    #[expect(clippy::too_many_arguments, reason = "pumps parked helper-binary peers against the shared MultiSuitePool")]
    fn pump_parked(
        &mut self,
        cx: &Cx,
        clock: PoolClock<'_>,
        ids: &ReadableRunIds<'h>,
        watch: &dyn Watch,
        serve_err: &mut Option<BinServeError>,
    ) -> Result<bool, BinServeError> {
        let Some(bin_pool) = self.pool else {
            return Ok(false);
        };
        let mut progress = bin_pool.pool.pump().map_err(|err| BinServeError {
            owner: None,
            package: owned_text("<code_pool>", self.tables),
            bin: owned_text("<code_pool>", self.tables),
            why: BinServeWhy::Pool(err),
        })?;

        let mut backend = RealBackend {
            bins: self.bins.as_slice(),
            cx,
            lent: self.lent,
            clock,
            ids,
            watch,
            pool: self.pool,
            tables: self.tables,
            alloc: self.alloc,
        };
        let conn_count = self.proto.conns().len();
        for idx in 0..conn_count {
            let Some((dead, bin_id, owner, slot, parked)) = self.proto.conn(idx).map(|c| {
                (c.dead, c.bin_id, c.owner, c.slot, c.session.as_ref().and_then(|s| s.parked))
            }) else {
                continue;
            };
            if dead {
                continue;
            }
            let (Some(bin_id), Some(park)) = (bin_id, parked) else {
                continue;
            };
            let Some(bin) = self.bins.get(bin_id) else {
                continue;
            };
            let suite_id = bin_pool.suite_id(bin_id);
            let child = bin_pool.child_of(slot);

            let mut resume_now = false;
            if park.peer {
                let done = !bin.suite_cache.borrow().is_in_flight(park.row, park.epoch);
                if done {
                    if let Some(session) = self.proto.conn_mut(idx).and_then(|c| c.session.as_mut()) {
                        session.parked = None;
                    }
                    resume_now = true;
                    progress = true;
                } else {
                    let open_park = clock.since_start().saturating_sub(park.since);
                    if open_park >= crate::test_drive::CODE_WAIT {
                        if let Some(conn) = self.proto.conn_mut(idx) {
                            if let Some(session) = conn.session.as_mut() {
                                session.parked = None;
                            }
                            conn.dead = true;
                        }
                        let waited = u64::try_from(open_park.as_nanos()).unwrap_or(u64::MAX);
                        if serve_err.is_none() {
                            *serve_err = Some(BinServeError {
                                owner,
                                package: owned_text(bin.package, self.tables),
                                bin: owned_text(bin.bin_name, self.tables),
                                why: BinServeWhy::CodeLate { waited },
                            });
                        }
                        progress = true;
                    }
                }
            } else {
                let answer_res = bin_pool.pool.answer(child, |producer, reply| {
                    let cross_suite = producer.map_or(false, |s| s != suite_id);
                    match reply {
                        Reply::Made(made) => {
                            let entry = made.entry.as_slice();
                            let mut sc = bin.suite_cache.borrow_mut();
                            if cross_suite {
                                match sc.verify_cross_suite_in_flight(park.row, park.epoch, entry, ids, self.alloc) {
                                    Ok(CrossSuiteVerdict::AlreadyDone) => return BinCame::Made,
                                    Ok(CrossSuiteVerdict::Retry) => return BinCame::RetrySuitePrivate,
                                    Ok(CrossSuiteVerdict::Holds) => {}
                                    Err(cause) => return BinCame::Failed(cause),
                                }
                            }
                            let mut codes = bin.codes.borrow_mut();
                            let finished = sc.finish_in_flight(
                                park.row, park.epoch, entry, made.poly_artifact.as_ref(), ids, &mut *codes, cx, watch,
                            );
                            match finished {
                                Ok(()) => BinCame::Made,
                                Err(cause) => BinCame::Failed(cause),
                            }
                        }
                        Reply::Refused(why) => {
                            if cross_suite {
                                BinCame::RetrySuitePrivate
                            } else {
                                match bin.suite_cache.borrow_mut().refused_in_flight(park.row, park.epoch) {
                                    Ok(()) => BinCame::Failed(ParentError::CodeRefused {
                                        symbol: park.symbol,
                                        why: why.for_asker(),
                                    }),
                                    Err(cause) => BinCame::Failed(cause),
                                }
                            }
                        }
                        Reply::Late { waited, .. } => BinCame::Late { waited },
                    }
                });
                let came = match answer_res {
                    Ok(Some(came)) => came,
                    Ok(None) => continue,
                    Err(err) => {
                        if let Some(conn) = self.proto.conn_mut(idx) {
                            if let Some(session) = conn.session.as_mut() {
                                session.parked = None;
                            }
                            conn.dead = true;
                        }
                        bin.suite_cache
                            .borrow_mut()
                            .release_in_flight(park.row, park.epoch, park.private_retry);
                        return Err(BinServeError {
                            owner,
                            package: owned_text(bin.package, self.tables),
                            bin: owned_text(bin.bin_name, self.tables),
                            why: BinServeWhy::Pool(err),
                        });
                    }
                };
                if let Some(session) = self.proto.conn_mut(idx).and_then(|c| c.session.as_mut()) {
                    session.parked = None;
                }
                progress = true;
                match came {
                    BinCame::Made => {
                        resume_now = true;
                    }
                    BinCame::RetrySuitePrivate => {
                        let decision = bin.suite_cache.borrow_mut().begin_suite_private_retry(
                            suite_id,
                            park.row,
                            park.epoch,
                            bin_pool.shared_alloc,
                        );
                        match decision {
                            RetryDecision::AlreadyDone => {
                                resume_now = true;
                            }
                            RetryDecision::WaitPeer => {
                                if let Some(session) = self.proto.conn_mut(idx).and_then(|c| c.session.as_mut()) {
                                    session.parked = Some(BinParked {
                                        since: clock.since_start(),
                                        symbol: park.symbol,
                                        row: park.row,
                                        epoch: park.epoch,
                                        peer: true,
                                        private_retry: false,
                                    });
                                }
                            }
                            RetryDecision::Submit(job) => {
                                if let Err(err) = bin_pool.pool.ask(child, None, job) {
                                    bin.suite_cache.borrow_mut().release_in_flight(park.row, park.epoch, true);
                                    if let Some(conn) = self.proto.conn_mut(idx) {
                                        conn.dead = true;
                                    }
                                    if serve_err.is_none() {
                                        *serve_err = Some(BinServeError {
                                            owner,
                                            package: owned_text(bin.package, self.tables),
                                            bin: owned_text(bin.bin_name, self.tables),
                                            why: BinServeWhy::Pool(err),
                                        });
                                    }
                                } else if let Some(session) =
                                    self.proto.conn_mut(idx).and_then(|c| c.session.as_mut())
                                {
                                    session.parked = Some(BinParked {
                                        since: clock.since_start(),
                                        symbol: park.symbol,
                                        row: park.row,
                                        epoch: park.epoch,
                                        peer: false,
                                        private_retry: true,
                                    });
                                }
                            }
                        }
                    }
                    BinCame::Failed(cause) => {
                        // Cross-suite verification can fail before finish consumes the flight.
                        // The session has already cleared its parked waiter.
                        bin.suite_cache.borrow_mut().release_in_flight(park.row, park.epoch, park.private_retry);
                        let err = BinServeError {
                            owner,
                            package: owned_text(bin.package, self.tables),
                            bin: owned_text(bin.bin_name, self.tables),
                            why: BinServeWhy::Parent(cause),
                        };
                        if let Some(conn) = self.proto.conn_mut(idx) {
                            conn.dead = true;
                        }
                        if err.why.spoils_binary() {
                            self.proto.mark_unservable(bin_id);
                        }
                        if err.is_tests() {
                            with alloc = self.alloc {
                                self.not_served.push(err);
                            }
                        } else if serve_err.is_none() {
                            *serve_err = Some(err);
                        }
                    }
                    BinCame::Late { waited } => {
                        bin.suite_cache
                            .borrow_mut()
                            .release_in_flight(park.row, park.epoch, park.private_retry);
                        if let Some(conn) = self.proto.conn_mut(idx) {
                            conn.dead = true;
                        }
                        if serve_err.is_none() {
                            *serve_err = Some(BinServeError {
                                owner,
                                package: owned_text(bin.package, self.tables),
                                bin: owned_text(bin.bin_name, self.tables),
                                why: BinServeWhy::CodeLate { waited },
                            });
                        }
                    }
                }
            }

            if resume_now {
                match self.proto.feed_bytes(idx, &[], &mut backend) {
                    Ok(_) => {}
                    Err(err) if err.is_tests() => {
                        with alloc = self.alloc {
                            self.not_served.push(err);
                        }
                    }
                    Err(err) => {
                        if serve_err.is_none() {
                            *serve_err = Some(err);
                        }
                    }
                }
                if self.proto.conn(idx).map_or(false, |c| !c.dead)
                    && !self.proto.pending_out(idx).is_empty()
                {
                    progress |= flush_peer(&mut self.proto, idx);
                }
            }
        }
        let bins_ref = self.bins.as_slice();
        self.proto.reap_dead_with(|bin_id, session| {
            release_session_parked(bins_ref, bin_id, session);
        });
        Ok(progress)
    }

    /// Non-blocking poll/accept/read/serve/write pump across the listener and every connected
    /// workspace binary process. Returns `Ok(true)` if any connection was accepted or made
    /// progress, or `Err(BinServeError)` if host-side code serving failed.
    pub(crate) fn pump(
        &mut self,
        cx: &Cx,
        clock: PoolClock<'_>,
        ids: &ReadableRunIds<'h>,
        watch: &dyn Watch,
    ) -> Result<bool, BinServeError> {
        let mut any_progress = false;
        let zero = Some(Timespec { sec: 0, nsec: 0 });
        let mut read_buf = [0u8; READ_CHUNK];
        for _ in 0..PUMP_BURSTS {
            let mut serve_err: Option<BinServeError> = None;
            let mut burst_progress = false;
            if self.pool.is_some() {
                if self.pump_parked(cx, clock, ids, watch, &mut serve_err)? {
                    burst_progress = true;
                }
                if let Some(err) = serve_err {
                    return Err(err);
                }
            }

            self.pollfds.clear();
            with alloc = self.alloc {
                self.pollfds.push(PollFd::new(self.listener.fd(), PollEvents::IN));
            }
            for conn in self.proto.conns() {
                let mut ev = PollEvents::IN;
                if conn.out_at < conn.outbox.len() {
                    ev = ev.with(PollEvents::OUT);
                }
                with alloc = self.alloc {
                    self.pollfds.push(PollFd::new(conn.transport.fd(), ev));
                }
            }
            let ready = match poll(self.pollfds.as_mut_slice(), zero) {
                Ok(n) => n,
                Err(Errno::Intr) => continue,
                Err(errno) => {
                    return Err(BinServeError {
                        owner: None,
                        package: owned_text("<listener>", self.tables),
                        bin: owned_text("<listener>", self.tables),
                        why: BinServeWhy::ListenerPoll(errno),
                    });
                }
            };
            if ready == 0 {
                if burst_progress {
                    any_progress = true;
                }
                break;
            }
            let mut backend = RealBackend {
                bins: self.bins.as_slice(),
                cx,
                lent: self.lent,
                clock,
                ids,
                watch,
                pool: self.pool,
                tables: self.tables,
                alloc: self.alloc,
            };
            if let Some(listen_pfd) = self.pollfds.first() {
                let found = listen_pfd.found();
                if found.contains(PollEvents::ERR) || found.contains(PollEvents::NVAL) {
                    return Err(BinServeError {
                        owner: None,
                        package: owned_text("<listener>", self.tables),
                        bin: owned_text("<listener>", self.tables),
                        why: BinServeWhy::ListenerPoll(Errno::BadF),
                    });
                }
                if found.contains(PollEvents::IN) {
                    loop {
                        match blaze_sys::posix::net::accept_unix(self.listener.fd()) {
                            Ok(fd) => {
                                let same_uid = match blaze_sys::posix::net::peer_is_self_uid(fd.fd()) {
                                    Ok(ok) => ok,
                                    Err(errno) => {
                                        drop(fd);
                                        return Err(BinServeError {
                                            owner: None,
                                            package: owned_text("<listener>", self.tables),
                                            bin: owned_text("<listener>", self.tables),
                                            why: BinServeWhy::ListenerPoll(errno),
                                        });
                                    }
                                };
                                if self.proto.accept(same_uid, fd).is_some() {
                                    burst_progress = true;
                                }
                            }
                            Err(Errno::Again | Errno::Intr) => break,
                            Err(errno) => {
                                return Err(BinServeError {
                                    owner: None,
                                    package: owned_text("<listener>", self.tables),
                                    bin: owned_text("<listener>", self.tables),
                                    why: BinServeWhy::ListenerPoll(errno),
                                });
                            }
                        }
                    }
                }
            }

            let conn_count = self.pollfds.len().saturating_sub(1);
            for idx in 0..conn_count {
                let Some(found) = self.pollfds.get(idx + 1).map(PollFd::found) else { continue };
                if found.bits() == 0 {
                    continue;
                }
                if found.contains(PollEvents::OUT) && !self.proto.pending_out(idx).is_empty() {
                    if flush_peer(&mut self.proto, idx) {
                        burst_progress = true;
                    }
                }
                let is_dead = self.proto.conn(idx).map_or(true, |c| c.dead);
                if !is_dead && (found.contains(PollEvents::IN) || found.contains(PollEvents::HUP)) {
                    for _ in 0..4 {
                        let Some(fd) = self.proto.conn(idx).filter(|c| !c.dead).map(|c| c.transport.fd()) else {
                            break;
                        };
                        let room = self.proto.inbox_room(idx).min(read_buf.len());
                        let Some(slice) = read_buf.get_mut(..room) else { break };
                        match blaze_sys::posix::io::read(fd, slice) {
                            Ok(0) => {
                                self.proto.on_eof(idx);
                                break;
                            }
                            Ok(n) => {
                                let Some(chunk) = read_buf.get(..n) else { break };
                                match self.proto.feed_bytes(idx, chunk, &mut backend) {
                                    Ok(prog) => {
                                        if prog {
                                            burst_progress = true;
                                        }
                                    }
                                    // One test's (its peer is dead): kept for its owner's NOT
                                    // RUN; every other peer goes on (rule 20).
                                    Err(err) if err.is_tests() => {
                                        with alloc = self.alloc {
                                            self.not_served.push(err);
                                        }
                                        burst_progress = true;
                                        break;
                                    }
                                    Err(err) => {
                                        if serve_err.is_none() {
                                            serve_err = Some(err);
                                        }
                                        break;
                                    }
                                }
                                if n < room {
                                    break;
                                }
                            }
                            Err(Errno::Again | Errno::Intr) => break,
                            Err(_) => {
                                self.proto.on_io_error(idx);
                                break;
                            }
                        }
                    }
                    if self.proto.conn(idx).map_or(false, |c| !c.dead)
                        && !self.proto.pending_out(idx).is_empty()
                        && flush_peer(&mut self.proto, idx)
                    {
                        burst_progress = true;
                    }
                }
                if found.contains(PollEvents::ERR) || found.contains(PollEvents::NVAL) {
                    self.proto.on_io_error(idx);
                }
            }

            let mut reaped_bins = with alloc = self.alloc { Scratch::new() };
            let bins_ref = self.bins.as_slice();
            self.proto.reap_dead_with(|bin_id, session| {
                release_session_parked(bins_ref, bin_id, session);
                if let Some(id) = bin_id.filter(|id| !reaped_bins.contains(id)) {
                    with alloc = self.alloc {
                        reaped_bins.push(id);
                    }
                }
            });
            if let Some(err) = serve_err {
                return Err(err);
            }
            for &reaped_id in reaped_bins.iter() {
                if !self.proto.is_unservable(reaped_id) {
                    self.maybe_build_boot_image(cx, reaped_id, self.lent)?;
                }
            }
            if burst_progress {
                any_progress = true;
            } else {
                break;
            }
        }
        Ok(any_progress)
    }
}

#[cfg(not(unix))]
pub(crate) struct BinServer<'a, 'h, 'm, 'p, 's, 'n> {
    never: core::convert::Infallible,
    _markers: core::marker::PhantomData<(&'a (), &'h (), &'m (), &'p (), &'s (), &'n ())>,
}

#[cfg(not(unix))]
fn empty_not_served(never: core::convert::Infallible) -> core::iter::Empty<BinServeError> {
    match never {}
}

#[cfg(not(unix))]
impl<'a, 'h, 'm, 'p, 's, 'n> BinServer<'a, 'h, 'm, 'p, 's, 'n> {
    /// Refuses loudly on non-Unix targets until native `CARGO_BIN_EXE` binary-server transport
    /// lands (issue `#1389`).
    #[expect(clippy::too_many_arguments, reason = "matches Unix BinServer::start signature")]
    pub(crate) fn start(
        _cx: &Cx,
        _fs: &'a bstd::fs::Fs,
        _home_root: crate::store::HomeRoot<'_>,
        _sock_nonce: u64,
        launcher: &str,
        _store: &str,
        _bins: &[BinSuite<'a, 'h>],
        _bin_fronts: &[SuiteFront],
        _pool: Option<BinPool<'p, 's, 'n>>,
        _lent: &'m CommandLent,
        _certificate: &crate::start_list::Certificate,
        _typed: crate::engine_body_record::TypedFrom<'h>,
        tables: Alloc<'static>,
        _make_watch: MakeWatch<'static>,
        _backing_heads: Option<&blaze_ladder::front2::program::lazy::BackingHeadsHandle>,
        _shared_alloc: blaze_own::SharedAlloc<'static>,
        _frame: &Frame,
        _alloc: Alloc<'a>,
    ) -> Result<BinServer<'a, 'h, 'm, 'p, 's, 'n>, BinStubError> {
        Err(BinStubError::StubSlot {
            path: owned_text(launcher, tables),
            why: "CARGO_BIN_EXE binary server requires Unix AF_UNIX sockets (not yet implemented on this OS, issue #1389)",
        })
    }

    pub(crate) fn not_served(&mut self) -> impl Iterator<Item = BinServeError> + '_ {
        empty_not_served(self.never)
    }

    pub(crate) fn save_verified(
        &self,
        _lent: &CommandLent,
        _certificate: &crate::start_list::Certificate,
    ) -> Result<(), DriveError> {
        match self.never {}
    }

    pub(crate) fn prepare_row_stubs<'f>(
        &self,
        _cx: &Cx,
        _package: &str,
        _suite: u32,
        _row: u32,
        _frame: &'f Frame,
        _row_alloc: Alloc<'f>,
    ) -> Result<Option<RowStubs<'f>>, BinStubError> {
        match self.never {}
    }

    pub(crate) fn drain_owner_evidence(
        &mut self,
        _suite: u32,
        _row: u32,
        _entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
        _keep: &mut Result<(), NotKept>,
        _keep_detail: &mut Option<Covariant<'static, String>>,
    ) -> Result<(), BinServeError> {
        match self.never {}
    }

    pub(crate) fn pump(
        &mut self,
        _cx: &Cx,
        _clock: PoolClock<'_>,
        _ids: &ReadableRunIds<'h>,
        _watch: &dyn Watch,
    ) -> Result<bool, BinServeError> {
        match self.never {}
    }
}

/// Sans-IO policy deciding when a helper binary's `SuiteCache` should build (or upgrade) its
/// `BZEX01` warm-boot slab: build immediately after the first cold peer finishes (`prev_warm == 0`),
/// and upgrade at most once if `warm_len` later grows by >= `BOOT_IMAGE_UPGRADE_MIN_DELTA` and >= 50%.
fn should_build_warm_boot_image(warm_len: usize, prev_warm: usize) -> bool {
    if warm_len == 0 {
        return false;
    }
    if prev_warm == 0 {
        return true;
    }
    warm_len.saturating_sub(prev_warm) >= BOOT_IMAGE_UPGRADE_MIN_DELTA
        && warm_len >= prev_warm.saturating_add(prev_warm / 2)
}

#[expect(clippy::too_many_arguments, reason = "loads and validates one cached BZEX01 + BZBF01 pair from CAS")]
fn load_cached_bin_boot_image<'a, 'm>(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    lent: &'m CommandLent,
    boot_key: crate::boot_image::ImageKey,
    head: blaze_ladder::run::special::StartHead,
    geom: crate::boot_image::Geometry,
    store: &str,
    alloc: Alloc<'a>,
) -> Result<Option<(BinBootImage<'a>, crate::boot_image::WarmRoot, &'m [u8])>, crate::boot_image::BootImageError> {
    let Some(image) = crate::boot_image::load_warm_image(cx, records_dir, lent, boot_key, head, geom)? else {
        return Ok(None);
    };
    let rec = image.record;
    let name_buf = crate::boot_image::record_file_name(rec);
    let file_name = core::str::from_utf8(&name_buf)
        .map_err(|_| crate::boot_image::BootImageError::BadSection { what: "BZEX01 file name not UTF-8" })?;
    let path = format_covariant(alloc, format_args!("{}/{}", store.trim_end_matches('/'), file_name));
    let path_hex = format_covariant(alloc, format_args!("{}", blaze_hex::Hex(path.as_bytes())));
    Ok(Some((
        BinBootImage {
            generation: 1,
            path,
            path_hex,
            rec_key: rec,
            warm_count: image.view.slot_count(),
        },
        image.root,
        image.frontier,
    )))
}

#[cfg(unix)]
fn flush_peer<S>(proto: &mut BinProtocol<'_, S, blaze_sys::posix::io::OwnedFd>, idx: usize) -> bool {
    let mut wrote_any = false;
    loop {
        let Some(fd) = proto.conn(idx).filter(|c| !c.dead).map(|c| c.transport.fd()) else { break };
        let pending = proto.pending_out(idx);
        if pending.is_empty() {
            break;
        }
        match blaze_sys::posix::io::write(fd, pending) {
            Ok(0) => {
                proto.on_io_error(idx);
                break;
            }
            Ok(n) => {
                if proto.ack_out(idx, n) {
                    wrote_any = true;
                }
            }
            Err(Errno::Again | Errno::Intr) => break,
            Err(_) => {
                proto.on_io_error(idx);
                break;
            }
        }
    }
    wrote_any
}

#[cfg(unix)]
fn create_private_bins_dir(rel_name: &str, tables: Alloc<'static>) -> Result<PrivateBinsDir, BinStubError> {
    let dir = format_covariant(tables, format_args!("/tmp/{rel_name}"));
    with_cstr(dir.as_str(), tables, |cdir| {
        blaze_sys::posix::proc::make_dir_mode(blaze_sys::Path::new(cdir), 0o700)
            .map_err(|errno| BinStubError::Stub { path: owned_text(dir.as_str(), tables), errno })
    })?;
    let guard = PrivateBinsDir {
        dir,
        pkg_dirs: with alloc = tables { Scratch::new() },
        files: with alloc = tables { Scratch::new() },
        tables,
    };
    chmod_path(guard.dir.as_str(), 0o700, tables)?;
    Ok(guard)
}

#[cfg(unix)]
fn create_private_socket_dir(nonce: u64, tables: Alloc<'static>) -> Result<PrivateSocketDir, BinStubError> {
    let dir = format_covariant(tables, format_args!("/tmp/bzb-{nonce:016x}"));
    let socket = format_covariant(tables, format_args!("{}/s", dir.as_str()));
    with_cstr(dir.as_str(), tables, |cdir| {
        blaze_sys::posix::proc::make_dir_mode(blaze_sys::Path::new(cdir), 0o700)
            .map_err(|errno| BinStubError::Socket { path: owned_text(dir.as_str(), tables), errno })
    })?;
    let guard = PrivateSocketDir { dir, socket, tables };
    chmod_path(guard.dir.as_str(), 0o700, tables).map_err(|err| match err {
        BinStubError::Stub { path, errno } => BinStubError::Socket { path, errno },
        other => other,
    })?;
    Ok(guard)
}

#[cfg(unix)]
fn create_private_shared_stubs_dir(nonce: u64, tables: Alloc<'static>) -> Result<PrivateSharedStubsDir, BinStubError> {
    let dir = format_covariant(tables, format_args!("/tmp/bzb-{nonce:016x}-s"));
    with_cstr(dir.as_str(), tables, |cdir| {
        blaze_sys::posix::proc::make_dir_mode(blaze_sys::Path::new(cdir), 0o700)
            .map_err(|errno| BinStubError::Stub { path: owned_text(dir.as_str(), tables), errno })
    })?;
    let guard = PrivateSharedStubsDir {
        dir,
        files: with alloc = tables { Scratch::new() },
        tables,
    };
    chmod_path(guard.dir.as_str(), 0o700, tables)?;
    Ok(guard)
}

#[cfg(unix)]
fn ensure_dir_posix(path: &str, tables: Alloc<'static>) -> Result<(), BinStubError> {
    with_cstr(path, tables, |cdir| {
        match blaze_sys::posix::proc::make_dir_mode(blaze_sys::Path::new(cdir), 0o700) {
            Ok(()) | Err(Errno::Exist) => Ok(()),
            Err(errno) => Err(BinStubError::Stub { path: owned_text(path, tables), errno }),
        }
    })
}

#[cfg(unix)]
fn link_path(from: &str, to: &str, tables: Alloc<'static>) -> Result<(), BinStubError> {
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::link_at;

    with_cstr(from, tables, |cfrom| {
        with_cstr(to, tables, |cto| {
            link_at(CWD, blaze_sys::Path::new(cfrom), CWD, blaze_sys::Path::new(cto))
                .map_err(|errno| BinStubError::Stub { path: owned_text(to, tables), errno })
        })
    })
}

#[cfg(unix)]
fn write_small_file_posix(
    path: &str,
    bytes: &[u8],
    mode: u32,
    tables: Alloc<'static>,
) -> Result<(), BinStubError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat, write};

    let fd = with_cstr(path, tables, |cpath| {
        let flags = OpenFlags::WRITE
            .with(OpenFlags::CREATE)
            .with(OpenFlags::EXCLUSIVE)
            .with(OpenFlags::CLOSE_ON_EXEC);
        openat(CWD, blaze_sys::Path::new(cpath), flags, mode)
            .map_err(|errno| BinStubError::Stub { path: owned_text(path, tables), errno })
    })?;
    let mut rest = bytes;
    while !rest.is_empty() {
        match write(fd.fd(), rest) {
            Ok(0) => {
                return Err(BinStubError::Stub { path: owned_text(path, tables), errno: Errno::Io });
            }
            Ok(n) => {
                rest = rest.get(n..).unwrap_or(&[]);
            }
            Err(Errno::Intr) => continue,
            Err(errno) => {
                return Err(BinStubError::Stub { path: owned_text(path, tables), errno });
            }
        }
    }
    Ok(())
}

/// Materializes one per-row hardlink to the ONE shared signed launcher binary for `bin_id`
/// (creating, patching, and Mach-O signing the shared stub lazily on first use only) plus its
/// tiny `<bin_name>.blaze-program` per-row sidecar (`owner=<suite>:<row>` and optional
/// `image_hex`/`image_gen`).
#[cfg(unix)]
#[expect(clippy::too_many_arguments, reason = "places one row's hardlinked shared stub and sidecar without copying or re-signing")]
fn prepare_shared_row_stub_files<'a, 'f>(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    sock_nonce: u64,
    launcher_abs: &str,
    bin_id: usize,
    package: &str,
    bin_name: &str,
    suite: u32,
    row: u32,
    base_config: &[u8],
    boot_image: Option<(&str, &str, u32)>,
    cached_launcher: &mut Option<LauncherTemplate<'a>>,
    shared_stubs: &mut SharedStubsPool<'a>,
    guard: &mut PrivateBinsDir,
    frame: &'f Frame,
    row_alloc: Alloc<'f>,
    tables: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Covariant<'f, String>, BinStubError> {
    // 1. Lazily create + patch + Mach-O sign ONE shared binary for `bin_id` across all rows.
    let shared_path_existing = shared_stubs.stubs.get(bin_id).and_then(|opt| opt.as_ref()).is_some();
    if !shared_path_existing {
        if shared_stubs.dir_guard.is_none() {
            let sguard = create_private_shared_stubs_dir(sock_nonce, tables)?;
            let srel_name = blaze_own::text::format(frame, core::format_args!("bzb-{sock_nonce:016x}-s"));
            let srel = Path::new(srel_name.as_str()).map_err(BinStubError::Path)?;
            let shandle = fs.home(cx, "/tmp", &srel).map_err(BinStubError::Home)?;
            shared_stubs.dir_guard = Some(sguard);
            shared_stubs.dir_handle = Some(shandle);
        }
        let shared_name = blaze_own::text::format(frame, core::format_args!("b{bin_id}"));
        let shared_rel = Path::new(shared_name.as_str()).map_err(BinStubError::Path)?;
        let (shared_abs, dir_handle) = match (shared_stubs.dir_guard.as_mut(), shared_stubs.dir_handle.as_ref()) {
            (Some(sguard), Some(shandle)) => {
                let abs = format_covariant(alloc, format_args!("{}/{}", sguard.dir.as_str(), shared_name.as_str()));
                with alloc = tables {
                    sguard.files.push(owned_text(abs.as_str(), tables));
                }
                (abs, shandle)
            }
            (None, None) | (None, Some(_)) | (Some(_), None) => {
                return Err(BinStubError::StubSlot {
                    path: owned_text(launcher_abs, tables),
                    why: "shared stub directory uninitialized",
                });
            }
        };
        place_self_describing_stub(
            cx,
            dir_handle,
            &shared_rel,
            launcher_abs,
            shared_abs.as_str(),
            base_config,
            cached_launcher,
            tables,
            alloc,
        )?;
        shared_stubs.signed_count = shared_stubs.signed_count.saturating_add(1);
        if let Some(slot) = shared_stubs.stubs.get_mut(bin_id) {
            *slot = Some(shared_abs);
        }
    }
    let shared_path = shared_stubs
        .stubs
        .get(bin_id)
        .and_then(|opt| opt.as_ref())
        .map(|path| path.as_str())
        .ok_or_else(|| BinStubError::StubSlot {
            path: owned_text(launcher_abs, tables),
            why: "shared stub missing after creation",
        })?;

    // 2. Create per-row `<package>` subdir, hardlink the single signed inode (0 copies, 0 signs),
    //    and write the tiny per-row `.blaze-program` sidecar.
    let pkg_abs = format_covariant(tables, format_args!("{}/{}", guard.dir.as_str(), package));
    ensure_dir_posix(pkg_abs.as_str(), tables)?;
    if !guard.pkg_dirs.iter().any(|p| p.as_str() == pkg_abs.as_str()) {
        with alloc = tables {
            guard.pkg_dirs.push(pkg_abs);
        }
    }
    let host_path = format_covariant(row_alloc, format_args!("{}/{}/{}", guard.dir.as_str(), package, bin_name));
    with alloc = tables {
        guard.files.push(owned_text(host_path.as_str(), tables));
    }
    link_path(shared_path, host_path.as_str(), tables)?;

    let sidecar_path = blaze_own::text::format(frame, core::format_args!("{}.blaze-program", host_path.as_str()));
    with alloc = tables {
        guard.files.push(owned_text(sidecar_path.as_str(), tables));
    }
    let mut sidecar = Covariant::new(String::new(), alloc);
    blaze_own::text::format_into(&mut sidecar, format_args!("owner={suite}:{row}\n"));
    if let Some((image_hex, image_digest, image_gen)) = boot_image {
        blaze_own::text::format_into(&mut sidecar, format_args!("image_hex={image_hex}\n"));
        blaze_own::text::format_into(&mut sidecar, format_args!("image_digest={image_digest}\n"));
        blaze_own::text::format_into(&mut sidecar, format_args!("image_gen={image_gen}\n"));
    }
    write_small_file_posix(sidecar_path.as_str(), sidecar.as_bytes(), 0o600, tables)?;
    Ok(host_path)
}

#[cfg(unix)]
fn with_cstr<T>(
    path: &str,
    tables: Alloc<'static>,
    f: impl FnOnce(&CStr) -> Result<T, BinStubError>,
) -> Result<T, BinStubError> {
    let bytes = path.as_bytes();
    let mut buf = [0u8; 4096];
    if bytes.len() >= buf.len() || bytes.contains(&0) {
        return Err(BinStubError::PathInvalid { path: owned_text(path, tables) });
    }
    if let Some(dst) = buf.get_mut(..bytes.len()) {
        dst.copy_from_slice(bytes);
    }
    let Some(with_nul) = buf.get(..=bytes.len()) else {
        return Err(BinStubError::PathInvalid { path: owned_text(path, tables) });
    };
    let Ok(cstr) = CStr::from_bytes_with_nul(with_nul) else {
        return Err(BinStubError::PathInvalid { path: owned_text(path, tables) });
    };
    f(cstr)
}

#[cfg(unix)]
#[expect(clippy::too_many_arguments, reason = "places one self-describing launcher stub using the command's directory, template cache, and allocators")]
fn place_self_describing_stub<'a>(
    cx: &Cx,
    pkg_dir: &Dir<ReadWrite>,
    bin_rel: &Path,
    launcher_abs: &str,
    stub_abs: &str,
    config: &[u8],
    cached_template: &mut Option<LauncherTemplate<'a>>,
    tables: Alloc<'static>,
    alloc: Alloc<'a>,
) -> Result<(), BinStubError> {
    let template = match cached_template.as_mut() {
        Some(t) => t,
        None => {
            let bytes = read_file_posix(launcher_abs, tables, alloc)?;
            let slot_offset = find_stub_slot(bytes.as_slice()).map_err(|why| BinStubError::StubSlot {
                path: owned_text(launcher_abs, tables),
                why,
            })?;
            cached_template.insert(LauncherTemplate { bytes, slot_offset })
        }
    };
    patch_stub_slot(template.bytes.as_mut_slice(), template.slot_offset, config).map_err(|why| {
        BinStubError::StubSlot { path: owned_text(stub_abs, tables), why }
    })?;
    #[cfg(target_os = "macos")]
    with alloc = alloc { resign_macho_after_patch(&mut template.bytes, template.slot_offset, STUB_SLOT_SIZE) }.map_err(|why| {
        BinStubError::MachoSignature { path: owned_text(stub_abs, tables), why }
    })?;
    pkg_dir
        .publish(cx, bin_rel, Content::bytes(template.bytes.as_slice()), Durable::No)
        .map_err(BinStubError::Fs)?;
    chmod_path(stub_abs, 0o755, tables)?;
    Ok(())
}

#[cfg(unix)]
fn read_file_posix<'a>(path: &str, tables: Alloc<'static>, alloc: Alloc<'a>) -> Result<Scratch<'a, u8>, BinStubError> {
    read_file_bytes(path, alloc).map_err(|why| match why {
        ReadFileError::InvalidPath => BinStubError::PathInvalid { path: owned_text(path, tables) },
        ReadFileError::Os(errno) => BinStubError::Stub { path: owned_text(path, tables), errno },
    })
}

#[cfg(unix)]
fn chmod_path(path: &str, mode: blaze_sys::posix::types::mode_t, tables: Alloc<'static>) -> Result<(), BinStubError> {
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::change_mode_at;

    with_cstr(path, tables, |cstr| {
        change_mode_at(CWD, blaze_sys::Path::new(cstr), mode)
            .map_err(|errno| BinStubError::Stub { path: owned_text(path, tables), errno })
    })
}

#[cfg(test)]
mod dst_tests {
    use super::{
        Alloc, BinBackend, BinProtocol, BinServeError, BinServeWhy, BinStubError, Child, ChildSent, Covariant,
        EnteredFn, Errno, HANDSHAKE_LEN, LauncherTemplate, ListenerPoll, MultiSuiteError, Needs, NotKept,
        ParentError, Reply, STUB_SLOT_HEADER, STUB_SLOT_MAGIC, STUB_SLOT_PATCHED, STUB_SLOT_SIZE,
        STUB_SLOT_UNPATCHED, Scratch, String, Vec, WireOut, dedup_sorted, find_stub_slot, format_covariant,
        owned_boot_err, owned_text, patch_stub_slot, read_be32, read_le32, resign_macho_after_patch,
        should_build_warm_boot_image, wire_out,
    };
    #[cfg(unix)]
    use super::{
        SharedStubsPool, chmod_path, create_private_bins_dir, create_private_socket_dir,
        interpret_listener_poll, prepare_shared_row_stub_files, read_file_posix, with_cstr,
        write_small_file_posix,
    };
    use blaze_hash::{FixedState, Set, SetOpts};
    use blaze_launch::wire::run::{Down, Needed, Symbol, Up};
    use blaze_launch::wire::{RecordId, split};
    use blaze_launch::{Slot, Tier};
    use blaze_run::postings::FnName;
    use blaze_typeck::ItemKey;

    use crate::start_list::Certificate;
    use crate::test_cache::{VerifiedDecode, decode_verified_status, encode_verified};

    /// Deterministic PRNG (xorshift64*) for reproducible DST interleavings.
    struct Rng(u64);

    impl Rng {
        fn new(seed: u64) -> Self {
            Self(if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed })
        }

        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            self.0 = x;
            x.wrapping_mul(0x2545_f491_4f6c_1dd1)
        }

        fn range(&mut self, upper: usize) -> usize {
            if upper <= 1 {
                return 0;
            }
            usize::try_from(self.next_u64() % bstd::int::Cast::<usize, u64>::widen(upper)).unwrap_or(0)
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PlantedBug {
        None,
        /// Re-introduces the bug where a still-live owned connection leaves a pure test keepable.
        LiveConnStillKeepable,
        /// Re-introduces the bug where queued or partially-handshaken peers leave a row keepable.
        UnattributedPeerStillKeepable,
        /// Re-introduces the bug where a listener poll error is swallowed as `Queued` instead of
        /// returning a typed `BinServeError`.
        SwallowListenerPollError,
        /// Re-introduces the bug where a binary serving error reports the wrong owner.
        WrongErrorOwner,
        /// Re-introduces the bug where an outbox overflow is silently ignored.
        IgnoreOutboxCap,
    }

    struct SimSession {
        served: u64,
    }

    struct SimBackend<'a> {
        bin_count: usize,
        /// Shared per-binary verified `(instance_key, content_key)` pairs persisted via `BZTV`.
        verified: Scratch<'a, Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>>,
        /// Shared per-binary warm symbol count populated across concurrent peers.
        warm_counts: Scratch<'a, usize>,
        /// Fault injection: trigger a typed `ParentError` on the next serve when set.
        inject_parent_err: bool,
        /// Fault injection: emit an oversized `Down::Bytes` frame past `max_outbox`.
        inject_outbox_overflow: bool,
        bug: PlantedBug,
        tables: Alloc<'static>,
        alloc: Alloc<'a>,
    }

    impl<'a> SimBackend<'a> {
        fn new(bin_count: usize, bug: PlantedBug, tables: Alloc<'static>, alloc: Alloc<'a>) -> Self {
            let mut verified = with alloc = alloc { Scratch::with_capacity(bin_count) };
            let mut warm_counts = with alloc = alloc { Scratch::with_capacity(bin_count) };
            for _ in 0..bin_count {
                with alloc = alloc {
                    verified.push(Set::new(SetOpts { hasher: FixedState::default(), alloc: tables, capacity: None }));
                    warm_counts.push(0);
                }
            }
            Self {
                bin_count,
                verified,
                warm_counts,
                inject_parent_err: false,
                inject_outbox_overflow: false,
                bug,
                tables,
                alloc,
            }
        }
    }

    impl<'a> BinBackend<'a> for SimBackend<'a> {
        type Session = SimSession;

        fn bin_count(&self) -> usize {
            self.bin_count
        }

        fn bin_names(&self, bin_id: usize) -> (&str, &str) {
            match bin_id {
                0 => ("pkg_a", "helper_pure"),
                1 => ("pkg_b", "helper_impure"),
                _ => ("pkg_c", "helper_extra"),
            }
        }

        fn on_handshake(
            &mut self,
            _slot: usize,
            bin_id: usize,
            owner: Option<(u32, u32)>,
            _image_gen: u32,
            keep: &mut Result<(), NotKept>,
            _keep_detail: &mut Option<Covariant<'static, String>>,
            outbox: &mut WireOut<Alloc<'a>>,
            _out_at: usize,
            _max_outbox: usize,
        ) -> Result<Self::Session, BinServeError> {
            // Bin 1 models an eager-native binary (impure from start); bin 0 starts pure.
            *keep = if bin_id == 1 { Err(NotKept::Foreign) } else { Ok(()) };
            Down::Personality { slot: Slot(0) }.encode(1, outbox).map_err(|why| BinServeError {
                owner,
                package: owned_text(self.bin_names(bin_id).0, self.tables),
                bin: owned_text(self.bin_names(bin_id).1, self.tables),
                why: BinServeWhy::Parent(ParentError::Wire(why)),
            })?;
            Ok(SimSession { served: 0 })
        }

        fn serve_frame(
            &mut self,
            bin_id: usize,
            owner: Option<(u32, u32)>,
            session: &mut Self::Session,
            inbox: &[u8],
            outbox: &mut WireOut<Alloc<'a>>,
            _out_at: usize,
            max_outbox: usize,
            keep: &mut Result<(), NotKept>,
            _keep_detail: &mut Option<Covariant<'static, String>>,
            entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
        ) -> Result<(usize, bool), BinServeError> {
            let Some((item, taken)) = split(inbox).map_err(|why| BinServeError {
                owner,
                package: owned_text(self.bin_names(bin_id).0, self.tables),
                bin: owned_text(self.bin_names(bin_id).1, self.tables),
                why: BinServeWhy::Parent(ParentError::Wire(why)),
            })? else {
                return Ok((0, true));
            };
            let (req_id, up) = Up::decode(item).map_err(|why| BinServeError {
                owner,
                package: owned_text(self.bin_names(bin_id).0, self.tables),
                bin: owned_text(self.bin_names(bin_id).1, self.tables),
                why: BinServeWhy::Parent(ParentError::Wire(why)),
            })?;
            if self.inject_parent_err {
                self.inject_parent_err = false;
                let err_owner = if self.bug == PlantedBug::WrongErrorOwner { Some((999, 999)) } else { owner };
                return Err(BinServeError {
                    owner: err_owner,
                    package: owned_text(self.bin_names(bin_id).0, self.tables),
                    bin: owned_text(self.bin_names(bin_id).1, self.tables),
                    why: BinServeWhy::Parent(ParentError::Full),
                });
            }
            let sym_bytes = match up {
                Up::Need { need: Needed::Symbol(Symbol(s)), .. } => s,
                Up::Need { need: Needed::Slot(Slot(n)), .. } => {
                    let mut b = [0u8; 32];
                    b[0..4].copy_from_slice(&n.to_le_bytes());
                    b
                }
                Up::Fault { .. } => [0xFF; 32],
            };
            session.served += 1;
            // Convention in DST: symbol byte 0 >= 0x80 marks an impure foreign call.
            if sym_bytes[0] >= 0x80 {
                if keep.is_ok() {
                    *keep = Err(NotKept::Foreign);
                }
            } else if keep.is_ok() {
                with alloc = self.alloc {
                    let mut name = Scratch::new();
                    name.extend_from_slice(&sym_bytes[..4]);
                    entered_fns.push(EnteredFn {
                        symbol: FnName(sym_bytes),
                        code_key: sym_bytes,
                        tabled: ItemKey(u128::from(sym_bytes[0])),
                        name,
                    });
                }
            }
            if let Some(vset) = self.verified.get_mut(bin_id) {
                let mut content = sym_bytes;
                content[31] ^= u8::try_from(bin_id).unwrap_or(0);
                vset.insert((sym_bytes, content));
            }
            if let Some(warm) = self.warm_counts.get_mut(bin_id) {
                *warm += 1;
            }
            if self.inject_outbox_overflow {
                self.inject_outbox_overflow = false;
                // Push more than `max_outbox` bytes into `outbox` to verify `BinProtocol` catches it.
                let over = max_outbox.saturating_add(128);
                let mut big = with alloc = self.alloc { Scratch::with_capacity(over) };
                with alloc = self.alloc {
                    big.resize(over, 0xAB);
                }
                if self.bug != PlantedBug::IgnoreOutboxCap {
                    outbox.extend_from_slice(big.as_slice());
                }
            } else {
                let rec = RecordId(sym_bytes);
                Down::Publish { slot: Slot(0), tier: Tier::Zero, record: rec }
                    .encode(req_id, outbox)
                    .map_err(|why| BinServeError {
                        owner,
                        package: owned_text(self.bin_names(bin_id).0, self.tables),
                        bin: owned_text(self.bin_names(bin_id).1, self.tables),
                        why: BinServeWhy::Parent(ParentError::Wire(why)),
                    })?;
            }
            Ok((taken, false))
        }
    }

    struct SimPeer<'a> {
        id: u64,
        bin_id: usize,
        owner: Option<(u32, u32)>,
        /// Bytes queued from client -> server (split into arbitrary tiny chunks).
        to_send: Scratch<'a, u8>,
        send_at: usize,
        /// Bytes received from server -> client.
        received: Scratch<'a, u8>,
        /// Expected symbols already processed by the server (oracle truth).
        oracle_keep: Result<(), NotKept>,
        oracle_entered: Scratch<'a, [u8; 32]>,
        /// Track whether handshake bytes have all been delivered.
        handshake_sent: bool,
        /// Track frame end offsets in `to_send` with each frame's symbol for exact oracle sync.
        frame_ends: Scratch<'a, (usize, [u8; 32])>,
        frame_idx: usize,
        closed: bool,
    }

    fn encode_handshake(bin_id: u32, owner: Option<(u32, u32)>, out: &mut Vec<u8>) using alloc: Alloc<'_> {
        encode_handshake_with_image(bin_id, owner, 0, out);
    }

    fn encode_handshake_with_image(bin_id: u32, owner: Option<(u32, u32)>, image_gen: u32, out: &mut Vec<u8>) using alloc: Alloc<'_> {
        out.extend_from_slice(&bin_id.to_le_bytes());
        let (s, r) = owner.unwrap_or((u32::MAX, u32::MAX));
        out.extend_from_slice(&s.to_le_bytes());
        out.extend_from_slice(&r.to_le_bytes());
        out.extend_from_slice(&image_gen.to_le_bytes());
    }

    fn run_dst(seed: u64, bug: PlantedBug) -> Result<(), &'static str> {
        const MAX_SIM_CONNS: usize = 6;
        const MAX_SIM_INBOX: usize = 512;
        const MAX_SIM_OUTBOX: usize = 2048;
        const BIN_COUNT: usize = 2;

        let alloc = blaze_own::testing::heap().alloc();
        let mut rng = Rng::new(seed);
        let mut proto: BinProtocol<'static, SimSession, ()> =
            BinProtocol::new(MAX_SIM_CONNS, MAX_SIM_INBOX, MAX_SIM_OUTBOX, alloc, alloc);
        let mut backend = SimBackend::new(BIN_COUNT, bug, alloc, alloc);
        let mut peers: Scratch<'static, SimPeer<'static>> = with alloc = alloc { Scratch::new() };
        // Simulated kernel accept queue on the listening socket (`same_uid` for each queued peer).
        let mut listen_queue: Scratch<'static, bool> = with alloc = alloc { Scratch::new() };

        // Oracle persisted BZTV set per binary (checked across simulated restarts).
        let mut oracle_bztv: Scratch<'static, Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>> =
            with alloc = alloc { Scratch::with_capacity(BIN_COUNT) };
        for _ in 0..BIN_COUNT {
            with alloc = alloc {
                oracle_bztv.push(Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None }));
            }
        }
        let cert_today = Certificate::for_tests([0x42; 32]);
        let cert_stale = Certificate::for_tests([0x99; 32]);

        for step in 0..400usize {
            // Invariant 1: active connection count never exceeds `max_conns`.
            if proto.conns().len() > MAX_SIM_CONNS {
                return Err("live connection count exceeded max_conns");
            }
            // Slots may be reused in any order, but every slot in the issued prefix
            // must occur exactly once across active peers and the free stack.
            let issued = proto.conns().len() + proto.free_slots.len();
            let mut seen = [false; MAX_SIM_CONNS];
            for slot in proto.conns().iter().map(|c| c.slot).chain(proto.free_slots.iter().copied()) {
                if slot >= issued || slot >= MAX_SIM_CONNS || seen[slot] {
                    return Err("duplicate or out-of-range relay slot");
                }
                seen[slot] = true;
            }
            // Invariant 2: every live peer respects inbox and outbox caps.
            for conn in proto.conns() {
                if conn.inbox.len() > MAX_SIM_INBOX {
                    return Err("live peer inbox exceeded max_inbox");
                }
                if conn.outbox.len().saturating_sub(conn.out_at) > MAX_SIM_OUTBOX {
                    return Err("live peer outbox exceeded max_outbox");
                }
            }

            let op = rng.range(100);
            if op < 12 {
                // Client calls `connect()`: enters the simulated kernel listener accept queue.
                if listen_queue.len() < 4 {
                    let same_uid = rng.range(8) != 0;
                    with alloc = alloc {
                        listen_queue.push(same_uid);
                    }
                }
            } else if op < 26 && !listen_queue.is_empty() {
                // Server calls `accept()` on the next peer queued on the listening socket.
                let same_uid = listen_queue.remove_swap(0);
                let was_full = proto.conns().len() >= MAX_SIM_CONNS;
                let accepted = proto.accept(same_uid, ());
                if !same_uid || was_full {
                    if accepted.is_some() {
                        return Err("accepted peer despite wrong UID or full table");
                    }
                    continue;
                }
                let Some(id) = accepted else {
                    return Err("failed to accept valid peer below cap");
                };
                let bin_id = if rng.range(12) == 0 { 99 } else { rng.range(BIN_COUNT) };
                let owner = if rng.range(6) == 0 {
                    None
                } else {
                    Some((u32::try_from(rng.range(2)).unwrap_or(0), u32::try_from(rng.range(4)).unwrap_or(0)))
                };
                let mut to_send = with alloc = alloc { Scratch::new() };
                with alloc = alloc {
                    encode_handshake(u32::try_from(bin_id).unwrap_or(0), owner, &mut to_send);
                }
                let mut frame_ends = with alloc = alloc { Scratch::new() };
                let frames = 1 + rng.range(4);
                for f in 0..frames {
                    let mut sym = [0u8; 32];
                    let impure = rng.range(5) == 0;
                    sym[0] = if impure {
                        0x80 | u8::try_from(rng.range(16)).unwrap_or(0)
                    } else {
                        u8::try_from(1 + rng.range(32)).unwrap_or(1)
                    };
                    sym[1] = u8::try_from(step & 0xff).unwrap_or(0);
                    sym[2] = u8::try_from(f).unwrap_or(0);
                    let mut frame_buf = wire_out(alloc);
                    Up::Need { need: Needed::Symbol(Symbol(sym)), thread: blaze_launch::Thread(0) }
                        .encode(u64::try_from(f + 1).unwrap_or(1), &mut frame_buf)
                        .map_err(|_| "encode Up::Need failed")?;
                    with alloc = alloc {
                        to_send.extend_from_slice(frame_buf.as_slice());
                        frame_ends.push((to_send.len(), sym));
                    }
                }
                with alloc = alloc {
                    peers.push(SimPeer {
                        id,
                        bin_id,
                        owner,
                        to_send,
                        send_at: 0,
                        received: Scratch::new(),
                        oracle_keep: if bin_id == 1 { Err(NotKept::Foreign) } else { Ok(()) },
                        oracle_entered: Scratch::new(),
                        handshake_sent: false,
                        frame_ends,
                        frame_idx: 0,
                        closed: false,
                    });
                }
            } else if op < 58 && !proto.conns().is_empty() {
                // Feed a random tiny chunk (1..=7 bytes) from a live peer into `BinProtocol`.
                let idx = rng.range(proto.conns().len());
                let Some(peer_id) = proto.conn(idx).map(|c| c.id) else { continue };
                let Some(peer) = peers.iter_mut().find(|p| p.id == peer_id) else { continue };
                if peer.send_at >= peer.to_send.len() {
                    proto.on_eof(idx);
                    peer.closed = true;
                    proto.reap_dead();
                    continue;
                }
                let want_parent_err = rng.range(40) == 0 && peer.handshake_sent && peer.bin_id < BIN_COUNT;
                let want_outbox_over = !want_parent_err && rng.range(45) == 0 && peer.handshake_sent && peer.bin_id < BIN_COUNT;
                let want_inbox_over = !want_parent_err && !want_outbox_over && rng.range(50) == 0 && peer.handshake_sent && peer.bin_id < BIN_COUNT;
                if want_inbox_over {
                    let mut junk = with alloc = alloc { Scratch::with_capacity(MAX_SIM_INBOX + 16) };
                    with alloc = alloc {
                        junk.resize(MAX_SIM_INBOX + 16, 0xFF);
                    }
                    match proto.feed_bytes(idx, junk.as_slice(), &mut backend) {
                        Err(err) => {
                            if err.owner != peer.owner {
                                return Err("inbox overflow error attributed to wrong owner");
                            }
                            peer.closed = true;
                            proto.reap_dead();
                        }
                        Ok(_) => return Err("inbox overflow was not rejected"),
                    }
                    continue;
                }
                // Pick chunk size; when injecting a serve fault, deliver up to the next frame boundary
                // so the fault deterministically fires on this step.
                let next_end = peer
                    .frame_ends
                    .get(peer.frame_idx)
                    .map_or(peer.to_send.len(), |&(end, _)| end);
                let chunk_len = if want_parent_err || want_outbox_over {
                    next_end.saturating_sub(peer.send_at).max(1)
                } else {
                    (1 + rng.range(7)).min(peer.to_send.len() - peer.send_at)
                };
                if want_parent_err {
                    backend.inject_parent_err = true;
                } else if want_outbox_over {
                    backend.inject_outbox_overflow = true;
                }
                let start = peer.send_at;
                let end = (start + chunk_len).min(peer.to_send.len());
                let Some(chunk) = peer.to_send.get(start..end) else { continue };
                let res = proto.feed_bytes(idx, chunk, &mut backend);
                peer.send_at = end;
                if !peer.handshake_sent && peer.send_at >= HANDSHAKE_LEN {
                    peer.handshake_sent = true;
                }
                match res {
                    Ok(_) => {
                        if want_parent_err {
                            return Err("injected parent error did not surface");
                        }
                        if want_outbox_over {
                            return Err("outbox overflow was not rejected");
                        }
                        if peer.bin_id >= BIN_COUNT && peer.handshake_sent {
                            peer.closed = true;
                        } else if peer.bin_id < BIN_COUNT {
                            while let Some(&(f_end, sym)) = peer.frame_ends.get(peer.frame_idx) {
                                if peer.send_at < f_end {
                                    break;
                                }
                                peer.frame_idx += 1;
                                if sym[0] >= 0x80 {
                                    if peer.oracle_keep.is_ok() {
                                        peer.oracle_keep = Err(NotKept::Foreign);
                                    }
                                } else if peer.oracle_keep.is_ok() {
                                    with alloc = alloc {
                                        peer.oracle_entered.push(sym);
                                    }
                                }
                                if let Some(oset) = oracle_bztv.get_mut(peer.bin_id) {
                                    let mut content = sym;
                                    content[31] ^= u8::try_from(peer.bin_id).unwrap_or(0);
                                    oset.insert((sym, content));
                                }
                            }
                        }
                    }
                    Err(err) => {
                        if err.owner != peer.owner {
                            return Err("serve error attributed to wrong owner");
                        }
                        if want_outbox_over && peer.bin_id < BIN_COUNT {
                            if let Some(&(f_end, sym)) = peer.frame_ends.get(peer.frame_idx)
                                && peer.send_at >= f_end
                            {
                                peer.frame_idx += 1;
                                if sym[0] >= 0x80 {
                                    if peer.oracle_keep.is_ok() {
                                        peer.oracle_keep = Err(NotKept::Foreign);
                                    }
                                } else if peer.oracle_keep.is_ok() {
                                    with alloc = alloc {
                                        peer.oracle_entered.push(sym);
                                    }
                                }
                                if let Some(oset) = oracle_bztv.get_mut(peer.bin_id) {
                                    let mut content = sym;
                                    content[31] ^= u8::try_from(peer.bin_id).unwrap_or(0);
                                    oset.insert((sym, content));
                                }
                            }
                        }
                        peer.closed = true;
                    }
                }
                proto.reap_dead();
            } else if op < 76 && !proto.conns().is_empty() {
                // Partial outbound drain (1..=32 bytes) or injected socket write error.
                let idx = rng.range(proto.conns().len());
                let Some(peer_id) = proto.conn(idx).map(|c| c.id) else { continue };
                let Some(peer) = peers.iter_mut().find(|p| p.id == peer_id) else { continue };
                if rng.range(16) == 0 {
                    proto.on_io_error(idx);
                    peer.closed = true;
                    proto.reap_dead();
                } else {
                    let pending = proto.pending_out(idx);
                    if !pending.is_empty() {
                        let take = (1 + rng.range(32)).min(pending.len());
                        if let Some(slice) = pending.get(..take) {
                            with alloc = alloc {
                                peer.received.extend_from_slice(slice);
                            }
                        }
                        proto.ack_out(idx, take);
                        if proto.conn(idx).is_some_and(|c| c.dead) {
                            peer.closed = true;
                        }
                        proto.reap_dead();
                    }
                }
            } else if op < 88 && !proto.conns().is_empty() {
                // Disconnect (EOF) a peer mid-handshake, mid-frame, or after completion.
                let idx = rng.range(proto.conns().len());
                let Some(peer_id) = proto.conn(idx).map(|c| c.id) else { continue };
                let Some(peer) = peers.iter_mut().find(|p| p.id == peer_id) else { continue };
                proto.on_eof(idx);
                if proto.conn(idx).is_some_and(|c| c.dead) {
                    peer.closed = true;
                }
                proto.reap_dead();
            } else if op < 95 {
                // Finish an owner `(suite, row)` and check the evidence + listener-poll oracle!
                use blaze_sys::posix::io::PollEvents;
                let suite = u32::try_from(rng.range(2)).unwrap_or(0);
                let row = u32::try_from(rng.range(4)).unwrap_or(0);
                // Derive the simulated kernel `poll` outcome from `listen_queue` plus occasional
                // injected kernel poll failures (`Errno::BadF` or `PollEvents::ERR`).
                let inject_poll_err = rng.range(12) == 0;
                let (poll_res, poll_found) = if inject_poll_err {
                    if rng.range(2) == 0 {
                        (Err(Errno::BadF), PollEvents::NONE)
                    } else {
                        (Ok(1), PollEvents::ERR)
                    }
                } else if !listen_queue.is_empty() {
                    (Ok(1), PollEvents::IN)
                } else {
                    (Ok(0), PollEvents::NONE)
                };
                let listener = match interpret_listener_poll(poll_res, poll_found) {
                    ListenerPoll::Err(_) if bug == PlantedBug::SwallowListenerPollError => ListenerPoll::Queued,
                    poll @ (ListenerPoll::Idle | ListenerPoll::Queued | ListenerPoll::Err(_)) => poll,
                };
                let mut drained_entered = with alloc = alloc { Scratch::new() };
                let mut drained_keep: Result<(), NotKept> = Ok(());

                let drain_res = if bug == PlantedBug::LiveConnStillKeepable {
                    // Simulate ONLY the live-owned-conn bug (still propagating poll errors and
                    // rejecting queued/pre-handshake peers).
                    match listener {
                        ListenerPoll::Err(errno) => Err(BinServeError {
                            owner: Some((suite, row)),
                            package: owned_text("<listener>", alloc),
                            bin: owned_text("<listener>", alloc),
                            why: BinServeWhy::ListenerPoll(errno),
                        }),
                        ListenerPoll::Queued | ListenerPoll::Idle => {
                            if listener == ListenerPoll::Queued && drained_keep.is_ok() {
                                drained_keep = Err(NotKept::Untraced);
                            }
                            for conn in proto.conns.iter_mut() {
                                if !conn.dead && conn.bin_id.is_none() {
                                    if drained_keep.is_ok() {
                                        drained_keep = Err(NotKept::Untraced);
                                    }
                                } else if conn.owner == Some((suite, row)) {
                                    if let Err(why) = conn.keep
                                        && drained_keep.is_ok()
                                    {
                                        drained_keep = Err(why);
                                    }
                                    while let Some(e) = conn.entered_fns.pop() {
                                        with alloc = alloc {
                                            drained_entered.push(e);
                                        }
                                    }
                                }
                            }
                            let mut i = 0;
                            while i < proto.evidence.len() {
                                if proto.evidence.get(i).is_some_and(|ev| ev.suite == suite && ev.row == row) {
                                    let mut ev = proto.evidence.remove_swap(i);
                                    if let Err(why) = ev.keep
                                        && drained_keep.is_ok()
                                    {
                                        drained_keep = Err(why);
                                    }
                                    while let Some(e) = ev.entered_fns.pop() {
                                        with alloc = alloc {
                                            drained_entered.push(e);
                                        }
                                    }
                                } else {
                                    i += 1;
                                }
                            }
                            Ok(())
                        }
                    }
                } else if bug == PlantedBug::UnattributedPeerStillKeepable {
                    // Simulate ONLY the queued/pre-handshake omission (still propagating poll errors).
                    match listener {
                        ListenerPoll::Err(errno) => Err(BinServeError {
                            owner: Some((suite, row)),
                            package: owned_text("<listener>", alloc),
                            bin: owned_text("<listener>", alloc),
                            why: BinServeWhy::ListenerPoll(errno),
                        }),
                        ListenerPoll::Queued | ListenerPoll::Idle => {
                            for conn in proto.conns.iter_mut() {
                                if conn.owner == Some((suite, row)) {
                                    if !conn.dead {
                                        if drained_keep.is_ok() {
                                            drained_keep = Err(conn.keep.err().unwrap_or(NotKept::Untraced));
                                        }
                                    } else if let Err(why) = conn.keep
                                        && drained_keep.is_ok()
                                    {
                                        drained_keep = Err(why);
                                    }
                                    while let Some(e) = conn.entered_fns.pop() {
                                        with alloc = alloc {
                                            drained_entered.push(e);
                                        }
                                    }
                                }
                            }
                            let mut i = 0;
                            while i < proto.evidence.len() {
                                if proto.evidence.get(i).is_some_and(|ev| ev.suite == suite && ev.row == row) {
                                    let mut ev = proto.evidence.remove_swap(i);
                                    if let Err(why) = ev.keep
                                        && drained_keep.is_ok()
                                    {
                                        drained_keep = Err(why);
                                    }
                                    while let Some(e) = ev.entered_fns.pop() {
                                        with alloc = alloc {
                                            drained_entered.push(e);
                                        }
                                    }
                                } else {
                                    i += 1;
                                }
                            }
                            Ok(())
                        }
                    }
                } else {
                    let mut drained_detail = None;
                    proto.drain_owner_evidence(suite, row, listener, &mut drained_entered, &mut drained_keep, &mut drained_detail)
                };

                if inject_poll_err {
                    match drain_res {
                        Err(err) => {
                            if err.owner != Some((suite, row)) {
                                return Err("listener poll error attributed to wrong owner");
                            }
                            if !matches!(err.why, BinServeWhy::ListenerPoll(_)) {
                                return Err("listener poll error had wrong variant");
                            }
                        }
                        Ok(()) => return Err("listener poll error was swallowed instead of propagated"),
                    }
                    continue;
                }
                if drain_res.is_err() {
                    return Err("unexpected listener poll error on healthy listener");
                }

                // Oracle: check whether ANY live peer currently has `owner == Some((suite, row))`,
                // OR any live peer is still pre-handshake (`bin_id.is_none()`), OR `listen_queue`
                // holds an unaccepted peer.
                let has_live_owned = proto
                    .conns()
                    .iter()
                    .any(|c| !c.dead && c.owner == Some((suite, row)));
                let has_unattributed = !listen_queue.is_empty()
                    || proto.conns().iter().any(|c| !c.dead && c.bin_id.is_none());
                let mut expected_keep: Result<(), NotKept> = Ok(());
                let mut expected_entered: Scratch<'static, [u8; 32]> = with alloc = alloc { Scratch::new() };
                let mut idx = 0;
                while idx < peers.len() {
                    let matches = peers
                        .get(idx)
                        .is_some_and(|p| p.handshake_sent && p.bin_id < BIN_COUNT && p.owner == Some((suite, row)));
                    if matches {
                        let is_closed = peers.get(idx).is_some_and(|p| p.closed);
                        if is_closed {
                            let p = peers.remove_swap(idx);
                            if let Err(why) = p.oracle_keep
                                && expected_keep.is_ok()
                            {
                                expected_keep = Err(why);
                            }
                            for sym in p.oracle_entered.iter() {
                                with alloc = alloc {
                                    expected_entered.push(*sym);
                                }
                            }
                            continue;
                        } else if let Some(p) = peers.get_mut(idx) {
                            // Still live -> row must be unkeepable, and live entered_fns were drained.
                            expected_keep = Err(NotKept::Untraced);
                            p.oracle_entered.clear();
                        }
                    }
                    idx += 1;
                }
                if has_live_owned && drained_keep.is_ok() {
                    return Err("row with live helper connection was marked keepable");
                }
                if has_unattributed && drained_keep.is_ok() {
                    return Err("row with queued or pre-handshake helper peer was marked keepable");
                }
                if !has_live_owned && !has_unattributed {
                    if drained_keep.is_ok() != expected_keep.is_ok() {
                        return Err("purity verdict diverged from oracle");
                    }
                    if drained_keep.is_ok() {
                        let mut got: Scratch<'static, [u8; 32]> = with alloc = alloc { Scratch::new() };
                        for e in drained_entered.iter() {
                            with alloc = alloc {
                                got.push(e.symbol.0);
                            }
                        }
                        got.sort_unstable();
                        expected_entered.sort_unstable();
                        if got.as_slice() != expected_entered.as_slice() {
                            return Err("entered_fns diverged from oracle");
                        }
                    }
                }
            } else {
                // Durability checkpoint: serialize `BZTV` verified pairs, verify exact round-trip
                // under `cert_today`, stale rejection under `cert_stale`, and corruption detection.
                for bin_id in 0..BIN_COUNT {
                    let Some(vset) = backend.verified.get(bin_id) else { continue };
                    let Some(oset) = oracle_bztv.get(bin_id) else { continue };
                    let mut pairs: Scratch<'static, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
                    for &pair in vset.iter() {
                        with alloc = alloc {
                            pairs.push(pair);
                        }
                    }
                    pairs.sort_unstable();
                    dedup_sorted(&mut pairs);
                    let mut bytes: Scratch<'static, u8> = with alloc = alloc { Scratch::new() };
                    let today = *cert_today.bytes();
                    let stale = *cert_stale.bytes();
                    with alloc = alloc {
                        encode_verified(today, today, pairs.as_slice(), &[], &mut bytes);
                    }
                    let mut reloaded_closed: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>> =
                        Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None });
                    let mut reloaded_ws: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>> =
                        Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None });
                    match decode_verified_status(bytes.as_slice(), today, today, &mut reloaded_closed, &mut reloaded_ws) {
                        VerifiedDecode::Loaded(n, 0) if n == oset.len() => {
                            for pair in oset.iter() {
                                if !reloaded_closed.contains(pair) {
                                    return Err("reloaded BZTV missed an oracle verified pair");
                                }
                            }
                        }
                        VerifiedDecode::Loaded(..) | VerifiedDecode::StaleCertificate | VerifiedDecode::Corrupt => {
                            return Err("BZTV round-trip failed under matching certificate");
                        }
                    }
                    let mut stale_closed: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>> =
                        Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None });
                    let mut stale_ws: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>> =
                        Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None });
                    if decode_verified_status(bytes.as_slice(), stale, stale, &mut stale_closed, &mut stale_ws)
                        != VerifiedDecode::StaleCertificate
                    {
                        return Err("BZTV did not reject stale certificate");
                    }
                    if let Some(last) = bytes.last_mut() {
                        *last ^= 0xFF;
                    }
                    let truncated = bytes.len().saturating_sub(1);
                    bytes.truncate(truncated);
                    let mut corrupt_closed: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>> =
                        Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None });
                    let mut corrupt_ws: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>> =
                        Set::new(SetOpts { hasher: FixedState::default(), alloc, capacity: None });
                    if decode_verified_status(bytes.as_slice(), today, today, &mut corrupt_closed, &mut corrupt_ws)
                        != VerifiedDecode::Corrupt
                    {
                        return Err("truncated BZTV was not flagged corrupt");
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn dst_concurrent_bin_protocol_matches_oracle_across_32_seeds() {
        for seed in 1u64..=32 {
            if let Err(why) = run_dst(seed, PlantedBug::None) {
                panic!("DST failed on seed {seed}: {why}");
            }
        }
    }

    #[test]
    fn dst_planted_bug_live_conn_keep_is_caught() {
        let mut caught = false;
        for seed in 1u64..=128 {
            if run_dst(seed, PlantedBug::LiveConnStillKeepable)
                == Err("row with live helper connection was marked keepable")
            {
                caught = true;
                break;
            }
        }
        assert!(caught, "planted bug LiveConnStillKeepable must be caught by the DST oracle");
    }

    #[test]
    fn dst_planted_bug_wrong_owner_error_is_caught() {
        let mut caught = false;
        for seed in 1u64..=32 {
            if run_dst(seed, PlantedBug::WrongErrorOwner) == Err("serve error attributed to wrong owner") {
                caught = true;
                break;
            }
        }
        assert!(caught, "planted bug WrongErrorOwner must be caught by the DST oracle");
    }

    #[test]
    fn dst_planted_bug_outbox_cap_bypass_is_caught() {
        let mut caught = false;
        for seed in 1u64..=32 {
            if run_dst(seed, PlantedBug::IgnoreOutboxCap) == Err("outbox overflow was not rejected") {
                caught = true;
                break;
            }
        }
        assert!(caught, "planted bug IgnoreOutboxCap must be caught by the DST oracle");
    }

    #[test]
    fn dst_planted_bug_unattributed_peer_keep_is_caught() {
        let mut caught = false;
        for seed in 1u64..=32 {
            if run_dst(seed, PlantedBug::UnattributedPeerStillKeepable)
                == Err("row with queued or pre-handshake helper peer was marked keepable")
            {
                caught = true;
                break;
            }
        }
        assert!(
            caught,
            "planted bug UnattributedPeerStillKeepable must be caught by the DST oracle"
        );
    }

    #[test]
    fn dst_planted_bug_swallow_listener_poll_error_is_caught() {
        let mut caught = false;
        for seed in 1u64..=32 {
            if run_dst(seed, PlantedBug::SwallowListenerPollError)
                == Err("listener poll error was swallowed instead of propagated")
            {
                caught = true;
                break;
            }
        }
        assert!(
            caught,
            "planted bug SwallowListenerPollError must be caught by the DST oracle"
        );
    }

    /// Brief test (b), the protocol half: three tests start the same binary, whose code cannot
    /// be made (a refusal of one instance, `Scope::One`). The first peer carries the whole cause,
    /// each later peer is refused with `Unservable` at its handshake or its next frame, the
    /// backend is asked to make the binary once (never retried, rule 3), and every failure names
    /// its own owner and is one test's (`is_tests`), so none stops the suite. Removing the
    /// `unservable` check in `feed_bytes` makes `made` 3 and the later causes `Parent`.
    #[test]
    fn a_binary_whose_code_cannot_be_made_is_diagnosed_once() {
        struct Refusing {
            made: u32,
            tables: Alloc<'static>,
        }

        impl<'a> BinBackend<'a> for Refusing {
            type Session = ();

            fn bin_count(&self) -> usize {
                1
            }

            fn bin_names(&self, _: usize) -> (&str, &str) {
                ("bgit", "bgit")
            }

            fn on_handshake(
                &mut self,
                _: usize,
                _: usize,
                owner: Option<(u32, u32)>,
                _: u32,
                _: &mut Result<(), NotKept>,
                _: &mut Option<Covariant<'static, String>>,
                _: &mut WireOut<Alloc<'a>>,
                _: usize,
                _: usize,
            ) -> Result<(), BinServeError> {
                self.made += 1;
                Err(BinServeError {
                    owner,
                    package: owned_text("bgit", self.tables),
                    bin: owned_text("bgit", self.tables),
                    why: BinServeWhy::Parent(ParentError::NoPersonality { function: None, path: None, symbol: [7; 32] }),
                })
            }

            fn serve_frame(
                &mut self,
                _: usize,
                _: Option<(u32, u32)>,
                _: &mut (),
                _: &[u8],
                _: &mut WireOut<Alloc<'a>>,
                _: usize,
                _: usize,
                _: &mut Result<(), NotKept>,
                _: &mut Option<Covariant<'static, String>>,
                _: &mut Scratch<'a, EnteredFn<'a>>,
            ) -> Result<(usize, bool), BinServeError> {
                Ok((0, true))
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let mut proto: BinProtocol<'static, (), ()> = BinProtocol::new(4, 512, 2048, alloc, alloc);
        let mut backend = Refusing { made: 0, tables: alloc };
        let mut causes = with alloc = alloc { Scratch::new() };
        for row in 0..3u32 {
            let idx = proto.conns().len();
            proto.accept(true, ()).expect("a slot");
            let mut hello = with alloc = alloc { Scratch::new() };
            with alloc = alloc {
                encode_handshake(0, Some((0, row)), &mut hello);
            }
            let err = proto.feed_bytes(idx, hello.as_slice(), &mut backend).expect_err("the binary's code is refused");
            assert!(err.is_tests(), "row {row}: one test's failure, not the suite's: {err}");
            assert_eq!(err.owner, Some((0, row)), "row {row}: the failure names its own test");
            with alloc = alloc {
                causes.push(err.why);
            }
        }
        assert_eq!(backend.made, 1, "the binary is made once, never again for a later test");
        assert!(matches!(causes[0], BinServeWhy::Parent(_)), "the first test carries the whole cause");
        assert!(causes[1..].iter().all(|why| matches!(why, BinServeWhy::Unservable)), "later tests point at the first");
    }

    #[test]
    fn stub_slot_find_and_patch_roundtrips_and_rejects_duplicates() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fake = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            fake.resize(STUB_SLOT_SIZE + 8192, 0u8);
        }
        let off = 4096usize;
        fake[off..off + 16].copy_from_slice(STUB_SLOT_MAGIC);
        fake[off + 16..off + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        assert_eq!(find_stub_slot(fake.as_slice()), Ok(off));

        // Duplicate marker must fail closed.
        let mut dup = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            dup.resize(STUB_SLOT_SIZE * 2 + 8192, 0u8);
        }
        dup[off..off + 16].copy_from_slice(STUB_SLOT_MAGIC);
        dup[off + 16..off + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        let off2 = off + STUB_SLOT_SIZE;
        dup[off2..off2 + 16].copy_from_slice(STUB_SLOT_MAGIC);
        dup[off2 + 16..off2 + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        assert!(find_stub_slot(dup.as_slice()).is_err());

        // Patching writes magic + patched tag + LE length + payload and zeroes the tail.
        let payload = b"mode=run\nsocket=/tmp/s\nbin=0\nowner=1:2\n";
        patch_stub_slot(fake.as_mut_slice(), off, payload).expect("patch 1");
        assert_eq!(&fake[off..off + 16], STUB_SLOT_MAGIC);
        assert_eq!(&fake[off + 16..off + 32], STUB_SLOT_PATCHED);
        assert_eq!(read_le32(fake.as_slice(), off + 32), Some(u32::try_from(payload.len()).expect("fixture length")));
        assert_eq!(&fake[off + STUB_SLOT_HEADER..off + STUB_SLOT_HEADER + payload.len()], payload);

        // Re-patching with a shorter payload zeroes trailing stale bytes from the first payload.
        let shorter = b"mode=run\n";
        patch_stub_slot(fake.as_mut_slice(), off, shorter).expect("patch 2");
        assert_eq!(read_le32(fake.as_slice(), off + 32), Some(u32::try_from(shorter.len()).expect("fixture length")));
        assert!(fake[off + STUB_SLOT_HEADER + shorter.len()..off + STUB_SLOT_SIZE].iter().all(|&b| b == 0));
    }

    #[test]
    fn resign_macho_after_patch_updates_adhoc_and_multi_blob_signatures() {
        let alloc = blaze_own::testing::heap().alloc();
        // Build a synthetic thin 64-bit Mach-O with __TEXT, __LINKEDIT, and LC_CODE_SIGNATURE.
        let text_len: usize = 32 * 1024;
        let slot_off: usize = 8 * 1024;
        let linkedit_off: usize = text_len;
        let sig_off: usize = linkedit_off;
        let mut macho = with alloc = alloc { Scratch::new() };
        with alloc = alloc { macho.resize(sig_off, 0u8); }

        // Mach-O 64-bit header: magic, ncmds = 3, sizeofcmds = 72 + 72 + 16 = 160.
        macho[0..4].copy_from_slice(&0xFEED_FACFu32.to_le_bytes());
        macho[16..20].copy_from_slice(&3u32.to_le_bytes());
        macho[20..24].copy_from_slice(&160u32.to_le_bytes());

        // LC_SEGMENT_64 __TEXT at offset 32 (72 bytes).
        let mut c = 32usize;
        macho[c..c + 4].copy_from_slice(&0x19u32.to_le_bytes());
        macho[c + 4..c + 8].copy_from_slice(&72u32.to_le_bytes());
        macho[c + 8..c + 15].copy_from_slice(b"__TEXT\0");
        macho[c + 48..c + 56].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(text_len).to_le_bytes());
        c += 72;

        // LC_SEGMENT_64 __LINKEDIT at offset 104 (72 bytes).
        let linkedit_cmd = c;
        macho[c..c + 4].copy_from_slice(&0x19u32.to_le_bytes());
        macho[c + 4..c + 8].copy_from_slice(&72u32.to_le_bytes());
        macho[c + 8..c + 19].copy_from_slice(b"__LINKEDIT\0");
        macho[c + 40..c + 48].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(linkedit_off).to_le_bytes());
        c += 72;

        // LC_CODE_SIGNATURE at offset 176 (16 bytes).
        let sig_cmd = c;
        macho[c..c + 4].copy_from_slice(&0x1Du32.to_le_bytes());
        macho[c + 4..c + 8].copy_from_slice(&16u32.to_le_bytes());
        macho[c + 8..c + 12].copy_from_slice(&u32::try_from(sig_off).expect("fixture length").to_le_bytes());

        // Put an unpatched slot at `slot_off`, then sign with `blaze_export::sign::sign`.
        macho[slot_off..slot_off + 16].copy_from_slice(STUB_SLOT_MAGIC);
        macho[slot_off + 16..slot_off + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        let init_sig_len = usize::try_from(blaze_export::sign::len("blaze-launcher", bstd::int::Cast::<usize, u64>::widen(sig_off))).expect("len");
        macho[sig_cmd + 12..sig_cmd + 16].copy_from_slice(&u32::try_from(init_sig_len).expect("fixture length").to_le_bytes());
        macho[linkedit_cmd + 48..linkedit_cmd + 56].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(init_sig_len).to_le_bytes());
        macho[linkedit_cmd + 32..linkedit_cmd + 40]
            .copy_from_slice(&blaze_mem::align::align_up_u64(bstd::int::Cast::<usize, u64>::widen(init_sig_len), 16 * 1024).to_le_bytes());
        with alloc = alloc { assert!(blaze_export::sign::sign(&mut macho, "blaze-launcher", bstd::int::Cast::<usize, u64>::widen(text_len), true)); }

        let verify_all_pages = |buf: &[u8]| {
            let sig_sz = usize::try_from(read_le32(buf, sig_cmd + 12).expect("sig_sz")).expect("usize");
            assert_eq!(sig_off + sig_sz, buf.len());
            assert_eq!(read_be32(buf, sig_off), Some(blaze_export::sign::SUPER_BLOB));
            assert_eq!(read_be32(buf, sig_off + 8), Some(1));
            let cd = sig_off + usize::try_from(read_be32(buf, sig_off + 16).expect("cd_rel")).expect("usize");
            assert_eq!(read_be32(buf, cd), Some(blaze_export::sign::CODE_DIRECTORY));
            let hash_off = usize::try_from(read_be32(buf, cd + 16).expect("hash_off")).expect("usize");
            let n_slots = usize::try_from(read_be32(buf, cd + 28).expect("n_slots")).expect("usize");
            let page = blaze_export::sign::PAGE;
            assert_eq!(n_slots, sig_off / page + usize::from(sig_off % page != 0));
            for p in 0..n_slots {
                let expected = blaze_export::sign::page_digest(&buf[p * page..((p + 1) * page).min(sig_off)]);
                let stored = &buf[cd + hash_off + p * 32..cd + hash_off + (p + 1) * 32];
                assert_eq!(stored, &expected, "page {p} hash mismatch");
            }
        };

        // 1. Fast path: patch slot and re-hash overlapping pages in place.
        patch_stub_slot(macho.as_mut_slice(), slot_off, b"mode=run\nowner=3:7\n").expect("patch fast");
        with alloc = alloc { resign_macho_after_patch(&mut macho, slot_off, STUB_SLOT_SIZE) }.expect("fast resign");
        verify_all_pages(macho.as_slice());

        // 2. General path: simulate a larger 2-blob (e.g. CMS-signed) signature (+256 bytes so
        // LC_CODE_SIGNATURE.datasize and __LINKEDIT sizes must change BEFORE page 0 is hashed!),
        // patch again, and verify every page hash (including page 0) matches the final image.
        let cms_sig_len = init_sig_len + 256;
        with alloc = alloc { macho.resize(sig_off + cms_sig_len, 0xCC); }
        macho[sig_off + 8..sig_off + 12].copy_from_slice(&2u32.to_be_bytes());
        macho[sig_cmd + 12..sig_cmd + 16].copy_from_slice(&u32::try_from(cms_sig_len).expect("fixture length").to_le_bytes());
        macho[linkedit_cmd + 48..linkedit_cmd + 56].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(cms_sig_len).to_le_bytes());
        macho[linkedit_cmd + 32..linkedit_cmd + 40]
            .copy_from_slice(&blaze_mem::align::align_up_u64(bstd::int::Cast::<usize, u64>::widen(cms_sig_len), 16 * 1024).to_le_bytes());
        patch_stub_slot(macho.as_mut_slice(), slot_off, b"mode=run\nowner=9:11\n").expect("patch general");
        with alloc = alloc { resign_macho_after_patch(&mut macho, slot_off, STUB_SLOT_SIZE) }.expect("general resign");
        verify_all_pages(macho.as_slice());
    }

    fn ok_stub<T>(res: Result<T, BinStubError>, what: &str) -> T {
        match res {
            Ok(v) => v,
            Err(why) => panic!("{what}: {why}"),
        }
    }

    #[test]
    fn chmod_path_succeeds_on_unix_domain_socket() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut nonce_bytes = [0u8; 8];
        blaze_sys::posix::io::getentropy(&mut nonce_bytes).expect("getentropy");
        let nonce = u64::from_le_bytes(nonce_bytes);
        let sock_dir_guard = ok_stub(create_private_socket_dir(nonce, alloc), "create private socket dir");
        let listener = blaze_sys::posix::net::listen_unix(sock_dir_guard.socket.as_bytes(), 8)
            .expect("listen on unix domain socket");
        ok_stub(
            chmod_path(sock_dir_guard.socket.as_str(), 0o600, alloc),
            "chmod_path must succeed on a Unix domain socket without openat (EOPNOTSUPP/ENXIO)",
        );
        let mode = ok_stub(
            with_cstr(sock_dir_guard.socket.as_str(), alloc, |cstr| {
                let st = blaze_sys::posix::proc::stat_at(
                    blaze_sys::posix::io::CWD,
                    blaze_sys::Path::new(cstr),
                    0,
                )
                .map_err(|errno| BinStubError::Socket {
                    path: owned_text(sock_dir_guard.socket.as_str(), alloc),
                    errno,
                })?;
                Ok(st.st_mode)
            }),
            "stat_at socket",
        );
        assert_eq!(mode & 0o777, 0o600, "socket permissions must be locked to 0o600");
        drop(listener);
        drop(sock_dir_guard);
    }

    /// Reproduces the `ripgrep/rg` `D194: child 507 ended and was told again` crash class at the
    /// `BinProtocol` + `PoolRelay` seam: 4 bounded slots at `child_base = 507` serve 64 sequential
    /// and concurrent peers (some completing asks, some disconnecting while a worker make is still
    /// in flight, some dying before handshake), verifying zero `ExitedChild` faults and clean drain.
    #[test]
    fn bin_protocol_reused_slots_reopen_relay_cleanly_across_peer_churn() {
        use blaze_engine::SVec;
        use blaze_engine::code_pool::{Affinity, CodeKey as EngineCodeKey, Time};
        use blaze_engine::code_pool::relay::{Options as RelayOptions, Relay as PoolRelay};
        use blaze_id::ContentId;

        const CHILD_BASE: usize = 507;
        const SLOTS: usize = 4;

        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        let opts = RelayOptions {
            alloc: shared,
            hash_seed: 77,
            children: CHILD_BASE + SLOTS,
            workers: 2,
            asks: 1024,
            deadline: Time(1 << 40),
            code_wait: 1 << 30,
            most_bytes: 1 << 20,
        };
        let mut relay: PoolRelay<'static, u32, ()> = PoolRelay::new(Time(0), opts).expect("relay");
        for c in 0..CHILD_BASE + SLOTS {
            relay.exited(Time(0), Child(c)).expect("init idle");
        }

        struct RelaySession {
            slot: usize,
            asked: bool,
        }
        struct RelayBackend<'r> {
            relay: &'r mut PoolRelay<'static, u32, ()>,
            now: u64,
            tables: Alloc<'static>,
        }
        impl<'a> BinBackend<'a> for RelayBackend<'_> {
            type Session = RelaySession;
            fn bin_count(&self) -> usize { 1 }
            fn bin_names(&self, _: usize) -> (&str, &str) { ("ripgrep", "rg") }
            fn on_handshake(
                &mut self,
                slot: usize,
                _bin_id: usize,
                owner: Option<(u32, u32)>,
                _image_gen: u32,
                _keep: &mut Result<(), NotKept>,
                _keep_detail: &mut Option<Covariant<'static, String>>,
                _outbox: &mut WireOut<Alloc<'a>>,
                _out_at: usize,
                _max_outbox: usize,
            ) -> Result<Self::Session, BinServeError> {
                self.now += 1;
                self.relay
                    .reopen(Time(self.now), Child(CHILD_BASE + slot))
                    .map_err(|err| BinServeError {
                        owner,
                        package: owned_text("ripgrep", self.tables),
                        bin: owned_text("rg", self.tables),
                        why: BinServeWhy::Pool(MultiSuiteError::Relay(err)),
                    })?;
                Ok(RelaySession { slot, asked: false })
            }
            fn serve_frame(
                &mut self,
                _bin_id: usize,
                owner: Option<(u32, u32)>,
                session: &mut Self::Session,
                inbox: &[u8],
                _outbox: &mut WireOut<Alloc<'a>>,
                _out_at: usize,
                _max_outbox: usize,
                _keep: &mut Result<(), NotKept>,
                _keep_detail: &mut Option<Covariant<'static, String>>,
                _entered_fns: &mut Scratch<'a, EnteredFn<'a>>,
            ) -> Result<(usize, bool), BinServeError> {
                if session.asked || inbox.is_empty() {
                    return Ok((0, true));
                }
                let tag = inbox[0];
                let key = (tag % 3 != 0).then(|| EngineCodeKey(ContentId::of("rg-test-sym", &[tag % 5])));
                self.now += 1;
                self.relay
                    .ask(Time(self.now), Child(CHILD_BASE + session.slot), key, Affinity(0), u32::from(tag))
                    .map_err(|err| BinServeError {
                        owner,
                        package: owned_text("ripgrep", self.tables),
                        bin: owned_text("rg", self.tables),
                        why: BinServeWhy::Pool(MultiSuiteError::Relay(err)),
                    })?;
                session.asked = true;
                Ok((1, true))
            }
        }

        let mut proto: BinProtocol<'static, RelaySession, ()> =
            BinProtocol::new(SLOTS, 256, 256, alloc, alloc);
        let mut backend = RelayBackend { relay: &mut relay, now: 1, tables: alloc };
        let mut inflight: Scratch<'static, (blaze_engine::code_pool::Worker, u32)> = with alloc = alloc { Scratch::new() };

        // Reap two pre-handshake peers out of the middle. A refused peer must leave
        // both holes available, and the swapped survivor must keep its relay slot.
        for _ in 0..SLOTS {
            proto.accept(true, ()).expect("initial slot");
        }
        assert_eq!(proto.accept(true, ()), None);
        let survivor = proto.conns()[3].id;
        let survivor_slot = proto.conns()[3].slot;
        proto.on_eof(1);
        proto.on_eof(2);
        proto.reap_dead();
        assert_eq!(proto.accept(false, ()), None);
        proto.accept(true, ()).expect("first reclaimed slot");
        proto.accept(true, ()).expect("second reclaimed slot");
        let mut occupied = [false; SLOTS];
        for conn in proto.conns() {
            assert!(!occupied[conn.slot], "relay slot assigned twice");
            occupied[conn.slot] = true;
        }
        assert_eq!(occupied, [true; SLOTS]);
        assert_eq!(proto.conns().iter().find(|c| c.id == survivor).map(|c| c.slot), Some(survivor_slot));
        for i in 0..SLOTS {
            proto.on_eof(i);
        }
        proto.reap_dead();

        for peer_num in 0..64u32 {
            // Fill up to SLOTS concurrent peers.
            assert!(proto.accept(true, ()).is_some(), "slot available");
            let idx = proto.conns().len() - 1;
            if peer_num % 7 == 0 {
                // Peer disconnects before handshake completes: never opens or exits relay slot.
                proto.on_eof(idx);
            } else {
                let mut hs = with alloc = alloc { Scratch::new() };
                with alloc = alloc {
                    encode_handshake(0, Some((0, peer_num)), &mut hs);
                    hs.push(peer_num.to_le_bytes()[0]);
                }
                proto
                    .feed_bytes(idx, hs.as_slice(), &mut backend)
                    .expect("handshake + ask must succeed across reused slots");
                while let Some((worker, _, tag)) = backend.relay.job() {
                    with alloc = alloc {
                        inflight.push((worker, tag));
                    }
                }
                // Half the peers disconnect BEFORE their in-flight make completes.
                if peer_num % 2 == 0 {
                    proto.on_eof(idx);
                }
            }

            // Reap dead peers -> withdraws their relay Child slot so the next peer can reopen it.
            let relay_ref = &mut *backend.relay;
            let now_ref = &mut backend.now;
            proto.reap_dead_with(|_, session| {
                *now_ref += 1;
                relay_ref
                    .exited(Time(*now_ref), Child(CHILD_BASE + session.slot))
                    .expect("reaped peer exits relay slot cleanly");
            });

            // Complete one in-flight worker job (may correspond to an already-reaped or reused slot!).
            if let Some((worker, tag)) = inflight.pop() {
                backend.now += 1;
                let mut bytes = SVec::new_in(shared);
                bytes.extend_from_slice(&[tag.to_le_bytes()[0]; 8]);
                backend.relay.made(Time(backend.now), worker, bytes).expect("worker made");
                while let Some((w, _, t)) = backend.relay.job() {
                    with alloc = alloc {
                        inflight.push((w, t));
                    }
                }
            }

            // Consume ready answers for live peers and close them so slots churn continuously.
            for i in 0..proto.conns().len() {
                let Some(slot) = proto.conn(i).and_then(|c| c.session.as_ref().map(|s| s.slot)) else {
                    continue;
                };
                if backend.relay.ready(Child(CHILD_BASE + slot)) {
                    let got = backend
                        .relay
                        .answer(Child(CHILD_BASE + slot), |r| matches!(r, Reply::Made(_)))
                        .expect("answer");
                    assert_eq!(got, Some(true));
                    proto.on_eof(i);
                }
            }
            let relay_ref = &mut *backend.relay;
            let now_ref = &mut backend.now;
            proto.reap_dead_with(|_, session| {
                *now_ref += 1;
                relay_ref
                    .exited(Time(*now_ref), Child(CHILD_BASE + session.slot))
                    .expect("completed peer exits relay slot cleanly");
            });
        }

        // Drain any remaining peers and in-flight jobs cleanly.
        for i in 0..proto.conns().len() {
            proto.on_eof(i);
        }
        let relay_ref = &mut *backend.relay;
        let now_ref = &mut backend.now;
        proto.reap_dead_with(|_, session| {
            *now_ref += 1;
            relay_ref
                .exited(Time(*now_ref), Child(CHILD_BASE + session.slot))
                .expect("final reap exits cleanly");
        });
        while let Some((worker, tag)) = inflight.pop() {
            backend.now += 1;
            let mut bytes = SVec::new_in(shared);
            bytes.extend_from_slice(&[tag.to_le_bytes()[0]; 8]);
            backend.relay.made(Time(backend.now), worker, bytes).expect("final drain made");
            while let Some((w, _, t)) = backend.relay.job() {
                with alloc = alloc {
                    inflight.push((w, t));
                }
            }
        }
        assert_eq!(backend.relay.next_wait(), None, "zero leaked child slots or waits");
    }

    #[test]
    fn drain_owner_evidence_propagates_foreign_symbol_detail() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut proto: BinProtocol<'_, (), ()> = BinProtocol::new(4, 1024, 4096, alloc, alloc);
        assert!(proto.accept(true, ()).is_some());
        let conn = proto.conn_mut(0).expect("accepted peer");
        conn.owner = Some((2, 7));
        conn.keep = Err(NotKept::Foreign);
        conn.keep_detail = Some(with alloc = alloc { Covariant::new(String::from_str("rg: pcre2_compile_8"), alloc) });
        conn.dead = true;
        proto.reap_dead_with(|_, _| {});

        let mut entered = with alloc = alloc { Scratch::new() };
        let mut keep = Ok(());
        let mut keep_detail = None;
        proto
            .drain_owner_evidence(2, 7, ListenerPoll::Idle, &mut entered, &mut keep, &mut keep_detail)
            .expect("idle listener must drain evidence");
        assert_eq!(keep, Err(NotKept::Foreign));
        assert_eq!(keep_detail.as_ref().map(|detail| detail.as_str()), Some("rg: pcre2_compile_8"));
    }

    /// Proves Fix #2: `prepare_shared_row_stub_files` creates, patches, and Mach-O-signs ONE
    /// shared launcher binary across N rows (sharing one inode + valid signature) instead of N
    /// separate copies/re-signs, while writing distinct per-row `.blaze-program` sidecars with
    /// each row's `owner=<suite>:<row>` and optional `BZEX01` coordinates (`image_hex`/`image_gen`),
    /// and cleaning up every hardlink, sidecar, and shared stub directory on drop.
    #[test]
    fn prepare_shared_row_stubs_signs_once_across_many_rows_with_distinct_sidecars() {
        use bstd::io::Io;
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let alloc = blaze_own::testing::heap().alloc();
        let frame = bstd::test::expect_ok(bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other));
        let io: Io = bstd::test::expect_ok(bstd::test::native("/tmp".as_ref()));
        let cx = bstd::test::expect_ok(io.cx(BUDGET, TASK_FRAME));
        let fs = bstd::test::expect_ok(io.need_fs());

        // 1. Build a synthetic validly signed thin 64-bit Mach-O `blaze-launcher` binary on disk.
        let text_len: usize = 32 * 1024;
        let slot_off: usize = 8 * 1024;
        let sig_off: usize = text_len;
        let mut macho = with alloc = alloc { Scratch::new() };
        with alloc = alloc { macho.resize(sig_off, 0u8); }
        macho[0..4].copy_from_slice(&0xFEED_FACFu32.to_le_bytes());
        macho[16..20].copy_from_slice(&3u32.to_le_bytes());
        macho[20..24].copy_from_slice(&160u32.to_le_bytes());
        let mut c = 32usize;
        macho[c..c + 4].copy_from_slice(&0x19u32.to_le_bytes());
        macho[c + 4..c + 8].copy_from_slice(&72u32.to_le_bytes());
        macho[c + 8..c + 15].copy_from_slice(b"__TEXT\0");
        macho[c + 48..c + 56].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(text_len).to_le_bytes());
        c += 72;
        let linkedit_cmd = c;
        macho[c..c + 4].copy_from_slice(&0x19u32.to_le_bytes());
        macho[c + 4..c + 8].copy_from_slice(&72u32.to_le_bytes());
        macho[c + 8..c + 19].copy_from_slice(b"__LINKEDIT\0");
        macho[c + 40..c + 48].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(sig_off).to_le_bytes());
        c += 72;
        let sig_cmd = c;
        macho[c..c + 4].copy_from_slice(&0x1Du32.to_le_bytes());
        macho[c + 4..c + 8].copy_from_slice(&16u32.to_le_bytes());
        macho[c + 8..c + 12].copy_from_slice(&u32::try_from(sig_off).expect("fixture length").to_le_bytes());
        macho[slot_off..slot_off + 16].copy_from_slice(STUB_SLOT_MAGIC);
        macho[slot_off + 16..slot_off + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        let init_sig_len = usize::try_from(blaze_export::sign::len("blaze-launcher", bstd::int::Cast::<usize, u64>::widen(sig_off))).expect("len");
        macho[sig_cmd + 12..sig_cmd + 16].copy_from_slice(&u32::try_from(init_sig_len).expect("fixture length").to_le_bytes());
        macho[linkedit_cmd + 48..linkedit_cmd + 56].copy_from_slice(&bstd::int::Cast::<usize, u64>::widen(init_sig_len).to_le_bytes());
        macho[linkedit_cmd + 32..linkedit_cmd + 40]
            .copy_from_slice(&blaze_mem::align::align_up_u64(bstd::int::Cast::<usize, u64>::widen(init_sig_len), 16 * 1024).to_le_bytes());
        with alloc = alloc { assert!(blaze_export::sign::sign(&mut macho, "blaze-launcher", bstd::int::Cast::<usize, u64>::widen(text_len), true)); }

        let mut nonce_bytes = [0u8; 8];
        bstd::test::expect_ok(blaze_sys::posix::io::getentropy(&mut nonce_bytes));
        let nonce = u64::from_le_bytes(nonce_bytes);
        let tpl_dir_name = blaze_own::text::format(&frame, core::format_args!("bzb-{nonce:016x}-tpl"));
        let mut tpl_guard = ok_stub(create_private_bins_dir(tpl_dir_name.as_str(), alloc), "tpl dir");
        let launcher_path = blaze_own::text::format(&frame, core::format_args!("{}/blaze-launcher", tpl_guard.dir.as_str()));
        with alloc = alloc {
            tpl_guard.files.push(owned_text(launcher_path.as_str(), alloc));
        }
        ok_stub(write_small_file_posix(launcher_path.as_str(), macho.as_slice(), 0o755, alloc), "write fake launcher");

        let base_config = b"mode=run\nsocket=/tmp/bzb-test/s\nbin=0\nstore_hex=2f746d70\nentry=c-main:11\n";
        let boot_path = "/tmp/fake-store/0123456789abcdef";
        let boot_hex = format_covariant(alloc, format_args!("{}", blaze_hex::Hex(boot_path.as_bytes())));
        let boot_digest = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

        let mut cached_launcher: Option<LauncherTemplate<'static>> = None;
        let mut shared_stubs = SharedStubsPool::new(1, alloc);
        let mut first_ino: Option<u64> = None;

        // 2. Prepare 16 rows (first 4 cold without BZEX01, next 12 warm with BZEX01 gen=1).
        for row in 0..16u32 {
            let suite = row / 8;
            let rel_name = blaze_own::text::format(&frame, core::format_args!("bzb-{nonce:016x}-r{suite}-{row}"));
            let mut row_guard = ok_stub(create_private_bins_dir(rel_name.as_str(), alloc), "row dir");
            let boot_arg = (row >= 4).then_some((boot_hex.as_str(), boot_digest, 1u32));
            let host_path = ok_stub(
                prepare_shared_row_stub_files(
                    &cx,
                    &fs,
                    nonce,
                    launcher_path.as_str(),
                    0,
                    "ripgrep",
                    "rg",
                    suite,
                    row,
                    base_config,
                    boot_arg,
                    &mut cached_launcher,
                    &mut shared_stubs,
                    &mut row_guard,
                    &frame,
                    alloc,
                    alloc,
                    alloc,
                ),
                "prepare row stub",
            );

            // Every row shares ONE single signed inode (0 copies, 0 Mach-O re-signs after row 0!).
            let st = ok_stub(
                with_cstr(host_path.as_str(), alloc, |cstr| {
                    blaze_sys::posix::proc::stat_at(blaze_sys::posix::io::CWD, blaze_sys::Path::new(cstr), 0)
                        .map_err(|errno| BinStubError::Stub { path: owned_text(host_path.as_str(), alloc), errno })
                }),
                "stat row stub",
            );
            let ino = u64::from(st.st_ino);
            match first_ino {
                None => first_ino = Some(ino),
                Some(want) => assert_eq!(ino, want, "row {row} must hardlink the single shared signed inode"),
            }
            assert_eq!(st.st_mode & 0o777, 0o755, "shared stub inode stays executable (0o755)");

            // Verify per-row `.blaze-program` sidecar has exact `owner=<suite>:<row>` and boot coords.
            let sidecar_path = blaze_own::text::format(&frame, core::format_args!("{}.blaze-program", host_path.as_str()));
            let sidecar_bytes = ok_stub(read_file_posix(sidecar_path.as_str(), alloc, alloc), "read sidecar");
            let sidecar_text = core::str::from_utf8(sidecar_bytes.as_slice()).expect("utf8 sidecar");
            let expected_owner = blaze_own::text::format(&frame, core::format_args!("owner={suite}:{row}\n"));
            assert!(
                sidecar_text.contains(expected_owner.as_str()),
                "row {row} sidecar missing `{}`: `{sidecar_text}`",
                expected_owner.as_str()
            );
            if row >= 4 {
                let expected_img = blaze_own::text::format(
                    &frame,
                    core::format_args!(
                        "image_hex={}\nimage_digest={boot_digest}\nimage_gen=1\n",
                        boot_hex.as_str()
                    ),
                );
                assert!(
                    sidecar_text.contains(expected_img.as_str()),
                    "warm row {row} sidecar missing BZEX01 coordinates: `{sidecar_text}`"
                );
            } else {
                assert!(
                    !sidecar_text.contains("image_hex=") && !sidecar_text.contains("image_digest="),
                    "cold row {row} must not carry image_hex/image_digest: `{sidecar_text}`"
                );
            }

            // Dropping the row guard removes the row dir cleanly while keeping the shared signed stub intact.
            let row_dir_copy = owned_text(row_guard.dir.as_str(), alloc);
            drop(row_guard);
            let exists_after = ok_stub(
                with_cstr(row_dir_copy.as_str(), alloc, |cstr| {
                    Ok(blaze_sys::posix::proc::stat_at(blaze_sys::posix::io::CWD, blaze_sys::Path::new(cstr), 0).is_ok())
                }),
                "stat after drop",
            );
            assert!(!exists_after, "row {row} dir must be cleaned up on drop");
        }

        // Core proof: ONE single patch + Mach-O sign across all 16 rows!
        assert_eq!(shared_stubs.signed_count, 1, "must sign ONE shared launcher stub across all 16 rows");

        // Verify the shared binary itself is self-describing (`EMBEDDED_STUB_SLOT` patched with base config).
        let shared_path = shared_stubs.stubs[0].as_ref().expect("shared stub path");
        let shared_bytes = ok_stub(read_file_posix(shared_path.as_str(), alloc, alloc), "read shared stub");
        let embedded = crate::launcher_stub::read_patched_slot(shared_bytes.as_slice()).expect("patched embedded slot");
        assert_eq!(embedded, base_config, "shared stub stays self-describing if copied without sidecar");

        // Dropping `shared_stubs` cleans up `/tmp/bzb-<nonce>-s`.
        let shared_dir = owned_text(shared_stubs.dir_guard.as_ref().expect("shared dir").dir.as_str(), alloc);
        drop(shared_stubs);
        drop(tpl_guard);
        let shared_exists = ok_stub(
            with_cstr(shared_dir.as_str(), alloc, |cstr| {
                Ok(blaze_sys::posix::proc::stat_at(blaze_sys::posix::io::CWD, blaze_sys::Path::new(cstr), 0).is_ok())
            }),
            "stat shared dir after drop",
        );
        assert!(!shared_exists, "shared stub dir must be cleaned up on drop");
    }

    struct WarmSlabBackend<'a, 'b> {
        img_bytes: &'b [u8],
        seen_gens: Scratch<'a, u32>,
        tables: Alloc<'static>,
        alloc: Alloc<'a>,
    }

    struct WarmSession<'a> {
        needs: Needs<'a>,
        child_sent: ChildSent<'a>,
    }

    fn sync_warm_slab_bytes<'a>(
        img_bytes: &[u8],
        needs: &mut Needs<'a>,
        child_sent: &mut ChildSent<'a>,
        warm_cursor: usize,
        owner: Option<(u32, u32)>,
        tables: Alloc<'static>,
    ) -> Result<(), BinServeError> {
        let view = match crate::boot_image::ImageView::verify(img_bytes) {
            Ok(v) => v,
            Err(why) => {
                return Err(BinServeError {
                    owner,
                    package: owned_text("ripgrep", tables),
                    bin: owned_text("rg", tables),
                    why: BinServeWhy::BootImage(owned_boot_err(why, tables)),
                });
            }
        };
        if let Err(why) = needs.load_boot_image_head(&view) {
            return Err(BinServeError {
                owner,
                package: owned_text("ripgrep", tables),
                bin: owned_text("rg", tables),
                why: BinServeWhy::Parent(why),
            });
        }
        child_sent.mark_boot_image(&view, warm_cursor);
        Ok(())
    }

    impl<'a> BinBackend<'a> for WarmSlabBackend<'a, '_> {
        type Session = WarmSession<'a>;
        fn bin_count(&self) -> usize { 1 }
        fn bin_names(&self, _: usize) -> (&str, &str) { ("ripgrep", "rg") }
        fn on_handshake(
            &mut self,
            _slot: usize,
            _bin_id: usize,
            owner: Option<(u32, u32)>,
            image_gen: u32,
            keep: &mut Result<(), NotKept>,
            _keep_detail: &mut Option<Covariant<'static, String>>,
            outbox: &mut WireOut<Alloc<'a>>,
            _out_at: usize,
            _max_outbox: usize,
        ) -> Result<Self::Session, BinServeError> {
            with alloc = self.alloc {
                self.seen_gens.push(image_gen);
            }
            let mut needs = Needs::new(self.alloc);
            let mut child_sent = ChildSent::new(self.alloc);
            if image_gen == 0 {
                // Cold peer receives initial wire frames (here a Personality/Declare).
                *keep = Ok(());
                let encoded = Down::Personality { slot: Slot(0) }.encode(1, outbox);
                if let Err(why) = encoded {
                    return Err(BinServeError {
                        owner,
                        package: owned_text("ripgrep", self.tables),
                        bin: owned_text("rg", self.tables),
                        why: BinServeWhy::Parent(ParentError::Wire(why)),
                    });
                }
            } else if image_gen == 1 {
                sync_warm_slab_bytes(self.img_bytes, &mut needs, &mut child_sent, 2, owner, self.tables)?;
                *keep = Err(NotKept::Untraced);
            } else {
                return Err(BinServeError {
                    owner,
                    package: owned_text("ripgrep", self.tables),
                    bin: owned_text("rg", self.tables),
                    why: BinServeWhy::Protocol("unknown BZEX01 boot image generation"),
                });
            }
            Ok(WarmSession { needs, child_sent })
        }
        fn serve_frame(
            &mut self,
            _: usize,
            _: Option<(u32, u32)>,
            _: &mut Self::Session,
            _: &[u8],
            _: &mut WireOut<Alloc<'a>>,
            _: usize,
            _: usize,
            _: &mut Result<(), NotKept>,
            _: &mut Option<Covariant<'static, String>>,
            _: &mut Scratch<'a, EnteredFn<'a>>,
        ) -> Result<(usize, bool), BinServeError> {
            Ok((0, true))
        }
    }

    fn make_test_bin_fn<'a>(
        alloc: Alloc<'a>,
        callee: [u8; 32],
        load_static: Option<[u8; 32]>,
    ) -> blaze_tier::record::RecordBytes<'a> {
        use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
        use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, encoded, seal};
        let mut rec = Emitted::new_in(alloc);
        let insts: [u32; 8] = [
            0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
            0x9100_03fd, // mov x29, sp
            0x9000_0010, // adrp x16, 0
            0xf940_0210, // ldr x16, [x16, #0]
            0xd63f_0200, // blr x16
            0x9000_0000, // adrp x0, 0
            0xf940_0000, // ldr x0, [x0, #0]
            0xd65f_03c0, // ret
        ];
        with alloc = alloc {
            for inst in insts {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            let t_callee = rec.target(Target { space: Space::Func, symbol: CodeSymbol(callee) });
            rec.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: t_callee, addend: 0 });
            rec.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: t_callee, addend: 0 });
            if let Some(st) = load_static {
                let t_st = rec.target(Target { space: Space::Static, symbol: CodeSymbol(st) });
                rec.relocs.push(Reloc { at: 20, in_relro: false, kind: RelocKind::GotPage21, target: t_st, addend: 0 });
                rec.relocs.push(Reloc { at: 24, in_relro: false, kind: RelocKind::GotPageOff12, target: t_st, addend: 0 });
            }
            bstd::test::expect_ok(declare(&mut rec, &BasicDeclares));
        }
        encoded(&bstd::test::expect_ok(seal(rec)), alloc)
    }

    fn ok_boot<T>(r: Result<T, crate::boot_image::BootImageError>, what: &str) -> T {
        match r {
            Ok(v) => v,
            Err(why) => {
                let mut msg = Covariant::new(String::new(), blaze_own::testing::heap().alloc());
                let _ = core::fmt::write(&mut msg, format_args!("{why}"));
                panic!("{what}: {msg}");
            }
        }
    }

    fn build_test_bzex01<'a>(
        entry_sym: [u8; 32],
        warm_callee: [u8; 32],
        cold_callee: [u8; 32],
        static_sym: [u8; 32],
        alloc: Alloc<'a>,
    ) -> (blaze_ladder::run::special::StartHead, crate::boot_image::Geometry, Scratch<'a, u8>) {
        use blaze_code::datum::{Datum as CodeDatum, Place as DatumPlace};
        use blaze_code::record::Symbol as CodeSymbol;
        use blaze_ladder::run::special::{EntryForm, EntryLine, StartHead};

        use crate::boot_image::{DatumInput, Geometry, GroupInput, build_image};

        let entry_bytes = make_test_bin_fn(alloc, warm_callee, Some(static_sym));
        let warm_bytes = make_test_bin_fn(alloc, cold_callee, None);
        let mut d = CodeDatum::new_in(DatumPlace::ReadOnly, 3, alloc);
        with alloc = alloc { d.bytes.extend_from_slice(&99u64.to_le_bytes()); }
        let mut datum_bytes = with alloc = alloc { Scratch::new() };
        bstd::test::expect_ok(d.seal()).encode(&mut (&mut *datum_bytes, alloc));

        let datums = [DatumInput { symbol: static_sym, bytes: datum_bytes.as_slice() }];
        let groups = [
            GroupInput {
                symbol: entry_sym,
                record_id: blaze_blake3::hash(entry_bytes.as_slice()),
                code_bytes: entry_bytes.as_slice(),
                proof: None,
                values: &[],
                datums: &datums,
                names_tls_desc: false,
                slot_flags: 0,
            },
            GroupInput {
                symbol: warm_callee,
                record_id: blaze_blake3::hash(warm_bytes.as_slice()),
                code_bytes: warm_bytes.as_slice(),
                proof: None,
                values: &[],
                datums: &[],
                names_tls_desc: false,
                slot_flags: 0,
            },
        ];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(entry_sym) },
            personality: None,
        };
        let geom = ok_boot(Geometry::for_page_size(16_384), "16K geom");
        let mut img_bytes = with alloc = alloc { Scratch::new() };
        ok_boot(build_image(head, &groups, geom, false, alloc, &mut img_bytes), "build BZEX01");
        (head, geom, img_bytes)
    }

    fn verify_test_bzex01_slots(img_bytes: &[u8]) -> (usize, u32, u32, u32) {
        let view = ok_boot(crate::boot_image::ImageView::verify(img_bytes), "verify BZEX01");
        (view.slot_count(), view.slot(0).code_off, view.slot(1).code_off, view.slot(2).code_off)
    }

    /// Proves `ImageKey::for_bin` Rule-21 determinism/input sensitivity, `should_build_warm_boot_image`
    /// policy, and 16-byte handshake wire encoding.
    #[test]
    fn bzex01_bin_image_key_handshake_and_rebuild_policy() {
        use blaze_code::record::Symbol as CodeSymbol;
        use blaze_emit::{Isa, Os};
        use blaze_ids::ContentId;
        use blaze_ladder::run::special::{EntryForm, EntryLine, StartHead};

        use crate::boot_image::{Geometry, ImageKey};

        let alloc = blaze_own::testing::heap().alloc();
        let entry_sym = [0x11u8; 32];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(entry_sym) },
            personality: None,
        };
        let geom = ok_boot(Geometry::for_page_size(16_384), "16K geom");

        // 1. Deterministic Rule-21 `ImageKey::for_bin` covering every input.
        let cert_a = Certificate::for_tests([0xA1; 32]);
        let cert_b = Certificate::for_tests([0xB2; 32]);
        let cid_a = ContentId([0x10; 32]);
        let cid_b = ContentId([0x20; 32]);
        let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs };
        let k1 = ImageKey::for_bin(&cert_a, cid_a, head, geom, isa, None);
        let k2 = ImageKey::for_bin(&cert_a, cid_a, head, geom, isa, None);
        assert_eq!(k1, k2, "ImageKey::for_bin must be deterministic");
        assert_ne!(k1, ImageKey::for_bin(&cert_b, cid_a, head, geom, isa, None), "cert must change key");
        assert_ne!(k1, ImageKey::for_bin(&cert_a, cid_b, head, geom, isa, None), "cache_id must change key");
        assert_ne!(k1, ImageKey::for_bin(&cert_a, cid_a, head, geom, isa, Some([0x77; 32])), "native must change key");

        // 2. Verify 16-byte handshake layout (`[bin_id, suite, row, image_gen]`).
        let mut hs = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            encode_handshake_with_image(3, Some((7, 19)), 2, &mut hs);
        }
        assert_eq!(hs.len(), HANDSHAKE_LEN);
        assert_eq!(u32::from_le_bytes([hs[0], hs[1], hs[2], hs[3]]), 3);
        assert_eq!(u32::from_le_bytes([hs[4], hs[5], hs[6], hs[7]]), 7);
        assert_eq!(u32::from_le_bytes([hs[8], hs[9], hs[10], hs[11]]), 19);
        assert_eq!(u32::from_le_bytes([hs[12], hs[13], hs[14], hs[15]]), 2);

        // 3. Verify rebuild threshold policy.
        assert!(!should_build_warm_boot_image(0, 0));
        assert!(should_build_warm_boot_image(1, 0), "build immediately after first warm run");
        assert!(!should_build_warm_boot_image(150, 100), "ignore small warm growth");
        assert!(!should_build_warm_boot_image(1200, 1000), "require >=50% growth even past delta");
        assert!(should_build_warm_boot_image(1500, 1000), "upgrade when growth >= 256 and >= 50%");
    }

    /// Proves Fix #1:
    /// 1. `ImageKey::for_bin` is deterministic and covers every input (Rule 21).
    /// 2. `Needs::load_boot_image_head` + `ChildSent::mark_boot_image` sync a `BZEX01` warm-boot
    ///    slab with ZERO wire bytes emitted at handshake (bound warm functions settled; stubbed
    ///    cold callees declared for on-demand resolution).
    /// 3. `BinProtocol` delivers `image_gen` from the 16-byte handshake to `on_handshake`, keeps
    ///    outbox empty for slab-booted peers, marks them conservatively unkept, and refuses an
    ///    unknown `image_gen` with a typed `BinServeWhy::Protocol` error.
    /// 4. `should_build_warm_boot_image` builds immediately after the first warm run and upgrades
    ///    only when `warm_len` grows substantially (`>= 256` and `>= 50%`).
    #[test]
    fn bzex01_warm_boot_image_syncs_handshake_with_zero_wire_bytes_and_rejects_unknown_gen() {
        use blaze_emit::{Isa, Os};
        use blaze_ids::ContentId;

        use crate::boot_image::{ImageKey, NONE_U32};

        let alloc = blaze_own::testing::heap().alloc();

        let entry_sym = [0x11u8; 32];
        let warm_callee = [0x22u8; 32];
        let cold_callee = [0x33u8; 32];
        let static_sym = [0x44u8; 32];

        let (head, geom, img_bytes) = build_test_bzex01(entry_sym, warm_callee, cold_callee, static_sym, alloc);

        // 1. Verify `ImageKey::for_bin` determinism and input sensitivity (Rule 21).
        let cert_a = Certificate::for_tests([0xA1; 32]);
        let cert_b = Certificate::for_tests([0xB2; 32]);
        let cid_a = ContentId([0x10; 32]);
        let cid_b = ContentId([0x20; 32]);
        let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs };
        let k1 = ImageKey::for_bin(&cert_a, cid_a, head, geom, isa, None);
        let k2 = ImageKey::for_bin(&cert_a, cid_a, head, geom, isa, None);
        assert_eq!(k1, k2, "ImageKey::for_bin must be deterministic");
        assert_ne!(k1, ImageKey::for_bin(&cert_b, cid_a, head, geom, isa, None), "cert must change key");
        assert_ne!(k1, ImageKey::for_bin(&cert_a, cid_b, head, geom, isa, None), "cache_id must change key");
        assert_ne!(k1, ImageKey::for_bin(&cert_a, cid_a, head, geom, isa, Some([0x77; 32])), "native must change key");

        // 2. Verify the `BZEX01` image layout.
        let (slot_count, off0, off1, off2) = verify_test_bzex01_slots(&img_bytes);
        assert_eq!(slot_count, 3, "entry, warm_callee, and stubbed cold_callee");
        assert_ne!(off0, NONE_U32);
        assert_ne!(off1, NONE_U32);
        assert_eq!(off2, NONE_U32, "cold_callee stays stubbed");

        // 3. Drive `BinProtocol` with `WarmSlabBackend` loading `view` via `load_boot_image_head`
        //    when `image_gen == 1`, verifying ZERO wire bytes emitted at handshake and exact slot sync.
        let mut proto: BinProtocol<'static, WarmSession<'static>, ()> =
            BinProtocol::new(4, 512, 4096, alloc, alloc);
        let mut backend = WarmSlabBackend {
            img_bytes: &img_bytes,
            seen_gens: with alloc = alloc { Scratch::new() },
            tables: alloc,
            alloc,
        };

        // Cold peer (gen = 0): emits initial wire bytes and stays pure (`Ok(())`).
        proto.accept(true, ()).expect("accept cold");
        let mut hs0 = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            encode_handshake_with_image(0, Some((0, 0)), 0, &mut hs0);
        }
        proto.feed_bytes(0, hs0.as_slice(), &mut backend).expect("cold handshake");
        assert!(!proto.pending_out(0).is_empty(), "cold peer emits initial frames");
        assert!(proto.conn(0).expect("c0").keep.is_ok());

        // Warm BZEX01 peer (gen = 1): ZERO wire bytes emitted at handshake, both warm functions
        // settled in `Needs`, cold callee declared (not settled), and `keep` marked `Untraced`.
        proto.accept(true, ()).expect("accept warm");
        let mut hs1 = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            encode_handshake_with_image(0, Some((0, 1)), 1, &mut hs1);
        }
        proto.feed_bytes(1, hs1.as_slice(), &mut backend).expect("warm handshake");
        assert!(proto.pending_out(1).is_empty(), "BZEX01 warm-boot handshake must emit 0 wire bytes");
        let c1 = proto.conn(1).expect("c1");
        assert_eq!(c1.keep, Err(NotKept::Untraced));
        let s1 = c1.session.as_ref().expect("s1");
        assert!(s1.needs.is_settled(&Symbol(entry_sym)), "entry_sym must be settled via BZEX01");
        assert!(s1.needs.is_settled(&Symbol(warm_callee)), "warm_callee must be settled via BZEX01");
        assert!(!s1.needs.is_settled(&Symbol(cold_callee)), "cold_callee stays stubbed for on-demand RPC");
        assert_eq!(s1.child_sent.warm_cursor, 2);

        // Invalid generation (gen = 99): refused loudly with typed `BinServeWhy::Protocol` (Rule 3).
        proto.accept(true, ()).expect("accept bad gen");
        let mut hs_bad = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            encode_handshake_with_image(0, Some((0, 2)), 99, &mut hs_bad);
        }
        let bad_err = proto.feed_bytes(2, hs_bad.as_slice(), &mut backend).expect_err("unknown gen must fail");
        assert!(matches!(bad_err.why, BinServeWhy::Protocol(_)), "unknown gen must fail with BinServeWhy::Protocol");
        assert_eq!(bad_err.owner, Some((0, 2)));
        assert_eq!(backend.seen_gens.as_slice(), &[0u32, 1, 99][..]);

        // 4. Verify rebuild threshold policy.
        assert!(!should_build_warm_boot_image(0, 0));
        assert!(should_build_warm_boot_image(1, 0), "build immediately after first warm run");
        assert!(!should_build_warm_boot_image(150, 100), "ignore small warm growth");
        assert!(!should_build_warm_boot_image(1200, 1000), "require >=50% growth even past delta");
        assert!(should_build_warm_boot_image(1500, 1000), "upgrade when growth >= 256 and >= 50%");
    }
}
