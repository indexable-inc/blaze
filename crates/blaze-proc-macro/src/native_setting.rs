//! The native scripts' setting at the command's edge (D112, brief N1, port27/tempo-deps NOTES).
//!
//! Until the deterministic sandbox runs, the tool-spawning build scripts run in the Seatbelt
//! native runner ([`crate::native_unit::native_outputs`]); that runner needs a
//! [`NativeSetting`]: the pinned C toolchain's shelf, the macOS SDK, a work folder and a
//! deadline. [`command_native_setting`] is its one producer: the command calls it once, beside
//! [`crate::fact_pins::command_spawn_setting`], and hands the result to every script of the
//! graph through `script_unit::Setting::native` (rule 75: nothing below the command reads the
//! machine for it). Each thing it needs and does not find is a typed error naming the path; it
//! never looks anywhere else (rule 3).
//!
//! - The shelf is `<home>/.blaze/toolchain/clang/<sha256 hex>`, the hex being the host's row of
//!   the clang pin table ([`CLANG_JSON`], `pins/clang.json`); its folder name is the
//!   compiler's digest in a native run's key, so the resolved folder must keep that name.
//! - The SDK is the folder the command was given (its own argument, or the edge's reading of the
//!   machine), resolved once; its `SDKSettings.json` must give a `Version`, which the run key
//!   holds ([`sdk_version`]). Only a host whose pin table row says `macos-sdk` takes one: any
//!   other sysroot is refused by name (a pinned glibc sysroot is not built yet).
//! - The work folder is `<home>/.blaze/native-work/<command>`, the command's own: packages
//!   held in records are written out and each run's `OUT_DIR` made under it, by run key.
//! - The deadline is [`NATIVE_RUN_DEADLINE`].
//!
//! Records of native runs are keyed by the toolchain's and SDK's digests and the host tools'
//! digests, and marked local (host_tools.rs, MARK "host-tool"): never offered to a shared cache.

use core::time::Duration;
use std::{
    fs::{self, metadata as stat_meta},
    io::{self, Read as _},
};

use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_build_script::toolchain::{self, PinError, Sysroot};
use blaze_pins::{CLANG_JSON, CLANG_PATH};
use blaze_own::Alloc;
use blaze_own::cap::String as CapString;

use crate::guarded::{Guarded, Scratch, guard, join_parts as text};
use crate::native_unit::{NativeSetting, Rpaths, sdk_version};

const SHELF_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::TOOLCHAIN.join("clang");
const MAX_LINK_DEPTH: usize = 16;
const MAX_DIR_DEPTH: usize = 64;
// Charge every visited entry, including repeated walks through directory
// aliases. A depth bound alone permits exponential expansion of a symlink DAG.
const MAX_SYSROOT_ENTRIES: usize = 1 << 20;

/// Where the pinned C toolchains are unpacked, under the home: one folder per archive digest.
pub const SHELF_DIR: &str = SHELF_PATH.as_str();

/// Where each command's native runs write, under the home: `<this>/<command>`.
pub const NATIVE_WORK_DIR: &str = blaze_paths::home::NATIVE_WORK;

/// The deadline of one native script run (rule 18). The longest of the five (D112) is
/// librocksdb-sys, which compiles RocksDB's C++ sources (several hundred translation units)
/// in one run with the pinned clang; on a loaded Mac that is minutes. Thirty minutes bounds it;
/// a run past it is a finding (rule 69), never waited out.
pub const NATIVE_RUN_DEADLINE: Duration = Duration::from_secs(30 * 60);

/// The command's native setting, its paths owned; [`OwnedNativeSetting::setting`] lends the
/// [`NativeSetting`] a `script_unit::Setting` holds.
pub struct OwnedNativeSetting<'a> {
    /// The resolved shelf, named by the pin's SHA-256.
    pub shelf: GuardedString<'a>,
    /// The resolved SDK/sysroot folder.
    pub sdk: GuardedString<'a>,
    /// Optional extra read-only root for split Linux kernel headers (e.g. NixOS where
    /// `<glibc-dev>/include/linux` symlinks into `/nix/store/<hash>-linux-headers-<ver>/include/linux`).
    pub sdk_extra: Option<GuardedString<'a>>,
    /// Optional split Linux libc runtime library directory (e.g. NixOS
    /// `/nix/store/<hash>-glibc-<ver>/lib`, holding `crt1.o`, `libc.so`, `libc_nonshared.a`) used
    /// when process-tree steps (`configure`/`make`) link against glibc under Landlock.
    pub sdk_lib: Option<GuardedString<'a>>,
    /// Optional host-architecture GCC runtime directory on FHS Linux (e.g.
    /// `/usr/lib/gcc/aarch64-linux-gnu/13`, holding `crtbeginS.o`, `libgcc.a`, `libstdc++.so`).
    pub sdk_gcc_lib: Option<GuardedString<'a>>,
    /// Optional resolved ELF dynamic linker path (e.g.
    /// `/nix/store/<hash>-glibc-<ver>/lib/ld-linux-aarch64.so.1`) preserved from Nix wrapper
    /// metadata (`nix-support/dynamic-linker` / `libc-ldflags`) or discovered inside `sdk_lib`.
    pub sdk_dynamic_linker: Option<GuardedString<'a>>,
    /// Optional extra runtime library search directories (`-rpath`) preserved from Nix wrapper
    /// `nix-support/libc-ldflags` / `NIX_LDFLAGS`, validated and hashed into `sdk_version`.
    pub sdk_rpaths: GuardedVec<'a, GuardedString<'a>>,
    /// NUL-separated view of `sdk_rpaths` so [`NativeSetting`] stays `Copy + Send + Sync`.
    sdk_rpaths_nul: Guarded<'a, CapString>,
    /// Canonical list of every Linux Landlock read path hashed beyond `<sdk>/include`
    /// (`<sdk_extra>/include`, NixOS `sdk_lib`/`sdk_rpaths`, keyed FHS libc/CRT files, external
    /// symlink targets, and external `sdk_dynamic_linker`), sorted and deduplicated so Landlock
    /// read grants match `sdk_version` 1:1 (Rule 21, Rule 30).
    pub sdk_extra_reads: GuardedVec<'a, GuardedString<'a>>,
    /// NUL-separated view of `sdk_extra_reads` so [`NativeSetting`] stays `Copy + Send + Sync`.
    sdk_extra_reads_nul: Guarded<'a, CapString>,
    /// The SDK's `Version` (macOS) or marker/tree SHA-256 hex (Linux host).
    pub sdk_version: GuardedString<'a>,
    /// Which sysroot model `pins/clang.json` selected for the host.
    pub sysroot: Sysroot,
    /// The resolved work folder, made if absent.
    pub work: GuardedString<'a>,
    pub deadline: Duration,
}

impl core::fmt::Debug for OwnedNativeSetting<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OwnedNativeSetting")
            .field("shelf", &self.shelf)
            .field("sdk", &self.sdk)
            .field("sdk_extra", &self.sdk_extra)
            .field("sdk_lib", &self.sdk_lib)
            .field("sdk_gcc_lib", &self.sdk_gcc_lib)
            .field("sdk_dynamic_linker", &self.sdk_dynamic_linker)
            .field("sdk_rpaths", &self.sdk_rpaths)
            .field("sdk_rpaths_nul", &self.sdk_rpaths_nul.0.as_str())
            .field("sdk_extra_reads", &self.sdk_extra_reads)
            .field("sdk_extra_reads_nul", &self.sdk_extra_reads_nul.0.as_str())
            .field("sdk_version", &self.sdk_version)
            .field("sysroot", &self.sysroot)
            .field("work", &self.work)
            .field("deadline", &self.deadline)
            .finish()
    }
}

impl OwnedNativeSetting<'_> {
    /// The setting `script_unit::Setting::native` takes, with the command's jobserver `jobs`
    /// (`crate::jobserver::Jobserver::new`, its fifo under `work`) and reusable filesystem-root
    /// capability `fs_root` (Rule 75).
    pub fn setting<'s>(
        &'s self,
        jobs: &'s crate::jobserver::Jobserver,
        fs_root: &'s bstd::fs::Dir<bstd::fs::ReadWrite>,
    ) -> NativeSetting<'s> {
        NativeSetting {
            shelf: self.shelf.as_str(),
            sdk: self.sdk.as_str(),
            sdk_extra: self.sdk_extra.as_deref(),
            sdk_lib: self.sdk_lib.as_deref(),
            sdk_gcc_lib: self.sdk_gcc_lib.as_deref(),
            sdk_dynamic_linker: self.sdk_dynamic_linker.as_deref(),
            sdk_rpaths: Rpaths(self.sdk_rpaths_nul.0.as_str()),
            sdk_extra_reads: Rpaths(self.sdk_extra_reads_nul.0.as_str()),
            sdk_version: self.sdk_version.as_str(),
            sysroot: self.sysroot,
            work: self.work.as_str(),
            deadline: self.deadline,
            jobs,
            shim: None,
            fs_root,
        }
    }
}

/// Which sysroot model `pins/clang.json` selects for `host` (e.g. `MacosSdk` vs `LinuxHost`).
pub fn host_sysroot<'t>(host: &'t str) -> Result<Sysroot, PinError<'t>> {
    toolchain::sysroot(CLANG_JSON, host)
}

/// What [`NativeRun::new`] opens the native runner from: a resolved setting
/// ([`command_native_setting`], or [`native_setting`] for a named shelf), the fact shim binary
/// to place in its work folder (D112, N7), the worker count the native runs' children share, and
/// the command's reusable filesystem-root capability (Rule 75).
pub struct NativeRunOpts<'a, 's> {
    pub setting: OwnedNativeSetting<'a>,
    /// The fact shim binary (`blaze-fact-shim`), as the edge found it.
    pub shim: &'s str,
    pub workers: core::num::NonZeroU32,
    /// Reusable filesystem-root capability opened once per command (`record::open_fs_root`).
    pub fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
}

/// The native runner, open for one command: its setting, the fact shim placed in its work
/// folder and the command's jobserver (its fifo under that folder, `workers - 1` tokens). Made
/// once a command by [`NativeRun::new`], the one place both a command and an example open it;
/// [`NativeRun::end`] removes the fifo when the command's scripts are over.
pub struct NativeRun<'a> {
    pub owned: OwnedNativeSetting<'a>,
    /// The placed shim's real path.
    pub shim: std::string::String,
    pub jobs: crate::jobserver::Jobserver,
    /// Reusable filesystem-root capability shared by every native script run in this command.
    pub fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
}

/// Why the native runner could not be opened; each names the path.
#[derive(Debug)]
pub enum NativeRunError {
    /// The fact shim could not be placed (D112, N7).
    Shim(crate::native_facts::NativeFactsError),
    /// The jobserver could not be made.
    Jobs(crate::jobserver::JobserverError),
}

impl core::fmt::Display for NativeRunError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NativeRunError::Shim(error) => write!(f, "the native runner's fact shim (D112, N7): {error}"),
            NativeRunError::Jobs(error) => write!(f, "the native runner's jobserver (D112): {error}"),
        }
    }
}

impl core::error::Error for NativeRunError {}

impl<'a> NativeRun<'a> {
    /// The runner over `opts.setting`: the shim copied into the work folder, then the
    /// jobserver made there. A failure of either is typed and names the path; nothing is left
    /// open by a failure (the jobserver is made last).
    pub fn new(opts: NativeRunOpts<'a, '_>) -> Result<NativeRun<'a>, NativeRunError> {
        let NativeRunOpts { setting, shim, workers, fs_root } = opts;
        let shim = crate::native_facts::place_shim(setting.work.as_str(), shim).map_err(NativeRunError::Shim)?;
        let jobs = crate::jobserver::Jobserver::new(crate::jobserver::JobserverOpts { work: setting.work.as_str(), workers, id: std::process::id() }).map_err(NativeRunError::Jobs)?;
        Ok(NativeRun { owned: setting, shim, jobs, fs_root })
    }

    /// The setting `script_unit::Setting::native` takes.
    pub fn setting(&self) -> NativeSetting<'_> {
        NativeSetting { shim: Some(self.shim.as_str()), ..self.owned.setting(&self.jobs, &self.fs_root) }
    }

    /// The jobserver ended: its descriptor closed, its fifo removed.
    pub fn end(&self) -> Result<(), crate::jobserver::JobserverError> {
        self.jobs.end()
    }
}

/// Why the command has no native setting; each names the path or the pin row.
#[derive(Debug)]
pub enum NativeSettingError<'a> {
    /// The pin table has no toolchain or no sysroot for the host.
    Pin(PinError<'a>),
    /// A pinned cross-sysroot failed path resolution, marker check, or SHA-256 verification.
    PinnedSysrootInvalid { words: GuardedString<'a> },
    /// The pinned toolchain is not unpacked on the shelf.
    NoShelf { path: GuardedString<'a>, error: io::Error },
    /// The shelf resolves to a folder not named by the pin's SHA-256 (its name is the key's
    /// compiler digest).
    ShelfNotPin { path: GuardedString<'a>, real: GuardedString<'a> },
    /// The shelf lacks a member of [`toolchain::SHELF_MEMBERS`] (an unpack from before the
    /// member was added: nm-row's `bin/llvm-nm`), named.
    ShelfIncomplete { shelf: GuardedString<'a>, member: &'static str },
    /// The SDK folder or its `SDKSettings.json` could not be read.
    NoSdk { path: GuardedString<'a>, error: io::Error },
    /// The SDK's `SDKSettings.json` gives no `Version`.
    SdkVersion { path: GuardedString<'a> },
    /// The work folder could not be made or resolved.
    Work { path: GuardedString<'a>, error: io::Error },
    /// A resolved path is not UTF-8 (Seatbelt's profile and the keys hold text).
    NotUtf8 { path: GuardedString<'a> },
    /// The live Linux host sysroot mutated between initial resolution and pre-commit revalidation.
    SysrootChanged { path: GuardedString<'a>, expected: [u8; 32], observed: [u8; 32] },
}

impl core::fmt::Display for NativeSettingError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NativeSettingError::Pin(error) => write!(f, "{error}: no native setting, so the tool-spawning build scripts cannot run (D112)"),
            NativeSettingError::PinnedSysrootInvalid { words } => f.write_str(words.as_str()),
            NativeSettingError::NoShelf { path, error } => write!(
                f,
                "{}: {error}: the pinned C toolchain ({}) is not unpacked there, so the tool-spawning build scripts cannot run (D112)",
                path.as_str(),
                CLANG_PATH
            ),
            NativeSettingError::ShelfNotPin { path, real } => write!(
                f,
                "{}: resolves to {}, whose name is not the pin's SHA-256 (the folder's name is the compiler's digest in the run key, D69)",
                path.as_str(),
                real.as_str()
            ),
            NativeSettingError::ShelfIncomplete { shelf, member } => write!(
                f,
                "{}/{member}: not on the shelf: the pinned archive ({}) was unpacked there without this member (toolchain::SHELF_MEMBERS, nm-row); unpack it from the same archive beside the rest, so the tool-spawning build scripts cannot run (D112)",
                shelf.as_str(),
                CLANG_PATH
            ),
            NativeSettingError::NoSdk { path, error } => write!(f, "{}: {error}: the target SDK/sysroot the native build scripts compile against (D112)", path.as_str()),
            NativeSettingError::SdkVersion { path } => write!(f, "{}: no `Version`, which a native script's key holds (D69)", path.as_str()),
            NativeSettingError::Work { path, error } => write!(f, "{}: {error}: the native build scripts' work folder (D112)", path.as_str()),
            NativeSettingError::NotUtf8 { path } => write!(f, "{}: resolves to a path that is not UTF-8 (Seatbelt's profile holds text)", path.as_str()),
            NativeSettingError::SysrootChanged { path, expected, observed } => {
                f.write_str("Linux host sysroot at `")?;
                f.write_str(path.as_str())?;
                f.write_str("` changed during execution (expected digest ")?;
                write!(f, "{}", blaze_hex::Hex(expected))?;
                f.write_str(", observed ")?;
                write!(f, "{}", blaze_hex::Hex(observed))?;
                f.write_str("): refusing to commit outputs under a stale key")
            }
        }
    }
}

impl core::error::Error for NativeSettingError<'_> {}

/// Seatbelt matches resolved paths. Copy the canonical spelling directly into its final owner.
fn resolved_as<'a, T>(
    path: &str,
    missing: impl FnOnce(&str, io::Error) -> NativeSettingError<'a>,
    own: impl FnOnce(&str, Alloc<'a>) -> T,
) -> Result<T, NativeSettingError<'a>> using alloc: Alloc<'a> {
    let real = fs::canonicalize(path).map_err(|error| missing(path, error))?;
    let real = real.to_str().ok_or_else(|| NativeSettingError::NotUtf8 { path: GuardedString::from_str_in(path, alloc) })?;
    Ok(own(real, alloc))
}

/// Keep canonical paths alive for the lifetime of the command settings.
fn resolved_sdk<'a>(path: &str, alloc: Alloc<'a>) -> Result<GuardedString<'a>, NativeSettingError<'a>> {
    with alloc = alloc {
        resolved_as(path, |path, error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(path, alloc), error }, GuardedString::from_str_in)
    }
}

fn resolved_probe<'a>(path: &str) -> Result<Guarded<'a, CapString>, NativeSettingError<'a>> using alloc: Alloc<'a> {
    resolved_as(path, |path, error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(path, alloc), error }, |real, alloc| {
        with alloc = alloc { guard(CapString::from_str(real), alloc) }
    })
}

/// The command's native setting for scripts run on `host`: the shelf of the host's clang pin
/// under `home`, the SDK folder `sdk`, the work folder of `command` under `home` (made if
/// absent), and [`NATIVE_RUN_DEADLINE`]. Called once per command at its edge (rule 75); a
/// missing shelf or SDK is a typed error naming the path (rule 3).
/// Optional Linux host runtime link inputs resolved at the command's edge (NixOS split glibc
/// runtime library dir, ELF dynamic linker path, and preserved `-rpath` directories).
#[derive(Clone, Copy, Default)]
pub struct LinuxLinkInputs<'s> {
    pub lib_dir: Option<&'s str>,
    pub dynamic_linker: Option<&'s str>,
    pub rpaths: &'s [&'s str],
}

pub fn command_native_setting<'a>(
    home: &str,
    sdk: &str,
    command: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    command_native_setting_with_link(home, sdk, LinuxLinkInputs::default(), command, host, alloc)
}

/// Same as [`command_native_setting`], optionally naming a separate Linux libc link-library
/// directory (`sdk_lib`, e.g. NixOS `/nix/store/<hash>-glibc-<ver>/lib`) to validate, mount
/// read-only for process-tree linking, and include in `sdk_version`.
pub fn command_native_setting_with_lib<'a>(
    home: &str,
    sdk: &str,
    sdk_lib: Option<&str>,
    command: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    command_native_setting_with_link(
        home,
        sdk,
        LinuxLinkInputs { lib_dir: sdk_lib, dynamic_linker: None, rpaths: &[] },
        command,
        host,
        alloc,
    )
}

fn command_paths<'a>(
    home: &str,
    command: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<(Guarded<'a, CapString>, Guarded<'a, CapString>), NativeSettingError<'a>> {
    let pin = toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    let mut hex = [0; 64];
    let digest = blaze_hex::encode_array_str(&pin.sha256, &mut hex);
    with alloc = alloc {
        let shelf = text(&[home, "/", SHELF_DIR, "/", digest]);
        let work = text(&[home, "/", NATIVE_WORK_DIR, "/", command]);
        if command.is_empty() || matches!(command, "." | "..") || command.contains('/') || command.contains('\\') {
            return Err(NativeSettingError::Work {
                path: GuardedString::from_str_in(work.0.as_str(), alloc),
                error: io::Error::new(io::ErrorKind::InvalidInput, "command must be one directory name"),
            });
        }
        Ok((shelf, work))
    }
}

/// Same as [`command_native_setting`], with full optional NixOS Linux runtime link inputs
/// (`lib_dir`, `dynamic_linker`, and preserved `rpaths`).
pub fn command_native_setting_with_link<'a>(
    home: &str,
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    command: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let (shelf, work) = command_paths(home, command, host, alloc)?;
    native_setting_with_link(shelf.0.as_str(), sdk, link, work.0.as_str(), host, alloc)
}

/// The native setting from a named `shelf`, `sdk` and `work` folder (an example or a test that
/// names its own; a command takes [`command_native_setting`]): the shelf must resolve to a
/// folder named by `host`'s clang pin, the SDK must give its `Version`, the work folder is made
/// if absent. Each path is resolved once.
pub fn native_setting<'a>(
    shelf: &str,
    sdk: &str,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    native_setting_with_link(shelf, sdk, LinuxLinkInputs::default(), work, host, alloc)
}

/// Explicit bound on buffered SDK marker/settings files (`SDKSettings.json`, `include/features.h`)
/// read whole into memory (rule 18). Streamed sysroot libraries/headers in [`hash_regular`] use a
/// fixed 16 KiB stack buffer and are not capped at 64 MiB (large shared libraries like `libLLVM.so`
/// in an ambient Nix rpath must hash cleanly without failing sysroot resolution).
const MAX_SDK_FILE_BYTES: u64 = 64 * 1024 * 1024;

fn read_bounded<'a>(path: &str) -> io::Result<Scratch<'a, u8>> using alloc: Alloc<'a> {
    let (file, meta) = crate::include_reads::open_artifact(path.as_ref())?;
    let expected_len = meta.len();
    if expected_len > MAX_SDK_FILE_BYTES {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    let cap = usize::try_from(expected_len).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    let mut out = Scratch::with_capacity(cap);
    stream_file(file, &meta, |chunk| out.extend_from_slice(chunk))?;
    Ok(out)
}

fn stream_file(file: fs::File, meta: &fs::Metadata, mut consume: impl FnMut(&[u8])) -> io::Result<()> {
    let limit = meta.len().checked_add(1).ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData))?;
    let mut file = file.take(limit);
    let mut buf = [0u8; 16 * 1024];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            return crate::include_reads::verify_unchanged(&file, meta);
        }
        if file.limit() == 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "SDK file grew while reading"));
        }
        consume(buf.get(..n).ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData))?);
    }
}

fn hash_regular(sha: &mut blaze_sha256::Sha256, path: &str) -> io::Result<()> {
    let (file, meta) = crate::include_reads::open_artifact(path.as_ref())?;
    sha.update(&meta.len().to_le_bytes());
    stream_file(file, &meta, |chunk| { sha.update(chunk); })
}

/// Resolved and content-keyed Linux host C library sysroot (headers + optional split NixOS
/// kernel headers, libc runtime libraries, dynamic linker, rpaths, and exact extra Landlock read
/// paths), produced independently of the clang shelf so script task keys (`scripts::parts`) can
/// hash the Linux sysroot identity even before a shelf is checked (Rule 21, Rule 30).
pub struct ResolvedLinuxSysroot<'a> {
    pub sdk: GuardedString<'a>,
    pub sdk_extra: Option<GuardedString<'a>>,
    pub sdk_lib: Option<GuardedString<'a>>,
    pub sdk_gcc_lib: Option<GuardedString<'a>>,
    pub sdk_dynamic_linker: Option<GuardedString<'a>>,
    pub sdk_rpaths: GuardedVec<'a, GuardedString<'a>>,
    pub sdk_extra_reads: GuardedVec<'a, GuardedString<'a>>,
    pub sdk_version: GuardedString<'a>,
    pub sdk_digest: [u8; 32],
}

/// Standard FHS C and C++ runtime / glibc linker files hashed and granted individually on FHS
/// hosts (where `/usr/lib/<multiarch>` also holds gigabytes of unrelated distribution libraries).
/// Sorted.
const FHS_LIBC_FILES: &[&str] = &[
    "Scrt1.o",
    "crt1.o",
    "crti.o",
    "crtn.o",
    "gcrt1.o",
    "libatomic.a",
    "libatomic.so",
    "libatomic.so.1",
    "libc.a",
    "libc.so",
    "libc.so.6",
    "libc_nonshared.a",
    "libdl.a",
    "libdl.so",
    "libdl.so.2",
    "libgcc_s.so",
    "libgcc_s.so.1",
    "libm.a",
    "libm.so",
    "libm.so.6",
    "libmvec.a",
    "libmvec.so",
    "libmvec.so.1",
    "libpthread.a",
    "libpthread.so",
    "libpthread.so.0",
    "libresolv.a",
    "libresolv.so",
    "libresolv.so.2",
    "librt.a",
    "librt.so",
    "librt.so.1",
    "libstdc++.a",
    "libstdc++.so",
    "libstdc++.so.6",
    "libsupc++.a",
    "libutil.a",
    "libutil.so",
    "libutil.so.1",
    "rcrt1.o",
];

const FHS_LIBC_MARKERS: &[&str] = &["crt1.o", "Scrt1.o", "libc.so", "libc.so.6"];
const FHS_GCC_REQUIRED: &[&str] = &["crtbegin.o", "crtbeginS.o", "crtend.o", "crtendS.o", "libgcc.a"];
const FHS_GCC_UNWIND: &[&str] = &["libgcc_s.so", "libgcc_s.so.1", "libgcc_eh.a"];
const FHS_GCC_LIBSTDCXX: &[&str] = &["libstdc++.so", "libstdc++.a"];

/// Whether `dir` holds a complete host GCC runtime covering every supported link mode (both
/// non-PIE `crtbegin.o`/`crtend.o` and PIE `crtbeginS.o`/`crtendS.o`, `libgcc.a`, unwind/shared
/// libgcc support, and C++ `libstdc++`), so an incomplete newer GCC directory never shadows a
/// complete older install.
fn has_complete_fhs_gcc_runtime(dir: &str) -> bool using alloc: Alloc<'_> {
    let exists_file = |name: &str| with alloc = alloc {
        let p = text(&[dir, "/", name]);
        stat_meta(p.0.as_str()).map_or(false, |m| m.is_file())
    };
    FHS_GCC_REQUIRED.iter().all(|name| exists_file(name))
        && FHS_GCC_UNWIND.iter().any(|name| exists_file(name))
        && FHS_GCC_LIBSTDCXX.iter().any(|name| exists_file(name))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SysrootEntryKind {
    File,
    Dir,
    Link,
    Other,
}

/// Unfiltered, deterministic listing of every direct entry in a granted sysroot directory (no
/// `target`/`.git`/`.blaze` exclusions and including subdirectories/empty directories), sorted by
/// entry name.
fn list_sysroot_dir_unfiltered<'a>(dir: &str, remaining: &mut usize) -> io::Result<Scratch<'a, (Guarded<'a, CapString>, SysrootEntryKind)>>
using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        *remaining = remaining.checked_sub(1)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "sysroot exceeds entry limit"))?;
        let name_os = entry.file_name();
        let Some(name) = name_os.to_str() else {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        };
        let ft = entry.file_type()?;
        let kind = if ft.is_symlink() {
            SysrootEntryKind::Link
        } else if ft.is_dir() {
            SysrootEntryKind::Dir
        } else if ft.is_file() {
            SysrootEntryKind::File
        } else {
            SysrootEntryKind::Other
        };
        out.push((guard(CapString::from_str(name), alloc), kind));
    }
    out.sort_unstable_by(|a, b| a.0.0.as_str().cmp(b.0.0.as_str()));
    Ok(out)
}

/// Host-architecture-specific FHS library directory, ELF loader, and GCC triple candidates so
/// multiarch hosts with cross-libc packages installed never pick a foreign architecture.
struct FhsArchPaths {
    lib_subdirs: &'static [&'static str],
    loaders: &'static [&'static str],
    fallback_loaders: &'static [&'static str],
    gcc_triples: &'static [&'static str],
}

fn fhs_arch_paths(host: &str) -> FhsArchPaths {
    if host.starts_with("aarch64-") {
        FhsArchPaths {
            lib_subdirs: &["lib/aarch64-linux-gnu", "lib64", "lib"],
            loaders: &["ld-linux-aarch64.so.1"],
            fallback_loaders: &["lib/ld-linux-aarch64.so.1"],
            gcc_triples: &["aarch64-linux-gnu", "aarch64-redhat-linux", "aarch64-suse-linux", "aarch64-unknown-linux-gnu"],
        }
    } else if host.starts_with("x86_64-") {
        FhsArchPaths {
            lib_subdirs: &["lib/x86_64-linux-gnu", "lib64", "lib"],
            loaders: &["ld-linux-x86-64.so.2"],
            fallback_loaders: &["lib64/ld-linux-x86-64.so.2"],
            gcc_triples: &["x86_64-linux-gnu", "x86_64-redhat-linux", "x86_64-suse-linux", "x86_64-pc-linux-gnu", "x86_64-unknown-linux-gnu"],
        }
    } else {
        FhsArchPaths {
            lib_subdirs: &["lib64", "lib"],
            loaders: &[],
            fallback_loaders: &[],
            gcc_triples: &[],
        }
    }
}

/// Compares GCC version folder names (e.g. `"13"`, `"14"`, `"14.2.1"`) numerically by dot-separated
/// components, falling back to lexicographical order.
fn compare_gcc_version(a: &str, b: &str) -> core::cmp::Ordering {
    let mut ai = a.split('.');
    let mut bi = b.split('.');
    loop {
        match (ai.next(), bi.next()) {
            (Some(ap), Some(bp)) => {
                let ord = match (ap.parse::<u64>(), bp.parse::<u64>()) {
                    (Ok(an), Ok(bn)) => an.cmp(&bn),
                    (Err(_), Err(_)) | (Ok(_), Err(_)) | (Err(_), Ok(_)) => ap.cmp(bp),
                };
                if ord != core::cmp::Ordering::Equal {
                    return ord;
                }
            }
            (Some(_), None) => return core::cmp::Ordering::Greater,
            (None, Some(_)) => return core::cmp::Ordering::Less,
            (None, None) => return a.cmp(b),
        }
    }
}

/// Locates the highest host-architecture GCC runtime directory (`<base>/lib{,64}/gcc/<triple>/<ver>`)
/// holding C/C++ runtime objects (`crtbegin*.o`, `libgcc.a`, `libstdc++.so*`).
fn find_fhs_gcc_dir<'a>(bases: &[&str], triples: &[&str]) -> Result<Option<Guarded<'a, CapString>>, NativeSettingError<'a>> using alloc: Alloc<'a> {
    let mut remaining = MAX_SYSROOT_ENTRIES;
    let mut best_ver: Option<Guarded<'a, CapString>> = None;
    let mut best_dir = None;
    for base in bases {
        for lib_sub in ["lib/gcc", "lib64/gcc"] {
            for triple in triples {
                let parent = if *base == "/" {
                    text(&["/", lib_sub, "/", triple])
                } else {
                    text(&[base, "/", lib_sub, "/", triple])
                };
                if !stat_meta(parent.0.as_str()).map_or(false, |m| m.is_dir()) {
                    continue;
                }
                let entries = list_sysroot_dir_unfiltered(parent.0.as_str(), &mut remaining)
                    .map_err(|error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(parent.0.as_str(), alloc), error })?;
                for (ver_s, kind) in entries.iter() {
                    if !matches!(kind, SysrootEntryKind::Dir | SysrootEntryKind::Link) {
                        continue;
                    }
                    let ver = ver_s.0.as_str();
                    if ver.is_empty() || !ver.bytes().next().map_or(false, |b| b.is_ascii_digit()) {
                        continue;
                    }
                    let cand = text(&[parent.0.as_str(), "/", ver]);
                    if !stat_meta(cand.0.as_str()).map_or(false, |m| m.is_dir()) {
                        continue;
                    }
                    let Ok(real_dir) = resolved_probe(cand.0.as_str()) else {
                        continue;
                    };
                    if !has_complete_fhs_gcc_runtime(real_dir.0.as_str()) {
                        continue;
                    }
                    let is_newer = best_ver
                        .as_ref()
                        .map_or(true, |cur| compare_gcc_version(ver, cur.0.as_str()) == core::cmp::Ordering::Greater);
                    if is_newer {
                        best_ver = Some(guard(CapString::from_str(ver), alloc));
                        best_dir = Some(real_dir);
                    }
                }
            }
        }
    }
    Ok(best_dir)
}

fn is_under_dir(path: &str, dir: &str) -> bool {
    path == dir || path.strip_prefix(dir).map_or(false, |rest| rest.starts_with('/'))
}

fn push_unique_str<'a>(out: &mut Scratch<'a, Guarded<'a, CapString>>, value: &str) using alloc: Alloc<'a> {
    if !value.is_empty() && !out.iter().any(|seen| seen.0.as_str() == value) {
        out.push(guard(CapString::from_str(value), alloc));
    }
}

/// Normalizes a symlink's observable target spelling for sysroot identity hashing (Rule 21,
/// Rule 25):
/// - Relative symlinks preserve their exact `readlink` spelling (`b"rel\0"`, `raw_target`).
/// - Absolute symlinks whose resolved target lies under a known sysroot root (`root_real`, `sdk`,
///   `sdk_extra`, `sdk_lib`) preserve the root tag plus the root-relative path so two
///   content-identical sysroot copies at different prefixes hash identically, while retargeting a
///   symlink between two files or directories with identical contents still moves `sdk_digest`.
/// - External absolute symlinks outside all known roots preserve their raw target spelling
///   (`b"abs\0"`, `raw_target`).
pub(crate) fn normalize_symlink_target<'s>(
    raw_target: &'s str,
    real_target: &'s str,
    known_roots: &[(&'static [u8], &str)],
) -> (&'static [u8], &'s str) {
    if !raw_target.starts_with('/') {
        return (b"rel\0", raw_target);
    }
    for &(tag, root) in known_roots {
        if root.is_empty() {
            continue;
        }
        if real_target == root {
            return (tag, "");
        }
        if let Some(rest) = real_target.strip_prefix(root).and_then(|r| r.strip_prefix('/')) {
            return (tag, rest);
        }
    }
    (b"abs\0", raw_target)
}

/// Resolves and hashes a `Sysroot::LinuxHost` sysroot (`sdk` + optional NixOS `link` inputs) for
/// `host` into its canonical roots, exact Landlock extra read paths, and path-independent 32-byte
/// SHA-256 content digest.
pub fn resolve_linux_sysroot<'a>(
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    host: &str,
    alloc: Alloc<'a>,
) -> Result<ResolvedLinuxSysroot<'a>, NativeSettingError<'a>> {
    with alloc = alloc { resolve_linux_sysroot_inner(sdk, link, host) }
}

fn resolve_linux_sysroot_inner<'a>(
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    host: &str,
) -> Result<ResolvedLinuxSysroot<'a>, NativeSettingError<'a>> using alloc: Alloc<'a> {
    let sdk = resolved_sdk(sdk, alloc)?;
    let settings_path = text(&[sdk.as_str(), "/", toolchain::LINUX_HOST_SYSROOT_MARKER]);
    let _settings = read_bounded(settings_path.0.as_str()).map_err(|error| NativeSettingError::NoSdk {
        path: GuardedString::from_str_in(settings_path.0.as_str(), alloc),
        error,
    })?;
    // On NixOS, `<glibc-dev>/include/linux` (and `asm/`, `asm-generic/`) symlinks into a
    // separate `/nix/store/<hash>-linux-headers-<ver>/include/...` store path. Mount that
    // root read-only beside `sdk` so Landlock permits following kernel-header symlinks.
    let linux_inc = text(&[sdk.as_str(), "/include/linux"]);
    let sdk_extra = match resolved_probe(linux_inc.0.as_str()) {
        Ok(real_linux) => {
            let inside_sdk = real_linux.0.as_str().strip_prefix(sdk.as_str()).map_or(false, |rest| rest.starts_with('/'));
            if inside_sdk {
                None
            } else {
                real_linux.0
                    .as_str()
                    .strip_suffix("/include/linux")
                    .filter(|root| !root.is_empty())
                    .map(|root| GuardedString::from_str_in(root, alloc))
            }
        }
        Err(NativeSettingError::NoSdk { error, .. })
            if matches!(error.kind(), io::ErrorKind::NotFound | io::ErrorKind::NotADirectory) =>
        {
            None
        }
        Err(error) => return Err(error),
    };
    let explicit_lib_dir = link.lib_dir.is_some();
    let mut sdk_lib = match link.lib_dir {
        Some(lib) => Some(resolved_sdk(lib, alloc)?),
        None => None,
    };
    let mut sdk_gcc_lib = None;
    let mut sdk_dynamic_linker = match link.dynamic_linker {
        Some(dyn_linker) => Some(resolved_sdk(dyn_linker, alloc)?),
        None => None,
    };
    let mut sdk_rpaths: GuardedVec<'a, GuardedString<'a>> = GuardedVec::new_in(alloc);
    for raw_rpath in link.rpaths {
        let real_rpath = resolved_sdk(raw_rpath, alloc)?;
        let same_as_lib = sdk_lib.as_ref().map_or(false, |l| l.as_str() == real_rpath.as_str());
        if !same_as_lib && !sdk_rpaths.iter().any(|seen| seen.as_str() == real_rpath.as_str()) {
            sdk_rpaths.push(real_rpath);
        }
    }
    let mut raw_extra_reads = Scratch::new();
    let mut granted_dirs = Scratch::new();
    let sdk_inc = text(&[sdk.as_str(), "/include"]);
    push_unique_str(&mut granted_dirs, sdk_inc.0.as_str());

    // Hash every file byte, empty directory, and symlink (both normalized target spelling and
    // resolved target contents) under `<sdk>/include` (on both FHS `/usr` and split NixOS roots),
    // plus optional `<sdk_extra>/include`, NixOS `<sdk_lib>` or keyed FHS libc/CRT files + host
    // GCC runtime dir, dynamic linker, and extra runtime rpaths in sorted relative-path order.
    // Collect every external resolved symlink target encountered during hashing so Landlock read
    // grants match `sdk_version` 1:1 (Rule 21, Rule 25).
    let sdk_digest = {
        let mut sha = blaze_sha256::Sha256::new();
        sha.update(b"blaze linux-host sysroot headers 3\0");
        let arch = fhs_arch_paths(host);
        sha.update(host.as_bytes());
        sha.update(&[0]);
        let sdk_s = sdk.as_str();
        let extra_s = sdk_extra.as_deref();
        let mut remaining = MAX_SYSROOT_ENTRIES;
        let mut hash_dir = |sha: &mut blaze_sha256::Sha256,
                        root_dir: &str,
                        tag: &[u8],
                        known_lib: Option<&str>,
                        discover_loader: &mut Option<Guarded<'a, CapString>>,
                        external_reads: &mut Scratch<'a, Guarded<'a, CapString>>|
        with alloc = alloc {
            let root_real = resolved_probe(root_dir)?;
            let mut known_roots = Scratch::<(&'static [u8], &str)>::with_capacity(4);
            known_roots.push((b"root\0", root_real.0.as_str()));
            known_roots.push((b"sdk\0", sdk_s));
            if let Some(extra) = extra_s {
                known_roots.push((b"extra\0", extra));
            }
            if let Some(lib) = known_lib {
                known_roots.push((b"lib\0", lib));
            }
            let mut init_anc = Scratch::new();
            init_anc.push(guard(CapString::from_str(root_real.0.as_str()), alloc));
            let mut stack = Scratch::new();
            stack.push((guard(CapString::new(), alloc), guard(CapString::from_str(root_real.0.as_str()), alloc), init_anc, 0, 0));
            sha.update(tag);
            while let Some((prefix, cur_dir, ancestors, link_depth, dir_depth)) = stack.pop() {
                let listed = list_sysroot_dir_unfiltered(cur_dir.0.as_str(), &mut remaining).map_err(|error| NativeSettingError::NoSdk {
                    path: GuardedString::from_str_in(cur_dir.0.as_str(), alloc),
                    error,
                })?;
                sha.update(b"D");
                sha.update(&crate::wire_len(prefix.0.len()).to_le_bytes());
                sha.update(prefix.0.as_bytes());
                sha.update(&crate::wire_len(listed.len()).to_le_bytes());
                let mut sub_dirs = Scratch::new();
                for (name_s, kind) in listed.iter() {
                    let name = name_s.0.as_str();
                    let full = text(&[cur_dir.0.as_str(), "/", name]);
                    if discover_loader.is_none()
                        && prefix.0.is_empty()
                        && arch.loaders.contains(&name)
                        && matches!(kind, SysrootEntryKind::File | SysrootEntryKind::Link)
                    {
                        *discover_loader = Some(guard(CapString::from_str(full.0.as_str()), alloc));
                    }
                    match kind {
                        SysrootEntryKind::File => {
                            sha.update(b"F");
                            sha.update(&crate::wire_len(name.len()).to_le_bytes());
                            sha.update(name.as_bytes());
                            hash_regular(sha, full.0.as_str()).map_err(|error| NativeSettingError::NoSdk {
                                path: GuardedString::from_str_in(full.0.as_str(), alloc),
                                error,
                            })?;
                        }
                        SysrootEntryKind::Dir => {
                            if dir_depth >= MAX_DIR_DEPTH {
                                return Err(NativeSettingError::NoSdk {
                                    path: GuardedString::from_str_in(full.0.as_str(), alloc),
                                    error: io::Error::from(io::ErrorKind::InvalidInput),
                                });
                            }
                            sha.update(b"S");
                            sha.update(&crate::wire_len(name.len()).to_le_bytes());
                            sha.update(name.as_bytes());
                            let mut next_anc = Scratch::with_capacity(ancestors.len() + 1);
                            for a in ancestors.iter() {
                                next_anc.push(guard(CapString::from_str(a.0.as_str()), alloc));
                            }
                            next_anc.push(guard(CapString::from_str(full.0.as_str()), alloc));
                            let next_prefix = if prefix.0.is_empty() {
                                guard(CapString::from_str(name), alloc)
                            } else {
                                text(&[prefix.0.as_str(), "/", name])
                            };
                            sub_dirs.push((next_prefix, full, next_anc, link_depth, dir_depth + 1));
                        }
                        SysrootEntryKind::Link => {
                            sha.update(b"L");
                            sha.update(&crate::wire_len(name.len()).to_le_bytes());
                            sha.update(name.as_bytes());
                            let raw_link_os = fs::read_link(full.0.as_str())
                                .map_err(|error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(full.0.as_str(), alloc), error })?;
                            let raw_link = raw_link_os
                                .to_str()
                                .ok_or_else(|| NativeSettingError::NotUtf8 { path: GuardedString::from_str_in(full.0.as_str(), alloc) })?;
                            let meta = stat_meta(full.0.as_str())
                                .map_err(|error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(full.0.as_str(), alloc), error })?;
                            if meta.is_file() {
                                let real_target = resolved_probe(full.0.as_str())?;
                                let (target_tag, target_spelling) =
                                    normalize_symlink_target(raw_link, real_target.0.as_str(), known_roots.as_slice());
                                sha.update(b"T");
                                sha.update(target_tag);
                                sha.update(&crate::wire_len(target_spelling.len()).to_le_bytes());
                                sha.update(target_spelling.as_bytes());
                                if !is_under_dir(real_target.0.as_str(), root_real.0.as_str()) {
                                    push_unique_str(external_reads, real_target.0.as_str());
                                }
                                sha.update(b"f");
                                hash_regular(sha, real_target.0.as_str()).map_err(|error| NativeSettingError::NoSdk {
                                    path: GuardedString::from_str_in(full.0.as_str(), alloc),
                                    error,
                                })?;
                            } else if meta.is_dir() {
                                let real_target = resolved_probe(full.0.as_str())?;
                                if link_depth >= MAX_LINK_DEPTH
                                    || dir_depth >= MAX_DIR_DEPTH
                                    || ancestors.iter().any(|a| a.0.as_str() == real_target.0.as_str())
                                {
                                    return Err(NativeSettingError::NoSdk {
                                        path: GuardedString::from_str_in(full.0.as_str(), alloc),
                                        error: io::Error::from(io::ErrorKind::InvalidInput),
                                    });
                                }
                                let (target_tag, target_spelling) =
                                    normalize_symlink_target(raw_link, real_target.0.as_str(), known_roots.as_slice());
                                sha.update(b"T");
                                sha.update(target_tag);
                                sha.update(&crate::wire_len(target_spelling.len()).to_le_bytes());
                                sha.update(target_spelling.as_bytes());
                                if !is_under_dir(real_target.0.as_str(), root_real.0.as_str()) {
                                    push_unique_str(external_reads, real_target.0.as_str());
                                }
                                sha.update(b"d");
                                let mut next_anc = Scratch::with_capacity(ancestors.len() + 1);
                                for a in ancestors.iter() {
                                    next_anc.push(guard(CapString::from_str(a.0.as_str()), alloc));
                                }
                                next_anc.push(guard(CapString::from_str(real_target.0.as_str()), alloc));
                                let next_prefix = if prefix.0.is_empty() {
                                    guard(CapString::from_str(name), alloc)
                                } else {
                                    text(&[prefix.0.as_str(), "/", name])
                                };
                                sub_dirs.push((next_prefix, real_target, next_anc, link_depth + 1, dir_depth + 1));
                            } else {
                                return Err(NativeSettingError::NoSdk {
                                    path: GuardedString::from_str_in(full.0.as_str(), alloc),
                                    error: io::Error::from(io::ErrorKind::InvalidInput),
                                });
                            }
                        }
                        SysrootEntryKind::Other => {
                            sha.update(b"O");
                            sha.update(&crate::wire_len(name.len()).to_le_bytes());
                            sha.update(name.as_bytes());
                        }
                    }
                }
                while let Some(sub) = sub_dirs.pop() {
                    stack.push(sub);
                }
            }
            Ok(())
        };
        let mut ignored_loader = None;
        hash_dir(&mut sha, sdk_inc.0.as_str(), b"sdk\0", sdk_lib.as_deref(), &mut ignored_loader, &mut raw_extra_reads)?;
        if let Some(extra) = sdk_extra.as_ref() {
            let extra_inc = text(&[extra.as_str(), "/include"]);
            hash_dir(&mut sha, extra_inc.0.as_str(), b"extra\0", sdk_lib.as_deref(), &mut ignored_loader, &mut raw_extra_reads)?;
            push_unique_str(&mut granted_dirs, extra_inc.0.as_str());
            push_unique_str(&mut raw_extra_reads, extra_inc.0.as_str());
        }
        if let Some(lib) = sdk_lib.as_ref() {
            let mut discovered_loader = None;
            hash_dir(&mut sha, lib.as_str(), b"lib\0", Some(lib.as_str()), &mut discovered_loader, &mut raw_extra_reads)?;
            push_unique_str(&mut granted_dirs, lib.as_str());
            push_unique_str(&mut raw_extra_reads, lib.as_str());
            if let (None, Some(found)) = (&sdk_dynamic_linker, discovered_loader) {
                sdk_dynamic_linker = Some(resolved_sdk(found.0.as_str(), alloc)?);
            }
        } else {
            // Standard FHS Linux host without explicit split Nix `lib_dir`: discover host-arch
            // FHS C/C++ runtime and glibc linker files (`crt1.o`, `Scrt1.o`, `libc.so*`,
            // `libstdc++.so*`, `libgcc_s.so*`, `ld-linux-*.so.*`) and the host GCC runtime
            // directory (`<sdk>/lib/gcc/<triple>/<ver>`), stream-hash every present file into
            // `sdk_digest`, and grant ONLY those exact hashed files (never the unhashed remainder
            // of `/usr/lib/*`).
            let sysroot_prefix = toolchain::linux_sysroot_prefix(sdk.as_str());
            let mut fhs_dirs = Scratch::new();
            let mut probe_base = |base: &str| with alloc = alloc {
                for sub in arch.lib_subdirs {
                    let cand = if base == "/" {
                        text(&["/", sub])
                    } else {
                        text(&[base, "/", sub])
                    };
                    if !stat_meta(cand.0.as_str()).map_or(false, |m| m.is_dir()) {
                        continue;
                    }
                    if let Ok(real_dir) = resolved_probe(cand.0.as_str()) {
                        let has_marker = FHS_LIBC_MARKERS.iter().any(|marker| with alloc = alloc {
                            let p = text(&[real_dir.0.as_str(), "/", marker]);
                            stat_meta(p.0.as_str()).map_or(false, |m| m.is_file())
                        });
                        if has_marker {
                            push_unique_str(&mut fhs_dirs, real_dir.0.as_str());
                        }
                    }
                }
            };
            probe_base(sdk.as_str());
            if sysroot_prefix != sdk.as_str() {
                probe_base(sysroot_prefix);
            }
            if let Some(primary) = fhs_dirs.first() {
                sdk_lib = Some(GuardedString::from_str_in(primary.0.as_str(), alloc));
            }
            if !fhs_dirs.is_empty() {
                sha.update(b"fhs-lib\0");
                for dir in fhs_dirs.iter() {
                    sha.update(b"D");
                    for name in FHS_LIBC_FILES.iter().chain(arch.loaders.iter()) {
                        let full = text(&[dir.0.as_str(), "/", name]);
                        if stat_meta(full.0.as_str()).map_or(false, |m| m.is_file()) {
                            let real_file = resolved_probe(full.0.as_str())?;
                            sha.update(b"F");
                            sha.update(&crate::wire_len(name.len()).to_le_bytes());
                            sha.update(name.as_bytes());
                            hash_regular(&mut sha, real_file.0.as_str())
                                .map_err(|error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(full.0.as_str(), alloc), error })?;
                            push_unique_str(&mut raw_extra_reads, real_file.0.as_str());
                            if sdk_dynamic_linker.is_none() && arch.loaders.contains(name) {
                                sdk_dynamic_linker = Some(GuardedString::from_str_in(real_file.0.as_str(), alloc));
                            }
                        }
                    }
                }
            }
            let gcc_bases: [&str; 2] = [sdk.as_str(), sysroot_prefix];
            let sdk_base = [sdk.as_str()];
            let gcc_slice: &[&str] = if sysroot_prefix != sdk.as_str() { &gcc_bases } else { &sdk_base };
            sdk_gcc_lib = find_fhs_gcc_dir(gcc_slice, arch.gcc_triples)?;
            if let Some(gcc_dir) = sdk_gcc_lib.as_ref() {
                // Hash the entire granted GCC runtime directory (every regular file, symlink, and
                // subdir) so Landlock (`sdk_extra_reads`) and `ShelfTree` (`/sdk-gcc` mount) match
                // `sdk_digest` 1:1 (Rule 21: no unkeyed file such as `libgomp.a` is ever readable).
                hash_dir(&mut sha, gcc_dir.0.as_str(), b"fhs-gcc\0", sdk_lib.as_deref(), &mut ignored_loader, &mut raw_extra_reads)?;
                push_unique_str(&mut granted_dirs, gcc_dir.0.as_str());
                push_unique_str(&mut raw_extra_reads, gcc_dir.0.as_str());
            }
            if sdk_dynamic_linker.is_none() {
                for loader_rel in arch.fallback_loaders {
                    let cand = if sysroot_prefix == "/" {
                        text(&["/", loader_rel])
                    } else {
                        text(&[sysroot_prefix, "/", loader_rel])
                    };
                    if !stat_meta(cand.0.as_str()).map_or(false, |m| m.is_file()) {
                        continue;
                    }
                    if let Ok(real_loader) = resolved_probe(cand.0.as_str()) {
                        sdk_dynamic_linker = Some(GuardedString::from_str_in(real_loader.0.as_str(), alloc));
                        break;
                    }
                }
            }
        }
        if let Some(dyn_linker) = sdk_dynamic_linker.as_ref() {
            let loader_name = dyn_linker.as_str().rsplit('/').next().unwrap_or("");
            sha.update(b"dyn\0");
            sha.update(&crate::wire_len(loader_name.len()).to_le_bytes());
            sha.update(loader_name.as_bytes());
            hash_regular(&mut sha, dyn_linker.as_str())
                .map_err(|error| NativeSettingError::NoSdk { path: GuardedString::from_str_in(dyn_linker.as_str(), alloc), error })?;
            push_unique_str(&mut raw_extra_reads, dyn_linker.as_str());
        }
        for rpath in sdk_rpaths.iter() {
            hash_dir(&mut sha, rpath.as_str(), b"rpath\0", sdk_lib.as_deref(), &mut ignored_loader, &mut raw_extra_reads)?;
            push_unique_str(&mut granted_dirs, rpath.as_str());
            push_unique_str(&mut raw_extra_reads, rpath.as_str());
        }
        sha.finish()
    };

    // Remove redundant children already covered by `<sdk>/include` or a granted
    // parent directory (`<sdk_extra>/include`, NixOS `sdk_lib`, `sdk_rpaths`).
    let mut sdk_extra_reads = GuardedVec::new_in(alloc);
    for entry in raw_extra_reads.iter() {
        let s = entry.0.as_str();
        if is_under_dir(s, sdk_inc.0.as_str()) {
            continue;
        }
        let covered_by_other_dir = granted_dirs.iter().any(|dir| {
            let d = dir.0.as_str();
            d != s && is_under_dir(s, d)
        });
        if covered_by_other_dir && (explicit_lib_dir || !sdk_lib.as_ref().map_or(false, |l| is_under_dir(s, l.as_str()))) {
            continue;
        }
        sdk_extra_reads.push(GuardedString::from_str_in(s, alloc));
    }
    sdk_extra_reads.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));

    let sdk_version = GuardedString::from_str_in(blaze_hex::encode_array_str(&sdk_digest, &mut [0; 64]), alloc);
    Ok(ResolvedLinuxSysroot {
        sdk,
        sdk_extra,
        sdk_lib,
        sdk_gcc_lib: sdk_gcc_lib.map(|dir| GuardedString::from_str_in(dir.0.as_str(), alloc)),
        sdk_dynamic_linker,
        sdk_rpaths,
        sdk_extra_reads,
        sdk_version,
        sdk_digest,
    })
}

/// Re-hashes the Linux host sysroot using the exact inputs (`sdk`, `link`, `host`) that produced
/// `expected_digest`, returning `Ok(())` only if the live host sysroot still resolves to the
/// identical 32-byte content digest. Refuses with [`NativeSettingError::SysrootChanged`] when the
/// sysroot mutated or became unreadable between initial resolution and output commit (Rule 21,
/// Rule 25).
pub fn verify_linux_sysroot_unchanged<'a>(
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    host: &str,
    expected_digest: [u8; 32],
    alloc: Alloc<'a>,
) -> Result<(), NativeSettingError<'a>> {
    let current = resolve_linux_sysroot(sdk, link, host, alloc)?;
    if current.sdk_digest != expected_digest {
        return Err(NativeSettingError::SysrootChanged {
            path: GuardedString::from_str_in(sdk, alloc),
            expected: expected_digest,
            observed: current.sdk_digest,
        });
    }
    Ok(())
}

/// Borrowed view of an already-resolved and content-keyed [`ResolvedLinuxSysroot`] so commands
/// reuse the exact sysroot snapshot computed at planning time without walking or hashing the
/// Linux sysroot twice (eliminating redundant I/O and TOCTOU drift between key and execution).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ResolvedLinuxSetting<'s> {
    pub sdk: &'s str,
    pub sdk_extra: Option<&'s str>,
    pub sdk_lib: Option<&'s str>,
    pub sdk_gcc_lib: Option<&'s str>,
    pub sdk_dynamic_linker: Option<&'s str>,
    pub sdk_rpaths: &'s [&'s str],
    pub sdk_extra_reads: &'s [&'s str],
    pub sdk_version: &'s str,
}

/// [`command_native_setting_with_link`] reusing an already-verified [`ResolvedLinuxSetting`]
/// instead of re-resolving or re-hashing the Linux host sysroot.
pub fn command_native_setting_from_resolved_linux<'a>(
    home: &str,
    linux: ResolvedLinuxSetting<'_>,
    command: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let (shelf, work) = command_paths(home, command, host, alloc)?;
    native_setting_from_resolved_linux(shelf.0.as_str(), linux, work.0.as_str(), host, alloc)
}

/// [`native_setting_with_link`] reusing an already-verified [`ResolvedLinuxSetting`] (validates
/// the pinned clang shelf and work folder without re-hashing the Linux sysroot).
pub fn native_setting_from_resolved_linux<'a>(
    shelf: &str,
    linux: ResolvedLinuxSetting<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let (shelf, sysroot) = validate_shelf(shelf, host, alloc)?;
    with alloc = alloc { finish_native_setting(shelf, sysroot, NativeSdk::Reused(linux), work) }
}

/// [`native_setting_from_resolved_linux`] for pure-Rust `VerifiedSafe` build scripts that require
/// no C compiler or host tools (`shelf = ""`, zero 1.83 GiB clang archive download, Rule 3/30).
pub fn native_setting_from_resolved_linux_no_shelf<'a>(
    linux: ResolvedLinuxSetting<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let _pin = toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    let sysroot = toolchain::sysroot(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    with alloc = alloc { finish_native_setting(GuardedString::new_in(alloc), sysroot, NativeSdk::Reused(linux), work) }
}

#[derive(Clone, Copy)]
enum PinnedSysrootProbeIgnore {
    TreeHashFailed,
}

impl bstd::error::Why for PinnedSysrootProbeIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::TreeHashFailed => "pinned-sysroot-tree: incomplete sysroot digest returns no candidate",
        }
    }
}

/// Visit each physical directory once. Links inside the sysroot contribute their spelling,
/// while their targets are already covered by the walk. No external target is keyed by name alone.
fn hash_pinned_tree(
    sha: &mut blaze_sha256::Sha256,
    root: &std::path::Path,
    dir: &str,
    depth: usize,
    exclude: Option<&str>,
    remaining: &mut usize,
) -> io::Result<()> using alloc: Alloc<'_> {
    if depth > MAX_DIR_DEPTH {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "pinned sysroot exceeds directory depth limit"));
    }
    let entries = list_sysroot_dir_unfiltered(dir, remaining)?;
    for (name, kind) in entries.iter() {
        if exclude == Some(name.0.as_str()) {
            continue;
        }
        let path = text(&[dir, "/", name.0.as_str()]);
        let path = path.0.as_str();
        sha.update(name.0.as_bytes());
        sha.update(&[0]);
        match kind {
            SysrootEntryKind::File => {
                sha.update(b"F");
                hash_regular(sha, path)?;
            }
            SysrootEntryKind::Dir => {
                sha.update(b"D");
                hash_pinned_tree(sha, root, path, depth + 1, None, remaining)?;
            }
            SysrootEntryKind::Link => {
                if !fs::canonicalize(path)?.starts_with(root) {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "link leaves pinned sysroot"));
                }
                sha.update(b"L");
                sha.update(crate::sandbox::os_bytes(fs::read_link(path)?.as_os_str()));
                sha.update(&[0]);
            }
            SysrootEntryKind::Other => return Err(io::Error::new(io::ErrorKind::InvalidInput, "special file in pinned sysroot")),
        }
    }
    // Empty names cannot occur, so a zero byte unambiguously ends each directory.
    sha.update(&[0]);
    Ok(())
}

/// Validates a pinned cross-sysroot directory at `path` for `target` against its marker file
/// (from `pins/clang.json`'s `cross_sysroots`) and computes its deterministic 32-byte content
/// SHA-256. Returns `None` when `path` or `<path>/<marker>` does not exist.
pub fn probe_pinned_sysroot_sha256(path: &str, marker: &str, alloc: Alloc<'_>) -> Option<[u8; 32]> {
    match pinned_digest(path, marker, alloc) {
        Ok(digest) => Some(digest),
        Err(err) => {
            bstd::error::ignored(err, PinnedSysrootProbeIgnore::TreeHashFailed);
            None
        }
    }
}

pub(crate) fn apple_sdk_key(path: &str, alloc: Alloc<'_>) -> io::Result<[u8; blaze_apple_sdk::SdkId::KEY_LEN]> {
    let read = |file: &str| with alloc = alloc {
        let full = text(&[path, "/", file]);
        read_bounded(full.0.as_str())
    };
    let settings = read(blaze_apple_sdk::SETTINGS)?;
    let version = read(blaze_apple_sdk::SYSTEM_VERSION)?;
    let invalid = |_| io::Error::from(io::ErrorKind::InvalidData);
    let (_, id) = blaze_apple_sdk::identity_of(
        core::str::from_utf8(&settings).map_err(invalid)?,
        core::str::from_utf8(&version).map_err(invalid)?,
    ).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
    Ok(id.key())
}

fn has_managed_sysroot_stamps(dir: &std::path::Path) -> io::Result<bool> {
    for stamp in [crate::clang_shelf::SYSROOT_ARCHIVE_STAMP, crate::clang_shelf::SYSROOT_TREE_STAMP] {
        match fs::symlink_metadata(dir.join(stamp)) {
            Ok(_) => return Ok(true),
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(err) => return Err(err),
        }
    }
    Ok(false)
}

pub(crate) fn pinned_digest(path: &str, marker: &str, alloc: Alloc<'_>) -> io::Result<[u8; 32]> {
    // Revalidation by the native task cache must use the same tree identity
    // as resolution. Never count the self-referential tree stamp as payload.
    let dir = std::path::Path::new(path);
    if dir.parent().is_some_and(|root| root.file_name() == Some(std::ffi::OsStr::new(toolchain::PINNED_SYSROOT_DIR_NAME)))
        && has_managed_sysroot_stamps(dir)?
    {
        let target = dir.file_name().and_then(|name| name.to_str())
            .ok_or_else(|| io::Error::from(io::ErrorKind::InvalidInput))?;
        let pin = match toolchain::cross_sysroot_pin(CLANG_JSON, target) {
            Ok(pin) => pin,
            // An explicitly selected SDK may live beside the managed triples.
            Err(PinError::NoSysroot { .. }) => return pinned_tree_digest(path, marker, None, alloc),
            Err(err) => return Err(io::Error::new(io::ErrorKind::InvalidData, err.to_string())),
        };
        if let Some(archive) = pin.sha256 {
            if marker != pin.marker {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "wrong managed sysroot marker"));
            }
            return default_sysroot_digest(path, marker, archive, alloc);
        }
    }
    pinned_tree_digest(path, marker, None, alloc)
}

fn default_sysroot_digest(path: &str, marker: &str, archive: [u8; 32], alloc: Alloc<'_>) -> io::Result<[u8; 32]> {
    use crate::clang_shelf::{SysrootReady, probe_cross_sysroot};
    match probe_cross_sysroot(std::path::Path::new(path), marker, archive) {
        SysrootReady::Ready(digest) => Ok(digest),
        SysrootReady::Unmanaged => pinned_tree_digest(path, marker, None, alloc),
        SysrootReady::Stale => Err(io::Error::new(io::ErrorKind::InvalidData,
            "missing or stale managed sysroot stamps or tree, reinstall the pinned sysroot")),
        SysrootReady::MissingMarker => Err(io::Error::from(io::ErrorKind::NotFound)),
        SysrootReady::ReadStampFailed(error) => Err(error),
    }
}

/// The installed tree includes the archive stamp. Exclude only the root file
/// that stores this digest, never a same-named file in a subdirectory.
pub(crate) fn installed_digest(path: &str, marker: &str) -> io::Result<[u8; 32]> {
    pinned_tree_digest(path, marker, Some(crate::clang_shelf::SYSROOT_TREE_STAMP), Alloc::global())
}

fn pinned_tree_digest(path: &str, marker: &str, exclude: Option<&str>, alloc: Alloc<'_>) -> io::Result<[u8; 32]> {
    let root = fs::canonicalize(path)?;
    if marker.contains('\\') || marker.split('/').any(|part| matches!(part, "" | "." | "..")) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid sysroot marker path"));
    }
    let marker_path = fs::canonicalize(root.join(marker))?;
    if !marker_path.starts_with(&root) || !fs::metadata(marker_path)?.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a marker file inside the sysroot"));
    }
    let dir = root.to_str().ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData))?;
    let mut sha = blaze_sha256::Sha256::new();
    sha.update(b"blaze pinned sysroot tree 2\0");
    sha.update(marker.as_bytes());
    sha.update(&[0]);
    let mut remaining = MAX_SYSROOT_ENTRIES;
    with alloc = alloc { hash_pinned_tree(&mut sha, &root, dir, 0, exclude, &mut remaining) }?;
    Ok(sha.finish())
}

/// Resolves and verifies a [`Sysroot::Pinned`] directory for `target` via
/// `BLAZE_SYSROOT_<TRIPLE>` (if set) or `<sysroots_root>/<target>` (e.g.
/// `<BLAZE_HOME>/sysroots/<target>` or `<HOME>/.blaze/sysroots/<target>`), checking the marker
/// from `pins/clang.json` and the archive and installed tree for managed roots.
/// Unmanaged SDKs (including those at the default path) and targets without an archive pin use their live
/// content digest. Returns `(canonical_path, content_sha256, source)`.
pub fn resolve_verified_pinned_sysroot<'t, 'a>(
    target: &'t str,
    env_override: Option<&str>,
    sysroots_root: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<(GuardedString<'a>, [u8; 32], toolchain::PinnedSysrootSource), NativeSettingError<'a>>
where
    't: 'a,
{
    let pin = toolchain::cross_sysroot_pin(CLANG_JSON, target).map_err(NativeSettingError::Pin)?;
    let (candidate, source) = toolchain::resolve_pinned_sysroot_path_in(target, env_override, sysroots_root, alloc)
        .map_err(|err| NativeSettingError::PinnedSysrootInvalid { words: with alloc = alloc { err.format_message() } })?;
    let inspect = || -> io::Result<(GuardedString<'a>, [u8; 32])> {
        let dir = std::path::Path::new(candidate.as_str());
        let real = fs::canonicalize(dir)?;
        let path = real.to_str().ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData))?;
        // Only treat the path as Blaze's managed default tree when resolved from the default
        // `sysroots_root` (or when an explicit env override points into that exact `sysroots_root`),
        // never merely because an unrelated custom path ends in `.../sysroots/<triple>`.
        let matches_sysroots_root = |p: &std::path::Path| {
            let Some(root) = sysroots_root else { return false };
            if p.file_name() != Some(std::ffi::OsStr::new(target)) {
                return false;
            }
            let root_path = std::path::Path::new(root);
            if p.parent() == Some(root_path) {
                return true;
            }
            let (Ok(canon_root), Some(parent)) = (fs::canonicalize(root_path), p.parent()) else {
                return false;
            };
            parent == canon_root.as_path()
        };
        let default_tree = source == toolchain::PinnedSysrootSource::HomeDefault
            || matches_sysroots_root(dir)
            || matches_sysroots_root(&real);
        let digest = match pin.sha256 {
            Some(archive) if default_tree => default_sysroot_digest(candidate.as_str(), pin.marker, archive, alloc)?,
            Some(_) | None => pinned_digest(path, pin.marker, alloc)?,
        };
        Ok((GuardedString::from_str_in(path, alloc), digest))
    };
    let (real, digest) = match inspect() {
        Ok(pair) => pair,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let err = toolchain::PinnedSysrootError::Missing { target, path: candidate.as_str(), source };
            return Err(NativeSettingError::PinnedSysrootInvalid { words: with alloc = alloc { err.format_message() } });
        }
        Err(error) => return Err(NativeSettingError::NoSdk { path: candidate, error }),
    };
    Ok((real, digest, source))
}

/// Builds an [`OwnedNativeSetting`] for a verified [`toolchain::VerifiedPinnedSysroot`] proof
/// token (Rule 74), validating the host's pinned `clang-23` shelf under `home` and wiring
/// `Sysroot::Pinned { sha256 }` for cross-compilation (`--sysroot <root>`, `--target=<triple>`,
/// and `-mmacosx-version-min=13.0` for Darwin targets).
pub fn command_native_setting_for_pinned<'a>(
    home: &str,
    verified: &toolchain::VerifiedPinnedSysroot<'_>,
    command: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let (shelf, work) = command_paths(home, command, host, alloc)?;
    native_setting_for_pinned(shelf.0.as_str(), verified, work.0.as_str(), host, alloc)
}

/// [`command_native_setting_for_pinned`] with explicit `shelf` and `work` paths (also used by
/// unit tests).
pub fn native_setting_for_pinned<'a>(
    shelf: &str,
    verified: &toolchain::VerifiedPinnedSysroot<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let (shelf, _host_sysroot) = validate_shelf(shelf, host, alloc)?;
    native_setting_for_pinned_with_shelf(shelf, verified, work, alloc)
}

/// [`native_setting_for_pinned`] without requiring an unpacked clang shelf (`shelf = ""`) for
/// pure-Rust `VerifiedSafe` build scripts.
pub fn native_setting_for_pinned_no_shelf<'a>(
    verified: &toolchain::VerifiedPinnedSysroot<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let _pin = toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    native_setting_for_pinned_with_shelf(GuardedString::new_in(alloc), verified, work, alloc)
}

fn pinned_sdk<'a>(path: &str, alloc: Alloc<'a>) -> Result<GuardedString<'a>, NativeSettingError<'a>> {
    let sdk = resolved_sdk(path, alloc)?;
    let meta = stat_meta(sdk.as_str()).map_err(|error| NativeSettingError::NoSdk {
        path: GuardedString::from_str_in(sdk.as_str(), alloc),
        error,
    })?;
    if !meta.is_dir() {
        return Err(NativeSettingError::NoSdk {
            path: sdk,
            error: io::Error::new(io::ErrorKind::NotADirectory, "pinned sysroot path is not a directory"),
        });
    }
    Ok(sdk)
}

fn native_setting_for_pinned_with_shelf<'a>(
    shelf: GuardedString<'a>,
    verified: &toolchain::VerifiedPinnedSysroot<'_>,
    work: &str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let sdk = pinned_sdk(verified.path(), alloc)?;
    let sdk_version = GuardedString::from_str_in(blaze_hex::encode_array_str(&verified.sha256(), &mut [0; 64]), alloc);
    with alloc = alloc { finish_native_setting(shelf, verified.as_sysroot(), NativeSdk::Single { sdk, sdk_version }, work) }
}

fn validate_shelf<'a>(
    shelf: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<(GuardedString<'a>, Sysroot), NativeSettingError<'a>> {
    validate_shelf_in(CLANG_JSON, shelf, host, alloc)
}

fn validate_shelf_in<'a>(
    clang_json: &'a str,
    shelf: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<(GuardedString<'a>, Sysroot), NativeSettingError<'a>> {
    let pin = toolchain::clang_pin(clang_json, host).map_err(NativeSettingError::Pin)?;
    let sysroot = toolchain::sysroot(clang_json, host).map_err(NativeSettingError::Pin)?;

    let mut hex = [0; 64];
    let digest = blaze_hex::encode_array_str(&pin.sha256, &mut hex);
    let named = shelf;
    let shelf = with alloc = alloc {
        resolved_as(named, |path, error| NativeSettingError::NoShelf { path: GuardedString::from_str_in(path, alloc), error }, GuardedString::from_str_in)
    }?;
    if shelf.as_str().rsplit('/').next() != Some(digest) {
        return Err(NativeSettingError::ShelfNotPin { path: GuardedString::from_str_in(named, alloc), real: GuardedString::from_str_in(shelf.as_str(), alloc) });
    }
    // The command verifies member hashes when ensuring its shelf. Check the original
    // directory here too, before canonicalization can hide a redirected digest folder.
    if let Err(member) = crate::clang_shelf::shelf_complete(std::path::Path::new(named), sysroot) {
        return Err(NativeSettingError::ShelfIncomplete { shelf: GuardedString::from_str_in(shelf.as_str(), alloc), member });
    }
    Ok((shelf, sysroot))
}

fn join_nul<'a>(items: &[GuardedString<'_>]) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut out = guard(CapString::new(), alloc);
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.0.push('\0');
        }
        out.0.push_str(item.as_str());
    }
    out
}

/// Move a freshly resolved Linux snapshot into the public setting, or copy a borrowed
/// snapshot once. Pinned and macOS SDKs have no additional Linux link inputs.
enum NativeSdk<'a, 's> {
    Linux(ResolvedLinuxSysroot<'a>),
    Reused(ResolvedLinuxSetting<'s>),
    Single { sdk: GuardedString<'a>, sdk_version: GuardedString<'a> },
}

fn finish_native_setting<'a>(
    shelf: GuardedString<'a>,
    sysroot: Sysroot,
    input: NativeSdk<'a, '_>,
    work: &str,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> using alloc: Alloc<'a> {
    let (sdk, sdk_extra, sdk_lib, sdk_gcc_lib, sdk_dynamic_linker, sdk_rpaths, sdk_extra_reads, sdk_version) = match input {
        NativeSdk::Linux(linux) => (
            linux.sdk,
            linux.sdk_extra,
            linux.sdk_lib,
            linux.sdk_gcc_lib,
            linux.sdk_dynamic_linker,
            linux.sdk_rpaths,
            linux.sdk_extra_reads,
            linux.sdk_version,
        ),
        NativeSdk::Reused(linux) => {
            let own = |text: &str| GuardedString::from_str_in(text, alloc);
            if linux.sdk_rpaths.len() > blaze_roots::MOST_ROOTS || linux.sdk_extra_reads.len() > blaze_roots::MOST_ROOTS {
                return Err(NativeSettingError::NoSdk {
                    path: own(linux.sdk),
                    error: io::Error::new(io::ErrorKind::InvalidInput, "Linux sysroot paths exceed the mount limit"),
                });
            }
            let own_paths = |paths: &[&str]| {
                let mut owned = GuardedVec::with_capacity_in(paths.len(), alloc);
                owned.extend_from_iter(paths.iter().copied().map(own));
                owned
            };
            let version = match sysroot {
                Sysroot::LinuxHost => own(linux.sdk_version),
                Sysroot::Pinned { sha256 } => GuardedString::from_str_in(blaze_hex::encode_array_str(&sha256, &mut [0; 64]), alloc),
                Sysroot::MacosSdk => {
                    return Err(NativeSettingError::NoSdk {
                        path: own(linux.sdk),
                        error: io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "resolved Linux host sysroot cannot be used with a macOS host SDK shelf",
                        ),
                    });
                }
            };
            (
                own(linux.sdk),
                linux.sdk_extra.map(own),
                linux.sdk_lib.map(own),
                linux.sdk_gcc_lib.map(own),
                linux.sdk_dynamic_linker.map(own),
                own_paths(linux.sdk_rpaths),
                own_paths(linux.sdk_extra_reads),
                version,
            )
        }
        NativeSdk::Single { sdk, sdk_version } => (sdk, None, None, None, None, GuardedVec::new_in(alloc), GuardedVec::new_in(alloc), sdk_version),
    };
    let sdk_rpaths_nul = join_nul(sdk_rpaths.as_slice());
    let sdk_extra_reads_nul = join_nul(sdk_extra_reads.as_slice());

    fs::create_dir_all(work).map_err(|error| NativeSettingError::Work { path: GuardedString::from_str_in(work, alloc), error })?;
    let work = resolved_as(work, |path, error| NativeSettingError::Work { path: GuardedString::from_str_in(path, alloc), error }, GuardedString::from_str_in)?;

    Ok(OwnedNativeSetting {
        shelf,
        sdk,
        sdk_extra,
        sdk_lib,
        sdk_gcc_lib,
        sdk_dynamic_linker,
        sdk_rpaths,
        sdk_rpaths_nul,
        sdk_extra_reads,
        sdk_extra_reads_nul,
        sdk_version,
        sysroot,
        work,
        deadline: NATIVE_RUN_DEADLINE,
    })
}

/// [`native_setting`] with optional Linux host runtime link inputs (`lib_dir`, `dynamic_linker`,
/// `rpaths`).
pub fn native_setting_with_link<'a>(
    shelf: &str,
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    native_setting_with_link_in(CLANG_JSON, shelf, sdk, link, work, host, alloc)
}

/// [`native_setting`] without requiring an unpacked clang shelf (`shelf = ""`) for pure-Rust
/// `VerifiedSafe` build scripts that never invoke C compilers or host tools.
pub fn native_setting_no_shelf<'a>(
    sdk: &str,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let _pin = toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    let sysroot = toolchain::sysroot(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    native_setting_with_validated_shelf(GuardedString::new_in(alloc), sysroot, sdk, LinuxLinkInputs::default(), work, host, alloc)
}

pub(crate) fn native_setting_with_link_in<'a>(
    clang_json: &'a str,
    shelf: &str,
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let (shelf, sysroot) = validate_shelf_in(clang_json, shelf, host, alloc)?;
    native_setting_with_validated_shelf(shelf, sysroot, sdk, link, work, host, alloc)
}

fn native_setting_with_validated_shelf<'a>(
    shelf: GuardedString<'a>,
    sysroot: Sysroot,
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {

    let input = match sysroot {
        Sysroot::MacosSdk => {
            let sdk = resolved_sdk(sdk, alloc)?;
            let settings_path = with alloc = alloc { text(&[sdk.as_str(), "/SDKSettings.json"]) };
            let settings_path = settings_path.0.as_str();
            let settings = with alloc = alloc { read_bounded(settings_path) };
            let settings = match settings {
                Ok(bytes) => bytes,
                Err(error) => return Err(NativeSettingError::NoSdk { path: GuardedString::from_str_in(settings_path, alloc), error }),
            };
            let settings = core::str::from_utf8(&settings).map_err(|error| NativeSettingError::NoSdk {
                path: GuardedString::from_str_in(settings_path, alloc),
                error: io::Error::new(io::ErrorKind::InvalidData, error),
            })?;
            let Some(version) = sdk_version(settings) else {
                return Err(NativeSettingError::SdkVersion { path: GuardedString::from_str_in(settings_path, alloc) });
            };
            NativeSdk::Single { sdk, sdk_version: GuardedString::from_str_in(version, alloc) }
        }
        Sysroot::LinuxHost => NativeSdk::Linux(resolve_linux_sysroot(sdk, link, host, alloc)?),
        Sysroot::Pinned { sha256 } => {
            let sdk = pinned_sdk(sdk, alloc)?;
            let version = GuardedString::from_str_in(blaze_hex::encode_array_str(&sha256, &mut [0; 64]), alloc);
            NativeSdk::Single { sdk, sdk_version: version }
        }
    };

    with alloc = alloc { finish_native_setting(shelf, sysroot, input, work) }
}
