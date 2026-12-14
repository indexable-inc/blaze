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
    fs,
    io::{self, Read as _},
};

use blaze_build_script::toolchain::{self, PinError, Sysroot};
use blaze_pins::{CLANG_JSON, CLANG_PATH};
use blaze_own::{AString, AVec, Alloc, String, Vec};
use blaze_own::cap::String as CapString;

use crate::guarded::{Guarded, Scratch, guard};
use crate::native_unit::{NativeSetting, Rpaths, sdk_version};

const SHELF_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::TOOLCHAIN.join("clang");
const MAX_LINK_DEPTH: usize = 16;
const MAX_DIR_DEPTH: usize = 64;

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
    pub shelf: AString<'a>,
    /// The resolved SDK/sysroot folder.
    pub sdk: AString<'a>,
    /// Optional extra read-only root for split Linux kernel headers (e.g. NixOS where
    /// `<glibc-dev>/include/linux` symlinks into `/nix/store/<hash>-linux-headers-<ver>/include/linux`).
    pub sdk_extra: Option<AString<'a>>,
    /// Optional split Linux libc runtime library directory (e.g. NixOS
    /// `/nix/store/<hash>-glibc-<ver>/lib`, holding `crt1.o`, `libc.so`, `libc_nonshared.a`) used
    /// when process-tree steps (`configure`/`make`) link against glibc under Landlock.
    pub sdk_lib: Option<AString<'a>>,
    /// Optional host-architecture GCC runtime directory on FHS Linux (e.g.
    /// `/usr/lib/gcc/aarch64-linux-gnu/13`, holding `crtbeginS.o`, `libgcc.a`, `libstdc++.so`).
    pub sdk_gcc_lib: Option<AString<'a>>,
    /// Optional resolved ELF dynamic linker path (e.g.
    /// `/nix/store/<hash>-glibc-<ver>/lib/ld-linux-aarch64.so.1`) preserved from Nix wrapper
    /// metadata (`nix-support/dynamic-linker` / `libc-ldflags`) or discovered inside `sdk_lib`.
    pub sdk_dynamic_linker: Option<AString<'a>>,
    /// Optional extra runtime library search directories (`-rpath`) preserved from Nix wrapper
    /// `nix-support/libc-ldflags` / `NIX_LDFLAGS`, validated and hashed into `sdk_version`.
    pub sdk_rpaths: AVec<'a, AString<'a>>,
    /// NUL-separated view of `sdk_rpaths` so [`NativeSetting`] stays `Copy + Send + Sync`.
    sdk_rpaths_nul: Guarded<'a, CapString>,
    /// Canonical list of every Linux Landlock read path hashed beyond `<sdk>/include`
    /// (`<sdk_extra>/include`, NixOS `sdk_lib`/`sdk_rpaths`, keyed FHS libc/CRT files, external
    /// symlink targets, and external `sdk_dynamic_linker`), sorted and deduplicated so Landlock
    /// read grants match `sdk_version` 1:1 (Rule 21, Rule 30).
    pub sdk_extra_reads: AVec<'a, AString<'a>>,
    /// NUL-separated view of `sdk_extra_reads` so [`NativeSetting`] stays `Copy + Send + Sync`.
    sdk_extra_reads_nul: Guarded<'a, CapString>,
    /// The SDK's `Version` (macOS) or marker/tree SHA-256 hex (Linux host).
    pub sdk_version: AString<'a>,
    /// Which sysroot model `pins/clang.json` selected for the host.
    pub sysroot: Sysroot,
    /// The resolved work folder, made if absent.
    pub work: AString<'a>,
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
    PinnedSysrootInvalid { words: AString<'a> },
    /// The pinned toolchain is not unpacked on the shelf.
    NoShelf { path: AString<'a>, error: io::Error },
    /// The shelf resolves to a folder not named by the pin's SHA-256 (its name is the key's
    /// compiler digest).
    ShelfNotPin { path: AString<'a>, real: AString<'a> },
    /// The shelf lacks a member of [`toolchain::SHELF_MEMBERS`] (an unpack from before the
    /// member was added: nm-row's `bin/llvm-nm`), named.
    ShelfIncomplete { shelf: AString<'a>, member: &'static str },
    /// The SDK folder or its `SDKSettings.json` could not be read.
    NoSdk { path: AString<'a>, error: io::Error },
    /// The SDK's `SDKSettings.json` gives no `Version`.
    SdkVersion { path: AString<'a> },
    /// The work folder could not be made or resolved.
    Work { path: AString<'a>, error: io::Error },
    /// A resolved path is not UTF-8 (Seatbelt's profile and the keys hold text).
    NotUtf8 { path: AString<'a> },
    /// The live Linux host sysroot mutated between initial resolution and pre-commit revalidation.
    SysrootChanged { path: AString<'a>, expected: AString<'a>, observed: AString<'a> },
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
                f.write_str(expected.as_str())?;
                f.write_str(", observed ")?;
                f.write_str(observed.as_str())?;
                f.write_str("): refusing to commit outputs under a stale key")
            }
        }
    }
}

impl core::error::Error for NativeSettingError<'_> {}

fn text<'a>(parts: &[&str]) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut out = guard(CapString::new(), alloc);
    for part in parts {
        out.0.push_str(part);
    }
    out
}

/// `path` resolved (Seatbelt matches resolved paths), as text in `alloc`; `missing` makes the
/// error for a path that cannot be resolved.
fn resolved<'a>(
    path: &str,
    missing: impl FnOnce(AString<'a>, io::Error) -> NativeSettingError<'a>,
    alloc: Alloc<'a>,
) -> Result<AString<'a>, NativeSettingError<'a>> {
    let real = fs::canonicalize(path).map_err(|error| missing(String::from_str_in(path, alloc), error))?;
    let real = real.to_str().ok_or_else(|| NativeSettingError::NotUtf8 { path: String::from_str_in(path, alloc) })?;
    Ok(String::from_str_in(real, alloc))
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
    let digest = blaze_hex::encode_in(&toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?.sha256, alloc);
    with alloc = alloc {
        let shelf = text(&[home, "/", SHELF_DIR, "/", digest.as_str()]);
        let work = text(&[home, "/", NATIVE_WORK_DIR, "/", command]);
        native_setting_with_link(shelf.0.as_str(), sdk, link, work.0.as_str(), host, alloc)
    }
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

fn stat_meta(path: &str) -> io::Result<fs::Metadata> {
    fs::metadata(path)
}

fn open_regular(path: &str) -> io::Result<(fs::File, u64)> {
    let meta = stat_meta(path)?;
    if !meta.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let expected_len = meta.len();
    let file = fs::File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    Ok((file, expected_len))
}

fn read_bounded<'a>(path: &str) -> io::Result<Scratch<'a, u8>> using alloc: Alloc<'a> {
    let (mut file, expected_len) = open_regular(path)?;
    if expected_len > MAX_SDK_FILE_BYTES {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    let cap = usize::try_from(expected_len).unwrap_or(0);
    let mut out = Scratch::with_capacity(cap);
    let mut buf = [0u8; 16 * 1024];
    let mut total = 0u64;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        total = total.saturating_add(u64::try_from(n).unwrap_or(u64::MAX));
        if total > MAX_SDK_FILE_BYTES {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        if let Some(chunk) = buf.get(..n) {
            out.extend_from_slice(chunk);
        }
    }
    Ok(out)
}

fn hash_regular(sha: &mut blaze_sha256::Sha256, path: &str) -> io::Result<()> {
    let (mut file, expected_len) = open_regular(path)?;
    sha.update(&expected_len.to_le_bytes());
    let mut buf = [0u8; 16 * 1024];
    let mut total = 0u64;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        total = total.saturating_add(u64::try_from(n).unwrap_or(u64::MAX));
        if total > expected_len {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        if let Some(chunk) = buf.get(..n) {
            sha.update(chunk);
        }
    }
    if total != expected_len {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    Ok(())
}

/// Resolved and content-keyed Linux host C library sysroot (headers + optional split NixOS
/// kernel headers, libc runtime libraries, dynamic linker, rpaths, and exact extra Landlock read
/// paths), produced independently of the clang shelf so script task keys (`scripts::parts`) can
/// hash the Linux sysroot identity even before a shelf is checked (Rule 21, Rule 30).
pub struct ResolvedLinuxSysroot<'a> {
    pub sdk: AString<'a>,
    pub sdk_extra: Option<AString<'a>>,
    pub sdk_lib: Option<AString<'a>>,
    pub sdk_gcc_lib: Option<AString<'a>>,
    pub sdk_dynamic_linker: Option<AString<'a>>,
    pub sdk_rpaths: AVec<'a, AString<'a>>,
    pub sdk_extra_reads: AVec<'a, AString<'a>>,
    pub sdk_version: AString<'a>,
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
        stat_meta(p.0.as_str()).is_ok_and(|m| m.is_file())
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
fn list_sysroot_dir_unfiltered<'a>(dir: &str) -> io::Result<Scratch<'a, (Guarded<'a, CapString>, SysrootEntryKind)>>
using alloc: Alloc<'a> {
    let mut out = Scratch::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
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
                    _ => ap.cmp(bp),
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

#[derive(Clone, Copy)]
enum DirectSubdirIgnore {
    Unreadable,
}

impl bstd::error::Why for DirectSubdirIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::Unreadable => "direct-subdirs-unreadable: absent or unreadable sysroot probe directory yields no candidates",
        }
    }
}

/// Locates the highest host-architecture GCC runtime directory (`<base>/lib{,64}/gcc/<triple>/<ver>`)
/// holding C/C++ runtime objects (`crtbegin*.o`, `libgcc.a`, `libstdc++.so*`).
fn find_fhs_gcc_dir<'a>(bases: &[&str], triples: &[&str]) -> Option<AString<'a>> using alloc: Alloc<'a> {
    let mut best_ver: Option<Guarded<'a, CapString>> = None;
    let mut best_dir: Option<AString<'a>> = None;
    for base in bases {
        for lib_sub in ["lib/gcc", "lib64/gcc"] {
            for triple in triples {
                let parent = if *base == "/" {
                    text(&["/", lib_sub, "/", triple])
                } else {
                    text(&[base, "/", lib_sub, "/", triple])
                };
                if !stat_meta(parent.0.as_str()).is_ok_and(|m| m.is_dir()) {
                    continue;
                }
                let entries = match list_sysroot_dir_unfiltered(parent.0.as_str()) {
                    Ok(entries) => entries,
                    Err(err) => {
                        bstd::error::ignored(err, DirectSubdirIgnore::Unreadable);
                        continue;
                    }
                };
                for (ver_s, kind) in entries.iter() {
                    if !matches!(kind, SysrootEntryKind::Dir | SysrootEntryKind::Link) {
                        continue;
                    }
                    let ver = ver_s.0.as_str();
                    if ver.is_empty() || !ver.bytes().next().is_some_and(|b| b.is_ascii_digit()) {
                        continue;
                    }
                    let cand = text(&[parent.0.as_str(), "/", ver]);
                    if !stat_meta(cand.0.as_str()).is_ok_and(|m| m.is_dir()) {
                        continue;
                    }
                    let Ok(real_dir) = resolved(cand.0.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc) else {
                        continue;
                    };
                    if !has_complete_fhs_gcc_runtime(real_dir.as_str()) {
                        continue;
                    }
                    let is_newer = best_ver
                        .as_ref()
                        .is_none_or(|cur| compare_gcc_version(ver, cur.0.as_str()) == core::cmp::Ordering::Greater);
                    if is_newer {
                        best_ver = Some(guard(CapString::from_str(ver), alloc));
                        best_dir = Some(real_dir);
                    }
                }
            }
        }
    }
    best_dir
}

fn is_under_dir(path: &str, dir: &str) -> bool {
    path == dir || path.strip_prefix(dir).is_some_and(|rest| rest.starts_with('/'))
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
    let sdk = resolved(sdk, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
    let settings_path = text(&[sdk.as_str(), "/", toolchain::LINUX_HOST_SYSROOT_MARKER]);
    let _settings = read_bounded(settings_path.0.as_str()).map_err(|error| NativeSettingError::NoSdk {
        path: String::from_str_in(settings_path.0.as_str(), alloc),
        error,
    })?;
    // On NixOS, `<glibc-dev>/include/linux` (and `asm/`, `asm-generic/`) symlinks into a
    // separate `/nix/store/<hash>-linux-headers-<ver>/include/...` store path. Mount that
    // root read-only beside `sdk` so Landlock permits following kernel-header symlinks.
    let linux_inc = text(&[sdk.as_str(), "/include/linux"]);
    let sdk_extra = match resolved(linux_inc.0.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc) {
        Ok(real_linux) => {
            let inside_sdk = real_linux.as_str().strip_prefix(sdk.as_str()).is_some_and(|rest| rest.starts_with('/'));
            if inside_sdk {
                None
            } else {
                real_linux
                    .as_str()
                    .strip_suffix("/include/linux")
                    .filter(|root| !root.is_empty())
                    .map(|root| String::from_str_in(root, alloc))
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
        Some(lib) => Some(resolved(lib, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?),
        None => None,
    };
    let mut sdk_gcc_lib: Option<AString<'a>> = None;
    let mut sdk_dynamic_linker = match link.dynamic_linker {
        Some(dyn_linker) => Some(resolved(dyn_linker, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?),
        None => None,
    };
    let mut sdk_rpaths: AVec<'a, AString<'a>> = Vec::new_in(alloc);
    for raw_rpath in link.rpaths {
        let real_rpath = resolved(raw_rpath, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
        let same_as_lib = sdk_lib.as_ref().is_some_and(|l| l.as_str() == real_rpath.as_str());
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
        sha.update(b"blaze linux-host sysroot headers 2\0");
        let sdk_s = sdk.as_str();
        let extra_s = sdk_extra.as_deref();
        let hash_dir = |sha: &mut blaze_sha256::Sha256,
                        root_dir: &str,
                        tag: &[u8],
                        known_lib: Option<&str>,
                        discover_loader: &mut Option<Guarded<'a, CapString>>,
                        external_reads: &mut Scratch<'a, Guarded<'a, CapString>>|
        with alloc = alloc {
            let root_real = resolved(root_dir, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
            let mut known_roots = Scratch::<(&'static [u8], &str)>::with_capacity(4);
            known_roots.push((b"root\0", root_real.as_str()));
            known_roots.push((b"sdk\0", sdk_s));
            if let Some(extra) = extra_s {
                known_roots.push((b"extra\0", extra));
            }
            if let Some(lib) = known_lib {
                known_roots.push((b"lib\0", lib));
            }
            let mut init_anc = Scratch::new();
            init_anc.push(guard(CapString::from_str(root_real.as_str()), alloc));
            let mut stack = Scratch::new();
            stack.push((guard(CapString::new(), alloc), guard(CapString::from_str(root_real.as_str()), alloc), init_anc, 0, 0));
            sha.update(tag);
            while let Some((prefix, cur_dir, ancestors, link_depth, dir_depth)) = stack.pop() {
                let listed = list_sysroot_dir_unfiltered(cur_dir.0.as_str()).map_err(|error| NativeSettingError::NoSdk {
                    path: String::from_str_in(cur_dir.0.as_str(), alloc),
                    error,
                })?;
                sha.update(b"D");
                sha.update(&u64::try_from(prefix.0.len()).unwrap_or(u64::MAX).to_le_bytes());
                sha.update(prefix.0.as_bytes());
                sha.update(&u64::try_from(listed.len()).unwrap_or(u64::MAX).to_le_bytes());
                let mut sub_dirs = Scratch::new();
                for (name_s, kind) in listed.iter() {
                    let name = name_s.0.as_str();
                    let full = text(&[cur_dir.0.as_str(), "/", name]);
                    if discover_loader.is_none()
                        && prefix.0.is_empty()
                        && name.starts_with("ld-linux")
                        && name.contains(".so")
                        && matches!(kind, SysrootEntryKind::File | SysrootEntryKind::Link)
                    {
                        *discover_loader = Some(guard(CapString::from_str(full.0.as_str()), alloc));
                    }
                    match kind {
                        SysrootEntryKind::File => {
                            sha.update(b"F");
                            sha.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
                            sha.update(name.as_bytes());
                            hash_regular(sha, full.0.as_str()).map_err(|error| NativeSettingError::NoSdk {
                                path: String::from_str_in(full.0.as_str(), alloc),
                                error,
                            })?;
                        }
                        SysrootEntryKind::Dir => {
                            if dir_depth >= MAX_DIR_DEPTH {
                                return Err(NativeSettingError::NoSdk {
                                    path: String::from_str_in(full.0.as_str(), alloc),
                                    error: io::Error::from(io::ErrorKind::InvalidInput),
                                });
                            }
                            sha.update(b"S");
                            sha.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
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
                            sha.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
                            sha.update(name.as_bytes());
                            let raw_link_os = fs::read_link(full.0.as_str())
                                .map_err(|error| NativeSettingError::NoSdk { path: String::from_str_in(full.0.as_str(), alloc), error })?;
                            let raw_link = raw_link_os
                                .to_str()
                                .ok_or_else(|| NativeSettingError::NotUtf8 { path: String::from_str_in(full.0.as_str(), alloc) })?;
                            let meta = stat_meta(full.0.as_str())
                                .map_err(|error| NativeSettingError::NoSdk { path: String::from_str_in(full.0.as_str(), alloc), error })?;
                            if meta.is_file() {
                                let real_target = resolved(
                                    full.0.as_str(),
                                    |path, err| NativeSettingError::NoSdk { path, error: err },
                                    alloc,
                                )?;
                                let (target_tag, target_spelling) =
                                    normalize_symlink_target(raw_link, real_target.as_str(), known_roots.as_slice());
                                sha.update(b"T");
                                sha.update(target_tag);
                                sha.update(&u64::try_from(target_spelling.len()).unwrap_or(u64::MAX).to_le_bytes());
                                sha.update(target_spelling.as_bytes());
                                if !is_under_dir(real_target.as_str(), root_real.as_str()) {
                                    push_unique_str(external_reads, real_target.as_str());
                                }
                                sha.update(b"f");
                                hash_regular(sha, real_target.as_str()).map_err(|error| NativeSettingError::NoSdk {
                                    path: String::from_str_in(full.0.as_str(), alloc),
                                    error,
                                })?;
                            } else if meta.is_dir() {
                                let real_target = resolved(
                                    full.0.as_str(),
                                    |path, err| NativeSettingError::NoSdk { path, error: err },
                                    alloc,
                                )?;
                                if link_depth >= MAX_LINK_DEPTH
                                    || dir_depth >= MAX_DIR_DEPTH
                                    || ancestors.iter().any(|a| a.0.as_str() == real_target.as_str())
                                {
                                    return Err(NativeSettingError::NoSdk {
                                        path: String::from_str_in(full.0.as_str(), alloc),
                                        error: io::Error::from(io::ErrorKind::InvalidInput),
                                    });
                                }
                                let (target_tag, target_spelling) =
                                    normalize_symlink_target(raw_link, real_target.as_str(), known_roots.as_slice());
                                sha.update(b"T");
                                sha.update(target_tag);
                                sha.update(&u64::try_from(target_spelling.len()).unwrap_or(u64::MAX).to_le_bytes());
                                sha.update(target_spelling.as_bytes());
                                if !is_under_dir(real_target.as_str(), root_real.as_str()) {
                                    push_unique_str(external_reads, real_target.as_str());
                                }
                                sha.update(b"d");
                                let mut next_anc = Scratch::with_capacity(ancestors.len() + 1);
                                for a in ancestors.iter() {
                                    next_anc.push(guard(CapString::from_str(a.0.as_str()), alloc));
                                }
                                next_anc.push(guard(CapString::from_str(real_target.as_str()), alloc));
                                let next_prefix = if prefix.0.is_empty() {
                                    guard(CapString::from_str(name), alloc)
                                } else {
                                    text(&[prefix.0.as_str(), "/", name])
                                };
                                let real_target = guard(CapString::from_str(real_target.as_str()), alloc);
                                sub_dirs.push((next_prefix, real_target, next_anc, link_depth + 1, dir_depth + 1));
                            } else {
                                return Err(NativeSettingError::NoSdk {
                                    path: String::from_str_in(full.0.as_str(), alloc),
                                    error: io::Error::from(io::ErrorKind::InvalidInput),
                                });
                            }
                        }
                        SysrootEntryKind::Other => {
                            sha.update(b"O");
                            sha.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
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
            if sdk_dynamic_linker.is_none()
                && let Some(found) = discovered_loader
            {
                sdk_dynamic_linker = Some(resolved(found.0.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc)?);
            }
        } else {
            // Standard FHS Linux host without explicit split Nix `lib_dir`: discover host-arch
            // FHS C/C++ runtime and glibc linker files (`crt1.o`, `Scrt1.o`, `libc.so*`,
            // `libstdc++.so*`, `libgcc_s.so*`, `ld-linux-*.so.*`) and the host GCC runtime
            // directory (`<sdk>/lib/gcc/<triple>/<ver>`), stream-hash every present file into
            // `sdk_digest`, and grant ONLY those exact hashed files (never the unhashed remainder
            // of `/usr/lib/*`).
            let arch = fhs_arch_paths(host);
            let sysroot_prefix = toolchain::linux_sysroot_prefix(sdk.as_str());
            let mut fhs_dirs = Scratch::new();
            let mut probe_base = |base: &str| with alloc = alloc {
                for sub in arch.lib_subdirs {
                    let cand = if base == "/" {
                        text(&["/", sub])
                    } else {
                        text(&[base, "/", sub])
                    };
                    if stat_meta(cand.0.as_str()).is_ok_and(|m| m.is_dir())
                        && let Ok(real_dir) = resolved(cand.0.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc)
                    {
                        let has_marker = FHS_LIBC_MARKERS.iter().any(|marker| with alloc = alloc {
                            let p = text(&[real_dir.as_str(), "/", marker]);
                            stat_meta(p.0.as_str()).is_ok_and(|m| m.is_file())
                        });
                        if has_marker {
                            push_unique_str(&mut fhs_dirs, real_dir.as_str());
                        }
                    }
                }
            };
            probe_base(sdk.as_str());
            if sysroot_prefix != sdk.as_str() {
                probe_base(sysroot_prefix);
            }
            if let Some(primary) = fhs_dirs.first() {
                sdk_lib = Some(String::from_str_in(primary.0.as_str(), alloc));
            }
            if !fhs_dirs.is_empty() {
                sha.update(b"fhs-lib\0");
                for dir in fhs_dirs.iter() {
                    sha.update(b"D");
                    for name in FHS_LIBC_FILES.iter().chain(arch.loaders.iter()) {
                        let full = text(&[dir.0.as_str(), "/", name]);
                        if stat_meta(full.0.as_str()).is_ok_and(|m| m.is_file()) {
                            let real_file = resolved(full.0.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
                            sha.update(b"F");
                            sha.update(&u64::try_from(name.len()).unwrap_or(u64::MAX).to_le_bytes());
                            sha.update(name.as_bytes());
                            hash_regular(&mut sha, real_file.as_str())
                                .map_err(|error| NativeSettingError::NoSdk { path: String::from_str_in(full.0.as_str(), alloc), error })?;
                            push_unique_str(&mut raw_extra_reads, real_file.as_str());
                            if sdk_dynamic_linker.is_none() && arch.loaders.contains(name) {
                                sdk_dynamic_linker = Some(real_file);
                            }
                        }
                    }
                }
            }
            let gcc_bases: [&str; 2] = [sdk.as_str(), sysroot_prefix];
            let gcc_slice = if sysroot_prefix != sdk.as_str() { &gcc_bases[..] } else { &gcc_bases[..1] };
            sdk_gcc_lib = find_fhs_gcc_dir(gcc_slice, arch.gcc_triples);
            if let Some(gcc_dir) = sdk_gcc_lib.as_ref() {
                // Hash the entire granted GCC runtime directory (every regular file, symlink, and
                // subdir) so Landlock (`sdk_extra_reads`) and `ShelfTree` (`/sdk-gcc` mount) match
                // `sdk_digest` 1:1 (Rule 21: no unkeyed file such as `libgomp.a` is ever readable).
                hash_dir(&mut sha, gcc_dir.as_str(), b"fhs-gcc\0", sdk_lib.as_deref(), &mut ignored_loader, &mut raw_extra_reads)?;
                push_unique_str(&mut granted_dirs, gcc_dir.as_str());
                push_unique_str(&mut raw_extra_reads, gcc_dir.as_str());
            }
            if sdk_dynamic_linker.is_none() {
                for loader_rel in arch.fallback_loaders {
                    let cand = if sysroot_prefix == "/" {
                        text(&["/", loader_rel])
                    } else {
                        text(&[sysroot_prefix, "/", loader_rel])
                    };
                    if stat_meta(cand.0.as_str()).is_ok_and(|m| m.is_file())
                        && let Ok(real_loader) = resolved(cand.0.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc)
                    {
                        sdk_dynamic_linker = Some(real_loader);
                        break;
                    }
                }
            }
        }
        if let Some(dyn_linker) = sdk_dynamic_linker.as_ref() {
            let loader_name = dyn_linker.as_str().rsplit('/').next().unwrap_or("");
            sha.update(b"dyn\0");
            sha.update(&u64::try_from(loader_name.len()).unwrap_or(u64::MAX).to_le_bytes());
            sha.update(loader_name.as_bytes());
            hash_regular(&mut sha, dyn_linker.as_str())
                .map_err(|error| NativeSettingError::NoSdk { path: String::from_str_in(dyn_linker.as_str(), alloc), error })?;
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
    let mut sdk_extra_reads: AVec<'a, AString<'a>> = Vec::new_in(alloc);
    for entry in raw_extra_reads.iter() {
        let s = entry.0.as_str();
        if is_under_dir(s, sdk_inc.0.as_str()) {
            continue;
        }
        let covered_by_other_dir = granted_dirs.iter().any(|dir| {
            let d = dir.0.as_str();
            d != s && is_under_dir(s, d)
        });
        if covered_by_other_dir && (explicit_lib_dir || !sdk_lib.as_ref().is_some_and(|l| is_under_dir(s, l.as_str()))) {
            continue;
        }
        sdk_extra_reads.push(String::from_str_in(s, alloc));
    }
    sdk_extra_reads.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));

    let sdk_version = blaze_hex::encode_in(&sdk_digest, alloc);
    Ok(ResolvedLinuxSysroot {
        sdk,
        sdk_extra,
        sdk_lib,
        sdk_gcc_lib,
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
            path: String::from_str_in(sdk, alloc),
            expected: blaze_hex::encode_in(&expected_digest, alloc),
            observed: blaze_hex::encode_in(&current.sdk_digest, alloc),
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
    let pin = toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    let digest = blaze_hex::encode_in(&pin.sha256, alloc);
    with alloc = alloc {
        let shelf = text(&[home, "/", SHELF_DIR, "/", digest.as_str()]);
        let work = text(&[home, "/", NATIVE_WORK_DIR, "/", command]);
        native_setting_from_resolved_linux(shelf.0.as_str(), linux, work.0.as_str(), host, alloc)
    }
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
    native_setting_from_resolved_linux_with_shelf(shelf, sysroot, linux, work, alloc)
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
    native_setting_from_resolved_linux_with_shelf(String::new_in(alloc), sysroot, linux, work, alloc)
}

fn native_setting_from_resolved_linux_with_shelf<'a>(
    shelf: AString<'a>,
    sysroot: Sysroot,
    linux: ResolvedLinuxSetting<'_>,
    work: &str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let sdk_version = match sysroot {
        Sysroot::LinuxHost => String::from_str_in(linux.sdk_version, alloc),
        Sysroot::Pinned { sha256 } => blaze_hex::encode_in(&sha256, alloc),
        Sysroot::MacosSdk => {
            return Err(NativeSettingError::NoSdk {
                path: String::from_str_in(linux.sdk, alloc),
                error: io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "resolved Linux host sysroot cannot be used with a macOS host SDK shelf",
                ),
            });
        }
    };
    let mut sdk_rpaths: AVec<'a, AString<'a>> = Vec::with_capacity_in(linux.sdk_rpaths.len(), alloc);
    for rpath in linux.sdk_rpaths {
        sdk_rpaths.push(String::from_str_in(rpath, alloc));
    }
    let mut sdk_extra_reads: AVec<'a, AString<'a>> = Vec::with_capacity_in(linux.sdk_extra_reads.len(), alloc);
    for path in linux.sdk_extra_reads {
        sdk_extra_reads.push(String::from_str_in(path, alloc));
    }
    finish_native_setting(
        shelf,
        sysroot,
        String::from_str_in(linux.sdk, alloc),
        linux.sdk_extra.map(|s| String::from_str_in(s, alloc)),
        linux.sdk_lib.map(|s| String::from_str_in(s, alloc)),
        linux.sdk_gcc_lib.map(|s| String::from_str_in(s, alloc)),
        linux.sdk_dynamic_linker.map(|s| String::from_str_in(s, alloc)),
        sdk_rpaths,
        sdk_extra_reads,
        sdk_version,
        work,
        alloc,
    )
}

#[derive(Clone, Copy)]
enum PinnedSysrootProbeIgnore {
    StatFailed,
    MarkerHashFailed,
    SystemVersionHashFailed,
}

impl bstd::error::Why for PinnedSysrootProbeIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::StatFailed => "pinned-sysroot-stat: candidate sysroot directory is absent or unreadable; caller reports PinnedSysrootError::Missing",
            Self::MarkerHashFailed => "pinned-sysroot-marker: sysroot marker file is absent or unreadable; caller reports PinnedSysrootError::Missing",
            Self::SystemVersionHashFailed => "pinned-sysroot-system-version: Darwin SystemVersion.plist is unreadable; caller reports PinnedSysrootError::Missing",
        }
    }
}

/// Validates a pinned cross-sysroot directory at `path` for `target` against its marker file
/// (from `pins/clang.json`'s `cross_sysroots`) and computes its deterministic 32-byte content
/// SHA-256. Returns `None` when `path` or `<path>/<marker>` does not exist.
pub fn probe_pinned_sysroot_sha256(path: &str, marker: &str, alloc: Alloc<'_>) -> Option<[u8; 32]> {
    let meta = match stat_meta(path) {
        Ok(meta) => meta,
        Err(err) => {
            bstd::error::ignored(err, PinnedSysrootProbeIgnore::StatFailed);
            return None;
        }
    };
    if !meta.is_dir() {
        return None;
    }
    let marker_path = with alloc = alloc { text(&[path.trim_end_matches('/'), "/", marker]) };
    let mut sha = blaze_sha256::Sha256::new();
    sha.update(b"blaze pinned sysroot marker 1\0");
    sha.update(marker.as_bytes());
    sha.update(&[0]);
    if let Err(err) = hash_regular(&mut sha, marker_path.0.as_str()) {
        bstd::error::ignored(err, PinnedSysrootProbeIgnore::MarkerHashFailed);
        return None;
    }
    // For Darwin SDK sysroots, also fold `SystemVersion.plist` so two SDK builds with the same
    // `SDKSettings.json` Version stay distinct (Rule 21).
    if marker == blaze_apple_sdk::SETTINGS {
        let sys_ver = with alloc = alloc { text(&[path.trim_end_matches('/'), "/", blaze_apple_sdk::SYSTEM_VERSION]) };
        if stat_meta(sys_ver.0.as_str()).is_ok_and(|m| m.is_file()) {
            sha.update(b"system-version\0");
            if let Err(err) = hash_regular(&mut sha, sys_ver.0.as_str()) {
                bstd::error::ignored(err, PinnedSysrootProbeIgnore::SystemVersionHashFailed);
                return None;
            }
        }
    }
    Some(sha.finish())
}

/// Resolves and verifies a [`Sysroot::Pinned`] directory for `target` via
/// `BLAZE_SYSROOT_<TRIPLE>` (if set) or `<home>/.blaze/sysroots/<target>`, checking the marker
/// from `pins/clang.json` (`cross_sysroots`) and, for Blaze-managed sysroots under
/// `~/.blaze/sysroots/<target>` carrying `.blaze-archive.sha256`, verifying that the unpacked
/// archive digest matches `pins/clang.json` (Rule 74). Returns `(canonical_path, content_sha256, source)`.
pub fn resolve_verified_pinned_sysroot<'t, 'a>(
    target: &'t str,
    env_override: Option<&str>,
    home: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<(AString<'a>, [u8; 32], toolchain::PinnedSysrootSource), NativeSettingError<'a>>
where
    't: 'a,
{
    let pin = toolchain::cross_sysroot_pin(CLANG_JSON, target).map_err(NativeSettingError::Pin)?;
    let (candidate, source) = toolchain::resolve_pinned_sysroot_path(target, env_override, home, alloc)
        .map_err(|err| NativeSettingError::PinnedSysrootInvalid { words: err.format_message(alloc) })?;
    let Some(content_sha) = probe_pinned_sysroot_sha256(candidate.as_str(), pin.marker, alloc) else {
        let err = toolchain::PinnedSysrootError::Missing {
            target,
            path: candidate.as_str(),
            source,
        };
        return Err(NativeSettingError::PinnedSysrootInvalid { words: err.format_message(alloc) });
    };
    if source == toolchain::PinnedSysrootSource::HomeDefault
        && let Some(expected_archive_sha) = pin.sha256
    {
        let stamp_path = with alloc = alloc {
            text(&[candidate.as_str().trim_end_matches('/'), "/", crate::clang_shelf::SYSROOT_ARCHIVE_STAMP])
        };
        let stamp_path = stamp_path.0.as_str();
        if stat_meta(stamp_path).is_ok_and(|m| m.is_file()) {
            let stamp_bytes = fs::read(stamp_path).map_err(|error| NativeSettingError::NoSdk {
                path: String::from_str_in(stamp_path, alloc),
                error,
            })?;
            let stamp_text = core::str::from_utf8(&stamp_bytes).map_err(|err| NativeSettingError::NoSdk {
                path: String::from_str_in(stamp_path, alloc),
                error: io::Error::new(io::ErrorKind::InvalidData, err),
            })?;
            let got_archive_sha = blaze_hex::decode_array::<32>(stamp_text.trim().as_bytes()).map_err(|err| {
                NativeSettingError::NoSdk {
                    path: String::from_str_in(stamp_path, alloc),
                    error: io::Error::new(io::ErrorKind::InvalidData, err),
                }
            })?;
            let _archive_proof = toolchain::verify_pinned_sysroot(
                target,
                candidate.as_str(),
                source,
                expected_archive_sha,
                |_| Some(got_archive_sha),
            )
            .map_err(|err| NativeSettingError::PinnedSysrootInvalid { words: err.format_message(alloc) })?;
        }
    }
    let verified = toolchain::verify_pinned_sysroot(
        target,
        candidate.as_str(),
        source,
        content_sha,
        |_| Some(content_sha),
    )
    .map_err(|err| NativeSettingError::PinnedSysrootInvalid { words: err.format_message(alloc) })?;
    let real = resolved(candidate.as_str(), |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
    Ok((real, verified.sha256(), verified.source()))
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
    let pin = toolchain::clang_pin(CLANG_JSON, host).map_err(NativeSettingError::Pin)?;
    let digest = blaze_hex::encode_in(&pin.sha256, alloc);
    with alloc = alloc {
        let shelf = text(&[home, "/", SHELF_DIR, "/", digest.as_str()]);
        let work = text(&[home, "/", NATIVE_WORK_DIR, "/", command]);
        native_setting_for_pinned(shelf.0.as_str(), verified, work.0.as_str(), host, alloc)
    }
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
    native_setting_for_pinned_with_shelf(String::new_in(alloc), verified, work, alloc)
}

fn native_setting_for_pinned_with_shelf<'a>(
    shelf: AString<'a>,
    verified: &toolchain::VerifiedPinnedSysroot<'_>,
    work: &str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let sdk = resolved(
        verified.path(),
        |path, error| NativeSettingError::NoSdk { path, error },
        alloc,
    )?;
    let meta = stat_meta(sdk.as_str()).map_err(|error| NativeSettingError::NoSdk {
        path: String::from_str_in(sdk.as_str(), alloc),
        error,
    })?;
    if !meta.is_dir() {
        return Err(NativeSettingError::NoSdk {
            path: sdk,
            error: io::Error::new(io::ErrorKind::NotADirectory, "pinned sysroot path is not a directory"),
        });
    }
    let sdk_version = blaze_hex::encode_in(&verified.sha256(), alloc);
    finish_native_setting(
        shelf,
        verified.as_sysroot(),
        sdk,
        None,
        None,
        None,
        None,
        Vec::new_in(alloc),
        Vec::new_in(alloc),
        sdk_version,
        work,
        alloc,
    )
}

fn validate_shelf<'a>(
    shelf: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<(AString<'a>, Sysroot), NativeSettingError<'a>> {
    validate_shelf_in(CLANG_JSON, shelf, host, alloc)
}

fn validate_shelf_in<'a>(
    clang_json: &'a str,
    shelf: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<(AString<'a>, Sysroot), NativeSettingError<'a>> {
    let pin = toolchain::clang_pin(clang_json, host).map_err(NativeSettingError::Pin)?;
    let sysroot = toolchain::sysroot(clang_json, host).map_err(NativeSettingError::Pin)?;

    let digest = blaze_hex::encode_in(&pin.sha256, alloc);
    let named = shelf;
    let shelf = resolved(named, |path, error| NativeSettingError::NoShelf { path, error }, alloc)?;
    if shelf.as_str().rsplit('/').next() != Some(digest.as_str()) {
        return Err(NativeSettingError::ShelfNotPin { path: String::from_str_in(named, alloc), real: shelf });
    }
    // nm-row: every member the native runs start or load is on the shelf (a link must lead to
    // a file); a shelf unpacked before a member was added is refused naming it.
    let member_there = |member: &str| with alloc = alloc {
        stat_meta(text(&[shelf.as_str(), "/", member]).0.as_str()).is_ok()
    };
    if let Some(member) = toolchain::shelf_missing_for(sysroot, member_there) {
        return Err(NativeSettingError::ShelfIncomplete { shelf, member });
    }
    Ok((shelf, sysroot))
}

fn join_nul<'a>(items: &[AString<'_>]) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut out = guard(CapString::new(), alloc);
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.0.push('\0');
        }
        out.0.push_str(item.as_str());
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn finish_native_setting<'a>(
    shelf: AString<'a>,
    sysroot: Sysroot,
    sdk: AString<'a>,
    sdk_extra: Option<AString<'a>>,
    sdk_lib: Option<AString<'a>>,
    sdk_gcc_lib: Option<AString<'a>>,
    sdk_dynamic_linker: Option<AString<'a>>,
    sdk_rpaths: AVec<'a, AString<'a>>,
    sdk_extra_reads: AVec<'a, AString<'a>>,
    sdk_version: AString<'a>,
    work: &str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {
    let sdk_rpaths_nul = with alloc = alloc { join_nul(sdk_rpaths.as_slice()) };
    let sdk_extra_reads_nul = with alloc = alloc { join_nul(sdk_extra_reads.as_slice()) };

    fs::create_dir_all(work).map_err(|error| NativeSettingError::Work { path: String::from_str_in(work, alloc), error })?;
    let work = resolved(work, |path, error| NativeSettingError::Work { path, error }, alloc)?;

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
    native_setting_with_validated_shelf(String::new_in(alloc), sysroot, sdk, LinuxLinkInputs::default(), work, host, alloc)
}

#[cfg_attr(not(test), allow(dead_code, reason = "custom pin table seam exercised by native_setting_tests"))]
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
    shelf: AString<'a>,
    sysroot: Sysroot,
    sdk: &str,
    link: LinuxLinkInputs<'_>,
    work: &str,
    host: &'a str,
    alloc: Alloc<'a>,
) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> {

    let (sdk, sdk_extra, sdk_lib, sdk_gcc_lib, sdk_dynamic_linker, sdk_rpaths, sdk_extra_reads, sdk_version) = match sysroot {
        Sysroot::MacosSdk => {
            let sdk = resolved(sdk, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
            let settings_path = with alloc = alloc { text(&[sdk.as_str(), "/SDKSettings.json"]) };
            let settings_path = settings_path.0.as_str();
            let settings = with alloc = alloc { read_bounded(settings_path) };
            let settings = match settings {
                Ok(bytes) => bytes,
                Err(error) => return Err(NativeSettingError::NoSdk { path: String::from_str_in(settings_path, alloc), error }),
            };
            let Some(version) = core::str::from_utf8(&settings).ok().and_then(sdk_version) else {
                return Err(NativeSettingError::SdkVersion { path: String::from_str_in(settings_path, alloc) });
            };
            (sdk, None, None, None, None, Vec::new_in(alloc), Vec::new_in(alloc), String::from_str_in(version, alloc))
        }
        Sysroot::LinuxHost => {
            let linux = resolve_linux_sysroot(sdk, link, host, alloc)?;
            (
                linux.sdk,
                linux.sdk_extra,
                linux.sdk_lib,
                linux.sdk_gcc_lib,
                linux.sdk_dynamic_linker,
                linux.sdk_rpaths,
                linux.sdk_extra_reads,
                linux.sdk_version,
            )
        }
        Sysroot::Pinned { sha256 } => {
            let sdk = resolved(sdk, |path, error| NativeSettingError::NoSdk { path, error }, alloc)?;
            let meta = stat_meta(sdk.as_str()).map_err(|error| NativeSettingError::NoSdk {
                path: String::from_str_in(sdk.as_str(), alloc),
                error,
            })?;
            if !meta.is_dir() {
                return Err(NativeSettingError::NoSdk {
                    path: sdk,
                    error: io::Error::new(io::ErrorKind::NotADirectory, "pinned sysroot path is not a directory"),
                });
            }
            let version = blaze_hex::encode_in(&sha256, alloc);
            (sdk, None, None, None, None, Vec::new_in(alloc), Vec::new_in(alloc), version)
        }
    };

    finish_native_setting(
        shelf,
        sysroot,
        sdk,
        sdk_extra,
        sdk_lib,
        sdk_gcc_lib,
        sdk_dynamic_linker,
        sdk_rpaths,
        sdk_extra_reads,
        sdk_version,
        work,
        alloc,
    )
}
