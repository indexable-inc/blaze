//! A build script's run: its `wasm32-wasip1` module (`_start`, built with the process shim
//! `guest/script_process.rs`) in a fresh Wasmtime instance over the [`ScriptSandbox`], within
//! fuel and memory limits (docs/v2/plan/design/build-scripts.md).
//!
//! - The run's base is [`blaze_build_script::key::base`]: the module's SHA-256, the whole
//!   environment, the answers it could be given, the C mode and the limits; it seeds a spawn's
//!   clock and randomness. Its reads are what the script read of its workspace (`file:`, `dir:`,
//!   `stat:` subjects, valued by [`crate::script_sandbox::answer_now`]).
//! - The answer is [`Outputs`]: the instructions, the files of `OUT_DIR` and the C requests
//!   deferred. A failed run gives a [`ScriptError`] naming the package.
//! - Nothing is kept here: the only cache of a run is the command's `Script` task record
//!   (decision D115, docs/v2/plan/design/drive.md), whose read list the
//!   task makes from [`ScriptRun::reads`].
//!
//! The compiled-for-host module is `<store>/build-script/compiled/<key>/code`, verified by its
//! sibling seal `<store>/build-script/compiled/<key>/code.seal` (mirroring `host.rs` Trust rules).

use core::hash::{Hash as _, Hasher as _};
use std::{
    fs::{self, File},
    io::{ErrorKind, Read as _},
    os::unix::fs::MetadataExt as _,
    path::{Path, PathBuf},
    sync::Arc,
};

use blaze_build_script::{
    Env, Outputs,
    instr::{OutputError, OutputLimits},
    key::{self, KeyInputs, RunnerKey},
    outputs::{FileError, FileLimits},
    probe::Table,
};
use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_wasi::{Answer, Errno, Stop, W32, W64, Width};
use bstd::sync::PublishOnce;
use wasmtime::{
    Caller, Config, Engine, InstancePre, Linker, Memory, Module, OperatorCost, OptLevel,
    RegallocAlgorithm, ResourceLimiter, Store as WasmStore, Trap, TypedFunc, WasmBacktraceDetails,
};

use crate::{
    host::{MAX_WASM_STACK, fuel_cost},
    module::sha256_hex,
    script_sandbox::{Read, Refusal, Script, ScriptSandbox},
};

/// The import module of the 32-bit process shim's calls.
const IMPORTS: &str = "blaze_build_script";

/// The import module of the 64-bit (`memory64`) process shim's calls.
const IMPORTS_64: &str = "blaze_build_script_64";

/// 32-bit WASI's module, for the calls `blaze_wasi` leaves out (the writes `OUT_DIR` takes).
const WASI: &str = <W32 as Width>::MODULE;

/// 64-bit (`memory64`) WASI's module, for the calls `blaze_wasi` leaves out.
const WASI_64: &str = <W64 as Width>::MODULE;

/// The most elements a module's tables may hold.
const TABLE_MAX: usize = 1 << 20;

/// Which limit stopped a script.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScriptLimit {
    Fuel,
    Memory,
    OutDir,
    Output,
}

/// Why a script gave no record.
#[derive(Debug)]
pub enum ScriptWhy {
    /// It ran past a limit.
    Limit(ScriptLimit, String),
    /// It did what the sandbox refuses: a path out, a spawn blaze does not answer, a wait.
    Refused(Refusal),
    /// It exited with a code other than 0: the last of its standard error.
    Exit { code: u32, stderr: String },
    /// It trapped (a panic is an abort under `panic=abort`): the last of its standard error.
    Trapped { why: String, stderr: String },
    /// It failed (an exit other than 0, or a trap) after asking a native tool `check` defers
    /// (a C compiler, `perl`, `configure`, `pkg-config`: D53), which answered with nothing: it
    /// cannot produce outputs in check mode. `request` is the last such spawn, its argv joined
    /// by spaces; `failure` the exit code or the trap; `stderr` the end of its standard error.
    NeedsDeferred { request: String, failure: String, stderr: String },
    /// Its output is not instructions within the limits.
    Output(OutputError),
    /// A file of `OUT_DIR` the record does not take.
    File { name: String, error: FileError },
    /// The module does not load or link.
    Load(String),
    /// The compiled-module store directory can be written by group or others, or has another
    /// owner than its parent compiled store: no compiled code is read from it or written to it.
    OpenStore { dir: PathBuf, mode: u32 },
}

/// A [`ScriptWhy`] with the package it is about.
#[derive(Debug)]
pub struct ScriptError {
    /// `name version`.
    pub package: String,
    pub why: ScriptWhy,
}

impl std::fmt::Display for ScriptError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let package = &self.package;
        match &self.why {
            ScriptWhy::Limit(limit, why) => write!(f, "the build script of {package} ran past its {limit:?} limit: {why}"),
            ScriptWhy::Refused(refusal) => write!(f, "the build script of {package} was stopped: {refusal:?}"),
            ScriptWhy::Exit { code, stderr } => write!(f, "the build script of {package} exited with code {code}; its standard error ends:\n{stderr}"),
            ScriptWhy::Trapped { why, stderr } => write!(f, "the build script of {package} trapped: {why}; its standard error ends:\n{stderr}"),
            ScriptWhy::NeedsDeferred { request, failure, stderr } => write!(
                f,
                "the build script of {package} cannot produce outputs in check mode: after `{request}`, a native tool check defers (D53) whose answer or files it may need, it {failure}; its standard error ends:\n{stderr}"
            ),
            ScriptWhy::Output(error) => write!(f, "the build script of {package} printed what blaze does not take: {error:?}"),
            ScriptWhy::File { name, error } => write!(f, "the build script of {package} left OUT_DIR/{name}, which the record does not take: {error:?}"),
            ScriptWhy::Load(why) => write!(f, "the build script of {package} does not load: {why}"),
            ScriptWhy::OpenStore { dir, mode } => write!(
                f,
                "the build script of {package} refused {}: mode {mode:o} lets group or others write it (or owner mismatch), so no compiled module is read from it or kept in it",
                dir.display()
            ),
        }
    }
}

impl std::error::Error for ScriptError {}

/// Why the runtime could not be made.
#[derive(Debug)]
pub enum RuntimeError {
    /// Wasmtime made no engine of the configuration.
    Engine(wasmtime::Error),
    /// The host's calls did not link.
    Link(wasmtime::Error),
}

impl std::fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RuntimeError::Engine(error) => write!(f, "Wasmtime could not make the build-script engine: {error:#}"),
            RuntimeError::Link(error) => write!(f, "the build-script host's calls could not be linked: {error:#}"),
        }
    }
}

impl std::error::Error for RuntimeError {}

/// Upper bound on in-process cached `InstancePre` entries per [`ScriptRuntime`] (Rule 18).
const MAX_LOADED_CACHE: usize = 64;

/// Upper bound on a `code.seal` file read from disk (Rule 18).
const MAX_SEAL_LEN: usize = 4096;

/// Same upper bound as `u64` for open-fd metadata comparisons without casts.
const MAX_SEAL_BYTES: u64 = 4096;

/// Shared handle to a compiled and pre-instantiated build-script module.
type SharedPre = Arc<InstancePre<ScriptHost>>;

/// Lock-free, fixed-capacity in-process cache of compiled/instantiated build-script modules keyed
/// by wasm SHA-256 (D179 published shape), avoiding repeated disk deserialization and linker
/// instantiation within one command with zero locks and zero heap allocations.
struct LoadedCache {
    slots: [PublishOnce<([u8; 32], SharedPre)>; MAX_LOADED_CACHE],
}

impl LoadedCache {
    fn new() -> Self {
        Self { slots: [const { PublishOnce::new() }; MAX_LOADED_CACHE] }
    }

    fn get(&self, sha256: &[u8; 32]) -> Option<SharedPre> {
        for slot in &self.slots {
            if let Some((key, pre)) = slot.get()
                && key == sha256
            {
                return Some(SharedPre::clone(pre));
            }
        }
        None
    }

    fn insert_or_get(&self, sha256: [u8; 32], pre: SharedPre) -> SharedPre {
        let mut pending = (sha256, SharedPre::clone(&pre));
        for slot in &self.slots {
            if let Some((key, existing)) = slot.get() {
                if *key == sha256 {
                    return SharedPre::clone(existing);
                }
                continue;
            }
            match slot.set(pending) {
                Ok(()) => return pre,
                Err(returned) => {
                    if let Some((key, existing)) = slot.get()
                        && *key == sha256
                    {
                        return SharedPre::clone(existing);
                    }
                    pending = returned;
                }
            }
        }
        pre
    }
}

/// The engine and linker build scripts run in, and the store their compiled modules are kept in.
pub struct ScriptRuntime {
    engine: Engine,
    linker: Linker<ScriptHost>,
    code_id: String,
    store: PathBuf,
    loaded: LoadedCache,
}

/// A script's module compiled for this host.
pub struct LoadedScript {
    pre: SharedPre,
    /// The SHA-256 of the module's bytes, which the run's key holds.
    pub sha256: [u8; 32],
    /// Whether this load compiled it.
    pub compiled: bool,
}

/// What one run gave.
pub struct ScriptRun<'a> {
    pub outputs: Outputs<'a>,
    /// The run's base key.
    pub base: ContentId,
    /// What it read.
    pub reads: Vec<Read>,
    pub fuel: u64,
    pub peak_memory: usize,
    pub spawns: u32,
}

/// A store's data: one run's sandbox.
pub struct ScriptHost {
    sandbox: ScriptSandbox,
    memory: Option<Memory>,
    limiter: Limiter,
    stop: Option<Stop>,
}

struct Limiter {
    memory: usize,
    peak: usize,
    over: bool,
}

impl ResourceLimiter for Limiter {
    fn memory_growing(&mut self, _current: usize, desired: usize, _maximum: Option<usize>) -> wasmtime::Result<bool> {
        if desired > self.memory {
            self.over = true;
            return Ok(false);
        }
        self.peak = self.peak.max(desired);
        Ok(true)
    }

    fn table_growing(&mut self, _current: usize, desired: usize, _maximum: Option<usize>) -> wasmtime::Result<bool> {
        Ok(desired <= TABLE_MAX)
    }
}

/// Runs `f` on the module's memory and the run's host; a [`Stop`] it returns is kept and ends
/// the instance.
fn with<R>(caller: &mut Caller<'_, ScriptHost>, f: impl FnOnce(&mut [u8], &mut ScriptHost) -> Result<R, Stop>) -> wasmtime::Result<R> {
    let Some(memory) = caller.data().memory else {
        return Err(wasmtime::Error::msg("the script called the host before its memory was found"));
    };
    let (mem, host) = memory.data_and_store_mut(caller);
    match f(mem, host) {
        Ok(it) => Ok(it),
        Err(stop) => {
            host.stop.get_or_insert(stop);
            Err(wasmtime::Error::msg("a call of the host stopped the build script"))
        }
    }
}

impl blaze_wasi::Embed for ScriptHost {
    fn with<R>(
        caller: &mut Caller<'_, ScriptHost>,
        f: impl FnOnce(&mut [u8], &mut dyn blaze_wasi::System) -> Result<R, Stop>, // dyn: `blaze_wasi`'s calls, shared by every embedder
    ) -> wasmtime::Result<R> {
        with(caller, |mem, host| f(mem, &mut host.sandbox))
    }
}

/// The WASI errno of an answer with no value.
fn errno(answer: Answer<()>) -> Result<i32, Stop> {
    Ok(match answer? {
        Ok(()) => 0,
        Err(Errno(code)) => i32::from(code),
    })
}

/// Build-script shim and WASI write-side ABI parameterized by pointer width (`W32` or `W64`).
trait ScriptWidth: Width {
    const SHIM: &'static str;
    const WASI_MODULE: &'static str;
    fn len_out(len: usize) -> Self::Ptr;
}

impl ScriptWidth for W32 {
    const SHIM: &'static str = IMPORTS;
    const WASI_MODULE: &'static str = WASI;
    fn len_out(len: usize) -> u32 {
        len as u32
    }
}

impl ScriptWidth for W64 {
    const SHIM: &'static str = IMPORTS_64;
    const WASI_MODULE: &'static str = WASI_64;
    fn len_out(len: usize) -> u64 {
        len as u64
    }
}

fn imports<W: ScriptWidth>(l: &mut Linker<ScriptHost>) -> wasmtime::Result<()> {
    let shim = W::SHIM;
    let wasi = W::WASI_MODULE;
    // The shim's lookup before a spawn (guest/script_process.rs `Command::spawn`): 1 when the
    // machine has the program, 0 for the OS's `NotFound` (D192). A module built before the
    // shim asked does not import it, and the linker's unused definition is nothing to it.
    l.func_wrap(shim, "found", |mut c: Caller<'_, ScriptHost>, program: W::Ptr, len: W::Ptr| {
        with(&mut c, |mem, host| {
            let program = blaze_wasi::bytes(mem, program.into(), len.into())?;
            Ok(u32::from(host.sandbox.found(program)?))
        })
    })?;
    l.func_wrap(shim, "spawn", |mut c: Caller<'_, ScriptHost>, request: W::Ptr, len: W::Ptr| {
        with(&mut c, |mem, host| {
            let request = blaze_wasi::bytes(mem, request.into(), len.into())?;
            host.sandbox.spawn(request)?;
            Ok(W::len_out(host.sandbox.reply.len()))
        })
    })?;
    l.func_wrap(shim, "reply", |mut c: Caller<'_, ScriptHost>, into: W::Ptr| {
        with(&mut c, |mem, host| {
            blaze_wasi::put(mem, into.into(), &host.sandbox.reply)?;
            host.sandbox.reply.clear();
            Ok(())
        })
    })?;
    l.func_wrap(wasi, "path_create_directory", |mut c: Caller<'_, ScriptHost>, fd: u32, path: W::Ptr, len: W::Ptr| {
        with(&mut c, |mem, host| {
            let path = blaze_wasi::bytes(mem, path.into(), len.into())?;
            errno(host.sandbox.create_dir(fd, path))
        })
    })?;
    // `fd_sync` and `fd_datasync` (cc syncs the files it writes): a script's files are the
    // sandbox's memory, which no crash tears, so a sync of an open descriptor is done once it is
    // known to be one. Scripts only: a proc macro writes nothing and is refused these.
    for name in ["fd_sync", "fd_datasync"] {
        l.func_wrap(wasi, name, |mut c: Caller<'_, ScriptHost>, fd: u32| {
            with(&mut c, |_, host| errno(blaze_wasi::System::fd_filetype(&mut host.sandbox, fd).map(|it| it.map(|_| ()))))
        })?;
    }
    // `path_link` (std's `fs::hard_link`, which cc imports): `OUT_DIR` holds files, not links,
    // so the sandbox answers ENOTSUP, a WASI errno the script sees and handles as on a file
    // system without hard links (cc then copies).
    l.func_wrap(wasi, "path_link", |_: Caller<'_, ScriptHost>, _: u32, _: u32, _: W::Ptr, _: W::Ptr, _: u32, _: W::Ptr, _: W::Ptr| -> i32 {
        i32::from(Errno::NOTSUP.0)
    })?;
    for (name, dir) in [("path_unlink_file", false), ("path_remove_directory", true)] {
        l.func_wrap(wasi, name, move |mut c: Caller<'_, ScriptHost>, fd: u32, path: W::Ptr, len: W::Ptr| {
            with(&mut c, |mem, host| {
                let path = blaze_wasi::bytes(mem, path.into(), len.into())?;
                errno(host.sandbox.remove(fd, path, dir))
            })
        })?;
    }
    l.func_wrap(
        wasi,
        "path_rename",
        |mut c: Caller<'_, ScriptHost>, fd: u32, from: W::Ptr, from_len: W::Ptr, to_fd: u32, to: W::Ptr, to_len: W::Ptr| {
            with(&mut c, |mem, host| {
                let from = blaze_wasi::bytes(mem, from.into(), from_len.into())?;
                let to = blaze_wasi::bytes(mem, to.into(), to_len.into())?;
                errno(host.sandbox.rename(fd, from, to_fd, to))
            })
        },
    )?;
    l.func_wrap(wasi, "fd_filestat_set_size", |mut c: Caller<'_, ScriptHost>, fd: u32, size: u64| {
        with(&mut c, |_, host| errno(host.sandbox.set_size(fd, size)))
    })?;
    // For 64-bit `wasm64-blaze-wasip1` guests, `library/wasi_rt` issues filesystem mutations
    // through `blaze_seed` with absolute paths (root preopen fd = 3). Route them straight into
    // `ScriptSandbox`'s existing `OUT_DIR`-only policy.
    if W::WASI_MODULE == WASI_64 {
        const SEED: &str = "blaze_seed";
        const ROOT_FD: u32 = 3;
        l.func_wrap(SEED, "create_dir", |mut c: Caller<'_, ScriptHost>, path: u64, len: u64| {
            with(&mut c, |mem, host| {
                let path = blaze_wasi::bytes(mem, path, len)?;
                errno(host.sandbox.create_dir(ROOT_FD, path))
            })
        })?;
        l.func_wrap(SEED, "remove_dir", |mut c: Caller<'_, ScriptHost>, path: u64, len: u64| {
            with(&mut c, |mem, host| {
                let path = blaze_wasi::bytes(mem, path, len)?;
                errno(host.sandbox.remove(ROOT_FD, path, true))
            })
        })?;
        l.func_wrap(SEED, "unlink", |mut c: Caller<'_, ScriptHost>, path: u64, len: u64| {
            with(&mut c, |mem, host| {
                let path = blaze_wasi::bytes(mem, path, len)?;
                errno(host.sandbox.remove(ROOT_FD, path, false))
            })
        })?;
        l.func_wrap(
            SEED,
            "rename",
            |mut c: Caller<'_, ScriptHost>, from: u64, from_len: u64, to: u64, to_len: u64| {
                with(&mut c, |mem, host| {
                    let from = blaze_wasi::bytes(mem, from, from_len)?;
                    let to = blaze_wasi::bytes(mem, to, to_len)?;
                    errno(host.sandbox.rename(ROOT_FD, from, ROOT_FD, to))
                })
            },
        )?;
        l.func_wrap(SEED, "hard_link", |_: Caller<'_, ScriptHost>, _: u64, _: u64, _: u64, _: u64| -> i32 {
            i32::from(Errno::NOTSUP.0)
        })?;
        l.func_wrap(SEED, "symlink", |_: Caller<'_, ScriptHost>, _: u64, _: u64, _: u64, _: u64| -> i32 {
            i32::from(Errno::NOTSUP.0)
        })?;
        l.func_wrap(SEED, "set_times", |_: Caller<'_, ScriptHost>, _: u64, _: u64, _: u32, _: u64, _: u64| -> i32 {
            i32::from(Errno::NOTSUP.0)
        })?;
        l.func_wrap(SEED, "fd_set_times", |_: Caller<'_, ScriptHost>, _: u32, _: u64, _: u64| -> i32 {
            i32::from(Errno::NOTSUP.0)
        })?;
        l.func_wrap(SEED, "set_len", |mut c: Caller<'_, ScriptHost>, fd: u32, len: u64| {
            with(&mut c, |_, host| errno(host.sandbox.set_size(fd, len)))
        })?;
        l.func_wrap(SEED, "sync", |mut c: Caller<'_, ScriptHost>, fd: u32, _data_only: u32| {
            with(&mut c, |_, host| errno(blaze_wasi::System::fd_filetype(&mut host.sandbox, fd).map(|it| it.map(|_| ()))))
        })?;
    }
    Ok(())
}

/// Streams `Hash` bytes directly into SHA-256 without heap allocation.
#[derive(Default)]
struct Bytes(blaze_sha256::Sha256);

impl core::hash::Hasher for Bytes {
    fn finish(&self) -> u64 {
        let digest = self.0.finish();
        let mut word = [0; 8];
        word.copy_from_slice(&digest[..8]);
        u64::from_le_bytes(word)
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
}

/// Every compiler and sandbox setting passed to Wasmtime for build scripts.
/// Both [`ScriptSettings::config`] and [`ScriptSettings::hash_into`] read from this single
/// definition so `.cwasm` cache keys cover every engine input (Rule 21, Rule 30).
///
/// Algorithm / complexity (Rule 16): uses `OptLevel::None` (skips Cranelift e-graph/mid-end
/// optimization passes for fast one-shot compile latency) paired with
/// `RegallocAlgorithm::Backtracking` (Wasmtime's production register allocator). Live 18-core Mac
/// pure-cold ripgrep measurements showed `RegallocAlgorithm::SinglePass` (`fastalloc`) caused a
/// 4.15x total / 7.8x worst-script regression (`11x 216 s, most 75 s, 97,797,845 allocs` vs
/// `12x 52 s, most 9.6 s, 27,352,262 allocs` with `Backtracking`) due to spill/move blowup on
/// large unoptimized wasm64 modules.
pub(crate) struct ScriptSettings {
    pub(crate) opt_level: OptLevel,
    pub(crate) regalloc: RegallocAlgorithm,
    pub(crate) nan_canonicalization: bool,
    pub(crate) consume_fuel: bool,
    pub(crate) fuel_cost: fn() -> OperatorCost,
    pub(crate) max_wasm_stack: usize,
    pub(crate) async_stack_size: usize,
    pub(crate) wasm_backtrace_details: bool,
    pub(crate) wasm_memory64: bool,
}

impl ScriptSettings {
    pub(crate) fn standard() -> Self {
        Self {
            opt_level: OptLevel::None,
            regalloc: RegallocAlgorithm::Backtracking,
            nan_canonicalization: true,
            consume_fuel: true,
            fuel_cost,
            max_wasm_stack: MAX_WASM_STACK,
            async_stack_size: MAX_WASM_STACK,
            wasm_backtrace_details: false,
            wasm_memory64: true,
        }
    }

    pub(crate) fn config(&self) -> Config {
        let mut config = Config::new();
        config
            .cranelift_opt_level(self.opt_level)
            .cranelift_regalloc_algorithm(self.regalloc)
            // A NaN's bits are the same on every host, so a script that prints a float gives
            // the same output wherever it ran.
            .cranelift_nan_canonicalization(self.nan_canonicalization)
            .consume_fuel(self.consume_fuel)
            .operator_cost((self.fuel_cost)())
            .max_wasm_stack(self.max_wasm_stack)
            .async_stack_size(self.async_stack_size)
            .wasm_backtrace_details(if self.wasm_backtrace_details {
                WasmBacktraceDetails::Enable
            } else {
                WasmBacktraceDetails::Disable
            })
            .wasm_memory64(self.wasm_memory64);
        config
    }

    fn hash_into(&self, bytes: &mut Bytes) {
        let opt_tag: &[u8] = match self.opt_level {
            OptLevel::None => b"opt=none\n",
            OptLevel::Speed => b"opt=speed\n",
            OptLevel::SpeedAndSize => b"opt=speed_and_size\n",
            _ => b"opt=other\n",
        };
        let regalloc_tag: &[u8] = match self.regalloc {
            RegallocAlgorithm::SinglePass => b"regalloc=single_pass\n",
            RegallocAlgorithm::Backtracking => b"regalloc=backtracking\n",
            _ => b"regalloc=other\n",
        };
        bytes.write(opt_tag);
        bytes.write(regalloc_tag);
        self.nan_canonicalization.hash(bytes);
        self.consume_fuel.hash(bytes);
        (self.fuel_cost)().hash(bytes);
        u64::try_from(self.max_wasm_stack).unwrap_or(u64::MAX).hash(bytes);
        u64::try_from(self.async_stack_size).unwrap_or(u64::MAX).hash(bytes);
        self.wasm_backtrace_details.hash(bytes);
        self.wasm_memory64.hash(bytes);
    }

    pub(crate) fn code_id_bytes_with(&self, engine: &Engine) -> [u8; 32] {
        let mut bytes = Bytes::default();
        bytes.write(b"blaze build-script host 5\n");
        self.hash_into(&mut bytes);
        engine.precompile_compatibility_hash().hash(&mut bytes);
        bytes.write(std::env::consts::ARCH.as_bytes());
        bytes.write(std::env::consts::OS.as_bytes());
        bytes.0.finish()
    }
}

/// Fixed-capacity stack buffer for formatting a `code.seal` payload (~250 bytes max).
struct SealBuf {
    bytes: [u8; 512],
    len: usize,
}

impl SealBuf {
    fn new() -> Self {
        Self { bytes: [0; 512], len: 0 }
    }

    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl core::fmt::Write for SealBuf {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let src = s.as_bytes();
        let end = self.len.checked_add(src.len()).ok_or(core::fmt::Error)?;
        if end > self.bytes.len() {
            return Err(core::fmt::Error);
        }
        self.bytes[self.len..end].copy_from_slice(src);
        self.len = end;
        Ok(())
    }
}

/// Formats the seal of a compiled build-script record into `out`: its byte size on the first line,
/// then the key's parts. Written atomically only after `code` is atomically renamed into place
/// (rule 74).
fn write_script_seal(out: &mut impl core::fmt::Write, key: &str, wasm_sha256: &str, code_id: &str, len: u64) {
    let _ = write!(out, "size {len}\ncode-key {key}\nwasm-sha256 {wasm_sha256}\ncode-id {code_id}\n");
}

/// Verifies that `dir` is not writable by group or others (`mode & 0o022 == 0`), returning its
/// owner uid, or a typed `ScriptWhy::OpenStore` refusal (Rule 9 / Trust).
fn private_dir(package: &str, dir: &Path) -> Result<u32, ScriptError> {
    let meta = fs::metadata(dir).map_err(|error| ScriptError {
        package: package.to_owned(),
        why: ScriptWhy::Load(format!("{}: {error}", dir.display())),
    })?;
    if meta.mode() & 0o022 != 0 {
        return Err(ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::OpenStore { dir: dir.to_owned(), mode: meta.mode() & 0o7777 },
        });
    }
    Ok(meta.uid())
}

impl ScriptRuntime {
    /// The runtime keeping compiled modules under `store` (`build-script/compiled`).
    pub fn new(store: &Path) -> Result<ScriptRuntime, RuntimeError> {
        let settings = ScriptSettings::standard();
        let engine = Engine::new(&settings.config()).map_err(RuntimeError::Engine)?;
        let code_id = crate::module::hex(&settings.code_id_bytes_with(&engine));
        let mut linker = Linker::new(&engine);
        imports::<W32>(&mut linker).map_err(RuntimeError::Link)?;
        imports::<W64>(&mut linker).map_err(RuntimeError::Link)?;
        blaze_wasi::link::<W32, ScriptHost>(&mut linker).map_err(RuntimeError::Link)?;
        blaze_wasi::link::<W64, ScriptHost>(&mut linker).map_err(RuntimeError::Link)?;
        Ok(ScriptRuntime {
            engine,
            linker,
            code_id,
            store: store.to_owned(),
            loaded: LoadedCache::new(),
        })
    }

    /// Host/compiler identity hashed into every compiled build-script record key.
    pub fn code_id(&self) -> &str {
        &self.code_id
    }

    /// Compiled record directory key for `wasm` under this runtime's [`Self::code_id`].
    #[cfg(test)]
    pub fn code_key(&self, wasm: &[u8]) -> String {
        sha256_hex(format!("{}\n{}\n", sha256_hex(wasm), self.code_id).as_bytes())
    }

    /// Opens `<dir>/code` once and verifies its open-fd `fstat` (regular file, `mode & 0o022 == 0`,
    /// `uid == owner`, exact size) against `<dir>/code.seal` (also verified via open-fd `fstat`
    /// and exact `(key, wasm_sha256, code_id, len)` match). Returns `Ok(None)` when missing,
    /// unsealed, or rejected (removing corrupt/mismatched files so the caller recompiles cleanly).
    fn open_sealed(
        &self,
        package: &str,
        key: &str,
        wasm_hex: &str,
        path: &Path,
        seal_path: &Path,
        owner: u32,
    ) -> Result<Option<File>, ScriptError> {
        let io = |at: &Path, error: std::io::Error| ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::Load(format!("{}: {error}", at.display())),
        };
        let seal_file = match File::open(seal_path) {
            Ok(file) => Some(file),
            Err(error) if error.kind() == ErrorKind::NotFound => None,
            Err(error) => return Err(io(seal_path, error)),
        };
        let code_file = match File::open(path) {
            Ok(file) => Some(file),
            Err(error) if error.kind() == ErrorKind::NotFound => None,
            Err(error) => return Err(io(path, error)),
        };
        let unsealed = match (seal_file, code_file) {
            (None, None) => return Ok(None),
            // Unsealed: leave `code` in place in case a concurrent writer is between its two
            // atomic renames; the caller compiles and atomically replaces both.
            (None, Some(_)) => true,
            (Some(_), None) => false,
            (Some(mut seal_file), Some(code_file)) => {
                // Verify mode, owner, regular-file kind, and size on the open descriptors
                // themselves (no TOCTOU window before `Module::deserialize_open_file`).
                let record = code_file.metadata().map_err(|e| io(path, e))?;
                let sealed = seal_file.metadata().map_err(|e| io(seal_path, e))?;
                let trust_ok = [&record, &sealed]
                    .into_iter()
                    .all(|meta| meta.is_file() && meta.mode() & 0o022 == 0 && meta.uid() == owner);
                if trust_ok && sealed.len() <= MAX_SEAL_BYTES {
                    let mut held_bytes = [0u8; MAX_SEAL_LEN + 1];
                    let mut read_len = 0;
                    while read_len < held_bytes.len() {
                        match seal_file.read(&mut held_bytes[read_len..]) {
                            Ok(0) => break,
                            Ok(n) => read_len += n,
                            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                            Err(e) => return Err(io(seal_path, e)),
                        }
                    }
                    if read_len <= MAX_SEAL_LEN {
                        let mut expected = SealBuf::new();
                        write_script_seal(&mut expected, key, wasm_hex, &self.code_id, record.len());
                        if &held_bytes[..read_len] == expected.as_bytes() {
                            return Ok(Some(code_file));
                        }
                    }
                }
                false
            }
        };
        if !unsealed {
            for at in [path, seal_path] {
                match fs::remove_file(at) {
                    Err(error) if error.kind() != ErrorKind::NotFound => return Err(io(at, error)),
                    _ => {}
                }
            }
        }
        Ok(None)
    }

    /// `wasm`, the module of `package`'s script, compiled for this host: from the bounded
    /// in-process cache, its verified sealed compiled record, or compiled and written atomically.
    #[allow(unsafe_code)]
    pub fn load(&self, package: &str, wasm: &[u8]) -> Result<LoadedScript, ScriptError> {
        let failed = |why: String| ScriptError { package: package.to_owned(), why: ScriptWhy::Load(why) };
        let sha256 = blaze_sha256::digest(wasm);
        if let Some(pre) = self.loaded.get(&sha256) {
            return Ok(LoadedScript { pre, sha256, compiled: false });
        }
        let wasm_hex = sha256_hex(wasm);
        let key = sha256_hex(format!("{wasm_hex}\n{}\n", self.code_id).as_bytes());
        let compiled_root = self.store.join("build-script/compiled");
        let dir = compiled_root.join(&key);
        let io = |path: &Path, error: std::io::Error| failed(format!("{}: {error}", path.display()));
        fs::create_dir_all(&compiled_root).map_err(|e| io(&compiled_root, e))?;
        let root_owner = private_dir(package, &compiled_root)?;
        fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
        let dir_owner = private_dir(package, &dir)?;
        if dir_owner != root_owner {
            let mode = fs::metadata(&dir).map(|m| m.mode() & 0o7777).unwrap_or(0);
            return Err(ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir, mode },
            });
        }
        let path = dir.join("code");
        let seal_path = dir.join("code.seal");
        let (compiled, compiled_now) = match self.open_sealed(package, &key, &wasm_hex, &path, &seal_path, root_owner)? {
            Some(file) => {
                let _span = tracing::info_span!("script: wasmtime deserialize", package = %package).entered();
                // SAFETY: `Module::deserialize_open_file` maps `file` and executes its bytes as
                // native machine code. Trust invariants verified before this call:
                // 1. Both `<store>/build-script/compiled` and `<key>` are verified non-group/world-
                //    writable (`mode & 0o022 == 0`) and share the same owner uid (`root_owner`).
                // 2. `file` was opened once and verified via `fstat` (`file.metadata()`) on that
                //    open descriptor: regular file, `mode & 0o022 == 0`, `uid == root_owner`, and
                //    exact byte length matching `code.seal`.
                // 3. `code.seal` was opened once, verified via `fstat` (`is_file`, `mode & 0o022 == 0`,
                //    `uid == root_owner`, bounded length), and matches `(key, wasm_sha256, code_id, len)`
                //    where `code_id` hashes every `ScriptSettings` field, Wasmtime's
                //    `precompile_compatibility_hash`, `ARCH`, and `OS`.
                // 4. Writers publish `code` then `code.seal` via atomic temp+rename (`write_unsynced`),
                //    never mutating `code` in place, so this open inode's bytes cannot change.
                let module = unsafe { Module::deserialize_open_file(&self.engine, file) };
                (module.map_err(|e| failed(format!("its compiled record {} does not load: {e:#}", path.display())))?, false)
            }
            None => {
                let _span = tracing::info_span!("script: wasmtime compile", package = %package).entered();
                let compiled = Module::new(&self.engine, wasm).map_err(|e| failed(format!("{e:#}")))?;
                let code = compiled.serialize().map_err(|e| failed(format!("{e:#}")))?;
                let len = u64::try_from(code.len()).unwrap_or(u64::MAX);
                // Write `code` via unique temp+rename first, then `code.seal` via unique temp+rename:
                // two threads loading the same module side-by-side never collide on one temp name,
                // and `code.seal` never names incomplete `code` bytes.
                blaze_core::fs::write_unsynced(&path, &code).map_err(|e| io(&path, e))?;
                let mut seal = SealBuf::new();
                write_script_seal(&mut seal, &key, &wasm_hex, &self.code_id, len);
                blaze_core::fs::write_unsynced(&seal_path, seal.as_bytes()).map_err(|e| io(&seal_path, e))?;
                (compiled, true)
            }
        };
        let pre = SharedPre::new(self.linker.instantiate_pre(&compiled).map_err(|e| failed(format!("{e:#}")))?);
        let pre = self.loaded.insert_or_get(sha256, pre);
        Ok(LoadedScript { pre, sha256, compiled: compiled_now })
    }

    /// The record's base key of `script` run by `loaded` with `env`.
    pub fn base(&self, loaded: &LoadedScript, script: &Script, env: &Env<'_>) -> ContentId {
        // This runner is the wasm one: a native script never reaches it (D65).
        let inputs = KeyInputs {
            module: loaded.sha256,
            env,
            // The checker's identity when it answers the probes (script_probes.rs), else the
            // pinned table's: what the run's probe answers are a function of (rule 21).
            answers: match &script.probes {
                Some(probes) => probes.id().0,
                None => Table { rows: &script.table }.id(),
            },
            c_mode: script.c_mode,
            limits: script.limits,
            runner: RunnerKey::Wasm,
        };
        let mut scratch = blaze_own::Vec::new_in(Alloc::global());
        // Brief S1: the `links` dependencies' files the sandbox serves are not text of this
        // script; their content is in the key (`DepViews::key`: the base itself with none).
        script.deps.key(key::base(&inputs, &mut scratch))
    }

    /// `script` run by `loaded`: its outputs and reads. `env` is the environment `script.env`
    /// was made from. Nothing is looked up or kept (the `Script` task's record is the cache).
    pub fn run<'a>(&self, loaded: &LoadedScript, script: Arc<Script>, env: &Env<'_>, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        let base = self.base(loaded, &script, env);
        self.fresh(loaded, script, base, alloc)
    }

    /// `script` run by `loaded` under `base`: its outputs and reads.
    pub(crate) fn fresh<'a>(&self, loaded: &LoadedScript, script: Arc<Script>, base: ContentId, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        // A spawn's clock and randomness are seeded by the run's base key (W2): the copy is
        // made only when the caller's `Script` does not hold it yet.
        let mut script = script;
        if script.step != base {
            Arc::make_mut(&mut script).step = base;
        }
        let package = script.package.clone();
        let named = |why: ScriptWhy| ScriptError { package: package.clone(), why };
        let limits = script.limits;
        let out_dir = script.out_dir().to_owned();
        let host = ScriptHost {
            sandbox: ScriptSandbox::new(Arc::clone(&script)),
            memory: None,
            limiter: Limiter { memory: usize::try_from(limits.memory).unwrap_or(usize::MAX), peak: 0, over: false },
            stop: None,
        };
        let mut store = WasmStore::new(&self.engine, host);
        store.limiter(|host| &mut host.limiter);
        store.set_fuel(limits.fuel).map_err(|e| named(ScriptWhy::Load(format!("{e:#}"))))?;
        let ran = {
            let _span = tracing::info_span!("script: wasmtime exec _start", package = %package).entered();
            start(&mut store, loaded)
        };
        let fuel = limits.fuel.saturating_sub(store.get_fuel().unwrap_or(0));
        let mut host = store.into_data();
        if let Err(error) = ran {
            stopped_by(&mut host, &error, fuel >= limits.fuel).map_err(named)?;
        }
        let sandbox = &host.sandbox;
        let output_limits = OutputLimits { line: limits.line as usize, output: limits.output as usize };
        let mut outputs = Outputs::read(&sandbox.stdout, &out_dir, output_limits, alloc).map_err(|e| named(ScriptWhy::Output(e)))?;
        let file_limits = FileLimits { bytes: limits.out_dir_bytes, files: limits.out_dir_files as usize };
        for (name, bytes) in sandbox.out_files() {
            outputs.add_file(name, bytes, file_limits, alloc).map_err(|error| named(ScriptWhy::File { name: name.to_owned(), error }))?;
        }
        c_inputs(sandbox, &mut outputs, alloc);
        let reads = std::mem::take(&mut host.sandbox.reads);
        Ok(ScriptRun { outputs, base, reads, fuel, peak_memory: host.limiter.peak, spawns: host.sandbox.spawns })
    }
}

/// The sandbox's deferred requests and the `OUT_DIR` states they saw, into `outputs`, after
/// its files (blaze-build-script outputs.rs, THE C INPUTS): a state's file whose bytes are the
/// record's own file of that name is [`Snap::Final`], any other held once by digest.
pub(crate) fn c_inputs<'a>(sandbox: &ScriptSandbox, outputs: &mut Outputs<'a>, alloc: Alloc<'a>) {
    use blaze_build_script::outputs::{CRequest, CState, CTree, Snap, snap_digest};
    for (argv, state) in &sandbox.c_requests {
        outputs.c_requests.push(CRequest { argv: blaze_own::String::from_str_in(argv, alloc), state: *state });
    }
    // Each process tree's folder and environment, by ascending request (outputs.rs `CTree`).
    for (request, cwd, env) in &sandbox.c_trees {
        let mut owned = blaze_own::Vec::with_capacity_in(env.len(), alloc);
        for (name, value) in env {
            owned.push((blaze_own::String::from_str_in(name, alloc), blaze_own::String::from_str_in(value, alloc)));
        }
        outputs.c_trees.push(CTree { request: *request, cwd: blaze_own::String::from_str_in(cwd, alloc), env: owned });
    }
    // Each final file's digest, taken once and only for a name a state holds.
    let mut finals: std::collections::BTreeMap<&str, Option<[u8; 32]>> = std::collections::BTreeMap::new();
    for state in &sandbox.c_states {
        let mut entries = blaze_own::Vec::with_capacity_in(state.len(), alloc);
        for (name, digest) in state {
            let snap = match digest {
                None => Snap::Folder,
                Some(digest) => {
                    let last = *finals.entry(name.as_str()).or_insert_with(|| outputs.file(name).map(snap_digest));
                    if last == Some(*digest) {
                        Snap::Final
                    } else {
                        let bytes = sandbox.c_held.get(digest).expect("c_inputs: snap_out holds every digest a state names");
                        outputs.hold_c_bytes(*digest, bytes, alloc);
                        Snap::Held(*digest)
                    }
                }
            };
            entries.push((blaze_own::String::from_str_in(name, alloc), snap));
        }
        outputs.c_states.push(CState { entries });
    }
}

/// Instantiates the module and runs `_start`.
fn start(store: &mut WasmStore<ScriptHost>, loaded: &LoadedScript) -> wasmtime::Result<()> {
    let instance = loaded.pre.instantiate(&mut *store)?;
    let Some(memory) = instance.get_memory(&mut *store, "memory") else {
        return Err(wasmtime::Error::msg("the module exports no memory"));
    };
    store.data_mut().memory = Some(memory);
    let start: TypedFunc<(), ()> = instance.get_typed_func(&mut *store, "_start")?;
    start.call(&mut *store, ())
}

/// Why an instance that ended in `error` gave no record; `Ok` for `proc_exit(0)`.
fn stopped_by(host: &mut ScriptHost, error: &wasmtime::Error, out_of_fuel: bool) -> Result<(), ScriptWhy> {
    let stderr = || String::from_utf8_lossy(&host.sandbox.stderr).into_owned();
    if let Some(refusal) = host.sandbox.refused.take() {
        let why = host.stop.take().map_or_else(String::new, |it| it.0);
        return Err(match refusal {
            Refusal::OutDir(_) => ScriptWhy::Limit(ScriptLimit::OutDir, why),
            Refusal::Output(_) => ScriptWhy::Limit(ScriptLimit::Output, why),
            refusal => ScriptWhy::Refused(refusal),
        });
    }
    let deferred = |failure: String| {
        host.sandbox.c_requests.last().map(|(request, _)| ScriptWhy::NeedsDeferred { request: request.replace('\0', " "), failure, stderr: stderr() })
    };
    match host.sandbox.exit {
        Some(0) => return Ok(()),
        Some(code) => return Err(deferred(format!("exited with code {code}")).unwrap_or_else(|| ScriptWhy::Exit { code, stderr: stderr() })),
        None => {}
    }
    let trap = error.downcast_ref::<Trap>().copied();
    if trap == Some(Trap::OutOfFuel) || out_of_fuel {
        let err_tail = stderr();
        let why = if err_tail.is_empty() {
            format!("ran out of fuel: it may loop forever ({error:#})")
        } else {
            format!("ran out of fuel: it may loop forever ({error:#}); its standard error ends:\n{err_tail}")
        };
        return Err(ScriptWhy::Limit(ScriptLimit::Fuel, why));
    }
    if host.limiter.over {
        return Err(ScriptWhy::Limit(ScriptLimit::Memory, format!("asked for more than {} bytes of memory: {error:#}", host.limiter.memory)));
    }
    let why = host.stop.take().map_or_else(|| format!("{error:#}"), |stop| stop.0);
    Err(deferred(format!("trapped: {why}")).unwrap_or_else(|| ScriptWhy::Trapped { why, stderr: stderr() }))
}
