#![blaze::host_glue]
//! Direct in-process native ARM64/host proc-macro execution: `blaze-sys` `dlopen` + `dlsym`
//! once per module key, invoking `blaze_proc_macro_expand` directly on the calling worker thread
//! with [`BlazePmHostCallbacks`] (~2 ns call overhead, zero Wasmtime, zero Cranelift, zero child
//! process).
//!
//! Each call encodes the [`ProcCall`] input through [`Server::new`], builds a stack-local
//! [`CallContext`] holding `&mut Server`, `&mut Sandbox`, reply/output buffers and the six
//! `extern "C"` trampolines (each wrapped in `std::panic::catch_unwind`), invokes the loaded
//! module's `blaze_proc_macro_expand`, and decodes the output buffer through [`Server::outcome`]
//! and [`Server::produce`].
//!
//! # Trust
//!
//! A native proc-macro shared library executes machine code inside this process. Before calling
//! `dlopen`, [`Runtime::load`] verifies:
//! - the module directory and shared library file are not writable by group or others
//!   (`mode & 0o022 == 0`) and share the directory's owner uid;
//! - the shared library file is a regular file whose SHA-256 equals `module.wasm_sha256`;
//! - both `blaze_proc_macro_expand` and `module.decls` resolve via `dlsym`.
//!
//! One runtime, two workers asking for one module at once: one loads it, the other waits on the
//! module's slot with a deadline ([`LOAD_DEADLINE`]) and a tracing span naming the module; past
//! it the wait is [`RuntimeError::Wait`].

#[cfg(unix)]
use std::os::unix::{ffi::OsStrExt as _, fs::MetadataExt as _};
#[cfg(windows)]
use std::os::windows::ffi::OsStrExt as _;
use std::{
    ffi::{CStr, CString, c_void},
    fs,
    hash::{Hash as _, Hasher as _},
    io::{self, Read as _},
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use blaze_expand::{Edition, HostAsk, HostError, HostWhy, ProcCall, ProcLimit, Produced, ReadAnswer, ReadKind, Reads};
use blaze_build_script::guarded::GuardedVec;
use blaze_own::Alloc;
use bstd::sync::PublishOnce;

use crate::{
    guarded::{Scratch, shared_guard},
    confined_worker::{ConfinedWorkerPool, MAX_PAYLOAD_BYTES, WORKER_EXPAND_DEADLINE},
    hook::AtomicList,
    module::{Exported, ModuleRecord, SAFETY_MARKER_FILE, sha256_hex},
    package_env::EnvRefused,
    parts::{Clock, Part, Parts},
    sandbox::{Package, Sandbox},
    server::{Outcome, ProduceError, Server, ServerError, ServerLimits, Tracked},
    vfs::{Errno, Stop},
};

pub use crate::{
    confined_worker::{SandboxError, is_worker_invocation, maybe_run_worker_and_exit, run_worker_main},
    module::ProcMacroExecTier,
};

/// Stack budget used for worker threads that load/expand proc macros.
pub const MAX_WASM_STACK: usize = 4 << 20;

/// C-ABI frame exchange callback for an in-process `VerifiedSafe` proc macro linked against
/// `blaze-comptime-sys` (exact match for `blaze_comptime_sys::c_export::InprocFrameFn`).
pub type ComptimeFrameFn = unsafe extern "C" fn(
    ctx: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> core::ffi::c_int;

/// Shared `#[repr(C)]` host callback ABI passed to a native proc-macro shared library's
/// `blaze_proc_macro_expand` entry point (shared with `blaze-cli/src/native_module_compile.rs`).
///
/// # Safety
/// Callbacks run serially on the expanding thread with the original exclusive `ctx`.
/// Each nonempty input must be initialized, immutable and contained in one live allocation
/// for the call. Writable buffers must be disjoint from inputs and host storage. Supply
/// the advertised capacity, or for `reply` the size returned by the preceding `dispatch`.
/// Frame out-pointers must be aligned, writable and distinct. Copy the returned frame
/// before calling back again or returning from the expansion.
#[repr(C)]
pub struct BlazePmHostCallbacks {
    pub ctx: *mut u8,
    pub dispatch: unsafe extern "C" fn(ctx: *mut u8, request: *const u8, len: usize) -> usize,
    pub reply: unsafe extern "C" fn(ctx: *mut u8, into: *mut u8),
    pub output: unsafe extern "C" fn(ctx: *mut u8, bytes: *const u8, len: usize),
    pub env_var: unsafe extern "C" fn(ctx: *mut u8, name: *const u8, len: usize, into: *mut u8, capacity: usize) -> isize,
    pub current_dir: unsafe extern "C" fn(ctx: *mut u8, into: *mut u8, capacity: usize) -> isize,
    /// Optional `blaze-comptime` wire frame exchange callback for `VerifiedSafe` in-process proc
    /// macros (appended at the end of the `#[repr(C)]` struct so existing 6-field shims stay
    /// binary-compatible).
    pub comptime_frame: Option<ComptimeFrameFn>,
}

/// Function pointer signature of the `blaze_proc_macro_expand` symbol exported by a compiled
/// native proc-macro shared library (`.dylib` on macOS, `.so` on Linux).
pub type NativeExpandFn = unsafe extern "C-unwind" fn(
    *const BlazePmHostCallbacks,
    *const c_void,
    u32,
    *const u8,
    usize,
) -> u32;
/// What one expansion may spend.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Logical step budget (retained for API compatibility; native execution runs directly).
    pub fuel: u64,
    /// Logical memory budget in bytes.
    pub memory: usize,
    /// The most bytes of output a macro may produce.
    pub output: usize,
    pub server: ServerLimits,
}

impl Limits {
    /// Standard limits for proc-macro expansion.
    pub const STANDARD: Limits = Limits { fuel: 1 << 34, memory: 1 << 30, output: 1 << 28, server: ServerLimits::STANDARD };
}

/// Why the runtime could not be made or a module loaded.
#[derive(Debug)]
pub enum RuntimeError {
    /// Runtime initialization refused its settings.
    Engine(String),
    /// Host symbol setup failed.
    Linker(String),
    /// The native shared library could not be opened via `dlopen` or lacked required symbols via `dlsym`.
    Compile { module: String, why: String },
    /// A concurrent loader already rendered the complete failure for this module.
    PreviousLoad(String),
    /// A file of the module record could not be read or inspected.
    Io { path: PathBuf, error: std::io::Error },
    /// The module's folder or shared library can be written by group or others (or has a
    /// mismatched owner): no native code is loaded from it.
    OpenStore { dir: PathBuf, mode: u32 },
    /// Another worker of this runtime was loading the module and did not finish by the
    /// deadline.
    Wait { module: String, waited: Duration },
    /// A worker thread of [`Runtime::load_all`] could not be started.
    Spawn(std::io::Error),
    /// The module's shared library could not be read or did not match its recorded SHA-256 digest.
    Wasm(crate::module::ModuleError),
    /// OS confinement for a [`ProcMacroExecTier::ConfinedWorker`] module could not be established
    /// (Rules 3 & 9: never silently falls back to unconfined in-process execution).
    Sandbox(SandboxError),
}

impl core::fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RuntimeError::Engine(why) => write!(f, "the proc-macro runtime could not initialize: {why}"),
            RuntimeError::Linker(why) => write!(f, "the proc-macro host's calls could not be prepared: {why}"),
            RuntimeError::Compile { module, why } => write!(f, "the native module of {module} does not load: {why}"),
            RuntimeError::PreviousLoad(message) => f.write_str(message),
            RuntimeError::Io { path, error } => write!(f, "{}: {error}", path.display()),
            RuntimeError::OpenStore { dir, mode } => {
                write!(f, "{}: mode {mode:o} lets group or others write it (or owner mismatch), so no native module is loaded from it", dir.display())
            }
            RuntimeError::Wait { module, waited } => write!(f, "the module of {module} was still being loaded by another worker after {waited:?}"),
            RuntimeError::Spawn(error) => write!(f, "a thread to load proc-macro modules could not be started: {error}"),
            RuntimeError::Wasm(error) => write!(f, "a proc-macro module's library could not be verified: {error}"),
            RuntimeError::Sandbox(error) => write!(f, "{error}"),
        }
    }
}

impl core::error::Error for RuntimeError {}

/// How long a worker waits for another worker of its runtime to load a module (Rule 18).
pub const LOAD_DEADLINE: Duration = Duration::from_secs(300);

/// Settings hashed into [`Runtime::code_id`] and [`Runtime::code_key`].
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct Settings {
    pub optimize: bool,
    pub nan_canonicalization: bool,
    pub consume_fuel: bool,
    pub max_wasm_stack: usize,
    pub async_stack_size: usize,
    pub wasm_backtrace_details: bool,
}

impl Settings {
    /// Standard settings for the native in-process proc-macro runtime.
    pub fn standard() -> Settings {
        Settings {
            optimize: false,
            nan_canonicalization: true,
            consume_fuel: true,
            max_wasm_stack: MAX_WASM_STACK,
            async_stack_size: MAX_WASM_STACK,
            wasm_backtrace_details: false,
        }
    }
}

/// Why a cached compiled record was refused (retained for [`CompiledFinding`] API compatibility).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    Unsealed,
    NoRecord,
    Open { mode: u32, uid: u32, owner: u32 },
    Size { held: String, found: u64 },
    Key { held: String },
}

/// A compiled record finding reported by the runtime.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledFinding {
    /// `name version`.
    pub module: String,
    pub record: PathBuf,
    pub why: Refused,
}

impl core::fmt::Display for CompiledFinding {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let record = self.record.display();
        let module = &self.module;
        match &self.why {
            Refused::Unsealed => write!(f, "the compiled record {record} of {module} has no seal"),
            Refused::NoRecord => write!(f, "the seal of {record} of {module} names no record"),
            Refused::Open { mode, uid, owner } => write!(
                f,
                "the compiled record {record} of {module} has mode {mode:o} and owner {uid} (its folder's is {owner}): others could have written it"
            ),
            Refused::Size { held, found } => {
                write!(f, "the compiled record {record} of {module} is {found} bytes, its seal says {held:?}")
            }
            Refused::Key { held } => write!(f, "the seal of {record} of {module} holds another key ({held:?})"),
        }
    }
}

/// Published outcome of a single-flight module load slot.
enum SlotOutcome {
    Ready(Arc<Loaded>),
    Failed(String),
}

/// One module's load slot in a runtime: lock-free single-flight state (`0` loading, `1` finished)
/// paired with `PublishOnce` and futex/ulock wake (`blaze_core::wait::{wait_shared, wake_shared}`).
struct Slot {
    tier: ProcMacroExecTier,
    key: String,
    dir: PathBuf,
    digest: String,
    decls: String,
    state: AtomicU64,
    result: PublishOnce<SlotOutcome>,
}

impl Slot {
    fn new(module: &ModuleRecord, tier: ProcMacroExecTier) -> Self {
        Self {
            tier,
            key: module.key.clone(),
            dir: module.dir.clone(),
            digest: module.wasm_sha256.clone(),
            decls: module.decls.clone(),
            state: AtomicU64::new(0),
            result: PublishOnce::new(),
        }
    }

    fn matches(&self, module: &ModuleRecord, tier: ProcMacroExecTier) -> bool {
        self.tier == tier && self.key == module.key && self.dir == module.dir
            && self.digest == module.wasm_sha256 && self.decls == module.decls
    }

    fn publish(&self, outcome: SlotOutcome) {
        match self.result.set(outcome) {
            Ok(()) => {}
            Err(duplicate) => drop(duplicate),
        }
        self.state.store(1, Ordering::Release);
        blaze_core::wait::wake_shared(&self.state);
    }
}

#[test]
fn module_slot_cannot_reuse_an_in_process_backend_for_a_confined_load() {
    let module = ModuleRecord {
        key: "key".into(),
        name: "test".into(),
        version: "1".into(),
        wasm_sha256: "ab".repeat(32),
        macros: Vec::new(),
        decls: "_DECLS".into(),
        dir: PathBuf::new(),
        compiled: PathBuf::new(),
    };
    let slot = Slot::new(&module, ProcMacroExecTier::InProcVerifiedSafe);
    assert!(slot.matches(&module, ProcMacroExecTier::InProcVerifiedSafe));
    assert!(!slot.matches(&module, ProcMacroExecTier::ConfinedWorker));
    assert!(!slot.matches(&module, ProcMacroExecTier::InProcSfiVerified));
}

/// Owned handle returned by `dlopen` (Unix) or `LoadLibraryW` (Windows), closed once when
/// dropped. Shared by proc-macro loading (`host.rs`) and in-process build scripts
/// (`comptime_script.rs`, rule 30).
pub(crate) struct NativeLib {
    handle: *mut c_void,
}

// SAFETY: A dynamic-loader handle (`dlopen` / `HMODULE`) is an opaque OS handle that is never
// mutated by Rust code after open and is only closed in `Drop` once every reference is gone.
unsafe impl Send for NativeLib {}
// SAFETY: Shared references to `NativeLib` never mutate or close `handle`; symbol addresses
// resolved from it are immutable for the lifetime of the loaded library.
unsafe impl Sync for NativeLib {}

impl Drop for NativeLib {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            #[cfg(unix)]
            // SAFETY: `self.handle` was returned non-null by `dlopen` in `NativeLib::open`.
            unsafe {
                blaze_sys::posix::thread::dlclose(self.handle);
            }
            #[cfg(windows)]
            // SAFETY: `self.handle` was returned non-null by `LoadLibraryW` in `NativeLib::open`.
            if unsafe { blaze_sys::windows::system::free_library(self.handle) }.is_err() {}
        }
    }
}

/// Platform `RTLD_LOCAL | RTLD_NOW` flags for `blaze_sys::posix::thread::dlopen`.
#[cfg(target_os = "macos")]
const fn dlopen_flags() -> core::ffi::c_int {
    use blaze_sys::posix::thread::RtldFlags;
    RtldFlags::LOCAL.with(RtldFlags::NOW).bits()
}

/// Platform `RTLD_LOCAL | RTLD_NOW` flags for `blaze_sys::posix::thread::dlopen`.
#[cfg(target_os = "linux")]
const fn dlopen_flags() -> core::ffi::c_int {
    blaze_sys::posix::thread::RTLD_LOCAL | blaze_sys::posix::thread::RTLD_NOW
}

impl NativeLib {
    /// Opens a verified native shared library (`dlopen` on Unix, `LoadLibraryW` on Windows),
    /// mapping any loader failure via `on_err`.
    ///
    /// # Safety
    ///
    /// Loading a shared library runs its module initializers inside this process; callers must
    /// verify the file before calling.
    pub(crate) unsafe fn open<E>(path: &Path, on_err: impl FnOnce(&str) -> E) -> Result<NativeLib, E> {
        #[cfg(unix)]
        {
            let c_path = match CString::new(path.as_os_str().as_bytes()) {
                Ok(c) => c,
                Err(_err) => return Err(on_err(&format!("{}: path contains interior NUL byte", path.display()))),
            };
            // SAFETY: Reading and clearing the thread-local loader error takes no pointers.
            unsafe { blaze_sys::posix::thread::dlerror() };
            // SAFETY: The caller verified the module and c_path stays NUL-terminated through dlopen.
            let handle = unsafe { blaze_sys::posix::thread::dlopen(c_path.as_ptr(), dlopen_flags()) };
            if handle.is_null() {
                return Err(on_err(&format!("dlopen({}) failed: {}", path.display(), last_dlerror())));
            }
            Ok(NativeLib { handle })
        }
        #[cfg(windows)]
        {
            let mut wide = [0u16; 4096];
            let mut len = 0usize;
            for unit in path.as_os_str().encode_wide() {
                if unit == 0 {
                    return Err(on_err("path contains interior NUL"));
                }
                let Some(slot) = wide.get_mut(len) else {
                    return Err(on_err("path exceeds 4095 UTF-16 code units"));
                };
                *slot = unit;
                len += 1;
            }
            // Include the first untouched zero as the terminator.
            let Some(wide) = wide.get(..=len) else {
                return Err(on_err("path exceeds 4095 UTF-16 code units"));
            };
            // SAFETY: Verified shared library path, NUL-terminated UTF-16.
            let handle = match unsafe { blaze_sys::windows::system::load_library_w(wide) } {
                Ok(h) => h,
                Err(win) => return Err(on_err(&format!("LoadLibraryW({}) failed: Win32 error {}", path.display(), win.code()))),
            };
            Ok(NativeLib { handle })
        }
    }

    /// Resolves a symbol address (`dlsym` on Unix, `GetProcAddress` on Windows), returning `None`
    /// when absent.
    pub(crate) fn lookup(&self, name: &CStr) -> Option<*mut c_void> {
        #[cfg(unix)]
        {
            // SAFETY: Reading and clearing the thread-local loader error takes no pointers.
            unsafe { blaze_sys::posix::thread::dlerror() };
            // SAFETY: self keeps the library loaded and name is a live NUL-terminated CStr.
            let sym = unsafe { blaze_sys::posix::thread::dlsym(self.handle, name.as_ptr()) };
            if sym.is_null() { None } else { Some(sym) }
        }
        #[cfg(windows)]
        {
            // SAFETY: `self.handle` is a live `HMODULE` and `name` is NUL-terminated ASCII.
            let sym = unsafe {
                blaze_sys::windows::system::GetProcAddress(self.handle, name.as_ptr().cast::<u8>())
            }?;
            Some(sym as *mut c_void)
        }
    }

    /// Resolves a required symbol address or maps the OS loader error via `on_err`.
    pub(crate) fn require<E>(&self, path: &Path, sym_name: &str, c_name: &CStr, on_err: impl FnOnce(&str) -> E) -> Result<*mut c_void, E> {
        match self.lookup(c_name) {
            Some(sym) => Ok(sym),
            None => {
                #[cfg(unix)]
                {
                    Err(on_err(&format!("dlsym({sym_name}) in {} failed: {}", path.display(), last_dlerror())))
                }
                #[cfg(windows)]
                {
                    Err(on_err(&format!(
                        "GetProcAddress({sym_name}) in {} failed: Win32 error {}",
                        path.display(),
                        blaze_sys::windows::WinError::last().code()
                    )))
                }
            }
        }
    }
}

/// Execution backend backing a [`Loaded`] proc-macro module.
enum LoadedBackend {
    /// Zero-`unsafe` verified closure: `dlopen` + `dlsym` directly in-process (~2 ns overhead).
    InProcVerifiedSafe {
        _lib: NativeLib,
        expand: NativeExpandFn,
        decls_ptr: *const c_void,
    },
    /// Reserved slot for Lean-4 SFI-verified in-process executor (Batch #14 Car #1).
    InProcSfiVerified,
    /// Pooled per-module OS-confined worker child process over FD 4 (Seatbelt / Landlock+seccomp).
    ConfinedWorker(ConfinedWorkerPool),
}

/// A verified proc-macro module ready to expand on its selected [`ProcMacroExecTier`].
pub struct Loaded {
    backend: LoadedBackend,
    /// The crate, `name version`, for errors.
    pub crate_name: String,
    /// Whether this load compiled the module (always `false` for pre-compiled native `.dylib`/`.so`).
    pub compiled: bool,
    /// The native shared library's size on disk in bytes.
    pub code_bytes: u64,
    pub load_time: Duration,
}

impl Loaded {
    /// The execution tier selected upfront for this module from `<dir>/safety`.
    pub fn tier(&self) -> ProcMacroExecTier {
        match &self.backend {
            LoadedBackend::InProcVerifiedSafe { .. } => ProcMacroExecTier::InProcVerifiedSafe,
            LoadedBackend::InProcSfiVerified => ProcMacroExecTier::InProcSfiVerified,
            LoadedBackend::ConfinedWorker(_) => ProcMacroExecTier::ConfinedWorker,
        }
    }
}

// SAFETY: `LoadedBackend::InProcVerifiedSafe` holds an owned `NativeLib` (`Send + Sync`), an
// immutable `NativeExpandFn`, and an immutable `decls_ptr` valid for `_lib`'s lifetime;
// `LoadedBackend::ConfinedWorker` holds a `ConfinedWorkerPool` guarded by `blaze_core::lock::Lock`.
unsafe impl Send for Loaded {}
// SAFETY: Concurrent worker threads may safely call `Runtime::expand` in parallel; each call uses
// its own stack-local `CallContext` / `Server` / `Sandbox` (or checks out an exclusive pooled
// confined worker child).
unsafe impl Sync for Loaded {}

/// The native proc-macro runtime caching each verified module once per key, routing
/// `VerifiedSafe` modules in-process and `unsafe` modules to pooled OS-confined workers.
pub struct Runtime {
    code_id: String,
    /// A package key can recur across stores or after a module has been rebuilt.
    slots: AtomicList<Slot>,
    /// Count of compilations performed by this runtime (0 for direct native `dlopen`).
    compiles: AtomicU64,
    /// Cumulative compile time in nanoseconds (0 for direct native `dlopen`).
    compile_ns: AtomicU64,
    /// Count of native shared libraries loaded.
    taken: AtomicU64,
    /// Per-phase expansion timing ([`Runtime::timed`] gives the clock).
    parts: Parts,
    /// Heap each call's [`Server`] lexes in (D102).
    heap: &'static blaze_own::Heap,
    /// Optional explicit worker executable path for [`ProcMacroExecTier::ConfinedWorker`]
    /// (defaults to `std::env::current_exe()`).
    worker_exe: Option<PathBuf>,
}

#[cfg(test)]
#[expect(clippy::disallowed_types, reason = "test-only adapter for script_probes_tests.rs")]
pub(crate) fn lock<T>(mutex: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// Hash each write in order without buffering the settings.
#[derive(Default)]
struct Bytes(blaze_sha256::Sha256);

impl core::hash::Hasher for Bytes {
    fn finish(&self) -> u64 {
        let digest = self.0.finish();
        let [a, b, c, d, e, f, g, h, ..] = digest;
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
}

/// What a runtime's module loads came to ([`Runtime::module_loads`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ModuleLoads {
    /// Modules loaded: `compiled + taken`.
    pub loaded: u64,
    /// Modules compiled by this process (0 for direct native `dlopen`).
    pub compiled: u64,
    /// Cumulative compile time across workers.
    pub compile_time: Duration,
    /// Native shared libraries loaded directly via `dlopen`.
    pub taken: u64,
}

impl core::fmt::Display for ModuleLoads {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "macro modules: {} loaded, {} compiled now ({} ms), {} taken native",
            self.loaded,
            self.compiled,
            self.compile_time.as_millis(),
            self.taken
        )
    }
}

impl Runtime {
    /// Creates a runtime with [`Settings::standard`].
    pub fn new(heap: &'static blaze_own::Heap) -> Result<Runtime, RuntimeError> {
        Runtime::with_settings(&Settings::standard(), heap)
    }

    /// Creates a runtime with `settings`; its calls' servers lex in `heap`.
    pub fn with_settings(settings: &Settings, heap: &'static blaze_own::Heap) -> Result<Runtime, RuntimeError> {
        let mut bytes = Bytes::default();
        bytes.write(b"blaze proc-macro host native 1\n");
        settings.hash(&mut bytes);
        bytes.write(std::env::consts::ARCH.as_bytes());
        bytes.write(std::env::consts::OS.as_bytes());
        let code_id = blaze_hex::Hex(&bytes.0.finish()).to_string();
        Ok(Runtime {
            code_id,
            slots: AtomicList::new(heap.shared()),
            compiles: AtomicU64::new(0),
            compile_ns: AtomicU64::new(0),
            taken: AtomicU64::new(0),
            parts: Parts::counted(),
            heap,
            worker_exe: None,
        })
    }

    /// Overrides the worker executable spawned for [`ProcMacroExecTier::ConfinedWorker`] modules
    /// (defaults to `std::env::current_exe()`).
    pub fn with_worker_exe(mut self, worker_exe: PathBuf) -> Self {
        if self.worker_exe.as_ref() != Some(&worker_exe) {
            self.slots = AtomicList::new(self.heap.shared());
        }
        self.worker_exe = Some(worker_exe);
        self
    }

    /// Creates a runtime with [`Settings::standard`], its calls' parts timed by `clock`.
    pub fn timed(clock: Clock, heap: &'static blaze_own::Heap) -> Result<Runtime, RuntimeError> {
        let mut runtime = Runtime::new(heap)?;
        runtime.parts = Parts::timed(clock);
        Ok(runtime)
    }

    /// Where the calls' time went so far.
    pub fn parts(&self) -> &Parts {
        &self.parts
    }

    /// The heap the runtime was handed ([`Runtime::new`]).
    pub fn heap(&self) -> &'static blaze_own::Heap {
        self.heap
    }

    /// Host/settings identity hashed into [`Runtime::code_key`].
    pub fn code_id(&self) -> &str {
        &self.code_id
    }

    /// Key for `module` under this host runtime's [`Runtime::code_id`].
    pub fn code_key(&self, module: &ModuleRecord) -> String {
        sha256_hex(format!("blaze native module 1\n{}\n{}\n", module.wasm_sha256, self.code_id).as_bytes())
    }

    /// How many modules this runtime compiled (always 0 for direct native `dlopen`).
    pub fn compiles(&self) -> u64 {
        self.compiles.load(Ordering::Relaxed)
    }

    /// What this runtime's module loads came to so far.
    pub fn module_loads(&self) -> ModuleLoads {
        let compiled = self.compiles.load(Ordering::Relaxed);
        let taken = self.taken.load(Ordering::Relaxed);
        ModuleLoads {
            loaded: compiled + taken,
            compiled,
            compile_time: Duration::from_nanos(self.compile_ns.load(Ordering::Relaxed)),
            taken,
        }
    }

    /// Findings recorded so far, taken.
    pub fn take_findings(&self) -> Vec<CompiledFinding> {
        Default::default()
    }

    /// Loads `module`'s native shared library once per runtime key via `dlopen` +
    /// `dlsym`. A concurrent worker asking for the same key waits up to [`LOAD_DEADLINE`].
    pub fn load(&self, module: &ModuleRecord) -> Result<Arc<Loaded>, RuntimeError> {
        use crate::ShareArc as _;
        crate::module::verify_includes(&module.dir).map_err(RuntimeError::Wasm)?;
        // A fresh command may see a downgraded or missing safety marker for the same
        // library. Select the tier once and use it for both slot lookup and loading.
        let tier = module.exec_tier().map_err(|error| RuntimeError::Io {
            path: module.dir.join(SAFETY_MARKER_FILE),
            error,
        })?;
        let (slot, mine) = match self.slots.find(|slot| slot.matches(module, tier)) {
            Some(slot) => (slot, false),
            None => {
                let fresh = Slot::new(module, tier);
                self.slots.insert_if_absent(fresh, |existing, _| existing.matches(module, tier))
            }
        };
        let label = || format!("{} {}", module.name, module.version);
        if mine {
            struct PanicGuard<'a> {
                slot: &'a Slot,
                published: bool,
            }
            impl Drop for PanicGuard<'_> {
                fn drop(&mut self) {
                    if !self.published {
                        self.slot.publish(SlotOutcome::Failed("proc-macro module loader panicked".into()));
                    }
                }
            }
            let mut guard = PanicGuard { slot, published: false };
            let loaded = self.load_now(module, tier);
            let outcome = match &loaded {
                Ok(loaded) => SlotOutcome::Ready(loaded.share_arc()),
                Err(error) => SlotOutcome::Failed(error.to_string()),
            };
            slot.publish(outcome);
            guard.published = true;
            return loaded;
        }
        struct Since(Instant);
        impl blaze_core::wait::Clock for Since {
            fn now(&self) -> Duration {
                self.0.elapsed()
            }
        }
        use blaze_core::wait::Clock as _;
        let started = Instant::now();
        let clock = Since(started);
        let deadline = blaze_core::wait::Deadline::after(clock.now(), LOAD_DEADLINE);
        let _span = (slot.state.load(Ordering::Acquire) == 0)
            .then(|| blaze_trace::info_span!("proc_macro_module_wait", module = %label()).entered());
        loop {
            if let Some(outcome) = slot.result.get() {
                return match outcome {
                    SlotOutcome::Ready(loaded) => Ok(loaded.share_arc()),
                    SlotOutcome::Failed(why) => Err(RuntimeError::PreviousLoad(why.clone())),
                };
            }
            match blaze_core::wait::wait_shared("proc_macro.host.slot.done", &slot.state, 0, deadline, &clock) {
                Ok(blaze_core::wait::Waited::Ready(())) => {}
                Ok(blaze_core::wait::Waited::Deadline) => {
                    return Err(RuntimeError::Wait { module: label(), waited: started.elapsed() });
                }
                Err(error) => {
                    return Err(RuntimeError::Io { path: module.module_path(), error: error.into() });
                }
            }
        }
    }

    /// Loads each of `modules` ([`Runtime::load`]) on `workers` threads, returning results in
    /// `modules`' order.
    pub fn load_all(&self, modules: &[&ModuleRecord], workers: usize) -> Result<Vec<Result<Arc<Loaded>, RuntimeError>>, RuntimeError> {
        let next = AtomicUsize::new(0);
        let shared = self.heap.shared();
        let worker = || {
            let mut done = shared_guard(blaze_own::cap::Vec::new(), shared);
            loop {
                let at = next.fetch_add(1, Ordering::Relaxed);
                let Some(module) = modules.get(at) else { return done };
                with alloc = shared.local() {
                    done.0.push((at, self.load(module)));
                }
            }
        };
        let mut all = std::thread::scope(|scope| {
            let alloc = shared.local();
            let mut handles = GuardedVec::new_in(alloc);
            let mut failure = None;
            for n in 0..workers.clamp(1, modules.len().max(1)) {
                let handle = std::thread::Builder::new()
                    .name(format!("proc-macro-load-{n}"))
                    .stack_size(MAX_WASM_STACK * 4)
                    .spawn_scoped(scope, worker);
                match handle {
                    Ok(handle) => handles.push(handle),
                    Err(error) => {
                        failure = Some(RuntimeError::Spawn(error));
                        break;
                    }
                }
            }
            let mut all = GuardedVec::with_capacity_in(modules.len(), alloc);
            // Join every worker even after failures so the scope never rethrows a worker panic.
            for handle in handles {
                match handle.join() {
                    Ok(mut done) => {
                        while let Some(entry) = done.0.pop() {
                            all.push(entry);
                        }
                    }
                    Err(payload) => {
                        failure.get_or_insert_with(|| {
                            RuntimeError::Engine(format!("module loader thread panicked: {}", panic_payload_message(&*payload)))
                        });
                    }
                }
            }
            match failure {
                Some(error) => Err(error),
                None => Ok(all),
            }
        })?;
        all.sort_unstable_by_key(|(at, _)| *at);
        Ok(all.into_iter().map(|(_, loaded)| loaded).collect())
    }

    /// Verifies permissions and SHA-256 of `module.module_path()`, opens it with `dlopen`,
    /// and resolves `blaze_proc_macro_expand` and `module.decls` with `dlsym`.
    fn load_now(&self, module: &ModuleRecord, tier: ProcMacroExecTier) -> Result<Arc<Loaded>, RuntimeError> {
        let started = Instant::now();
        let crate_name = format!("{} {}", module.name, module.version);
        let compile = |why: String| RuntimeError::Compile { module: crate_name.clone(), why };

        let owner = private_dir(&module.dir)?;
        let path = module.module_path();
        let (file, meta) = crate::include_reads::open_artifact(&path)
            .map_err(|error| RuntimeError::Io { path: path.clone(), error })?;
        #[cfg(unix)]
        if meta.mode() & 0o022 != 0 || meta.uid() != owner {
            return Err(RuntimeError::OpenStore { dir: path, mode: meta.mode() & 0o7777 });
        }
        #[cfg(not(unix))]
        let _ = owner;
        let code_bytes = meta.len();
        let mut file = file.take(code_bytes.saturating_add(1));

        // Stream the library file once to verify its SHA-256 against `module.wasm_sha256` before
        // handing it to `dlopen` (Trust rule: never execute unverified bytes).
        let mut hasher = blaze_sha256::Sha256::new();
        let mut buf = [0u8; 64 * 1024];
        loop {
            match file.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if let Some(chunk) = buf.get(..n) {
                        hasher.update(chunk);
                    }
                }
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(RuntimeError::Io { path: path.clone(), error }),
            }
        }
        crate::include_reads::verify_unchanged(&file, &meta)
            .map_err(|error| RuntimeError::Io { path: path.clone(), error })?;
        drop(file);
        let found = blaze_hex::Hex(&hasher.finish()).to_string();
        if found != module.wasm_sha256 {
            return Err(RuntimeError::Wasm(crate::module::ModuleError::Digest {
                key: module.key.clone(),
                held: module.wasm_sha256.clone(),
                found,
            }));
        }

        let decls_name = module.decls.trim();
        if decls_name.is_empty() {
            return Err(compile("module record has an empty `decls` symbol name".to_owned()));
        }
        let c_decls = CString::new(decls_name)
            .map_err(|error| compile(format!("decls symbol `{decls_name}` contains interior NUL byte at {}", error.nul_position())))?;

        let backend = match tier {
            ProcMacroExecTier::InProcVerifiedSafe => {
                let compile_str = |why: &str| compile(why.to_owned());
                // SAFETY: `path` was SHA-256 verified above before opening.
                let lib = unsafe { NativeLib::open(&path, compile_str) }?;
                let symbol = CStr::from_bytes_with_nul(b"blaze_proc_macro_expand\0")
                    .map_err(|err| compile(format!("invalid expansion symbol: {err}")))?;
                let expand_sym = lib.require(&path, "blaze_proc_macro_expand", symbol, compile_str)?;
                let decls_sym = lib.require(&path, decls_name, &c_decls, compile_str)?;
                // SAFETY: The verified shim exports a non-null C entry point with these
                // arguments and result. C-unwind callers can call a non-unwinding C
                // function. The backend retains the library and the shim reads only
                // the common repr(C) prefix of the callbacks.
                let expand: NativeExpandFn = unsafe { core::mem::transmute::<*mut c_void, NativeExpandFn>(expand_sym) };
                LoadedBackend::InProcVerifiedSafe { _lib: lib, expand, decls_ptr: decls_sym.cast_const() }
            }
            ProcMacroExecTier::InProcSfiVerified => LoadedBackend::InProcSfiVerified,
            ProcMacroExecTier::ConfinedWorker => {
                let worker_exe = match &self.worker_exe {
                    Some(exe) => exe.clone(),
                    None => std::env::current_exe().map_err(|e| {
                        RuntimeError::Sandbox(SandboxError::WorkerExe {
                            module: crate_name.clone(),
                            why: e.to_string(),
                        })
                    })?,
                };
                let pool = ConfinedWorkerPool::new(
                    crate_name.clone(),
                    worker_exe,
                    path,
                    decls_name.to_owned(),
                )
                .map_err(RuntimeError::Sandbox)?;
                LoadedBackend::ConfinedWorker(pool)
            }
        };

        self.taken.fetch_add(1, Ordering::Relaxed);
        Ok(Arc::new(Loaded {
            backend,
            crate_name,
            compiled: false,
            code_bytes,
            load_time: started.elapsed(),
        }))
    }
}

/// Reads the thread-local error message from `dlerror()`.
#[cfg(unix)]
fn last_dlerror() -> String {
    // SAFETY: `dlerror()` returns either null or a valid thread-local NUL-terminated string
    // valid until the next `dl*` call on this thread; we copy it immediately to an owned `String`.
    let ptr = unsafe { blaze_sys::posix::thread::dlerror() };
    if ptr.is_null() {
        return "unknown dynamic loader error".to_owned();
    }
    // SAFETY: Checked non-null above; `dlerror` guarantees NUL termination.
    unsafe { CStr::from_ptr(ptr) }.to_string_lossy().into_owned()
}

/// The owner of `dir`, when group and others cannot write it and (on macOS) no extended ACL
/// (`ACL_TYPE_EXTENDED`, issue #1617) is attached.
fn private_dir(dir: &Path) -> Result<u32, RuntimeError> {
    let meta = fs::metadata(dir).map_err(|error| RuntimeError::Io { path: dir.to_owned(), error })?;
    #[cfg(not(unix))]
    {
        if !meta.is_dir() {
            return Err(RuntimeError::Io {
                path: dir.to_owned(),
                error: io::Error::new(io::ErrorKind::NotADirectory, "not a directory"),
            });
        }
        return Ok(0);
    }
    #[cfg(unix)]
    {
        if meta.mode() & 0o022 != 0 {
            return Err(RuntimeError::OpenStore { dir: dir.to_owned(), mode: meta.mode() & 0o7777 });
        }
        #[cfg(target_os = "macos")]
        {
            let cpath = CString::new(crate::sandbox::os_bytes(dir.as_os_str())).map_err(|error| RuntimeError::Io {
                path: dir.to_owned(),
                error: io::Error::new(io::ErrorKind::InvalidInput, error),
            })?;
            match blaze_sys::macos::has_extended_acl(&cpath) {
                Ok(false) => {}
                Ok(true) => {
                    return Err(RuntimeError::Io {
                        path: dir.to_owned(),
                        error: io::Error::new(
                            io::ErrorKind::PermissionDenied,
                            format!(
                                "has a macOS extended ACL that may grant access beyond 0700 (remove it with `chmod -N {}`)",
                                dir.display()
                            ),
                        ),
                    });
                }
                Err(errno) => {
                    return Err(RuntimeError::Io {
                        path: dir.to_owned(),
                        error: io::Error::from_raw_os_error(i32::from(errno.raw())),
                    });
                }
            }
        }
        Ok(meta.uid())
    }
}

/// Stack-local state referenced by [`BlazePmHostCallbacks::ctx`] during one in-process expansion
/// or driven over FD 4 by [`ConfinedWorkerPool::expand`].
pub(crate) struct CallContext {
    pub(crate) server: Server,
    pub(crate) sandbox: Sandbox,
    pub(crate) output_limit: usize,
    /// Reply buffer filled by `host_dispatch` and drained by `host_reply`.
    pub(crate) reply: GuardedVec<'static, u8>,
    /// Reply buffer filled by `host_comptime_frame`, kept live until the next `comptime_frame`
    /// call (matching `blaze_comptime_sys::c_export::InprocFrameFn`).
    pub(crate) comptime_reply: crate::guarded::Guarded<'static, blaze_own::cap::Vec<u8>>,
    /// Final expansion output frame written once by `host_output`.
    output: Option<Scratch<'static, u8>>,
    /// First fatal host-side stop recorded during the call.
    pub(crate) stop: Option<Stop>,
    pub(crate) server_error: Option<ServerError>,
    pub(crate) over_output: bool,
    pub(crate) requests: u64,
    pub(crate) clock: Option<Clock>,
    pub(crate) bridge_nanos: u64,
}

impl CallContext {
    fn request_text<'a>(&mut self, field: &str, bytes: &'a [u8]) -> Option<&'a str> {
        match core::str::from_utf8(bytes) {
            Ok(text) => Some(text),
            Err(error) => {
                self.stop.get_or_insert_with(|| Stop(format!("{field} is not UTF-8: {error}")));
                None
            }
        }
    }

    fn record_panic(&mut self, payload: Box<dyn std::any::Any + Send>) {
        let msg = panic_payload_message(&*payload);
        self.stop.get_or_insert_with(|| Stop(format!("host callback panicked: {msg}")));
    }
}

pub(crate) fn panic_payload_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_owned()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "panic payload is not a string".to_owned()
    }
}

/// Validate the representable bounds before borrowing an ABI input. Empty buffers may be null.
///
/// # Safety
/// For non-null inputs of representable length up to MAX_PAYLOAD_BYTES the guest must supply one initialized,
/// immutable allocation covering the input for `'a`, bounded by the synchronous callback.
pub(crate) unsafe fn callback_bytes<'a>(ptr: *const u8, len: usize) -> Option<&'a [u8]> {
    if len == 0 {
        return Some(&[]);
    }
    if len > MAX_PAYLOAD_BYTES || ptr.is_null() || isize::try_from(len).is_err() || ptr.addr().checked_add(len).is_none() {
        return None;
    }
    // SAFETY: Non-null, non-wrapping byte range within isize. The caller guarantees its
    // allocation, initialization, immutability and lifetime. Bytes require alignment one.
    Some(unsafe { core::slice::from_raw_parts(ptr, len) })
}

/// Writes `value` into `[into..into+value.len()]` when `value.len() <= capacity`, returning
/// `value.len()` as `isize` (or `-2` on overflow / null non-empty destination).
///
/// # Safety
/// When `!value.is_empty()` and `value.len() <= capacity`, `into` must be valid for writes of
/// `value.len()` bytes and disjoint from `value` and `ctx`.
pub(crate) unsafe fn write_sized_reply(ctx: Option<&mut CallContext>, into: *mut u8, capacity: usize, value: &[u8]) -> isize {
    let Ok(n) = isize::try_from(value.len()) else {
        if let Some(ctx) = ctx {
            ctx.stop.get_or_insert_with(|| Stop(format!("value of {} bytes exceeds host isize", value.len())));
        }
        return -2;
    };
    if !value.is_empty() && value.len() <= capacity {
        if into.is_null() || into.addr().checked_add(value.len()).is_none() {
            if let Some(ctx) = ctx {
                ctx.stop.get_or_insert_with(|| Stop("null or wrapping destination buffer passed to host callback".to_owned()));
            }
            return -2;
        }
        // SAFETY: The caller supplies disjoint writable storage, checked for null and
        // capacity above. The destination may be uninitialized until this copy.
        unsafe { core::ptr::copy_nonoverlapping(value.as_ptr(), into, value.len()) };
    }
    n
}

/// Shared bridge dispatch handler used by both in-process `host_dispatch` and confined worker IPC.
pub(crate) fn dispatch_from_host(ctx: &mut CallContext, req: &[u8]) -> usize {
    if ctx.stop.is_some() {
        ctx.reply.clear();
        return 0;
    }
    let Some(requests) = ctx.requests.checked_add(1) else {
        ctx.stop = Some(Stop("bridge request count overflow".to_owned()));
        ctx.reply.clear();
        return 0;
    };
    ctx.requests = requests;
    let clock = ctx.clock;
    let at = clock.map_or(0, |c| c());
    let served = ctx.server.dispatch(req, &mut ctx.reply);
    if let Some(c) = clock {
        ctx.bridge_nanos = ctx.bridge_nanos.saturating_add(c().saturating_sub(at));
    }
    match served {
        Ok(()) => ctx.reply.len(),
        Err(error) => {
            ctx.server_error = Some(error);
            ctx.stop = Some(Stop(error.to_string()));
            ctx.reply.clear();
            0
        }
    }
}

/// Shared output frame handler used by both in-process `host_output` and confined worker IPC.
pub(crate) fn output_from_host(ctx: &mut CallContext, slice: &[u8]) {
    if ctx.stop.is_some() {
        return;
    }
    if ctx.output.is_some() {
        ctx.stop = Some(Stop("gave its output twice".to_owned()));
        return;
    }
    if slice.len() > ctx.output_limit {
        ctx.over_output = true;
        ctx.stop = Some(Stop(format!("gave {} bytes of output, more than its {}", slice.len(), ctx.output_limit)));
        return;
    }
    with alloc = ctx.comptime_reply.1 {
        let mut output = Scratch::new();
        match output.try_extend_from_slice(slice) {
            Ok(()) => ctx.output = Some(output),
            Err(error) => ctx.stop = Some(Stop(format!("copying {} bytes of macro output: {error:?}", slice.len()))),
        }
    }
}

/// `BlazePmHostCallbacks::dispatch` trampoline.
unsafe extern "C" fn host_dispatch(ctx_ptr: *mut u8, request: *const u8, len: usize) -> usize {
    if ctx_ptr.is_null() {
        return 0;
    }
    // SAFETY: `ctx_ptr` was constructed from `addr_of_mut!(call_ctx)` in `expand_with_fn`, which stays
    // exclusively alive on the calling stack for the duration of the synchronous native call.
    let ctx = unsafe { &mut *ctx_ptr.cast::<CallContext>() };
    let res = catch_unwind(AssertUnwindSafe(|| {
        if ctx.stop.is_some() {
            ctx.reply.clear();
            return 0;
        }
        if len > MAX_PAYLOAD_BYTES {
            ctx.server_error = Some(ServerError::Limit(ProcLimit::Output));
            ctx.stop = Some(Stop("dispatch request exceeds frame limit".to_owned()));
            ctx.reply.clear();
            return 0;
        }
        // SAFETY: The guest keeps the request buffer immutable and live for this callback.
        let Some(req) = (unsafe { callback_bytes(request, len) }) else {
            ctx.stop = Some(Stop("null or oversized request buffer passed to host dispatch".to_owned()));
            ctx.reply.clear();
            return 0;
        };
        dispatch_from_host(ctx, req)
    }));
    match res {
        Ok(n) => n,
        Err(payload) => {
            ctx.record_panic(payload);
            ctx.reply.clear();
            0
        }
    }
}

/// `BlazePmHostCallbacks::reply` trampoline.
unsafe extern "C" fn host_reply(ctx_ptr: *mut u8, into: *mut u8) {
    if ctx_ptr.is_null() {
        return;
    }
    // SAFETY: The serial callback has exclusive access to the live CallContext in expand_with_fn.
    let ctx = unsafe { &mut *ctx_ptr.cast::<CallContext>() };
    let res = catch_unwind(AssertUnwindSafe(|| {
        if !ctx.reply.is_empty() {
            if into.is_null() || into.addr().checked_add(ctx.reply.len()).is_none() {
                ctx.stop.get_or_insert_with(|| Stop("null or wrapping reply buffer passed to host reply".to_owned()));
                ctx.reply.clear();
                return;
            }
            // SAFETY: The guest provides a disjoint allocation of the size returned by
            // dispatch. Copy directly into its potentially uninitialized storage.
            unsafe { core::ptr::copy_nonoverlapping(ctx.reply.as_ptr(), into, ctx.reply.len()) };
        }
        ctx.reply.clear();
    }));
    if let Err(payload) = res {
        ctx.record_panic(payload);
        ctx.reply.clear();
    }
}

/// `BlazePmHostCallbacks::output` trampoline.
unsafe extern "C" fn host_output(ctx_ptr: *mut u8, bytes: *const u8, len: usize) {
    if ctx_ptr.is_null() {
        return;
    }
    // SAFETY: The serial callback has exclusive access to the live CallContext in expand_with_fn.
    let ctx = unsafe { &mut *ctx_ptr.cast::<CallContext>() };
    let res = catch_unwind(AssertUnwindSafe(|| {
        if ctx.stop.is_some() {
            return;
        }
        if len > MAX_PAYLOAD_BYTES {
            ctx.over_output = true;
            ctx.stop = Some(Stop(format!("gave {len} bytes of output, more than its {}", ctx.output_limit)));
            return;
        }
        // SAFETY: The guest keeps the output buffer immutable and live for this callback.
        let Some(slice) = (unsafe { callback_bytes(bytes, len) }) else {
            ctx.stop = Some(Stop("null or oversized output buffer passed to host output".to_owned()));
            return;
        };
        output_from_host(ctx, slice);
    }));
    if let Err(payload) = res {
        ctx.record_panic(payload);
    }
}

/// `BlazePmHostCallbacks::env_var` trampoline.
unsafe extern "C" fn host_env_var(ctx_ptr: *mut u8, name: *const u8, len: usize, into: *mut u8, capacity: usize) -> isize {
    if ctx_ptr.is_null() {
        return -1;
    }
    // SAFETY: The serial callback has exclusive access to the live CallContext in expand_with_fn.
    let ctx = unsafe { &mut *ctx_ptr.cast::<CallContext>() };
    let res = catch_unwind(AssertUnwindSafe(|| {
        if ctx.stop.is_some() {
            return -1;
        }
        if len > crate::wide(blaze_comptime::WireLimits::SHIPPED.most_name) {
            ctx.stop = Some(Stop(format!("environment variable name of {len} bytes exceeds wire limit")));
            return -1;
        }
        // SAFETY: The guest keeps the name buffer immutable and live for this callback.
        let Some(name_bytes) = (unsafe { callback_bytes(name, len) }) else {
            ctx.stop = Some(Stop("null or oversized variable name passed to host env_var".to_owned()));
            return -1;
        };
        let Some(name_str) = ctx.request_text("environment variable name", name_bytes) else { return -1 };
        match ctx.sandbox.var(name_str) {
            Ok(Some(value)) => {
                // SAFETY: Guest guarantees `into` is valid for writes up to `capacity` bytes.
                unsafe { write_sized_reply(Some(ctx), into, capacity, value.as_bytes()) }
            }
            Ok(None) => -1,
            // Kept in `sandbox.env_refused`: `resolve_outcome` reports it as `CallError::EnvUnknown`.
            Err(refused) => {
                ctx.stop = Some(Stop(refused.to_string()));
                -1
            }
        }
    }));
    match res {
        Ok(n) => n,
        Err(payload) => {
            ctx.record_panic(payload);
            -1
        }
    }
}

/// `BlazePmHostCallbacks::current_dir` trampoline.
unsafe extern "C" fn host_current_dir(ctx_ptr: *mut u8, into: *mut u8, capacity: usize) -> isize {
    if ctx_ptr.is_null() {
        return -1;
    }
    // SAFETY: The serial callback has exclusive access to the live CallContext in expand_with_fn.
    let ctx = unsafe { &mut *ctx_ptr.cast::<CallContext>() };
    let res = catch_unwind(AssertUnwindSafe(|| {
        if ctx.stop.is_some() {
            return -1;
        }
        let dir = ctx.sandbox.track_cwd();
        // SAFETY: Guest guarantees `into` is valid for writes up to `capacity` bytes.
        unsafe { write_sized_reply(Some(ctx), into, capacity, dir.as_bytes()) }
    }));
    match res {
        Ok(n) => n,
        Err(payload) => {
            ctx.record_panic(payload);
            -1
        }
    }
}

/// Encodes `answer` into `ctx.comptime_reply` as a length-prefixed `blaze-comptime` wire frame.
fn write_comptime_answer(ctx: &mut CallContext, answer: &blaze_comptime::Answer<'_>) -> Result<(), ()> {
    ctx.comptime_reply.0.clear();
    let encoded = with alloc = ctx.comptime_reply.1 {
        blaze_comptime::wire::write_answer(answer, &mut ctx.comptime_reply.0, blaze_comptime::WireLimits::SHIPPED)
    };
    if let Err(err) = encoded {
        ctx.stop.get_or_insert_with(|| Stop(format!("failed to encode comptime reply frame: {err:?}")));
        ctx.comptime_reply.0.clear();
        return Err(());
    }
    Ok(())
}

/// Shared `blaze-comptime` wire frame handler used by both in-process `host_comptime_frame`
/// and confined worker IPC (`confined_worker.rs`), tracking every `open`/`stat`/`read_dir`/
/// `getcwd`/`getenv` read through [`CallContext::sandbox`] with exact digests (Rule 21 & Rule 30).
///
/// On return `0`, the encoded reply frame (if any) sits in `ctx.comptime_reply`. On `-1`, the
/// frame was refused and any fatal stop is recorded in `ctx.stop` / `ctx.sandbox`.
pub(crate) fn handle_comptime_frame(ctx: &mut CallContext, req: &[u8]) -> core::ffi::c_int {
    use blaze_comptime::{
        Answer, Call, FileKind, PROTOCOL, SysError, Want, WireLimits, Words,
        wire::{read_call, split_frame},
    };
    use crate::sandbox::{ComptimeFound, ComptimeWant};

    if ctx.stop.is_some() || ctx.sandbox.env_refused.is_some() || ctx.sandbox.refused.is_some() {
        return -1;
    }
    let body = match split_frame(req, WireLimits::SHIPPED) {
        Ok(Some((body, consumed))) if consumed == req.len() => body,
        Ok(Some(_)) => {
            ctx.stop.get_or_insert_with(|| Stop("trailing bytes in comptime_frame request".to_owned()));
            return -1;
        }
        Ok(None) => {
            ctx.stop.get_or_insert_with(|| Stop("truncated frame passed to host comptime_frame".to_owned()));
            return -1;
        }
        Err(err) => {
            ctx.stop.get_or_insert_with(|| Stop(format!("invalid comptime_frame header: {err:?}")));
            return -1;
        }
    };
    let call = match read_call(body, WireLimits::SHIPPED) {
        Ok(call) => call,
        Err(err) => {
            ctx.stop.get_or_insert_with(|| Stop(format!("invalid comptime_frame call: {err:?}")));
            return -1;
        }
    };

    let wrote = match call {
        Call::Hello { protocol } => {
            if protocol != PROTOCOL {
                ctx.stop.get_or_insert_with(|| Stop(format!("comptime protocol mismatch: guest={protocol}, host={PROTOCOL}")));
                return -1;
            }
            write_comptime_answer(ctx, &Answer::Hello { protocol: PROTOCOL })
        }
        Call::Cwd => {
            let cwd = ctx.sandbox.track_cwd();
            write_comptime_answer(ctx, &Answer::Value { value: Some(cwd.as_bytes()) })
        }
        Call::Args => write_comptime_answer(ctx, &Answer::Words { words: Words::EMPTY }),
        Call::Env { name } => {
            let Some(name_str) = ctx.request_text("environment variable name", name) else { return -1 };
            match ctx.sandbox.var(name_str) {
                Ok(Some(value)) => write_comptime_answer(ctx, &Answer::Value { value: Some(value.as_bytes()) }),
                Ok(None) => write_comptime_answer(ctx, &Answer::Value { value: None }),
                Err(refused) => {
                    ctx.stop.get_or_insert_with(|| Stop(refused.to_string()));
                    return -1;
                }
            }
        }
        Call::EnvAll => {
            let package = ctx.sandbox.track_env_names();
            let alloc = ctx.comptime_reply.1;
            let mut words = with alloc = alloc { Scratch::new() };
            for name in package.env_names() {
                match ctx.sandbox.var(name) {
                    Ok(Some(val)) => {
                        // Include '=' and the terminating NUL before growing the list.
                        let additional = name.len().checked_add(val.len())
                            .and_then(|n| n.checked_add(2));
                        let remaining = crate::wide(WireLimits::SHIPPED.most_words).saturating_sub(words.len());
                        let Some(additional) = additional.filter(|&n| n <= remaining) else {
                            ctx.stop = Some(Stop("environment list exceeds comptime wire limit".to_owned()));
                            return -1;
                        };
                        with alloc = alloc {
                            if let Err(error) = words.try_reserve(additional) {
                                ctx.stop = Some(Stop(format!("allocating the environment list: {error:?}")));
                                return -1;
                            }
                            words.extend_from_slice(name.as_bytes());
                            words.push(b'=');
                            words.extend_from_slice(val.as_bytes());
                            words.push(0);
                        }
                    }
                    Ok(None) => {}
                    Err(refused) => {
                        ctx.stop.get_or_insert_with(|| Stop(refused.to_string()));
                        return -1;
                    }
                }
            }
            let Some(words) = Words::new(&words) else {
                ctx.stop = Some(Stop("unterminated environment list".to_owned()));
                return -1;
            };
            write_comptime_answer(ctx, &Answer::Words { words })
        }
        Call::Look { path, want } => {
            let mapped = match want {
                Want::Read => ComptimeWant::Read,
                Want::Stat => ComptimeWant::Stat,
                Want::List => ComptimeWant::List,
            };
            match ctx.sandbox.comptime_look(path, mapped) {
                Ok(ComptimeFound::File(bytes)) => write_comptime_answer(ctx, &Answer::File { bytes: &bytes }),
                Ok(ComptimeFound::StatFile(len)) => {
                    write_comptime_answer(ctx, &Answer::Stat { kind: FileKind::File, len })
                }
                Ok(ComptimeFound::StatDir) => {
                    write_comptime_answer(ctx, &Answer::Stat { kind: FileKind::Dir, len: 0 })
                }
                Ok(ComptimeFound::Listing(words)) => {
                    let Some(names) = Words::new(&words) else {
                        ctx.stop = Some(Stop("unterminated directory listing".to_owned()));
                        return -1;
                    };
                    write_comptime_answer(ctx, &Answer::Listing { names })
                }
                Ok(ComptimeFound::NotFound) => write_comptime_answer(ctx, &Answer::Error(SysError::NotFound)),
                Ok(ComptimeFound::IsADir) => write_comptime_answer(ctx, &Answer::Error(SysError::IsADir)),
                Ok(ComptimeFound::NotADir) => write_comptime_answer(ctx, &Answer::Error(SysError::NotADir)),
                Err(stop) => {
                    ctx.stop.get_or_insert(stop);
                    return -1;
                }
            }
        }
        Call::TrackPath { path } => {
            let Some(path_str) = ctx.request_text("comptime TrackPath path", path) else { return -1 };
            if let Err(stop) = ctx.sandbox.track_path(path_str) {
                ctx.stop.get_or_insert(stop);
                return -1;
            }
            write_comptime_answer(ctx, &Answer::Done)
        }
        Call::TrackEnv { name, .. } => {
            let Some(name_str) = ctx.request_text("comptime TrackEnv variable", name) else { return -1 };
            if let Err(refused) = ctx.sandbox.var(name_str) {
                ctx.stop.get_or_insert_with(|| Stop(refused.to_string()));
                return -1;
            }
            write_comptime_answer(ctx, &Answer::Done)
        }
        Call::Clock { .. } => write_comptime_answer(ctx, &Answer::Clock { ns: 0 }),
        Call::Random { len } => {
            if len > WireLimits::SHIPPED.most_random {
                write_comptime_answer(ctx, &Answer::Error(SysError::TooLarge))
            } else {
                let alloc = ctx.comptime_reply.1;
                let mut zeros = with alloc = alloc { Scratch::new() };
                if let Err(error) = (with alloc = alloc { zeros.try_resize(crate::wide(len), 0u8) }) {
                    ctx.stop = Some(Stop(format!("allocating {len} bytes of deterministic entropy: {error:?}")));
                    return -1;
                }
                write_comptime_answer(ctx, &Answer::Random { bytes: &zeros })
            }
        }
        Call::Write { .. } | Call::Sleep { .. } => write_comptime_answer(ctx, &Answer::Done),
        Call::WriteFile { .. }
        | Call::SetLen { .. }
        | Call::CreateDir { .. }
        | Call::Remove { .. }
        | Call::Rename { .. } => write_comptime_answer(ctx, &Answer::Error(SysError::ReadOnly)),
        Call::Spawn { .. } => write_comptime_answer(ctx, &Answer::Error(SysError::NotFound)),
        Call::Thread | Call::Socket | Call::Denied { .. } | Call::Bridge { .. } => {
            write_comptime_answer(ctx, &Answer::Error(SysError::Unsupported))
        }
        Call::Return { .. } | Call::Exit { .. } => {
            ctx.comptime_reply.0.clear();
            return 0;
        }
    };

    if wrote.is_err() {
        return -1;
    }
    0
}

/// `BlazePmHostCallbacks::comptime_frame` trampoline: serves `blaze-comptime` wire frames from a
/// `VerifiedSafe` in-process proc macro directly through [`CallContext::sandbox`], tracking every
/// `open`/`stat`/`read_dir`/`getcwd`/`getenv` read with exact digests matching `sandbox::answer_now`.
unsafe extern "C" fn host_comptime_frame(
    ctx_ptr: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> core::ffi::c_int {
    if ctx_ptr.is_null() || reply_ptr_out.is_null() || reply_len_out.is_null() {
        return -1;
    }
    // SAFETY: Both slots are non-null. The callback contract requires distinct, aligned,
    // writable slots disjoint from the request and host storage through the final writes.
    unsafe {
        *reply_ptr_out = core::ptr::null();
        *reply_len_out = 0;
    }
    // SAFETY: The serial callback has exclusive access to the live CallContext in expand_with_fn.
    let ctx = unsafe { &mut *ctx_ptr.cast::<CallContext>() };
    let res = catch_unwind(AssertUnwindSafe(|| -> core::ffi::c_int {
        if ctx.stop.is_some() || ctx.sandbox.env_refused.is_some() || ctx.sandbox.refused.is_some() {
            return -1;
        }
        // SAFETY: The guest keeps the request immutable and live through handle_comptime_frame.
        let req = unsafe { callback_bytes(req_ptr, req_len) };
        let Some(req) = req.filter(|bytes| !bytes.is_empty()) else {
            ctx.stop.get_or_insert_with(|| Stop("empty, null or oversized request passed to host comptime_frame".to_owned()));
            return -1;
        };
        let rc = handle_comptime_frame(ctx, req);
        if rc != 0 {
            return rc;
        }
        // SAFETY: The slots remain writable as above. CallContext owns the initialized
        // frame until the next callback or expansion return. InprocTransport copies it
        // synchronously before either can happen.
        unsafe {
            *reply_ptr_out = ctx.comptime_reply.0.as_ptr();
            *reply_len_out = ctx.comptime_reply.0.len();
        }
        0
    }));
    match res {
        Ok(rc) => rc,
        Err(payload) => {
            ctx.record_panic(payload);
            ctx.comptime_reply.0.clear();
            -1
        }
    }
}

/// Why one call gave no expansion. Its words ([`std::fmt::Display`]) name what stopped it as
/// the macro saw it (a path from the tree it is served, `/workspace/..` or `/package/..`, a
/// variable's name): never a path on this machine, so they may stand in a record (rule 25).
#[derive(Clone, Debug)]
pub enum CallError {
    /// A limit it ran past.
    Limit { limit: ProcLimit, why: String },
    /// A question the host refuses (a position in a file).
    Refused(String),
    /// A variable read whose value this build does not know (package_env.rs): refused by name,
    /// never answered unset.
    EnvUnknown(EnvRefused),
    /// OS confinement for a [`ProcMacroExecTier::ConfinedWorker`] expansion could not be
    /// established (Rules 3 & 9).
    Sandbox(SandboxError),
    /// The module broke the protocol, panicked across FFI, crashed inside its sandbox, or stopped otherwise.
    Failed(String),
}

impl CallError {
    /// The client decodes one handle for expand1 and two for expand2.
    pub(crate) fn check_kind(expected: blaze_expand::ProcKind, call: &ProcCall<'_>) -> Result<(), Self> {
        if expected != call.kind {
            return Err(Self::Failed(format!("a {:?} call targets a {expected:?} export", call.kind)));
        }
        Ok(())
    }

    /// The error `blaze-expand` takes.
    pub fn host_error(&self) -> HostError {
        let why = match self {
            CallError::Limit { limit, .. } => HostWhy::Limit(*limit),
            CallError::Refused(_) | CallError::EnvUnknown(_) => HostWhy::Refused,
            CallError::Sandbox(_) | CallError::Failed(_) => HostWhy::Failed,
        };
        HostError { ask: HostAsk::ProcMacro, why }
    }
}

impl core::fmt::Display for CallError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            // The sandbox's own refusal (rule 9): its words name the path as the macro named it.
            CallError::Limit { limit: ProcLimit::Paths, why } => write!(f, "was refused a path by its sandbox: {why}"),
            CallError::Limit { limit, why } => write!(f, "ran past its {limit:?} limit: {why}"),
            CallError::Refused(why) => write!(f, "asked what blaze does not answer: {why}"),
            CallError::EnvUnknown(refused) => write!(f, "{refused}"),
            CallError::Sandbox(error) => write!(f, "failed OS confinement: {error}"),
            CallError::Failed(why) => write!(f, "failed: {why}"),
        }
    }
}

/// A [`CallError`] with the macro and the call it is about.
#[derive(Debug)]
pub struct ExpandError {
    /// `crate version`.
    pub krate: String,
    /// The macro's name and kind.
    pub name: String,
    pub error: CallError,
}

impl core::fmt::Display for ExpandError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the proc macro `{}` of {} {}", self.name, self.krate, self.error)
    }
}

impl core::error::Error for ExpandError {}

/// What one call gave, with its accounting.
pub struct Ran<'a> {
    pub produced: Produced<'a>,
    pub fuel: u64,
    pub peak_memory: usize,
    pub requests: u64,
}

impl Runtime {
    /// Runs `export` of `loaded` on `call`, in `package`, within `limits`, routing automatically
    /// by `loaded.tier()`:
    /// - [`ProcMacroExecTier::InProcVerifiedSafe`]: direct in-process `dlopen` call.
    /// - [`ProcMacroExecTier::ConfinedWorker`]: pooled OS-confined worker child over FD 4.
    /// - [`ProcMacroExecTier::InProcSfiVerified`]: reserved for Lean-4 SFI in-process executor.
    pub fn expand<'a>(
        &self,
        loaded: &Loaded,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        package: Arc<Package>,
        limits: Limits,
        alloc: Alloc<'a>,
    ) -> Result<Ran<'a>, ExpandError> {
        match &loaded.backend {
            LoadedBackend::InProcVerifiedSafe { expand, decls_ptr, .. } => {
                // SAFETY: `loaded` owns the `NativeLib` handle keeping both `expand` and
                // `decls_ptr` valid for the entire duration of this synchronous call.
                unsafe {
                    self.expand_with_fn(&loaded.crate_name, *expand, *decls_ptr, export, call, edition, package, limits, alloc)
                }
            }
            LoadedBackend::InProcSfiVerified => Err(ExpandError {
                krate: loaded.crate_name.clone(),
                name: format!("{} ({:?})", export.name, export.kind),
                error: CallError::Sandbox(SandboxError::Init {
                    module: loaded.crate_name.clone(),
                    why: "InProcSfiVerified executor is not installed in this build (never falls back unconfined)".to_owned(),
                }),
            }),
            LoadedBackend::ConfinedWorker(pool) => {
                self.expand_confined(&loaded.crate_name, pool, export, call, edition, package, limits, alloc)
            }
        }
    }

    /// Alias for [`Runtime::expand`].
    pub fn run<'a>(
        &self,
        loaded: &Loaded,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        package: Arc<Package>,
        limits: Limits,
        alloc: Alloc<'a>,
    ) -> Result<Ran<'a>, ExpandError> {
        self.expand(loaded, export, call, edition, package, limits, alloc)
    }

    fn prepare_call(
        &self,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        package: Arc<Package>,
        limits: Limits,
        mark: &mut crate::parts::Mark<'_>,
    ) -> Result<(CallContext, GuardedVec<'static, u8>), CallError> {
        CallError::check_kind(export.kind, call)?;
        let mut run_input = GuardedVec::new_in(self.heap.alloc());
        let server = Server::new(edition, limits.server, call, self.heap.alloc(), &mut run_input).map_err(|error| {
            if let ServerError::Limit(limit) = error {
                CallError::Limit { limit, why: error.to_string() }
            } else {
                CallError::Failed(format!("its input could not be served: {error}"))
            }
        })?;
        mark.lap(Part::Serve);

        let call_ctx = CallContext {
            server,
            sandbox: Sandbox::new(package),
            output_limit: limits.output.min(MAX_PAYLOAD_BYTES),
            reply: GuardedVec::new_in(self.heap.alloc()),
            comptime_reply: crate::guarded::guard(blaze_own::cap::Vec::new(), self.heap.alloc()),
            output: None,
            stop: None,
            server_error: None,
            over_output: false,
            requests: 0,
            clock: self.parts.clock(),
            bridge_nanos: 0,
        };
        mark.lap(Part::Setup);
        Ok((call_ctx, run_input))
    }

    /// Runs `export` inside `pool`'s OS-confined worker child over FD 4, driving the exact same
    /// [`CallContext`] (`Server` + `Sandbox` + `resolve_outcome` + `Reads`) as in-process runs.
    fn expand_confined<'a>(
        &self,
        crate_name: &str,
        pool: &ConfinedWorkerPool,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        package: Arc<Package>,
        limits: Limits,
        alloc: Alloc<'a>,
    ) -> Result<Ran<'a>, ExpandError> {
        let named = |error| ExpandError {
            krate: crate_name.to_owned(),
            name: format!("{} ({:?})", export.name, export.kind),
            error,
        };
        let failed = |why: String| named(CallError::Failed(why));
        let mut mark = self.parts.start();
        let (mut call_ctx, run_input) = self.prepare_call(export, call, edition, package, limits, &mut mark)
            .map_err(&named)?;

        let call_result = pool
            .expand(&mut call_ctx, export.index, &run_input, WORKER_EXPAND_DEADLINE, self.heap.shared())
            .map_err(|err| named(CallError::Sandbox(err)))?;

        let in_call = mark.split();
        let bridge = call_ctx.bridge_nanos.min(in_call);
        self.parts.add(Part::Guest, in_call - bridge);
        self.parts.add_many(Part::Bridge, bridge, call_ctx.requests);
        mark.lap(Part::Free);

        finish_expansion(&mut call_ctx, export, call, &mut mark, call_result, named, failed, alloc)
    }

    /// Runs `export` directly through a `NativeExpandFn` + `decls_ptr` pair using stack-local
    /// [`BlazePmHostCallbacks`] and [`Server`].
    ///
    /// # Safety
    /// `expand_fn` must obey the [`NativeExpandFn`] ABI and the serial, exclusive callback
    /// and buffer contract of [`BlazePmHostCallbacks`]. The caller must keep the function
    /// and its matching declaration table live throughout the call. The guest may only
    /// read the input and declarations and must retain no pointers past return.
    pub unsafe fn expand_with_fn<'a>(
        &self,
        crate_name: &str,
        expand_fn: NativeExpandFn,
        decls_ptr: *const c_void,
        export: &Exported,
        call: &ProcCall<'_>,
        edition: Edition,
        package: Arc<Package>,
        limits: Limits,
        alloc: Alloc<'a>,
    ) -> Result<Ran<'a>, ExpandError> {
        let named = |error| ExpandError {
            krate: crate_name.to_owned(),
            name: format!("{} ({:?})", export.name, export.kind),
            error,
        };
        let failed = |why: String| named(CallError::Failed(why));
        let mut mark = self.parts.start();
        let (mut call_ctx, run_input) = self.prepare_call(export, call, edition, package, limits, &mut mark)
            .map_err(&named)?;

        let callbacks = BlazePmHostCallbacks {
            ctx: core::ptr::addr_of_mut!(call_ctx).cast::<u8>(),
            dispatch: host_dispatch,
            reply: host_reply,
            output: host_output,
            env_var: host_env_var,
            current_dir: host_current_dir,
            comptime_frame: Some(host_comptime_frame),
        };

        let call_result = catch_unwind(AssertUnwindSafe(|| {
            // SAFETY: Caller guarantees `expand_fn` and `decls_ptr` follow the `NativeExpandFn`
            // ABI; `callbacks` and `call_ctx` remain valid on this stack frame for the entire call,
            // and `run_input` is readable for `run_input.len()` bytes.
            unsafe { expand_fn(&callbacks, decls_ptr, export.index, run_input.as_ptr(), run_input.len()) }
        }));

        let in_call = mark.split();
        let bridge = call_ctx.bridge_nanos.min(in_call);
        self.parts.add(Part::Guest, in_call - bridge);
        self.parts.add_many(Part::Bridge, bridge, call_ctx.requests);
        mark.lap(Part::Free);

        finish_expansion(&mut call_ctx, export, call, &mut mark, call_result, named, failed, alloc)
    }
}

/// Shared post-execution finalization for both in-process and OS-confined proc-macro expansions
/// (Rule 30: one outcome resolution, tracked-read collection, and token production path).
fn finish_expansion<'a>(
    call_ctx: &mut CallContext,
    export: &Exported,
    call: &ProcCall<'_>,
    mark: &mut crate::parts::Mark<'_>,
    call_result: Result<u32, Box<dyn std::any::Any + Send>>,
    named: impl Fn(CallError) -> ExpandError,
    failed: impl Fn(String) -> ExpandError,
    alloc: Alloc<'a>,
) -> Result<Ran<'a>, ExpandError> {
    let outcome = resolve_outcome(call_ctx, export.index, call_result).map_err(&named)?;
    mark.lap(Part::Outcome);
    // Record any tracked environment variables and paths from the bridge server.
    for tracked in call_ctx.server.take_tracked() {
        match tracked {
            Tracked::Env(name) => {
                if let Err(refused) = call_ctx.sandbox.var(&name) {
                    return Err(named(CallError::EnvUnknown(refused)));
                }
            }
            Tracked::Path(path) => {
                if let Err(stop) = call_ctx.sandbox.track_path(&path) {
                    if let Some((limit, why)) = call_ctx.sandbox.refused.take() {
                        return Err(named(CallError::Limit { limit, why }));
                    }
                    return Err(failed(stop.0));
                }
            }
        }
    }
    let mut reads = Reads::new_in(alloc);
    for read in &call_ctx.sandbox.reads {
        let answer = read.digest.map_or(ReadAnswer::Absent, ReadAnswer::Digest);
        reads.push(ReadKind::ProcMacro, &read.subject, answer).map_err(|e| failed(format!("its reads do not fit: {e:?}")))?;
    }
    if let (true, Ok(file)) = (call_ctx.server.asked_file, call.file) {
        let answer = ReadAnswer::Digest(crate::sandbox::call_file_digest(file));
        reads.push(ReadKind::ProcMacro, crate::sandbox::CALL_FILE, answer).map_err(|e| failed(format!("its reads do not fit: {e:?}")))?;
    }
    mark.lap(Part::Reads);

    let (handle, panicked) = match &outcome {
        Outcome::Tokens(handle) => (*handle, None),
        Outcome::Panicked(message) => (None, Some(message.as_str())),
    };
    let produced = call_ctx.server.produce(handle, panicked, reads, alloc).map_err(|error| {
        if let ProduceError::Server(ServerError::Limit(limit)) = error {
            named(CallError::Limit { limit, why: format!("{error:?}") })
        } else {
            failed(format!("its output does not make tokens: {error:?}"))
        }
    })?;
    mark.lap(Part::Produce);
    Ok(Ran { produced, fuel: 0, peak_memory: 0, requests: call_ctx.requests })
}

/// Classifies the result of an in-process native `blaze_proc_macro_expand` call, prioritizing
/// host-side policy/bridge stops over guest status codes or unwinds.
fn resolve_outcome(
    ctx: &mut CallContext,
    index: u32,
    call_result: Result<u32, Box<dyn std::any::Any + Send>>,
) -> Result<Outcome, CallError> {
    if let Some(refused) = ctx.sandbox.env_refused.take() {
        return Err(CallError::EnvUnknown(refused));
    }
    if let Some((limit, why)) = ctx.sandbox.refused.take() {
        return Err(CallError::Limit { limit, why });
    }
    if let Some(server_error) = ctx.server_error.take() {
        return Err(match server_error {
            ServerError::Limit(limit) => CallError::Limit { limit, why: server_error.to_string() },
            ServerError::Position { .. }
            | ServerError::FileUnknown { .. }
            | ServerError::FileOfDefSite
            | ServerError::FileOfMadeCall
            | ServerError::FileOfMadeToken => CallError::Refused(server_error.to_string()),
            ServerError::Malformed { .. }
            | ServerError::NoSuchMethod(_)
            | ServerError::NoSuchStream { .. }
            | ServerError::NoSuchSpan { .. }
            | ServerError::BadPunct(_)
            | ServerError::UnbalancedGroup { .. }
            | ServerError::Trailing { .. }
            | ServerError::ArgumentsOnNonAttribute { .. } => {
                CallError::Failed(format!("its request was not the bridge's: {server_error}"))
            }
        });
    }
    if ctx.over_output {
        let why = ctx.stop.take().map_or_else(String::new, |it| it.0);
        return Err(CallError::Limit { limit: ProcLimit::Output, why });
    }
    if let Some(stop) = ctx.stop.take() {
        return Err(CallError::Failed(stop.0));
    }

    match call_result {
        Ok(0) => match ctx.output.take() {
            Some(bytes) => ctx.server.outcome(&bytes).map_err(|e| CallError::Failed(format!("its output is not the bridge's: {e}"))),
            None => Err(CallError::Failed("returned without giving an output".to_owned())),
        },
        Ok(1) => Err(CallError::Failed(format!("the module has no macro at index {index}"))),
        Ok(status) if status & 0xff == 2 => {
            let errno = status >> 8;
            let name = u16::try_from(errno).ok().and_then(|it| Errno(it).name()).unwrap_or("?");
            Err(CallError::Failed(format!("the shim could not enter its package's folder: {name} (errno {errno})")))
        }
        Ok(status) => {
            if let Some(bytes) = ctx.output.take() {
                match ctx.server.outcome(&bytes) {
                    Ok(Outcome::Panicked(message)) => return Ok(Outcome::Panicked(message)),
                    Ok(Outcome::Tokens(_)) => {}
                    Err(error) => return Err(CallError::Failed(format!("module status {status}, invalid output: {error}"))),
                }
            }
            Err(CallError::Failed(format!("the module returned status {status}, which the shim has not")))
        }
        Err(payload) => {
            if let Some(bytes) = ctx.output.take() {
                return match ctx.server.outcome(&bytes) {
                    Ok(Outcome::Panicked(message)) => Ok(Outcome::Panicked(message)),
                    Ok(Outcome::Tokens(_)) => Err(CallError::Failed(format!("panicked after it gave its output: {}", panic_payload_message(&*payload)))),
                    Err(e) => Err(CallError::Failed(format!("its output is not the bridge's: {e}"))),
                };
            }
            Ok(Outcome::Panicked(panic_payload_message(&*payload)))
        }
    }
}
