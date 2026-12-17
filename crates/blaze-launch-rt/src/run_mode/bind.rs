//! THE BINDER SEAM (D175, comptime-native.md "The table bound"; rules 30, 76, 78): how the run
//! gives a C name a record calls or reads its address. One composable seam, `Bind`, with
//! strategy as a type parameter and typed refusals ([`BindError`]):
//!
//! 1. A C name the PROGRAM defines (a C unit's global symbol or a Rust `#[no_mangle]`
//!    fn or static) is a symbol the parent declared (`Down::Declare`, a function slot) or told
//!    (`Down::Data`, a static): its symbol is the name's own (`Symbol::of_name`), so a
//!    record's `Space::Outside` target of it resolves to that slot or static BEFORE any
//!    strategy is asked (`run_mode.rs` `Bound`).
//! 2. Next, [`Bind::intercept`] lets a strategy claim runtime-owned symbols (even when a
//!    `native_lib` dylib is loaded!):
//!    - [`LauncherOwn<B>`] intercepts `__dso_handle`, `pthread_create` (so every user thread
//!      announces its birth to `threads.rs` and the sampler), `_Unwind_RaiseException` (Unix,
//!      restores `span_exit` shadow frames before libunwind walks the stack), and Linux
//!      `dl_iterate_phdr` (backtraces). On Windows ARM64 it owns guest `CreateThread`
//!      and `atexit` through the last descendant and guest std's FLS unload hook.
//!    - [`ObservedBind<B>`] layers zero-touch telemetry wrappers (`malloc`, `calloc`, `realloc`,
//!      `free`, `read`, `write`, `close`, `connect`, `getenv`, `pthread_mutex_lock`) on top of
//!      `B`, emitting lock-free 64-byte events into `crate::telemetry` with zero overhead when
//!      the plain `LauncherOwn<Dlsym>` type is chosen instead.
//!    - [`Table`] (compile-time runs) overrides `intercept` with `None` and walls every symbol
//!      through `blaze-comptime-sys`'s table — comptime isolation holds by type.
//! 3. Otherwise the strategy's [`Bind::address`] resolves the symbol (`Dlsym`, `Table`, or
//!    `native_lib` when present). Refusal is a typed [`BindError`].

#[cfg(unix)]
use core::ffi::{c_char, c_int, c_void};
use core::ffi::CStr;
use core::fmt;

use crate::wide;
#[cfg(unix)]
use crate::fn_address;

use blaze_comptime_sys::child::{Binding, binding};
use blaze_comptime_sys::{How, NAMES, Os, Unbound, find};

#[cfg(unix)]
use crate::telemetry::{AllocOp, Event, IoOp, current_thread_id, emit_lossy, now_ns};

/// Why [`Bind::address`] refused to bind a C name (rule 19 & 76: typed error, never bare `&str`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BindError {
    /// No loaded image defines the symbol (`dlsym`).
    NotFound,
    /// A Windows qualified import names an unsupported DLL or export.
    #[cfg(windows)]
    UnsupportedDllImport,
    /// A compile-time program requested a C name outside `blaze-comptime-sys`'s table.
    NotInTable,
    /// `blaze-comptime-sys`'s table answers this name only on the other OS.
    OtherSystem,
    /// A data row of `blaze-comptime-sys`'s table was not bound before the run started.
    DataUnbound,
}

impl BindError {
    /// Human-readable reason text carried by [`super::RunModeError::Outside`].
    pub const fn reason(self) -> &'static str {
        match self {
            BindError::NotFound => "no image of this process defines it (`dlsym`)",
            #[cfg(windows)]
            BindError::UnsupportedDllImport => "expected an allowed Windows system DLL and a named export (dll!symbol)",
            BindError::NotInTable => {
                "a compile-time program binds only the names blaze-comptime-sys's table answers (table.rs `NAMES`), and it has no row for this one"
            }
            BindError::OtherSystem => {
                "blaze-comptime-sys's table answers this name only on the other system"
            }
            BindError::DataUnbound => {
                "a data row of blaze-comptime-sys's table not bound before the run (run_mode/bind.rs `Table::bind`)"
            }
        }
    }
}

impl fmt::Display for BindError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.reason())
    }
}

impl core::error::Error for BindError {}

/// How a run binds a C name no record of the program defines.
pub trait Bind {
    /// Permit the run to supply PE compiler leaves, UCRT inline functions and scoped CreateThread.
    /// A restricted binder must retain authority over every name it refuses.
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_runtime(&self) -> bool {
        false
    }

    /// Optional runtime-owned interception checked BEFORE `native_lib` and [`Bind::address`].
    fn intercept(&mut self, _name: &str) -> Option<u64> {
        None
    }

    /// The address C name `name` binds to (`cname`: the same bytes, NUL-ended), or why it does
    /// not ([`BindError`]).
    fn address(&mut self, name: &str, cname: &CStr) -> Result<u64, BindError>;
}

/// An ordinary run's fallback binding: the images this process loaded, in the loader's order
/// (`dlsym(RTLD_DEFAULT, name)`).
#[derive(Clone, Copy, Debug, Default)]
pub struct Dlsym;

impl Bind for Dlsym {
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_runtime(&self) -> bool {
        true
    }

    fn address(&mut self, name: &str, cname: &CStr) -> Result<u64, BindError> {
        // On pure-JIT Linux GNU runs (no guest native `.so`), bind glibc `libc_nonshared.a`
        // wrappers against `GUEST_DSO_HANDLE` BEFORE `dlsym(RTLD_DEFAULT, ...)` so an exported
        // symbol in an unrelated image or `LD_PRELOAD` cannot bind a foreign `__dso_handle`.
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        if let Some(jit) = crate::native_lib::jit_glibc_nonshared(name) {
            return Ok(jit);
        }
        let _ = name;
        #[cfg(unix)]
        {
            // SAFETY: `RTLD_DEFAULT` searches all loaded images and `cname` is NUL-terminated.
            let address = unsafe {
                blaze_sys::posix::thread::dlsym(blaze_sys::posix::thread::RTLD_DEFAULT, cname.as_ptr())
            };
            crate::native_lib::dlsym_addr(address).ok_or(BindError::NotFound)
        }
        #[cfg(target_os = "windows")]
        {
            if name.as_bytes() != cname.to_bytes() {
                return Err(BindError::UnsupportedDllImport);
            }
            if let Some((dll, symbol)) = name.split_once('!') {
                return windows_import::qualified(dll, symbol, cname);
            }
            #[cfg(target_arch = "aarch64")]
            {
                let (dll, export) = blaze_export::pe::classify_windows_import(name);
                let library = windows_import::system(dll)?;
                let resolved = if export == name {
                    library.resolve(cname)
                } else {
                    // UCRT aliases such as hypotf -> _hypotf.
                    let alias = std::ffi::CString::new(export).map_err(|_| BindError::UnsupportedDllImport)?;
                    library.resolve(&alias)
                };
                // The PE default is kernel32 even for a host-provided symbol.
                // CRT inline functions may also be supplied by a loaded image.
                // Keep process lookup only for those plain-name misses.
                if resolved != Err(BindError::NotFound) || !matches!(dll, "kernel32.dll" | "ucrtbase.dll") {
                    return resolved;
                }
            }
            blaze_sys::windows::system::find_process_symbol(cname)
                .map(wide)
                .ok_or(BindError::NotFound)
        }
    }
}

#[cfg(windows)]
mod windows_import {
    use core::ffi::CStr;
    use std::sync::OnceLock;

    use blaze_sys::windows::{
        Handle,
        foundation::HMODULE,
        system::{GetProcAddress, GetSystemDirectoryW, LOAD_LIBRARY_SEARCH_SYSTEM32, LoadLibraryExW},
    };

    use super::BindError;

    pub(super) struct SystemDll {
        name: &'static str,
        module: OnceLock<Option<usize>>,
    }

    // Only the system libraries used by std, blaze-sys and the ARM64 PE
    // classifier. No guest DLL path or search directory reaches the loader.
    static DLLS: &[SystemDll] = &[
        SystemDll::new("advapi32.dll"),
        SystemDll::new("api-ms-win-core-memory-l1-1-5.dll"),
        SystemDll::new("api-ms-win-core-memory-l1-1-6.dll"),
        SystemDll::new("api-ms-win-core-synch-l1-2-0.dll"),
        #[cfg(target_arch = "aarch64")]
        SystemDll::new("bcrypt.dll"),
        SystemDll::new("bcryptprimitives.dll"),
        SystemDll::new("crypt32.dll"),
        SystemDll::new("kernel32.dll"),
        SystemDll::new("mswsock.dll"),
        SystemDll::new("ntdll.dll"),
        #[cfg(target_arch = "aarch64")]
        SystemDll::new("ole32.dll"),
        SystemDll::new("shell32.dll"),
        SystemDll::new("ucrtbase.dll"),
        #[cfg(target_arch = "aarch64")]
        SystemDll::new("user32.dll"),
        SystemDll::new("userenv.dll"),
        SystemDll::new("winhvplatform.dll"),
        SystemDll::new("ws2_32.dll"),
    ];

    impl SystemDll {
        const fn new(name: &'static str) -> Self {
            Self { name, module: OnceLock::new() }
        }

        fn load(&self) -> Option<usize> {
            let mut path = [0u16; 512];
            let mut at = 0;
            // API sets name loader contracts. Use an absolute path for files so
            // an already loaded library with the same basename cannot win.
            if !self.name.starts_with("api-ms-win-") {
                // SAFETY: path has room for the declared count of UTF-16 units.
                let n = unsafe { GetSystemDirectoryW(path.as_mut_ptr(), path.len() as u32) } as usize;
                if n == 0 || n >= path.len() {
                    return None;
                }
                at = n;
                if path[n - 1] != u16::from(b'\\') {
                    path[at] = u16::from(b'\\');
                    at += 1;
                }
            }
            if at + self.name.len() >= path.len() {
                return None;
            }
            for b in self.name.bytes() {
                path[at] = u16::from(b);
                at += 1;
            }
            // SAFETY: NUL-terminated allowlisted ASCII name, system directory only,
            // including dependency search. The reserved file handle must be null.
            let module = unsafe { LoadLibraryExW(path.as_ptr(), Handle::NULL, LOAD_LIBRARY_SEARCH_SYSTEM32) };
            (!module.is_null()).then_some(module as usize)
        }

        pub(super) fn resolve(&'static self, symbol: &CStr) -> Result<u64, BindError> {
            // Guest code can outlive its binder. Keep one loader reference per
            // allowlisted module for the process lifetime, shared across runs.
            let module = (*self.module.get_or_init(|| self.load())).ok_or(BindError::NotFound)?;
            // SAFETY: the module remains loaded and the export name is NUL-terminated.
            let proc = unsafe { GetProcAddress(module as HMODULE, symbol.as_ptr().cast()) }
                .ok_or(BindError::NotFound)?;
            Ok(proc as *const () as u64)
        }
    }

    pub(super) fn system(dll: &str) -> Result<&'static SystemDll, BindError> {
        DLLS.iter().find(|row| row.name.eq_ignore_ascii_case(dll)).ok_or(BindError::UnsupportedDllImport)
    }

    pub(super) fn qualified(dll: &str, symbol: &str, cname: &CStr) -> Result<u64, BindError> {
        let invalid = BindError::UnsupportedDllImport;
        let library = system(dll)?;
        if symbol.is_empty() || !symbol.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Err(invalid);
        }
        let bytes = cname.to_bytes_with_nul().get(dll.len() + 1..).ok_or(invalid)?;
        let export = CStr::from_bytes_with_nul(bytes).map_err(|_| invalid)?;
        library.resolve(export)
    }

    #[cfg(test)]
    mod tests {
        use super::{BindError, CStr, SystemDll};
        use crate::run_mode::bind::{Bind, Dlsym};

        fn lookup(name: &CStr) -> Result<u64, BindError> {
            Dlsym.address(name.to_str().expect("ASCII test import"), name)
        }

        #[test]
        fn system_imports_use_their_own_module_and_keep_it_loaded() {
            let name = c"GetCurrentProcessId";
            let plain = blaze_sys::windows::system::find_process_symbol(name).expect("kernel32");
            assert_eq!(lookup(name), Ok(plain as u64));
            let qualified = lookup(c"KERNEL32.dll!GetCurrentProcessId").expect("qualified");
            assert_ne!(qualified, 0);
            assert_eq!(lookup(c"kernel32.DLL!GetCurrentProcessId"), Ok(qualified));
            assert!(lookup(c"api-ms-win-core-synch-l1-2-0.dll!WaitOnAddress").is_ok());
            // The process has GetCurrentProcessId, but the specified DLL does not.
            assert_eq!(lookup(c"ucrtbase.dll!GetCurrentProcessId"), Err(BindError::NotFound));
        }

        #[test]
        #[cfg(target_arch = "aarch64")]
        fn windows_arm64_plain_sdk_imports_match_qualified_exports() {
            use crate::run_mode::Table;
            let mut table = Table::no_data(blaze_comptime_sys::Os::Linux);
            for (plain, qualified) in [
                (c"GetSystemMetrics", c"USER32.dll!GetSystemMetrics"),
                (c"BCryptGenRandom", c"bcrypt.dll!BCryptGenRandom"),
                (c"CoTaskMemFree", c"ole32.dll!CoTaskMemFree"),
                (c"WaitOnAddress", c"api-ms-win-core-synch-l1-2-0.dll!WaitOnAddress"),
                (c"hypotf", c"ucrtbase.dll!_hypotf"),
            ] {
                let at = lookup(plain).expect("plain SDK import");
                assert_ne!(at, 0);
                assert_eq!(lookup(qualified), Ok(at));
                for name in [plain, qualified] {
                    assert_eq!(table.address(name.to_str().expect("ASCII"), name), Err(BindError::NotInTable));
                }
            }
            assert_eq!(lookup(c"user32.dll!BCryptGenRandom"), Err(BindError::NotFound));
        }

        #[test]
        fn missing_module_or_export_never_falls_through_to_process_search() {
            static MISSING: SystemDll = SystemDll::new("blaze-missing-system-test-44e1b641.dll");
            assert_eq!(MISSING.resolve(c"GetCurrentProcessId"), Err(BindError::NotFound));
            assert_eq!(lookup(c"kernel32.dll!BlazeMissingExport"), Err(BindError::NotFound));
            assert_eq!(lookup(c"kernel32.dll!getcurrentprocessid"), Err(BindError::NotFound));
        }

        #[test]
        fn qualified_imports_refuse_paths_unknown_modules_and_malformed_exports() {
            for name in [
                c"..\\kernel32.dll!GetCurrentProcessId",
                c"C:/Windows/System32/kernel32.dll!GetCurrentProcessId",
                c"example.dll!GetCurrentProcessId",
                c"!GetCurrentProcessId",
                c"kernel32.dll!",
                c"kernel32.dll!#1",
                c"kernel32.dll!x!GetCurrentProcessId",
            ] {
                assert_eq!(lookup(name), Err(BindError::UnsupportedDllImport));
            }
            assert_eq!(
                Dlsym.address("kernel32.dll!x", c"GetCurrentProcessId"),
                Err(BindError::UnsupportedDllImport),
            );
        }
    }
}

/// Composable launcher-owned interception layer for ordinary `run_mode` runs.
///
/// Always intercepts:
/// - `__dso_handle` (the placed program's synthetic DSO handle)
/// - `pthread_create` → [`crate::threads::create`] (registers every user thread with the
///   mutator epoch table, CPU sampler, and telemetry ring)
/// - `_Unwind_RaiseException` (Unix) → [`crate::observe::unwind_raise_exception`] (restores
///   `span_exit` frames on the stack before libunwind walks it)
/// - `dl_iterate_phdr` (Linux) → [`crate::symbols::iterate`] (in-process backtrace symbols)
///
/// Optionally intercepts:
/// - `remap_bins`: `CARGO_BIN_EXE_*` guest path remapping (`super::bin_remap`)
/// - `observe_test_reads`: sandboxed test OS-call read wrappers
///   ([`crate::observe::test_reads::test_intercept`]), enabled only in test observation mode so
///   normal `blaze run` pays zero overhead.
///
/// Intentionally does NOT intercept `sigaction`/`signal` in `run_mode`: `run_mode` installs
/// `fault_report::install` (chained directly to the previous action), not `signals::install`.
#[derive(Clone, Copy, Debug, Default)]
pub struct LauncherOwn<B> {
    inner: B,
    remap_bins: bool,
    observe_test_reads: bool,
    standalone: bool,
}

impl<B> LauncherOwn<B> {
    pub const fn new(inner: B) -> LauncherOwn<B> {
        LauncherOwn { inner, remap_bins: false, observe_test_reads: false, standalone: false }
    }

    pub const fn with_bin_remap(inner: B, remap_bins: bool) -> LauncherOwn<B> {
        LauncherOwn { inner, remap_bins, observe_test_reads: false, standalone: false }
    }

    /// Bundle runs have no control thread to receive thread lifecycle messages.
    #[cfg(unix)]
    pub(crate) const fn for_bundle(inner: B) -> LauncherOwn<B> {
        LauncherOwn { inner, remap_bins: false, observe_test_reads: false, standalone: true }
    }

    /// Enables or disables sandboxed test-read symbol interception
    /// ([`crate::observe::test_reads::test_intercept`]). Disabled by default so ordinary
    /// `blaze run` binds direct libc symbols with zero wrapper overhead.
    pub const fn with_test_reads(mut self, observe_test_reads: bool) -> LauncherOwn<B> {
        self.observe_test_reads = observe_test_reads;
        self
    }
}

impl<B: Bind> Bind for LauncherOwn<B> {
    fn intercept(&mut self, name: &str) -> Option<u64> {
        // SAFETY: each fn_address type argument coerces its entry to a thin function pointer.
        if let Some(addr) = match name {
            "__dso_handle" => Some(wide((&raw const crate::native_lib::GUEST_DSO_HANDLE).expose_provenance())),
            #[cfg(all(windows, target_arch = "aarch64"))]
            "atexit" => Some(wide((super::thread_locals::windows::atexit as *const ()).expose_provenance())),
            #[cfg(all(windows, target_arch = "aarch64"))]
            _ if !self.standalone && self.inner.arm64_runtime() && (name == "CreateThread"
                || name.strip_suffix("!CreateThread").is_some_and(|dll| dll.eq_ignore_ascii_case("kernel32.dll"))) =>
            {
                Some(wide((super::thread_locals::windows::create_thread as *const ()).expose_provenance()))
            }
            #[cfg(unix)]
            "pthread_create" if !self.standalone => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(crate::threads::create) }),
            #[cfg(unix)]
            "_Unwind_RaiseException" => {
                Some(unsafe { fn_address::<unsafe extern "C-unwind" fn(_) -> _>(crate::observe::unwind_raise_exception) })
            }
            #[cfg(target_os = "linux")]
            "dl_iterate_phdr" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(crate::symbols::iterate) }),
            #[cfg(unix)]
            "blaze_poll_page" => Some(crate::poll::poll_page_addr()),
            _ => None,
        } {
            return Some(addr);
        }
        #[cfg(not(unix))]
        let _ = (self.remap_bins, self.observe_test_reads, self.standalone);
        #[cfg(unix)]
        if self.remap_bins {
            use super::bin_remap;
            // SAFETY: each remap wrapper is explicitly coerced to a thin C function pointer.
            if let Some(target) = match name {
                "execve" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(bin_remap::remap_execve) }),
                "execv" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_execv) }),
                "execvp" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_execvp) }),
                #[cfg(target_os = "linux")]
                "execvpe" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(bin_remap::remap_execvpe) }),
                #[cfg(target_os = "macos")]
                "execvP" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(bin_remap::remap_execv_p) }),
                "execl" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, ...) -> _>(bin_remap::remap_execl) }),
                "execlp" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, ...) -> _>(bin_remap::remap_execlp) }),
                "execle" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, ...) -> _>(bin_remap::remap_execle) }),
                "posix_spawn" => {
                    Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _, _, _) -> _>(bin_remap::remap_posix_spawn) })
                }
                "posix_spawnp" => {
                    Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _, _, _) -> _>(bin_remap::remap_posix_spawnp) })
                }
                "posix_spawn_file_actions_addopen" => {
                    Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _, _) -> _>(bin_remap::remap_posix_spawn_file_actions_addopen) })
                }
                #[cfg(target_os = "macos")]
                "posix_spawn_file_actions_addchdir_np" => {
                    Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_posix_spawn_file_actions_addchdir_np) })
                }
                "chdir" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(bin_remap::remap_chdir) }),
                "opendir" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(bin_remap::remap_opendir) }),
                "system" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(bin_remap::remap_system) }),
                "popen" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_popen) }),
                "stat" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_stat) }),
                "lstat" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_lstat) }),
                "fstatat" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(bin_remap::remap_fstatat) }),
                #[cfg(target_os = "linux")]
                "stat64" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_stat64) }),
                #[cfg(target_os = "linux")]
                "lstat64" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_lstat64) }),
                #[cfg(target_os = "linux")]
                "fstatat64" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(bin_remap::remap_fstatat64) }),
                #[cfg(target_os = "linux")]
                "statx" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _, _) -> _>(bin_remap::remap_statx) }),
                "access" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_access) }),
                "faccessat" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(bin_remap::remap_faccessat) }),
                "realpath" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_realpath) }),
                "readlink" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(bin_remap::remap_readlink) }),
                "readlinkat" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(bin_remap::remap_readlinkat) }),
                "fopen" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(bin_remap::remap_fopen) }),
                "open" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, ...) -> _>(bin_remap::remap_open) }),
                "openat" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, ...) -> _>(bin_remap::remap_openat) }),
                #[cfg(target_os = "linux")]
                "open64" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, ...) -> _>(bin_remap::remap_open) }),
                #[cfg(target_os = "linux")]
                "openat64" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _, ...) -> _>(bin_remap::remap_openat) }),
                _ => None,
            } {
                return Some(target);
            }
        }
        #[cfg(unix)]
        if self.observe_test_reads {
            if let Some(target) = crate::observe::test_reads::test_intercept(name) {
                return Some(target);
            }
        }
        self.inner.intercept(name)
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    fn arm64_runtime(&self) -> bool {
        self.inner.arm64_runtime()
    }

    fn address(&mut self, name: &str, cname: &CStr) -> Result<u64, BindError> {
        self.inner.address(name, cname)
    }
}

/// Zero-touch OS/allocator/sync telemetry wrapper layered over any `B: Bind` (typically
/// `ObservedBind<LauncherOwn<Dlsym>>`). Active only when chosen by the launcher (`BLAZE_LAUNCH_TELEMETRY`);
/// plain `LauncherOwn<Dlsym>` pays zero overhead.
#[cfg(unix)]
#[derive(Clone, Copy, Debug, Default)]
pub struct ObservedBind<B> {
    inner: B,
}

#[cfg(unix)]
impl<B> ObservedBind<B> {
    pub const fn new(inner: B) -> ObservedBind<B> {
        ObservedBind { inner }
    }
}

#[cfg(unix)]
impl<B: Bind> Bind for ObservedBind<B> {
    fn intercept(&mut self, name: &str) -> Option<u64> {
        if let Some(addr) = self.inner.intercept(name) {
            return Some(addr);
        }
        // SAFETY: each tracing wrapper is explicitly coerced to a thin C function pointer.
        match name {
            "malloc" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(traced_malloc) }),
            "calloc" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(traced_calloc) }),
            "realloc" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _) -> _>(traced_realloc) }),
            "posix_memalign" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(traced_posix_memalign) }),
            "free" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(traced_free) }),
            "read" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(traced_read) }),
            "write" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(traced_write) }),
            "close" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(traced_close) }),
            "connect" => Some(unsafe { fn_address::<unsafe extern "C" fn(_, _, _) -> _>(traced_connect) }),
            "getenv" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(traced_getenv) }),
            "pthread_mutex_lock" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(traced_mutex_lock) }),
            "pthread_mutex_unlock" => Some(unsafe { fn_address::<unsafe extern "C" fn(_) -> _>(traced_mutex_unlock) }),
            _ => None,
        }
    }

    fn address(&mut self, name: &str, cname: &CStr) -> Result<u64, BindError> {
        self.inner.address(name, cname)
    }
}

/// Sets the allocation telemetry byte-sampling interval (`0` records every allocation;
/// `N > 0` samples roughly every `N` allocated bytes like Go's `MemProfileRate`).
#[cfg(unix)]
pub fn set_alloc_sample_bytes(bytes: u64) {
    crate::telemetry::set_alloc_sample_bytes(bytes);
}

#[cfg(unix)]
#[inline(always)]
fn caller_frames() -> [u64; 3] {
    crate::telemetry::capture_caller_frames(1)
}

/// Reads the immediate caller's return address from the current frame record.
#[cfg(unix)]
#[inline(always)]
fn caller_return_addr() -> u64 {
    caller_frames()[0]
}

#[cfg(unix)]
extern "C" fn traced_malloc(size: usize) -> *mut c_void {
    let guard = crate::telemetry::try_enter_alloc_hook();
    // SAFETY: libc accepts every size, including zero. We only record the returned address.
    let ptr = unsafe { crate::libc_interpose::malloc(size) };
    if guard.is_some() && crate::telemetry::should_sample_alloc(size) {
        let frames = caller_frames();
        emit_lossy(Event::alloc(
            current_thread_id(),
            AllocOp::Malloc,
            now_ns(),
            wide(ptr.addr()),
            wide(size),
            frames,
        ));
    }
    ptr
}

#[cfg(unix)]
extern "C" fn traced_calloc(count: usize, size: usize) -> *mut c_void {
    let guard = crate::telemetry::try_enter_alloc_hook();
    // SAFETY: libc receives both factors intact and handles product overflow itself.
    let ptr = unsafe { crate::libc_interpose::calloc(count, size) };
    let total = count.saturating_mul(size);
    if guard.is_some() && crate::telemetry::should_sample_alloc(total) {
        let frames = caller_frames();
        emit_lossy(Event::alloc(
            current_thread_id(),
            AllocOp::Calloc,
            now_ns(),
            wide(ptr.addr()),
            wide(total),
            frames,
        ));
    }
    ptr
}

#[cfg(unix)]
// SAFETY: Caller gives null or sole ownership of a live libc allocation for resizing.
unsafe extern "C" fn traced_realloc(ptr: *mut c_void, size: usize) -> *mut c_void {
    let guard = crate::telemetry::try_enter_alloc_hook();
    // SAFETY: forwarded from caller with C-library `realloc` contract.
    let out = unsafe { crate::libc_interpose::realloc(ptr, size) };
    if guard.is_some() && crate::telemetry::should_sample_alloc(size) {
        let frames = caller_frames();
        emit_lossy(Event::alloc(
            current_thread_id(),
            AllocOp::Realloc,
            now_ns(),
            wide(out.addr()),
            wide(size),
            frames,
        ));
    }
    out
}

#[cfg(unix)]
// SAFETY: Caller provides an aligned, exclusively writable pointer slot through return.
unsafe extern "C" fn traced_posix_memalign(
    memptr: *mut *mut c_void,
    alignment: usize,
    size: usize,
) -> c_int {
    let guard = crate::telemetry::try_enter_alloc_hook();
    // SAFETY: forwarded from caller with POSIX `posix_memalign` contract.
    let ret = unsafe { crate::libc_interpose::posix_memalign(memptr, alignment, size) };
    if guard.is_some() && ret == 0 && !memptr.is_null() && crate::telemetry::should_sample_alloc(size) {
        // SAFETY: `ret == 0` guarantees `*memptr` was written by `posix_memalign`.
        let ptr = unsafe { *memptr };
        let frames = caller_frames();
        emit_lossy(Event::alloc(
            current_thread_id(),
            AllocOp::PosixMemalign,
            now_ns(),
            wide(ptr.addr()),
            wide(size),
            frames,
        ));
    }
    ret
}

#[cfg(unix)]
// SAFETY: Caller transfers a live libc allocation exactly once or passes null.
unsafe extern "C" fn traced_free(ptr: *mut c_void) {
    let guard = crate::telemetry::try_enter_alloc_hook();
    if guard.is_some() && crate::telemetry::alloc_sample_bytes() == 0 && !ptr.is_null() {
        let frames = caller_frames();
        emit_lossy(Event::alloc(
            current_thread_id(),
            AllocOp::Free,
            now_ns(),
            wide(ptr.addr()),
            0,
            frames,
        ));
    }
    // SAFETY: forwarded from caller with C-library `free` contract.
    unsafe { crate::libc_interpose::free(ptr) };
}

#[cfg(unix)]
// SAFETY: Caller permits reads on fd and exclusive writes to buf for count bytes.
unsafe extern "C" fn traced_read(fd: c_int, buf: *mut c_void, count: usize) -> isize {
    let lr = caller_return_addr();
    let start = now_ns();
    // SAFETY: forwarded from caller with POSIX `read` contract.
    let ret = unsafe { crate::libc_interpose::read(fd, buf, count) };
    let end = now_ns();
    emit_lossy(Event::io(
        current_thread_id(),
        IoOp::Read,
        end,
        end.saturating_sub(start),
        i64::from(fd).cast_unsigned(),
        wide(ret.cast_unsigned()),
        lr,
    ));
    ret
}

#[cfg(unix)]
// SAFETY: Caller permits writes on fd and keeps count bytes readable at buf during the call.
unsafe extern "C" fn traced_write(fd: c_int, buf: *const c_void, count: usize) -> isize {
    let lr = caller_return_addr();
    let start = now_ns();
    // SAFETY: forwarded from caller with POSIX `write` contract.
    let ret = unsafe { crate::libc_interpose::write(fd, buf, count) };
    let end = now_ns();
    emit_lossy(Event::io(
        current_thread_id(),
        IoOp::Write,
        end,
        end.saturating_sub(start),
        i64::from(fd).cast_unsigned(),
        wide(ret.cast_unsigned()),
        lr,
    ));
    ret
}

#[cfg(unix)]
// SAFETY: Caller owns fd and must retire its users before closing it.
unsafe extern "C" fn traced_close(fd: c_int) -> c_int {
    let lr = caller_return_addr();
    let start = now_ns();
    // SAFETY: the caller transfers fd and we close it once, without retrying on error.
    let ret = unsafe { crate::libc_interpose::close(fd) };
    let end = now_ns();
    emit_lossy(Event::io(
        current_thread_id(),
        IoOp::Close,
        end,
        end.saturating_sub(start),
        i64::from(fd).cast_unsigned(),
        i64::from(ret).cast_unsigned(),
        lr,
    ));
    ret
}

#[cfg(unix)]
// SAFETY: Caller supplies a live socket and a readable socket address of len bytes.
unsafe extern "C" fn traced_connect(
    fd: c_int,
    addr: *const blaze_sys::posix::net::sockaddr,
    len: blaze_sys::posix::types::socklen_t,
) -> c_int {
    let lr = caller_return_addr();
    let start = now_ns();
    // SAFETY: forwarded from caller with POSIX `connect` contract.
    let ret = unsafe { crate::libc_interpose::connect(fd, addr, len) };
    let end = now_ns();
    emit_lossy(Event::io(
        current_thread_id(),
        IoOp::Connect,
        end,
        end.saturating_sub(start),
        i64::from(fd).cast_unsigned(),
        i64::from(ret).cast_unsigned(),
        lr,
    ));
    ret
}

#[cfg(unix)]
// SAFETY: Caller keeps name NUL-terminated and excludes concurrent environment mutation.
unsafe extern "C" fn traced_getenv(name: *const c_char) -> *mut c_char {
    let lr = caller_return_addr();
    let start = now_ns();
    // SAFETY: forwarded from caller with POSIX `getenv` contract.
    let ret = unsafe { blaze_sys::posix::proc::getenv(name) };
    let end = now_ns();
    emit_lossy(Event::io(
        current_thread_id(),
        IoOp::Getenv,
        end,
        end.saturating_sub(start),
        wide(name.addr()),
        wide(ret.addr()),
        lr,
    ));
    ret
}

/// Bounded lock-free mutex-holder cache (`mutex_ptr -> (holder_tid, holder_pc)`) so blocked
/// threads report WHO held the lock and WHERE they acquired it (YourKit/Tracy lock attribution).
#[cfg(unix)]
struct LockSlot {
    sequence: core::sync::atomic::AtomicU64,
    mutex: core::sync::atomic::AtomicU64,
    holder_tid: core::sync::atomic::AtomicU32,
    holder_pc: core::sync::atomic::AtomicU64,
}

#[cfg(unix)]
impl LockSlot {
    const fn empty() -> Self {
        Self {
            sequence: core::sync::atomic::AtomicU64::new(0),
            mutex: core::sync::atomic::AtomicU64::new(0),
            holder_tid: core::sync::atomic::AtomicU32::new(0),
            holder_pc: core::sync::atomic::AtomicU64::new(0),
        }
    }

    // Colliding mutexes have independent owners. Only one may replace the
    // tuple at a time. Lose a sample on contention, never wait inside a hook.
    fn replace(&self, seq: u64, mutex: u64, tid: u32, pc: u64) {
        use core::sync::atomic::{Ordering, fence};
        if seq & 1 != 0 || self.sequence.compare_exchange(
            seq, seq.wrapping_add(1), Ordering::Acquire, Ordering::Relaxed,
        ).is_err() {
            return;
        }
        fence(Ordering::Release);
        self.mutex.store(mutex, Ordering::Relaxed);
        self.holder_tid.store(tid, Ordering::Relaxed);
        self.holder_pc.store(pc, Ordering::Relaxed);
        self.sequence.store(seq.wrapping_add(2), Ordering::Release);
    }
}

#[cfg(unix)]
const LOCK_SLOTS: usize = 1024;
#[cfg(unix)]
static LOCK_HOLDERS: [LockSlot; LOCK_SLOTS] = [const { LockSlot::empty() }; LOCK_SLOTS];

#[cfg(unix)]
#[inline]
fn lock_slot_idx(mutex_addr: u64) -> usize {
    // Only the top ten bits of the product enter the table index.
    let hash = mutex_addr.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 54;
    blaze_own::blaze_int::Cast::<u64, usize>::truncate(hash) & (LOCK_SLOTS - 1)
}

#[cfg(unix)]
#[inline]
fn read_lock_holder(mutex_addr: u64) -> (u32, u64) {
    use core::sync::atomic::{Ordering, fence};
    let slot = &LOCK_HOLDERS[lock_slot_idx(mutex_addr)];
    let seq = slot.sequence.load(Ordering::Acquire);
    if seq & 1 != 0 || slot.mutex.load(Ordering::Relaxed) != mutex_addr {
        return (0, 0);
    }
    let holder = (slot.holder_tid.load(Ordering::Relaxed), slot.holder_pc.load(Ordering::Relaxed));
    // Seeing any replacement field orders its odd claim before the recheck.
    fence(Ordering::Acquire);
    if slot.sequence.load(Ordering::Relaxed) == seq {
        holder
    } else {
        (0, 0)
    }
}

#[cfg(unix)]
#[inline]
fn set_lock_holder(mutex_addr: u64, tid: u32, pc: u64) {
    let slot = &LOCK_HOLDERS[lock_slot_idx(mutex_addr)];
    slot.replace(slot.sequence.load(core::sync::atomic::Ordering::Relaxed), mutex_addr, tid, pc);
}

#[cfg(unix)]
#[inline]
fn clear_lock_holder(mutex_addr: u64, tid: u32) {
    use core::sync::atomic::Ordering;
    let slot = &LOCK_HOLDERS[lock_slot_idx(mutex_addr)];
    let seq = slot.sequence.load(Ordering::Acquire);
    if slot.mutex.load(Ordering::Relaxed) == mutex_addr && slot.holder_tid.load(Ordering::Relaxed) == tid {
        // Conditional on the exact generation we inspected, even for a reused address.
        slot.replace(seq, 0, 0, 0);
    }
}

#[cfg(unix)]
// SAFETY: Caller keeps the initialized mutex live and obeys its type's locking rules.
unsafe extern "C" fn traced_mutex_lock(mutex: *mut blaze_sys::posix::thread::pthread_mutex_t) -> c_int {
    let lr = caller_return_addr();
    let tid = current_thread_id();
    let addr = wide(mutex.addr());
    let (prev_holder_tid, prev_holder_pc) = read_lock_holder(addr);
    let start = now_ns();
    // SAFETY: forwarded from caller with POSIX `pthread_mutex_lock` contract.
    let ret = unsafe { blaze_sys::posix::thread::pthread_mutex_lock(mutex) };
    let end = now_ns();
    if ret == 0 {
        set_lock_holder(addr, tid, lr);
    }
    emit_lossy(Event::sync_wait(
        tid,
        end,
        end.saturating_sub(start),
        addr,
        lr,
        if prev_holder_tid != tid { prev_holder_tid } else { 0 },
        if prev_holder_tid != tid { prev_holder_pc } else { 0 },
    ));
    ret
}

#[cfg(unix)]
// SAFETY: Caller owns the initialized mutex and keeps it live through release.
unsafe extern "C" fn traced_mutex_unlock(mutex: *mut blaze_sys::posix::thread::pthread_mutex_t) -> c_int {
    let addr = wide(mutex.addr());
    clear_lock_holder(addr, current_thread_id());
    // SAFETY: forwarded from caller with POSIX `pthread_mutex_unlock` contract.
    unsafe { blaze_sys::posix::thread::pthread_mutex_unlock(mutex) }
}

/// The most data rows (`How::Data`) one system's table may hold: [`Table::bind`] keeps each
/// row's address in a fixed array, and refuses a table with more.
pub const MOST_DATA_ROWS: usize = 4;

/// A compile-time run's binding (D175): every name through blaze-comptime-sys's table, for the
/// system the code was built for (rule 75: `os` is handed in, never read from the host).
///
/// THREADS: the layer's one cell (blaze-comptime-sys child.rs `LAYER`) is touched only by the
/// thread that installed it and, once `run` starts, by the program's thread. The binder runs on
/// `run`'s CONTROL thread, so it must never touch the cell. Only a data row's binding does
/// (`environ`'s pointer array is built in the layer), so [`Table::bind`] binds every data row
/// of `os` on the installing thread BEFORE `run` starts its threads (the spawn orders those
/// writes before every read), and [`Bind::address`] answers a data row from that list. Every
/// other row is answered from constants (`find`, `function`) or the process's own `dlsym`.
/// This is by construction: a `Table` exists only through `bind`.
#[derive(Clone, Copy, Debug)]
pub struct Table {
    os: Os,
    /// Each data row of `os` and the address the layer gave it, `count` of them.
    data: [(&'static str, usize); MOST_DATA_ROWS],
    count: usize,
}

/// Why a [`Table`] could not be made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableError {
    /// The table of `os` holds more data rows than [`MOST_DATA_ROWS`].
    TooManyData { os: Os, most: usize },
    /// The layer gave no address for data row `name` (it has no word for it: a bug of
    /// blaze-comptime-sys, whose test checks every row has one).
    DataUnbound { name: &'static str, why: Unbound },
}

impl core::fmt::Display for TableError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TableError::TooManyData { os, most } => write!(
                f,
                "blaze-comptime-sys's table for {os:?} holds more than {most} data rows (run_mode/bind.rs `MOST_DATA_ROWS`)"
            ),
            TableError::DataUnbound { name, why } => {
                write!(f, "blaze-comptime-sys's layer gives no word for its data row `{name}` ({why:?}; child.rs `data`)")
            }
        }
    }
}

impl Table {
    /// The table of `os`, its data rows bound now, on the calling thread: call it on the thread
    /// that installed the layer, after `install` and before `run` (the struct's doc).
    pub fn bind(os: Os) -> Result<Table, TableError> {
        let mut table = Table { os, data: [("", 0); MOST_DATA_ROWS], count: 0 };
        for row in NAMES.iter().filter(|row| row.how == How::Data && row.on.has(os)) {
            let dest = table.data.get_mut(table.count)
                .ok_or(TableError::TooManyData { os, most: MOST_DATA_ROWS })?;
            let at = match binding(row.c, os) {
                Ok(Binding::Here(at)) => at,
                Ok(Binding::Own) => return Err(TableError::DataUnbound { name: row.c, why: Unbound::NotInTable }),
                Err(refused) => return Err(TableError::DataUnbound { name: row.c, why: refused.why }),
            };
            *dest = (row.c, at);
            table.count += 1;
        }
        Ok(table)
    }

    /// The table of `os` with NO data row bound (a test with no layer installed): a data row
    /// asked of it is refused by [`Bind::address`].
    #[cfg(test)]
    pub(crate) fn no_data(os: Os) -> Table {
        Table { os, data: [("", 0); MOST_DATA_ROWS], count: 0 }
    }

    /// The system this table answers for.
    pub fn os(&self) -> Os {
        self.os
    }
}

impl Bind for Table {
    fn intercept(&mut self, name: &str) -> Option<u64> {
        #[cfg(unix)]
        if name == "blaze_poll_page" {
            return Some(crate::poll::poll_page_addr());
        }
        let _ = name;
        None
    }

    fn address(&mut self, name: &str, cname: &CStr) -> Result<u64, BindError> {
        // A data row: the address `bind` took on the layer's thread; the cell is not touched.
        if let Some(&(_, at)) = self.data.iter().take(self.count).find(|(row, _)| *row == name) {
            return Ok(wide(at));
        }
        if matches!(find(name, self.os), Ok(row) if row.how == How::Data) {
            return Err(BindError::DataUnbound);
        }
        match binding(name, self.os) {
            Ok(Binding::Here(at)) => Ok(wide(at)),
            // A row the table admits as the process's own (memory, strings, unwinding).
            Ok(Binding::Own) => Dlsym.address(name, cname),
            Err(refused) => Err(match refused.why {
                Unbound::NotInTable => BindError::NotInTable,
                Unbound::OtherSystem { .. } => BindError::OtherSystem,
            }),
        }
    }
}

#[cfg(all(test, unix))]
mod test_read_bind_tests {
    use super::{Bind, Dlsym, LauncherOwn, ObservedBind};
    use crate::observe::test_reads;

    #[test]
    fn test_read_intercepts_are_active_only_when_enabled() {
        let syms = [
            "open",
            "openat",
            "stat",
            "lstat",
            "fstatat",
            "opendir",
            "readdir",
            "closedir",
            "getenv",
            "clock_gettime",
        ];
        // Normal `blaze run` binder (`observe_test_reads == false`) pays zero wrapper overhead.
        let mut plain = LauncherOwn::new(Dlsym);
        for sym in syms {
            assert_eq!(plain.intercept(sym), None, "normal run must not intercept `{sym}`");
        }

        // Test observation binder wires all 10 `test_reads::test_intercept` symbols.
        let mut test_bind = LauncherOwn::new(Dlsym).with_test_reads(true);
        for sym in syms {
            assert_eq!(
                test_bind.intercept(sym),
                test_reads::test_intercept(sym),
                "test mode must bind `{sym}` to test_reads::test_intercept",
            );
        }
        // Core launcher intercepts and unintercepted libc symbols stay intact.
        let create: unsafe extern "C" fn(_, _, _, _) -> _ = crate::threads::create;
        // SAFETY: the signature above coerces the entry to a thin C function pointer.
        assert_eq!(test_bind.intercept("pthread_create"), Some(unsafe { crate::fn_address(create) }));
        assert_eq!(test_bind.intercept("memcpy"), None);

        // When layered under `ObservedBind`, test-mode `getenv` wins over telemetry `traced_getenv`.
        let mut layered = ObservedBind::new(LauncherOwn::new(Dlsym).with_test_reads(true));
        assert_eq!(layered.intercept("getenv"), test_reads::test_intercept("getenv"));
    }
}
