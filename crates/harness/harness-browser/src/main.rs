//! `harness-browser`: the harness's embedded Chromium (README.md). One binary is both CEF's browser process (`Harness
//! Browser.app/Contents/MacOS/Harness Browser`, started by the daemon) and every helper (`... Helper (Renderer).app` and
//! the rest, started by Chromium with `--type=`).
//!
//! Modules:
//! - host: the UI thread's state (views, connections, the app's port), the command queue, every step.
//! - handlers: CEF's interfaces (app, browser process, per-view client and handlers, DevTools observer, tasks,
//!   the manage window's delegates).
//! - kernel: the Unix socket (accept, per-connection reader and writer threads).
//! - app_link: the app's Mach messages.
//! - ring: Metal blits into each watched view's ring of IOSurfaces.
//! - cdp_ids, keys, ui: sans-IO cores (DevTools id renumbering; Mac key codes to CEF key events; a UI view's origin).
//! - extensions: the profile's installed extensions.
//! - manage: the Chrome-style manage window.
//! - app_class: the NSApplication subclass CEF requires on macOS.
//! - parent: the kqueue watch on the daemon's pid.
//!
//! macOS only: every item is gated on it, and off macOS the binary is the stub `main` below, so blaze's workspace
//! check and tests on Linux pass over it (CEF and its bindings are macOS dependencies alone, Cargo.toml).
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

#[cfg(target_os = "macos")]
mod app_class;
#[cfg(target_os = "macos")]
mod app_link;
#[cfg(target_os = "macos")]
mod cdp_ids;
#[cfg(target_os = "macos")]
mod disk;
#[cfg(target_os = "macos")]
mod extensions;
#[cfg(target_os = "macos")]
mod handlers;
#[cfg(target_os = "macos")]
mod host;
#[cfg(target_os = "macos")]
mod kernel;
#[cfg(target_os = "macos")]
mod keys;
#[cfg(target_os = "macos")]
mod location;
#[cfg(target_os = "macos")]
mod manage;
#[cfg(target_os = "macos")]
mod parent;
#[cfg(target_os = "macos")]
mod places;
#[cfg(target_os = "macos")]
mod ring;
#[cfg(target_os = "macos")]
mod slots;
#[cfg(target_os = "macos")]
mod ui;

#[cfg(target_os = "macos")]
use blaze_text::{Put, PutDisplay, Show, Writes};
#[cfg(target_os = "macos")]
use cef::*;
#[cfg(target_os = "macos")]
use core::ffi::{c_char, c_int, c_void};
#[cfg(target_os = "macos")]
use harness_mach::c_str;
#[cfg(target_os = "macos")]
use std::ffi::CString;
#[cfg(target_os = "macos")]
use std::os::unix::ffi::OsStrExt;
#[cfg(target_os = "macos")]
use std::os::unix::fs::PermissionsExt;
#[cfg(target_os = "macos")]
use std::path::{Path, PathBuf};

#[cfg(target_os = "macos")]
use crate::extensions::Lossy;

/// Contain panics from our CEF and Objective-C handler bodies before returning to the caller.
#[cfg(target_os = "macos")]
fn callback<T>(fallback: T, f: impl FnOnce() -> T) -> T {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(value) => value,
        Err(payload) => {
            // Release the payload's resources unless its destructor itself panics.
            if let Err(second) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(payload))) {
                core::mem::forget(second);
            }
            fallback
        }
    }
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("harness-browser: the harness's embedded browser runs on macOS only (crates/harness/README.md)");
    std::process::exit(1)
}

/// The program's entry, the one place that names the process heap (`Heap::process`, a plain binary's `fn main`).
/// Not bstd's `rt::run_with_heap`: CEF owns the main thread's run loop and the process's exit
/// (`cef_execute_process`, `cef_run_message_loop`), so bstd's world and pool around `main` would sit unused while
/// CEF runs. The browser process's allocator is the heap's shared handle (`heap.shared()`), handed down.
#[cfg(target_os = "macos")]
fn main() {
    let heap = blaze_own::Heap::process();
    let args = args::Args::new();
    let helper = std::env::args().skip(1).any(|a| a.starts_with("--type="));
    let r = if helper { helper_main(&args) } else { browser_main(&args, heap.shared()) };
    match r {
        Ok(code) => std::process::exit(code),
        Err(e) => {
            let e = blaze_text::Shown(&e);
            if helper {
                eprintln!("harness-browser helper failed: {e}");
            } else {
                // The daemon reads this line on stdout (crates/harness/harness/src/browser.rs).
                println!("harness-browser failed: {e}");
                eprintln!("harness-browser failed: {e}");
            }
            std::process::exit(1);
        }
    }
}

/// What stopped the process before CEF ran, naming the path, the variable or the call.
#[cfg(target_os = "macos")]
enum MainError {
    Exe(std::io::Error),
    NoParent { exe: PathBuf },
    NoFramework { lib: PathBuf },
    LoadRefused { lib: PathBuf },
    Nul { lib: PathBuf },
    SandboxLoad { lib: PathBuf, why: CString },
    NoSandboxInit { lib: PathBuf },
    NoSandboxDestroy { lib: PathBuf },
    SandboxRefused { lib: PathBuf },
    NotSubprocess { code: i32 },
    Env { name: &'static str, error: std::env::VarError },
    Pid { text: String, error: core::num::ParseIntError },
    CreateDir { path: PathBuf, error: std::io::Error },
    Chmod { path: PathBuf, error: std::io::Error },
    NotUtf8 { path: PathBuf },
    Install(app_class::InstallError),
    Initialize { log: PathBuf },
}

#[cfg(target_os = "macos")]
fn path_text<'p, P: Put + ?Sized>(out: &'p mut P, path: &Path) -> &'p mut P {
    out.show(&Lossy(path.as_os_str().as_bytes()))
}

#[cfg(target_os = "macos")]
impl Show for MainError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Exe(e) => out.str("finding this executable's path: ").put_display(e),
            Self::NoParent { exe } => path_text(out, exe).str(" has no parent directory"),
            Self::NoFramework { lib } => path_text(out.str("the Chromium Embedded Framework is not at "), lib).str(
                " (this binary must run from inside Harness Browser.app: \
                 uv run --frozen crates/harness/scripts/cef.py '{\"op\": \"bundle\", \"profile\": \"release\"}')",
            ),
            Self::LoadRefused { lib } => path_text(out.str("cef_load_library refused "), lib),
            Self::Nul { lib } => path_text(out, lib).str(" has a NUL byte"),
            Self::SandboxLoad { lib, why } => path_text(out.str("loading the sandbox library "), lib).str(": ").show(&Lossy(why.as_bytes())),
            Self::NoSandboxInit { lib } => path_text(out, lib).str(" has no cef_sandbox_initialize"),
            Self::NoSandboxDestroy { lib } => path_text(out, lib).str(" has no cef_sandbox_destroy"),
            Self::SandboxRefused { lib } => path_text(out.str("cef_sandbox_initialize ("), lib).str(") refused to sandbox this helper"),
            Self::NotSubprocess { code } => {
                out.str("started with --type= but cef_execute_process returned ").int(*code).str(" (not a CEF sub-process)")
            }
            Self::Env { name, error } => out.str(name).str(" is not set (").put_display(error).str("); the harness daemon starts this host with it"),
            Self::Pid { text, error } => out.str("HARNESS_DAEMON_PID=").escaped(text).str(" is not a pid: ").put_display(error),
            Self::CreateDir { path, error } => path_text(out.str("creating "), path).str(": ").put_display(error),
            Self::Chmod { path, error } => path_text(out.str("chmod 0700 "), path).str(": ").put_display(error),
            Self::NotUtf8 { path } => path_text(out, path).str(" is not UTF-8, which CEF's settings cannot carry"),
            Self::Install(e) => out.show(e),
            Self::Initialize { log } => path_text(out.str("cef_initialize failed (its log: "), log).str(")"),
        };
    }
}

/// This executable's path. bstd has no `current_exe` (a gap in the report).
#[cfg(target_os = "macos")]
fn exe() -> Result<PathBuf, MainError> {
    std::env::current_exe().map_err(MainError::Exe)
}

#[cfg(target_os = "macos")]
fn parent(exe: &Path) -> Result<&Path, MainError> {
    exe.parent().ok_or_else(|| MainError::NoParent { exe: exe.to_path_buf() })
}

/// Load the framework at `rel` from the executable's directory, checking it is there first (cef-rs's loader panics on
/// a path that does not resolve).
#[cfg(target_os = "macos")]
fn load_framework(exe: &Path, helper: bool) -> Result<library_loader::LibraryLoader, MainError> {
    let rel = if helper { "../../.." } else { "../Frameworks" };
    let lib = parent(exe)?.join(rel).join("Chromium Embedded Framework.framework/Chromium Embedded Framework");
    if !lib.exists() {
        return Err(MainError::NoFramework { lib });
    }
    let loader = library_loader::LibraryLoader::new(exe, helper);
    if !loader.load() {
        return Err(MainError::LoadRefused { lib });
    }
    // Pins the C API version the bindings were generated for (CEF checks it against the framework).
    let _ = api_hash(sys::CEF_API_VERSION_LAST, 0);
    Ok(loader)
}

// ---------------------------------------------------------------- helpers

/// The helper drops the sandbox after CEF unloads and before returning to main.
#[cfg(target_os = "macos")]
struct Sandbox {
    ctx: *mut c_void,
    destroy: unsafe extern "C" fn(*mut c_void),
    _library: SandboxLibrary,
}

#[cfg(target_os = "macos")]
impl Drop for Sandbox {
    fn drop(&mut self) {
        // SAFETY: this owns one successful initialization. Its matching destructor
        // is resolved from _library, which remains loaded until this call returns.
        unsafe { (self.destroy)(self.ctx) };
    }
}

#[cfg(target_os = "macos")]
struct SandboxLibrary(*mut c_void);

#[cfg(target_os = "macos")]
impl Drop for SandboxLibrary {
    fn drop(&mut self) {
        // SAFETY: we own one successful dlopen. Any initialized context was destroyed before this drop.
        unsafe { libc::dlclose(self.0) };
    }
}

/// Initialise the macOS sandbox before the framework loads, with `libcef_sandbox.dylib` beside the framework. libc's
/// dlopen: bstd has none (a gap in the report).
#[cfg(target_os = "macos")]
fn sandbox(exe: &Path, args: &MainArgs) -> Result<Sandbox, MainError> {
    let lib = parent(exe)?.join("../../../Chromium Embedded Framework.framework/Libraries/libcef_sandbox.dylib");
    let Ok(c) = CString::new(lib.as_os_str().as_bytes()) else { return Err(MainError::Nul { lib }) };
    // SAFETY: c is a live NUL-terminated path and both flags are valid on macOS.
    let h = unsafe { libc::dlopen(c.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    if h.is_null() {
        // SAFETY: dlerror takes no arguments. Its non-null thread-local C string is copied immediately.
        let why = unsafe {
            let message = libc::dlerror();
            if message.is_null() { c_str!("dlopen failed without a diagnostic").to_owned() } else { core::ffi::CStr::from_ptr(message).to_owned() }
        };
        return Err(MainError::SandboxLoad { lib, why });
    }
    let library = SandboxLibrary(h);
    // SAFETY: library owns the live handle and the static symbol name is NUL-terminated.
    let sym = unsafe { libc::dlsym(library.0, c_str!("cef_sandbox_initialize").as_ptr()) };
    if sym.is_null() {
        return Err(MainError::NoSandboxInit { lib });
    }
    // SAFETY: the live library handle owns both symbols. Resolve cleanup before creating a context.
    let destroy = unsafe { libc::dlsym(library.0, c_str!("cef_sandbox_destroy").as_ptr()) };
    if destroy.is_null() {
        return Err(MainError::NoSandboxDestroy { lib });
    }
    // SAFETY: cef_sandbox_destroy takes the opaque context pointer and returns void (cef_sandbox.h).
    let destroy: unsafe extern "C" fn(*mut c_void) = unsafe { core::mem::transmute(destroy) };
    // SAFETY: cef_sandbox.h specifies this ABI. The library and CEF's argument storage are live through the call.
    let ctx = unsafe {
        let init: unsafe extern "C" fn(c_int, *mut *mut c_char) -> *mut c_void = core::mem::transmute(sym);
        init(args.argc, args.argv)
    };
    if ctx.is_null() {
        return Err(MainError::SandboxRefused { lib });
    }
    Ok(Sandbox { ctx, destroy, _library: library })
}

#[cfg(target_os = "macos")]
fn helper_main(args: &args::Args) -> Result<i32, MainError> {
    let exe = exe()?;
    let _sandbox = sandbox(&exe, args.as_main_args())?;
    let _loader = load_framework(&exe, true)?;
    let code = execute_process(Some(args.as_main_args()), None, core::ptr::null_mut());
    if code < 0 {
        return Err(MainError::NotSubprocess { code });
    }
    Ok(code)
}

// ---------------------------------------------------------------- the browser process

/// One variable the daemon starts the host with. std's env: bstd's `Env` lives in its world, which CEF's entry does
/// not run in (see `main`).
#[cfg(target_os = "macos")]
fn env(name: &'static str) -> Result<String, MainError> {
    std::env::var(name).map_err(|error| MainError::Env { name, error })
}

#[cfg(target_os = "macos")]
fn cef_path(p: &Path) -> Result<CefString, MainError> {
    p.to_str().map(CefString::from).ok_or_else(|| MainError::NotUtf8 { path: p.to_path_buf() })
}

/// The browser process; `alloc` is the host's allocator for the process's life (`main`'s `heap.shared()`).
#[cfg(target_os = "macos")]
fn browser_main(args: &args::Args, alloc: host::Al) -> Result<i32, MainError> {
    let home_text = env("HARNESS_HOME")?;
    let pid_text = env("HARNESS_DAEMON_PID")?;
    let daemon_pid: i32 = match pid_text.parse() {
        Ok(p) => p,
        Err(error) => return Err(MainError::Pid { text: pid_text, error }),
    };
    let home_bytes = blaze_own::HostPath::from_bytes(home_text.as_bytes());
    let dir_bytes = harness_proto::browser::dir(home_bytes, alloc);
    let dir = PathBuf::from(std::ffi::OsStr::from_bytes(&dir_bytes));
    let mut home = blaze_own::Vec::with_capacity_in(home_text.len().min(4096), alloc);
    home.extend_from_slice(home_text.as_bytes());
    let config = host::Config { home, dir: dir_bytes, daemon_pid, alloc };
    std::fs::create_dir_all(&dir).map_err(|error| MainError::CreateDir { path: dir.clone(), error })?;
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).map_err(|error| MainError::Chmod { path: dir.clone(), error })?;
    let profile = dir.join("profile");
    std::fs::create_dir_all(&profile).map_err(|error| MainError::CreateDir { path: profile.clone(), error })?;

    let exe = exe()?;
    let _loader = load_framework(&exe, false)?;
    app_class::install().map_err(MainError::Install)?;

    let log = dir.join("cef.log");
    let settings = Settings {
        no_sandbox: 0,
        windowless_rendering_enabled: 1,
        root_cache_path: cef_path(&dir)?,
        cache_path: cef_path(&profile)?,
        persist_session_cookies: 1,
        log_file: cef_path(&log)?,
        remote_debugging_port: 0,
        keychain_service_name: CefString::from("Harness Browser Safe Storage"),
        keychain_account_name: CefString::from("Harness Browser"),
        ..Default::default()
    };
    // The process handler carries the configuration to `host::start` (OnContextInitialized).
    let mut app = handlers::app(config);
    if initialize(Some(args.as_main_args()), Some(&settings), Some(&mut app), core::ptr::null_mut()) != 1 {
        return Err(MainError::Initialize { log });
    }
    // Waits for: quit_message_loop (host::stop_loop: the daemon exited, a Quit, or every view closed after one).
    run_message_loop();
    host::teardown();
    shutdown();
    Ok(0)
}
