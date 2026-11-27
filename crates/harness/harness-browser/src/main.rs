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
use cef::*;
#[cfg(target_os = "macos")]
use std::ffi::{CString, c_char, c_int, c_void};
#[cfg(target_os = "macos")]
use std::os::unix::fs::PermissionsExt;
#[cfg(target_os = "macos")]
use std::path::{Path, PathBuf};

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("harness-browser: the harness's embedded browser runs on macOS only (crates/harness/README.md)");
    std::process::exit(1)
}

#[cfg(target_os = "macos")]
fn main() {
    let args = args::Args::new();
    let helper = std::env::args().skip(1).any(|a| a.starts_with("--type="));
    let r = if helper { helper_main(&args) } else { browser_main(&args) };
    match r {
        Ok(code) => std::process::exit(code),
        Err(e) => {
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

#[cfg(target_os = "macos")]
fn exe() -> Result<PathBuf, String> {
    std::env::current_exe().map_err(|e| format!("finding this executable's path: {e}"))
}

/// Load the framework at `rel` from the executable's directory, checking it is there first (cef-rs's loader panics on
/// a path that does not resolve).
#[cfg(target_os = "macos")]
fn load_framework(exe: &Path, helper: bool) -> Result<library_loader::LibraryLoader, String> {
    let rel = if helper { "../../.." } else { "../Frameworks" };
    let dir = exe.parent().ok_or_else(|| format!("{} has no parent directory", exe.display()))?;
    let lib = dir.join(rel).join("Chromium Embedded Framework.framework/Chromium Embedded Framework");
    if !lib.exists() {
        return Err(format!(
            "the Chromium Embedded Framework is not at {} (this binary must run from inside Harness Browser.app: \
             uv run --frozen crates/harness/scripts/cef.py '{{\"op\": \"bundle\", \"profile\": \"release\"}}')",
            lib.display()
        ));
    }
    let loader = library_loader::LibraryLoader::new(exe, helper);
    if !loader.load() {
        return Err(format!("cef_load_library refused {}", lib.display()));
    }
    // Pins the C API version the bindings were generated for (CEF checks it against the framework).
    let _ = api_hash(sys::CEF_API_VERSION_LAST, 0);
    Ok(loader)
}

// ---------------------------------------------------------------- helpers

/// The helper's sandbox context (`cef_sandbox_initialize`'s), kept for the process's life.
#[cfg(target_os = "macos")]
struct Sandbox {
    _ctx: *mut c_void,
}

/// Initialise the macOS sandbox before the framework loads, with `libcef_sandbox.dylib` beside the framework.
#[cfg(target_os = "macos")]
fn sandbox(exe: &Path, args: &MainArgs) -> Result<Sandbox, String> {
    let dir = exe.parent().ok_or_else(|| format!("{} has no parent directory", exe.display()))?;
    let lib = dir.join("../../../Chromium Embedded Framework.framework/Libraries/libcef_sandbox.dylib");
    let c = CString::new(lib.as_os_str().as_encoded_bytes()).map_err(|_| format!("{} has a NUL byte", lib.display()))?;
    // SAFETY: dlopen of a path we built; the handle is kept for the process's life (never dlclosed).
    let h = unsafe { libc::dlopen(c.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
    if h.is_null() {
        // SAFETY: dlerror's thread-local message, read at once.
        let why = unsafe { std::ffi::CStr::from_ptr(libc::dlerror()) }.to_string_lossy().into_owned();
        return Err(format!("loading the sandbox library {}: {why}", lib.display()));
    }
    // SAFETY: a symbol of the handle just opened.
    let sym = unsafe { libc::dlsym(h, c"cef_sandbox_initialize".as_ptr()) };
    if sym.is_null() {
        return Err(format!("{} has no cef_sandbox_initialize", lib.display()));
    }
    // SAFETY: cef_sandbox.h's `void* cef_sandbox_initialize(int argc, char** argv)`.
    let init: extern "C" fn(c_int, *mut *mut c_char) -> *mut c_void = unsafe { std::mem::transmute(sym) };
    let ctx = init(args.argc, args.argv);
    if ctx.is_null() {
        return Err(format!("cef_sandbox_initialize ({}) refused to sandbox this helper", lib.display()));
    }
    Ok(Sandbox { _ctx: ctx })
}

#[cfg(target_os = "macos")]
fn helper_main(args: &args::Args) -> Result<i32, String> {
    let exe = exe()?;
    let _sandbox = sandbox(&exe, args.as_main_args())?;
    let _loader = load_framework(&exe, true)?;
    let code = execute_process(Some(args.as_main_args()), None, std::ptr::null_mut());
    if code < 0 {
        return Err(format!("started with --type= but cef_execute_process returned {code} (not a CEF sub-process)"));
    }
    Ok(code)
}

// ---------------------------------------------------------------- the browser process

#[cfg(target_os = "macos")]
fn env(name: &str) -> Result<String, String> {
    std::env::var(name).map_err(|e| format!("{name} is not set ({e}); the harness daemon starts this host with it"))
}

#[cfg(target_os = "macos")]
fn cef_path(p: &Path) -> Result<CefString, String> {
    p.to_str().map(CefString::from).ok_or_else(|| format!("{} is not UTF-8, which CEF's settings cannot carry", p.display()))
}

#[cfg(target_os = "macos")]
/// The browser process. `alloc` is the host's allocator for the process's life: PORT STATE, `main` does not yet hand
/// it (it must come from bstd's `Heap` grant as `heap.shared()`; the report lists the entry as undone).
fn browser_main(args: &args::Args, alloc: host::Al) -> Result<i32, String> {
    use std::os::unix::ffi::OsStrExt;
    let home_text = env("HARNESS_HOME")?;
    let pid_text = env("HARNESS_DAEMON_PID")?;
    let daemon_pid: i32 = pid_text.parse().map_err(|e| format!("HARNESS_DAEMON_PID={pid_text:?} is not a pid: {e}"))?;
    let home_bytes = blaze_own::HostPath::from_bytes(home_text.as_bytes());
    let dir_bytes = harness_proto::browser::dir(home_bytes, alloc);
    let dir = PathBuf::from(std::ffi::OsStr::from_bytes(&dir_bytes));
    let mut home = blaze_own::Vec::with_capacity_in(home_text.len(), alloc);
    home.extend_from_slice(home_text.as_bytes());
    let config = host::Config { home, dir: dir_bytes, daemon_pid, alloc };
    std::fs::create_dir_all(&dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).map_err(|e| format!("chmod 0700 {}: {e}", dir.display()))?;
    let profile = dir.join("profile");
    std::fs::create_dir_all(&profile).map_err(|e| format!("creating {}: {e}", profile.display()))?;

    let exe = exe()?;
    let _loader = load_framework(&exe, false)?;
    app_class::install().map_err(|e| blaze_text::Shown(&e).to_string())?;

    let settings = Settings {
        no_sandbox: 0,
        windowless_rendering_enabled: 1,
        root_cache_path: cef_path(&dir)?,
        cache_path: cef_path(&profile)?,
        persist_session_cookies: 1,
        log_file: cef_path(&dir.join("cef.log"))?,
        remote_debugging_port: 0,
        keychain_service_name: CefString::from("Harness Browser Safe Storage"),
        keychain_account_name: CefString::from("Harness Browser"),
        ..Default::default()
    };
    // The process handler carries the configuration to `host::start` (OnContextInitialized).
    let mut app = handlers::app(config);
    if initialize(Some(args.as_main_args()), Some(&settings), Some(&mut app), std::ptr::null_mut()) != 1 {
        return Err(format!("cef_initialize failed (its log: {})", dir.join("cef.log").display()));
    }
    // Waits for: quit_message_loop (host::stop_loop: the daemon exited, a Quit, or every view closed after one).
    run_message_loop();
    host::teardown();
    shutdown();
    Ok(0)
}
