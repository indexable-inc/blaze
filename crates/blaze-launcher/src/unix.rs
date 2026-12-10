//! blaze's launcher: the process a program runs in under `blaze run` and `blaze test`
//! (docs/plan/design/launcher.md, section 2).
//!
//! The file a program runs from is a clone of this binary; beside it, the sidecar
//! `<exe>.blaze-program` names the program and the socket of the process that serves its code
//! records. Started, with the program's own arguments and environment, the launcher:
//!
//! 1. reads the sidecar and connects to the socket it names; with nothing listening there it
//!    stops and says so;
//! 2. maps its code area and starts its control thread, which says `Hello` and from then on
//!    is the one thread that writes code (`blaze_launch_rt::control`);
//! 3. waits for the word to start, runs the program's initializers as the system's loader
//!    would (`argc`, `argv`, `envp`), and calls its `main(argc, argv)` on this, the process's
//!    first thread;
//! 4. ends with what `main` returned, through `exit`, as a linked program's start code does.
//!
//! The program is this process: its arguments, environment, descriptors, signals and exit
//! status are the process's own, and nothing of it runs anywhere else. No function of it has
//! code here until it is first called.
//!
//! Told to start again (an edit that cannot be applied to a running program), the control
//! thread `execv`s this file with the same arguments: the same process id and terminal.

// The launcher's own messages go to its stderr, as a loader's do: it has no other channel.
use crate::comptime;

use std::env;
use std::ffi::{CString, OsStr, OsString, c_char, c_int};
use std::io::Write;
use std::os::fd::OwnedFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};

use blaze_launch::wire::ProgramId;
use blaze_launch_rt::{Config, Driver, Loaded};
use blaze_sys::posix::io::{ClockId, clock_gettime, close_on_exec, nanosleep, set_close_on_exec, write};
use blaze_sys::posix::signal::exit_now;
use blaze_sys::{Errno, Fd, Timespec};
use blaze_text::adapt::PutDisplay as _;
use blaze_text::{Put, Show, Writes};

/// The exit status of a launcher that could not start its program: as a shell's for a
/// command it could not run.
const CANNOT_RUN: i32 = 127;

/// The process's standard error: the launcher's one channel, as a loader's.
const STDERR: Fd = Fd::new(2);

const LAUNCH_VARS: &[&str] = &[
    "BLAZE_LAUNCH_FD",
    "BLAZE_LAUNCH_STORE",
    "BLAZE_LAUNCH_ENTRY",
    "BLAZE_LAUNCH_NATIVE",
    "BLAZE_LAUNCH_UNWOUND_FILE",
    "BLAZE_LAUNCH_SANDBOX_TEMP",
    "BLAZE_LAUNCH_BINS_DIR",
    "BLAZE_LAUNCH_BINS_SOCK_DIR",
    "BLAZE_LAUNCH_BIN_MAP",
    "BLAZE_LAUNCH_WORKSPACE",
    blaze_launch::grants::VAR,
    blaze_launch::telemetry::VAR,
    "BLAZE_LAUNCH_EXPLORE",
    "BLAZE_ALLOC_SAMPLE_BYTES",
];

/// Code given back and made inaccessible, read by the process's fault handler.
static RETIRED: blaze_launch_rt::retired::Table<{ 1 << 14 }> = blaze_launch_rt::retired::Table::new();

/// Writes `parts`, in order, to standard error, each whole. Only the launcher's last words
/// go through it: every caller ends the process next, so a write the system refuses (other
/// than an interrupted one, which is made again) ends the words there and nothing else.
fn say(parts: &[&[u8]]) {
    for part in parts {
        let mut rest: &[u8] = part;
        while !rest.is_empty() {
            match write(STDERR, rest) {
                Ok(0) => return,
                Ok(wrote) => rest = rest.get(wrote..).unwrap_or(&[]),
                Err(Errno::Intr) => {}
                Err(_) => return,
            }
        }
    }
}

/// Says `why` and ends the process with `status`.
fn stop(status: i32, why: &str) -> ! {
    // The process ends below whether or not its last words could be written.
    say(&[b"blaze: ", why.as_bytes(), b"\n"]);
    std::process::exit(status)
}

/// [`stop`] for a run whose program already ran: says `why`, flushes stdio and leaves by
/// `_exit`, so dyld TLS destructors cannot try JIT stub resolution after the control thread
/// stopped.
fn stop_now(status: i32, why: &str) -> ! {
    // The process ends below whether or not its last words could be written.
    say(&[b"blaze: ", why.as_bytes(), b"\n"]);
    // SAFETY: flushes every C stdio stream; it takes no memory of ours.
    unsafe {
        blaze_sys::posix::io::fflush(core::ptr::null_mut());
    }
    exit_now(status)
}

/// What a sidecar says.
enum Sidecar {
    /// Legacy daemon sidecar: `socket` + `program` (64 hex digits).
    Daemon {
        /// The socket of the process that serves the program's code records.
        socket: PathBuf,
        program: ProgramId,
    },
    /// `mode=run` stub sidecar (e.g. `blaze test` `CARGO_BIN_EXE_*` launcher stubs): connects to
    /// `socket`, writes the 16-byte little-endian `[bin, owner_suite, owner_row, image_gen]`
    /// handshake, optionally maps a content-addressed `BZBI01` warm-boot image via
    /// `BLAZE_LAUNCH_IMAGE`, then speaks the `run_mode` wire protocol (`blaze_launch::wire::run`)
    /// directly over that stream.
    Run {
        socket: PathBuf,
        bin: u32,
        owner: (u32, u32),
        store: PathBuf,
        entry: OsString,
        native: Option<OsString>,
        image: Option<PathBuf>,
        image_digest: Option<[u8; 64]>,
        image_gen: u32,
    },
    /// `mode=jit-exec` self-describing executable produced by default `blaze build`: re-execs
    /// `blaze jit-exec --exe <self> --arg0 <argv[0]> --manifest <hex> -- <user args...>`, which
    /// opens the pinned CAS build directly and spawns `<self>` with `BLAZE_LAUNCH_FD=3`.
    JitExec {
        blaze: PathBuf,
        raw_manifest: String,
    },
}

/// Decodes an even-length hex string into a `PathBuf` using a stack buffer (used for `store_hex=`
/// so arbitrary Unix paths containing newlines or non-UTF-8 bytes survive line-oriented sidecars).
fn hex_path(hex: &str) -> Option<PathBuf> {
    let mut buf = [0u8; 4096];
    let len = blaze_hex::decode_into(hex.as_bytes(), &mut buf).ok()?;
    Some(PathBuf::from(OsStr::from_bytes(&buf[..len])))
}

/// Capacity and tags of the in-binary stub configuration slot patched by `blaze test` when creating
/// self-describing `CARGO_BIN_EXE_*` launcher stubs (owned by `blaze_launch`).
use blaze_launch::{
    STUB_SLOT_HEADER, STUB_SLOT_MAGIC, STUB_SLOT_PATCHED, STUB_SLOT_SIZE,
    STUB_SLOT_UNPATCHED_HEADER,
};

#[repr(C)]
struct StubSlotBytes {
    header: [u8; 32],
    rest: [u8; STUB_SLOT_SIZE - 32],
}

#[repr(C, align(4096))]
pub struct EmbeddedStubSlot(core::cell::UnsafeCell<StubSlotBytes>);

// SAFETY: `EMBEDDED_STUB_SLOT` is patched offline in the stub executable before process start
// and is only ever read at startup (never mutated at runtime).
unsafe impl Sync for EmbeddedStubSlot {}

#[unsafe(no_mangle)]
#[used]
pub static EMBEDDED_STUB_SLOT: EmbeddedStubSlot = EmbeddedStubSlot(core::cell::UnsafeCell::new(StubSlotBytes {
    // Magic (16 bytes) + unpatched tag (16 bytes). `blaze test` locates this exact 36-byte header
    // (including the trailing 0u32 length) once in `blaze-launcher`, replaces the tag with
    // `STUB_SLOT_PATCHED`, and writes the length + UTF-8 config payload so stubs stay runnable
    // even if copied to another path without an adjacent `.blaze-program` file.
    header: STUB_SLOT_UNPATCHED_HEADER,
    rest: [0u8; STUB_SLOT_SIZE - 32],
}));

/// Returns `true` when this binary carries a patched `EMBEDDED_STUB_SLOT` (a `CARGO_BIN_EXE_*`
/// stub or default `blaze build` JIT executable), so user flags like `--viewer` are forwarded to
/// the program instead of intercepted by `blaze-launcher`'s own helper flags.
fn has_patched_stub_slot() -> bool {
    let ptr: *const StubSlotBytes = core::hint::black_box(EMBEDDED_STUB_SLOT.0.get().cast_const());
    // SAFETY: `EMBEDDED_STUB_SLOT` is a `'static`, 4096-byte aligned `StubSlotBytes` of
    // `STUB_SLOT_SIZE` bytes, never mutated at runtime.
    let slot: &[u8] = unsafe { core::slice::from_raw_parts(ptr.cast::<u8>(), STUB_SLOT_SIZE) };
    slot.get(..16) == Some(STUB_SLOT_MAGIC.as_slice()) && slot.get(16..32) == Some(STUB_SLOT_PATCHED.as_slice())
}

fn parse_owner_field(label: &str, raw: &str) -> Result<(u32, u32), String> {
    let (s, r) = raw.split_once(':').ok_or_else(|| {
        format!("the sidecar {label} names owner `{raw}`, expected `<suite>:<row>`")
    })?;
    let suite = s.parse::<u32>().map_err(|_| {
        format!("the sidecar {label} names owner suite `{s}`, which is no u32")
    })?;
    let row = r.parse::<u32>().map_err(|_| {
        format!("the sidecar {label} names owner row `{r}`, which is no u32")
    })?;
    Ok((suite, row))
}

fn sidecar_path_for(exe: &Path) -> PathBuf {
    let mut path = exe.as_os_str().to_owned();
    path.push(".blaze-program");
    PathBuf::from(path)
}

/// Reads an optional adjacent `<exe>.blaze-program` per-row overlay sidecar for a shared
/// `EMBEDDED_STUB_SLOT` `mode=run` stub. Returns `Ok(None)` strictly on `NotFound` (e.g. when a
/// test copied `CARGO_BIN_EXE_<name>` without the sidecar); any other I/O error fails loudly.
fn read_optional_row_sidecar(exe: &Path) -> Result<Option<(String, String)>, String> {
    let direct = sidecar_path_for(exe);
    match std::fs::read_to_string(&direct) {
        Ok(text) => return Ok(Some((direct.display().to_string(), text))),
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => {}
        Err(why) => {
            return Err(format!("the row sidecar {} does not read: {why}", direct.display()));
        }
    }
    if let Ok(canon) = std::fs::canonicalize(exe)
        && canon != exe
    {
        let resolved = sidecar_path_for(&canon);
        match std::fs::read_to_string(&resolved) {
            Ok(text) => return Ok(Some((resolved.display().to_string(), text))),
            Err(why) if why.kind() == std::io::ErrorKind::NotFound => {}
            Err(why) => {
                return Err(format!("the row sidecar {} does not read: {why}", resolved.display()));
            }
        }
    }
    Ok(None)
}

/// Reads the stub's embedded configuration slot when patched by `blaze test`, otherwise reads the
/// adjacent `<exe>.blaze-program` sidecar (`name=value` per line). For `mode=run` stubs using a
/// shared signed launcher binary, an adjacent `<exe>.blaze-program` supplies per-row `owner=` and
/// optional `image_hex=`/`image_gen=` fields without copying or re-signing the launcher per row.
fn sidecar(exe: &Path) -> Result<Sidecar, String> {
    // Pass the slot pointer through `black_box` so LLVM cannot constant-fold the initial bytes
    // even under LTO.
    let ptr: *const StubSlotBytes = core::hint::black_box(EMBEDDED_STUB_SLOT.0.get().cast_const());
    // SAFETY: `EMBEDDED_STUB_SLOT` is a `'static`, 4096-byte aligned `StubSlotBytes` of
    // `STUB_SLOT_SIZE` bytes, never mutated at runtime.
    let slot: &[u8] = unsafe { core::slice::from_raw_parts(ptr.cast::<u8>(), STUB_SLOT_SIZE) };
    let (label, owned_text, from_embedded);
    let text: &str = if slot.get(..16) == Some(STUB_SLOT_MAGIC.as_slice())
        && slot.get(16..32) == Some(STUB_SLOT_PATCHED.as_slice())
    {
        let Some(&[b0, b1, b2, b3]) = slot.get(32..36) else {
            return Err(format!("{} has a truncated embedded stub header", exe.display()));
        };
        let Ok(len) = usize::try_from(u32::from_le_bytes([b0, b1, b2, b3])) else {
            return Err(format!("{} has an out-of-range embedded stub length", exe.display()));
        };
        let end = match STUB_SLOT_HEADER.checked_add(len) {
            Some(end) if end <= STUB_SLOT_SIZE => end,
            _ => return Err(format!("{} has an invalid embedded stub length ({len})", exe.display())),
        };
        let Some(payload) = slot.get(STUB_SLOT_HEADER..end) else {
            return Err(format!("{} has an unreadable embedded stub payload", exe.display()));
        };
        label = exe.display().to_string();
        from_embedded = true;
        core::str::from_utf8(payload)
            .map_err(|why| format!("{} has non-UTF-8 embedded stub config: {why}", exe.display()))?
    } else {
        let path = sidecar_path_for(exe);
        owned_text = std::fs::read_to_string(&path).map_err(|why| {
            format!(
                "{} is a clone of blaze's launcher and its sidecar {} does not read: {why}. Run it with \
                 `blaze run`",
                exe.display(),
                path.display()
            )
        })?;
        label = path.display().to_string();
        from_embedded = false;
        &owned_text
    };

    let line = |name: &str| text.lines().find_map(|line| line.strip_prefix(name)?.strip_prefix('='));
    let field = |name: &str| {
        line(name).ok_or_else(|| format!("the sidecar {label} has no `{name}`: run the program with `blaze run`"))
    };
    if line("mode") == Some("jit-exec") {
        let blaze_hex = line("blaze_hex")
            .ok_or_else(|| format!("the JIT executable {label} has no `blaze_hex`: rebuild with `blaze build`"))?;
        let blaze = hex_path(blaze_hex)
            .ok_or_else(|| format!("the JIT executable {label} has malformed `blaze_hex`: rebuild with `blaze build`"))?;
        return Ok(Sidecar::JitExec { blaze, raw_manifest: text.to_owned() });
    }
    let socket = PathBuf::from(field("socket")?);
    if line("mode") == Some("run") {
        let bin_raw = field("bin")?;
        let bin = bin_raw.parse::<u32>().map_err(|_| {
            format!("the sidecar {label} names bin `{bin_raw}`, which is no u32")
        })?;
        let mut owner = match line("owner") {
            None => (u32::MAX, u32::MAX),
            Some(raw) => parse_owner_field(&label, raw)?,
        };
        let store = match line("store_hex") {
            Some(hex) => hex_path(hex).ok_or_else(|| {
                format!("the sidecar {label} has malformed `store_hex`")
            })?,
            None => PathBuf::from(field("store")?),
        };
        let entry = OsString::from(field("entry")?);
        let native = line("native").map(OsString::from);
        let mut image = match line("image_hex") {
            Some(hex) => Some(hex_path(hex).ok_or_else(|| {
                format!("the sidecar {label} has malformed `image_hex`")
            })?),
            None => None,
        };
        let parse_digest = |raw: &str| -> Option<[u8; 64]> {
            let bytes = raw.as_bytes();
            if bytes.len() == 64 && bytes.iter().all(u8::is_ascii_hexdigit) {
                let mut arr = [0u8; 64];
                arr.copy_from_slice(bytes);
                return Some(arr);
            }
            None
        };
        let mut bad_digest = false;
        let mut image_digest = match line("image_digest") {
            Some(raw) => match parse_digest(raw) {
                Some(arr) => Some(arr),
                None => {
                    bad_digest = true;
                    None
                }
            },
            None => None,
        };
        let mut image_gen = match line("image_gen") {
            Some(raw) => raw.parse::<u32>().map_err(|_| {
                format!("the sidecar {label} names image_gen `{raw}`, which is no u32")
            })?,
            None => 0,
        };
        if from_embedded
            && let Some((row_label, row_text)) = read_optional_row_sidecar(exe)?
        {
            let row_line = |name: &str| row_text.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix('='));
            if let Some(raw) = row_line("owner") {
                owner = parse_owner_field(&row_label, raw)?;
            }
            if let Some(hex) = row_line("image_hex") {
                image = Some(hex_path(hex).ok_or_else(|| {
                    format!("the row sidecar {row_label} has malformed `image_hex`")
                })?);
            }
            if let Some(raw) = row_line("image_digest") {
                match parse_digest(raw) {
                    Some(arr) => {
                        image_digest = Some(arr);
                        bad_digest = false;
                    }
                    None => bad_digest = true,
                }
            }
            if let Some(raw) = row_line("image_gen") {
                image_gen = raw.parse::<u32>().map_err(|_| {
                    format!("the row sidecar {row_label} names image_gen `{raw}`, which is no u32")
                })?;
            }
        }
        if bad_digest || image.is_some() != (image_gen > 0) || image.is_some() != image_digest.is_some() {
            return Err(format!(
                "the sidecar {label} has malformed or mismatched `image_hex` / `image_digest` / `image_gen` ({image_gen})"
            ));
        }
        return Ok(Sidecar::Run { socket, bin, owner, store, entry, native, image, image_digest, image_gen });
    }
    let hex = field("program")?;
    let Ok(id) = blaze_hex::decode_array::<32>(hex.as_bytes()) else {
        return Err(format!(
            "the sidecar {label} names program `{hex}`, which is no 64 hex digits: run the program with `blaze run`"
        ));
    };
    Ok(Sidecar::Daemon { socket, program: ProgramId(id) })
}

/// The path this process was started from, read once at its start: a new file may be placed
/// at the path while the program runs, and the file this process maps is then one the system
/// no longer names.
static STARTED_FROM: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();

/// Boots a self-describing JIT-on-call executable produced by default `blaze build`: replaces this
/// process image with `blaze jit-exec --exe <self> --arg0 <argv[0]> --manifest <hex> -- <args...>`,
/// preserving PID, environment, working directory, stdio, and process group. `blaze jit-exec` opens
/// the pinned CAS answer and spawns `<self>` with `BLAZE_LAUNCH_FD=3`.
fn exec_jit_built(blaze: &Path, exe: &Path, raw_manifest: &str) -> ! {
    let manifest_hex = blaze_hex::Hex(raw_manifest.as_bytes()).to_string().into_bytes();
    let to_cstr = |label: &str, bytes: Vec<u8>| -> CString {
        CString::new(bytes).unwrap_or_else(|_| {
            stop(CANNOT_RUN, &format!("{} cannot boot JIT executable: {label} contains a NUL byte", exe.display()))
        })
    };
    let blaze_c = to_cstr("blaze path", blaze.as_os_str().as_bytes().to_vec());
    let exe_c = to_cstr("executable path", exe.as_os_str().as_bytes().to_vec());
    let mut raw_args = std::env::args_os();
    let arg0_bytes = raw_args
        .next()
        .map_or_else(|| exe.as_os_str().as_bytes().to_vec(), |a| a.into_vec());
    let arg0_c = to_cstr("argv[0]", arg0_bytes);
    let manifest_c = to_cstr("manifest", manifest_hex);

    let mut args: Vec<CString> = Vec::new();
    args.push(blaze_c.clone());
    args.push(CString::new("jit-exec").expect("static"));
    args.push(CString::new("--exe").expect("static"));
    args.push(exe_c);
    args.push(CString::new("--arg0").expect("static"));
    args.push(arg0_c);
    args.push(CString::new("--manifest").expect("static"));
    args.push(manifest_c);
    args.push(CString::new("--").expect("static"));
    for (idx, arg) in raw_args.enumerate() {
        args.push(to_cstr(&format!("argument {}", idx + 1), arg.into_vec()));
    }
    let mut argv: Vec<*const c_char> = args.iter().map(|s| s.as_ptr()).collect();
    argv.push(core::ptr::null());
    // SAFETY: `blaze_c` and every element of `argv` are valid NUL-terminated C strings alive across
    // the call, and `argv` is NULL-terminated. The process environment is inherited unchanged.
    let failed = unsafe { execv_inherit_env(blaze_c.as_ptr(), argv.as_ptr()) };
    stop(
        CANNOT_RUN,
        &format!(
            "{} is a blaze JIT executable and could not start `{}`: {failed}. Rebuild with `blaze build` or `blaze build --standalone`",
            exe.display(),
            blaze.display()
        ),
    )
}

/// Replaces this process image with `path` and `argv`, inheriting the current process environment.
/// Returns the OS error if `exec` fails.
///
/// # Safety
///
/// `path` and every element of `argv` are valid NUL-terminated C strings alive across the call,
/// and `argv` is NULL-terminated.
unsafe fn execv_inherit_env(path: *const c_char, argv: *const *const c_char) -> std::io::Error {
    #[cfg(target_os = "macos")]
    {
        // SAFETY: the caller's contract for `path` and `argv`.
        unsafe { blaze_sys::posix::proc::execv(path, argv) };
        std::io::Error::last_os_error()
    }
    #[cfg(target_os = "linux")]
    {
        // SAFETY: the caller's contract for `path` and `argv`; `environ` is the process's
        // NULL-terminated environment array maintained by the runtime.
        let errno = unsafe { blaze_sys::posix::proc::execve_raw(path, argv, environ) };
        std::io::Error::from_raw_os_error(i32::from(errno.raw()))
    }
}

/// Starts the program again in place: the file at the path this process was started from,
/// with this process's arguments and environment. It does not return: where the program
/// cannot be started again the process ends, saying why, since what it would run on is code
/// that was replaced (rule `no-fallback`).
fn restart(why: &str) -> String {
    say(&[b"blaze: restart needed: ", why.as_bytes(), b"\n"]);
    let Some(exe) = STARTED_FROM.get() else {
        stop(101, "the program must start again, and the path it was started from was never read");
    };
    let c = |text: OsString| CString::new(text.into_vec()).ok();
    let Some(path) = c(exe.clone().into_os_string()) else {
        stop(101, &format!("the program must start again, and {} has a NUL in its path", exe.display()));
    };
    // alloc: the arguments of the one `execv`
    let args: Option<Vec<CString>> = std::env::args_os().map(c).collect();
    let Some(args) = args else {
        stop(101, "the program must start again, and an argument of this process has a NUL in it");
    };
    let mut argv: Vec<*const c_char> = args.iter().map(|it| it.as_ptr()).collect(); // alloc: as above
    argv.push(core::ptr::null());
    // SAFETY: `path` and every element of `argv` are C strings that live across the call,
    // and `argv` ends in a null. The environment is the process's own.
    let failed = unsafe { execv_inherit_env(path.as_ptr(), argv.as_ptr()) };
    stop(101, &format!("the program must start again, and starting {} failed: {failed}", exe.display()))
}

unsafe extern "C" {
    /// The process's environment, as the C library keeps it.
    static environ: *const *const c_char;
}

/// The bytes of the exchange a hosted program's calls pass through (bstd `Hosting`): the size
/// `blaze run`'s in-process host lends (blaze-cli program.rs `EXCHANGE`), which goes with that
/// path (run.md piece 13), leaving this one.
const EXCHANGE: usize = 4096;

/// The threads the hosted world's native driver may run file calls on: one, since the hosted
/// wire carries no file effect yet (run.md, "The hosted world": `Timer` and `Random` alone).
const HOSTED_FILE_THREADS: usize = 1;

/// The run path's mode (docs/plan/design/run.md, piece 5): the parent, `blaze run`, set
/// `BLAZE_LAUNCH_FD=3` (its socket pair's end), `BLAZE_LAUNCH_STORE` (the folder of code records)
/// and `BLAZE_LAUNCH_ENTRY` (`<unit|c-main|hosted|comptime>:<symbol>`), and for a hosted entry
/// `BLAZE_LAUNCH_GRANTS` (blaze-launch grants.rs: the `(kind, name)` pairs the command line
/// granted), and for a program that links C `BLAZE_LAUNCH_NATIVE` (its native library record's
/// 64 hex digits: run_mode.rs `run`'s `native`). Each is read once here and removed from the
/// environment the program gets. A
/// `comptime:` entry (D175) is a compile-time program: its host on descriptor 4 (comptime.rs).
/// Never returns: the program, or for a compile-time one this launcher, ends the process.
fn run_mode(fd: OsString, os: &'static blaze_core::Os, shared: blaze_own::SharedAlloc<'static>) -> ! {
    use blaze_launch::{grants, telemetry};
    use blaze_launch_rt::run_mode::{self, Dlsym, End, EntryForm, Folder, Handed, LauncherOwn, ObservedBind, STOPPED, Start};
    use std::os::fd::{FromRawFd, OwnedFd};

    if fd.as_encoded_bytes() != b"3" {
        stop(
            CANNOT_RUN,
            &format!("BLAZE_LAUNCH_FD is `{}`: the run mode takes its parent's socket on descriptor 3 only", fd.display()),
        );
    }
    let Some(store) = std::env::var_os("BLAZE_LAUNCH_STORE") else {
        stop(CANNOT_RUN, "BLAZE_LAUNCH_FD is set and BLAZE_LAUNCH_STORE (the folder of the run's code records) is not");
    };
    let Some(entry) = std::env::var_os("BLAZE_LAUNCH_ENTRY") else {
        stop(CANNOT_RUN, "BLAZE_LAUNCH_FD is set and BLAZE_LAUNCH_ENTRY (`<unit|c-main|hosted|comptime>:<symbol>`) is not");
    };
    let start = match Start::parse(entry.as_encoded_bytes()) {
        Ok(start) => start,
        Err(why) => stop(CANNOT_RUN, &why.to_string()),
    };
    // The program's native library (blaze-launch wire/run.rs `Down::Native`'s rule): set only
    // when the program links C, and then the parent's first frame is its `Native`. A
    // compile-time program has none.
    let native = match (std::env::var_os("BLAZE_LAUNCH_NATIVE"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime) => stop(CANNOT_RUN, "BLAZE_LAUNCH_NATIVE is set for a compile-time program, which links no native library"),
        (Some(raw), _) => match run_mode::parse_native_start(raw.as_encoded_bytes()) {
            Ok(start) => Some(start),
            Err(why) => stop(CANNOT_RUN, &format!("BLAZE_LAUNCH_NATIVE (the program's native library record): {why}")),
        },
    };
    /// The entry's form with what only a hosted one has: its grants' text.
    enum Form {
        Unit,
        CMain,
        Hosted(OsString),
        Comptime,
    }
    // Grants are a hosted program's alone: the parent sets the variable for a hosted entry
    // (the empty text when the command line granted nothing) and for no other.
    let form = match (start.form, std::env::var_os(grants::VAR)) {
        (EntryForm::Unit, None) => Form::Unit,
        (EntryForm::CMain, None) => Form::CMain,
        (EntryForm::Comptime, None) => Form::Comptime,
        (EntryForm::Hosted, Some(granted)) => Form::Hosted(granted),
        (EntryForm::Hosted, None) => stop(
            CANNOT_RUN,
            &format!("BLAZE_LAUNCH_ENTRY names a hosted entry and {} (the grants of its command line) is not set", grants::VAR),
        ),
        (EntryForm::Unit | EntryForm::CMain | EntryForm::Comptime, Some(_)) => stop(
            CANNOT_RUN,
            &format!("{} is set and BLAZE_LAUNCH_ENTRY names no hosted entry: grants are a hosted program's", grants::VAR),
        ),
    };
    // Optional per-run shared-memory telemetry ring file (`BLAZE_LAUNCH_TELEMETRY`): read once
    // and removed before any program thread starts.
    let telemetry_path = match (std::env::var_os(telemetry::VAR), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime) => stop(
            CANNOT_RUN,
            &format!("{} is set for a compile-time program, which runs walled under Table", telemetry::VAR),
        ),
        (Some(path), _) => Some(path),
    };
    // Optional unwind marker path (`BLAZE_LAUNCH_UNWOUND_FILE`, set only by `blaze test` for
    // harnessed tests): runs the entry with `End::Return` so an uncaught Rust panic unwinding
    // out of the test entry writes the marker and exits 101 instead of aborting with SIGABRT,
    // keeping genuine SIGABRTs (C `abort()`, double-panic, allocator abort) distinct.
    enum UnwoundSink {
        File(PathBuf),
        Fd(OwnedFd),
    }
    let unwound_sink = match (std::env::var_os("BLAZE_LAUNCH_UNWOUND_FILE"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_UNWOUND_FILE is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => {
            if let Some(fd_str) = raw.to_str().and_then(|s| s.strip_prefix("fd:")) {
                let fd: i32 = match fd_str.parse() {
                    Ok(n) if n > 3 => n,
                    _ => stop(CANNOT_RUN, "BLAZE_LAUNCH_UNWOUND_FILE fd target is invalid"),
                };
                // `fd` must be open, and is marked close-on-exec at once, so no subprocess
                // spawned by the test inherits the launcher-owned unwind channel.
                if close_on_exec(Fd::new(fd)).is_err() {
                    stop(CANNOT_RUN, "BLAZE_LAUNCH_UNWOUND_FILE fd is not open");
                }
                if let Err(why) = set_close_on_exec(Fd::new(fd), true) {
                    stop(CANNOT_RUN, &format!("BLAZE_LAUNCH_UNWOUND_FILE fd {fd} could not be marked close-on-exec: {why}"));
                }
                // SAFETY: `fd` was inherited from `blaze test` exclusively for this launcher.
                Some(UnwoundSink::Fd(unsafe { OwnedFd::from_raw_fd(fd) }))
            } else {
                Some(UnwoundSink::File(PathBuf::from(raw)))
            }
        }
    };
    #[cfg(target_os = "linux")]
    let sandbox_temp = match (std::env::var_os("BLAZE_LAUNCH_SANDBOX_TEMP"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_SANDBOX_TEMP is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    #[cfg(target_os = "linux")]
    let bins_dir = match (env::var_os("BLAZE_LAUNCH_BINS_DIR"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BINS_DIR is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    #[cfg(target_os = "linux")]
    let bins_sock_dir = match (env::var_os("BLAZE_LAUNCH_BINS_SOCK_DIR"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BINS_SOCK_DIR is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    let bin_map = match (env::var_os("BLAZE_LAUNCH_BIN_MAP"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BIN_MAP is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    // The checkout `/workspace` names for a workspace member's test (D96 (3)): its compiled-in
    // `env!("CARGO_MANIFEST_DIR")` is `/workspace/<member dir>`.
    let workspace = match (env::var_os("BLAZE_LAUNCH_WORKSPACE"), start.form) {
        (None, _) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_WORKSPACE is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    let open_explore = env::var_os("BLAZE_LAUNCH_EXPLORE").is_some_and(|v| v == "1");
    if let Some(raw_stride) = env::var_os("BLAZE_ALLOC_SAMPLE_BYTES") {
        if let Some(stride) = raw_stride.to_str().and_then(|s| s.parse::<u64>().ok()) {
            blaze_launch_rt::telemetry::set_alloc_sample_bytes(stride);
        }
    }
    // SAFETY: one thread runs (nothing has been started yet), so nothing reads the environment
    // while it changes.
    for var in LAUNCH_VARS {
        unsafe { env::remove_var(var) };
    }
    let remap_bins = match bin_map {
        None => false,
        Some(raw) => match run_mode::bin_remap::install(raw.as_encoded_bytes(), shared.local()) {
            Ok(active) => active,
            Err(why) => stop(CANNOT_RUN, &why.to_string()),
        },
    };
    let remap_workspace = match workspace {
        None => false,
        Some(raw) => match run_mode::bin_remap::install_workspace(raw.as_encoded_bytes(), shared.local()) {
            Ok(()) => true,
            Err(why) => stop(CANNOT_RUN, &why.to_string()),
        },
    };
    // The path wrappers serve both maps: a bound wrapper rewrites a `/workspace` path and a stub path.
    let remap_bins = remap_bins || remap_workspace;
    #[cfg(target_os = "linux")]
    if let Some(raw_temp) = sandbox_temp {
        let Ok(temp_c) = CString::new(raw_temp.into_vec()) else {
            stop(CANNOT_RUN, "BLAZE_LAUNCH_SANDBOX_TEMP holds a NUL byte");
        };
        let Ok(store_c) = CString::new(store.as_encoded_bytes()) else {
            stop(CANNOT_RUN, "BLAZE_LAUNCH_STORE holds a NUL byte");
        };
        let cwd_c = match std::env::current_dir() {
            Ok(p) => match CString::new(p.into_os_string().into_vec()) {
                Ok(c) => c,
                Err(_) => stop(CANNOT_RUN, "current working directory holds a NUL byte"),
            },
            Err(why) => stop(CANNOT_RUN, &format!("current working directory could not be read: {why}")),
        };
        let bins_c = match bins_dir {
            None => None,
            Some(raw) => match CString::new(raw.into_vec()) {
                Ok(c) => Some(c),
                Err(_) => stop(CANNOT_RUN, "BLAZE_LAUNCH_BINS_DIR holds a NUL byte"),
            },
        };
        let sock_c = match bins_sock_dir {
            None => None,
            Some(raw) => match CString::new(raw.into_vec()) {
                Ok(c) => Some(c),
                Err(_) => stop(CANNOT_RUN, "BLAZE_LAUNCH_BINS_SOCK_DIR holds a NUL byte"),
            },
        };
        let mut keep_ro_buf: [&core::ffi::CStr; 4] = [store_c.as_c_str(); 4];
        let mut keep_ro_len = 1usize;
        if let Some(slot) = keep_ro_buf.get_mut(keep_ro_len) {
            *slot = cwd_c.as_c_str();
            keep_ro_len += 1;
        }
        if let Some(bins) = bins_c.as_ref()
            && let Some(slot) = keep_ro_buf.get_mut(keep_ro_len)
        {
            *slot = bins.as_c_str();
            keep_ro_len += 1;
        }
        if let Some(sock) = sock_c.as_ref()
            && let Some(slot) = keep_ro_buf.get_mut(keep_ro_len)
        {
            *slot = sock.as_c_str();
            keep_ro_len += 1;
        }
        let keep_ro = keep_ro_buf.get(..keep_ro_len).unwrap_or(&[]);
        let temp_mount = match blaze_sys::linux::confine::enter_test_sandbox(
            temp_c.as_c_str(),
            keep_ro,
            Some(cwd_c.as_c_str()),
            bins_c.as_deref(),
        ) {
            Ok(mount) => mount,
            Err(why) => stop(CANNOT_RUN, &format!("Linux test sandbox refused: {why:?}")),
        };
        if let Ok(mount_str) = temp_mount.to_str() {
            // SAFETY: still single-threaded before any launcher/guest thread starts; point
            // `$TMPDIR` at the exact non-colliding short mount chosen for this test's temp folder.
            unsafe {
                env::set_var("TMPDIR", mount_str);
            }
        }
    }
    let telemetry_on = match telemetry_path {
        Some(path) => {
            let path_buf = PathBuf::from(&path);
            let meta_path = path_buf.with_extension("meta");
            let pkg = std::env::args_os()
                .next()
                .and_then(|s| s.into_string().ok())
                .unwrap_or_else(|| String::from("program"));
            // The wall clock's milliseconds since 1970; a clock that does not read stops the run
            // (rule `no-fallback`: never a made-up start time in the meta file).
            let now_ms = match clock_gettime(ClockId::Realtime) {
                Ok(now) => u64::try_from(now.sec)
                    .unwrap_or(0)
                    .saturating_mul(1_000)
                    .saturating_add(u64::try_from(now.nsec / 1_000_000).unwrap_or(0)),
                Err(why) => stop(CANNOT_RUN, &format!("{}: the wall clock does not read: {why}", telemetry::VAR)),
            };
            let pid = blaze_sys::posix::thread::getpid();
            if let Err(why) = std::fs::write(&meta_path, format!("pid={pid}\npackage={pkg}\nstarted_ms={now_ms}\n")) {
                stop(CANNOT_RUN, &format!("{}: the run's meta file {} could not be written: {why}", telemetry::VAR, meta_path.display()));
            }
            let Ok(cpath) = CString::new(path.into_vec()) else {
                stop(CANNOT_RUN, &format!("{} holds a NUL byte", telemetry::VAR));
            };
            let mapped = match blaze_launch_rt::telemetry::MappedRing::attach_file(&cpath) {
                Ok(ring) => ring,
                // No file there yet: this launcher makes the run's ring. Any other refusal (a
                // corrupt or foreign file) is kept as it is, for whoever reads it.
                Err(blaze_launch_rt::telemetry::TelemetryError::Absent) => {
                    match blaze_launch_rt::telemetry::MappedRing::create(&cpath, blaze_launch_rt::telemetry::DEFAULT_CAP) {
                        Ok(ring) => ring,
                        Err(why) => stop(
                            CANNOT_RUN,
                            &format!("{}: could not create the telemetry ring {}: {why}", telemetry::VAR, path_buf.display()),
                        ),
                    }
                }
                Err(why) => stop(
                    CANNOT_RUN,
                    &format!(
                        "{}: {} is there but is not a telemetry ring this launcher can attach ({why}); it was left untouched",
                        telemetry::VAR,
                        path_buf.display(),
                    ),
                ),
            };
            if let Err(why) = mapped.install_forever() {
                stop(
                    CANNOT_RUN,
                    &format!("{}: the telemetry ring {} could not be installed: {why}", telemetry::VAR, path_buf.display()),
                );
            }
            if open_explore {
                if let (Ok(exe), Some(runs_dir)) = (std::env::current_exe(), path_buf.parent()) {
                    let _ = std::process::Command::new(exe)
                        .arg("--open-explore")
                        .arg("--runs-dir")
                        .arg(runs_dir)
                        .stdin(std::process::Stdio::null())
                        .stdout(std::process::Stdio::null())
                        .stderr(std::process::Stdio::null())
                        .spawn();
                }
            }
            true
        }
        None => false,
    };
    // Asks whether descriptor 3 is open; changes nothing.
    if close_on_exec(Fd::new(3)).is_err() {
        stop(CANNOT_RUN, "BLAZE_LAUNCH_FD is 3 and descriptor 3 is not open: start the program with `blaze run`");
    }
    // SAFETY: descriptor 3 is open (checked above) and is the parent's socket, which nothing
    // else in this process owns: this is its one owner.
    let socket = unsafe { OwnedFd::from_raw_fd(3) };
    let store = store.into_vec();
    let folder = Folder::new(&store);
    // An ordinary run always goes through `LauncherOwn<Dlsym>` (so `pthread_create` registers
    // every user thread with the sampler/epoch table and `_Unwind_RaiseException` restores
    // span_exit frames). When `BLAZE_LAUNCH_TELEMETRY` is set, `ObservedBind` layers zero-touch
    // alloc/IO/mutex telemetry on top; otherwise plain `LauncherOwn<Dlsym>` pays zero overhead.
    let ordinary = |socket, handed| {
        let end = if unwound_sink.is_some() { End::ExitOrReturnUnwound } else { End::Exit };
        let ran = if telemetry_on {
            run_mode::run(
                socket,
                &folder,
                start.entry,
                native,
                handed,
                ObservedBind::new(LauncherOwn::with_bin_remap(Dlsym, remap_bins)),
                end,
                shared,
            )
        } else {
            run_mode::run(
                socket,
                &folder,
                start.entry,
                native,
                handed,
                LauncherOwn::with_bin_remap(Dlsym, remap_bins),
                end,
                shared,
            )
        };
        match ran {
            Ok(status) => stop(STOPPED, &format!("the run returned status {status} where it ends the process")),
            Err(run_mode::RunModeError::Unwound) => {
                if let Some(sink) = unwound_sink.as_ref() {
                    // The marker is how the parent learns the entry unwound: a marker not written
                    // ends the run with blaze's own status and says where, never a bare 101.
                    match sink {
                        UnwoundSink::File(path) => {
                            if let Err(why) = std::fs::write(path, b"1") {
                                stop_now(STOPPED, &format!(
                                    "the program's entry unwound, and the unwind marker {} could not be written: {why}",
                                    path.display(),
                                ));
                            }
                        }
                        UnwoundSink::Fd(fd) => {
                            use std::os::fd::AsRawFd;
                            // One 5-byte length-prefixed sentinel frame on the open launcher-owned
                            // unwind socket, before exiting 101.
                            let frame: [u8; 5] = [0, 0, 0, 1, b'1'];
                            match write(Fd::new(fd.as_raw_fd()), &frame) {
                                Ok(wrote) if wrote == frame.len() => {}
                                Ok(wrote) => stop_now(STOPPED, &format!(
                                    "the program's entry unwound, and the unwind marker frame on descriptor {} was not written whole ({wrote} of {} bytes)",
                                    fd.as_raw_fd(),
                                    frame.len(),
                                )),
                                Err(why) => stop_now(STOPPED, &format!(
                                    "the program's entry unwound, and the unwind marker frame on descriptor {} was not written: {why}",
                                    fd.as_raw_fd(),
                                )),
                            }
                        }
                    }
                    // Flush stdio buffers and exit directly with `_exit(101)` so dyld TLS
                    // destructors cannot attempt JIT stub resolution after the control thread
                    // stopped.
                    // SAFETY: flushes every C stdio stream; it takes no memory of ours.
                    unsafe {
                        blaze_sys::posix::io::fflush(core::ptr::null_mut());
                    }
                    exit_now(101);
                }
                stop(STOPPED, "an uncaught panic unwound out of the program's entry")
            }
            Err(why) => why.to_string(),
        }
    };
    let why = match form {
        // Nothing of the hosted world is made for these: the start stays the launcher's own.
        Form::Unit => ordinary(socket, Handed::Unit),
        Form::CMain => ordinary(socket, Handed::CMain),
        // A compile-time program (D175): the layer on descriptor 4 first, then the run with
        // its C names bound through the table, which RETURNS the entry's status (G5); the
        // launcher ends the process as the entry's return from C `main` does, through the
        // layer's `exit`.
        Form::Comptime => 'comptime: {
            if let Err(why) = comptime::install(shared.local()) {
                break 'comptime why.to_string();
            }
            let (argc, argv) = match comptime::argv() {
                Ok(args) => args,
                Err(why) => break 'comptime why.to_string(),
            };
            // SAFETY: `argc` and `argv` are the layer's (`child::argv`): `argc` strings and a
            // null, in words the installed layer keeps, unchanged, for the process's life.
            let args = unsafe { run_mode::ComptimeArgs::new(argc, argv) };
            // The table's data rows bound HERE, on the thread that installed the layer, before
            // `run` starts its threads: its control thread binds the rest from constants and
            // never touches the layer's cell (run_mode/bind.rs `Table`).
            let table = match run_mode::Table::bind(comptime::OS) {
                Ok(table) => table,
                Err(why) => break 'comptime why.to_string(),
            };
            match run_mode::run(socket, &folder, start.entry, None, Handed::Comptime(args), table, End::Return, shared) {
                Ok(status) => comptime::exit(status).to_string(),
                Err(why) => why.to_string(),
            }
        }
        Form::Hosted(granted) => {
            let grants = match grants::parse(granted.as_encoded_bytes()) {
                Ok(grants) => grants,
                Err(why) => stop(CANNOT_RUN, &why.to_string()),
            };
            // The host's world, its arguments and grants, and the table into it: locals of this
            // block, which `run` never leaves once the program starts (it ends the process), so
            // they live, unmoved, until the process ends.
            let host = make_host(os, &grants, shared);
            let table = host.table();
            // SAFETY: `table` is made by `host`, a `Hosting` of this process; both are locals of
            // this block, never moved after this line, and dropped only after `run` returned,
            // which it does only when the program could not start (its control thread joined,
            // no program code ran): `HostTableAt::new`'s contract.
            let at = unsafe { run_mode::HostTableAt::new(core::ptr::NonNull::from(&table).cast()) };
            ordinary(socket, Handed::Hosted(at))
        }
    };
    stop(STOPPED, &format!("the program could not start: {why}"))
}

/// The host of a hosted program, made in its own process (run.md, "Every program runs in the
/// child"): bstd's `Hosting` over this process's real world, giving the process's command line
/// (the program's name first, as the parent spawned it: blaze-cli program.rs `argv`) and the
/// command line's `grants`. The world is made with `os`, the root of real-OS authority `main`
/// took, and is the native driver's over the start directory with no folder above it (a hosted
/// program reaches no file yet), an empty environment (the environment is owed on the hosted
/// wire: run.md, "The hosted world") and an empty command line of its own: the program's
/// arguments are the host's, answered by the table's `arg`.
fn make_host(
    os: &'static blaze_core::Os,
    grants: &blaze_launch::grants::Grants<'_>,
    shared: blaze_own::SharedAlloc<'static>,
) -> Box<bstd::hosting::Hosting> {
    use bstd::args::ArgList;
    use bstd::env::Vars;
    use bstd::io::{Io, Limits, NativeWorld};

    // bstd's host takes its arguments and grants as owned strings: once per run.
    let mut args: Vec<String> = Vec::new();
    for (at, arg) in std::env::args_os().enumerate() {
        match arg.into_string() {
            Ok(arg) => args.push(arg),
            Err(_) => stop(CANNOT_RUN, &format!("argument {at} of this process is not UTF-8, and a hosted program's arguments are text")),
        }
    }
    let grants: Vec<(String, String)> = grants.iter().map(|(kind, name)| (String::from(kind), String::from(name))).collect();
    let world = NativeWorld {
        root: std::path::Path::new("."),
        threads: HOSTED_FILE_THREADS,
        env: Vars::given(Vec::new()),
        args: ArgList::given(Vec::new()),
        host_name: std::sync::Arc::from(""),
        // Drawn at the first `Io::rng`, not here: the start draws no randomness.
        seed: None,
        above: 0,
        limits: Limits::USUAL,
    };
    let io = match Io::native_in(os, world) {
        Ok(io) => io,
        Err(why) => stop(CANNOT_RUN, &format!("the hosted program's world could not be made: {why}")),
    };
    bstd::hosting::Hosting::new(io, args, grants, EXCHANGE, shared)
}

fn viewer_config_from_args() -> blaze_launch_rt::viewer::ViewerConfig {
    let home = std::env::var_os("HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp"));
    let mut cfg = blaze_launch_rt::viewer::ViewerConfig::for_home(&home);
    let mut args = std::env::args().skip(2);
    while let Some(arg) = args.next() {
        if arg == "--runs-dir" {
            if let Some(dir) = args.next() {
                cfg.runs_dir = PathBuf::from(dir);
            }
        } else if arg == "--port" {
            if let Some(p) = args.next().and_then(|s| s.parse::<u16>().ok()) {
                cfg.port = p;
            }
        }
    }
    cfg
}

/// Runs the local loopback telemetry viewer daemon until idle expiry, its tables in `shared`
/// (the heap `main` named).
fn run_viewer_daemon(shared: blaze_own::SharedAlloc<'static>) -> ! {
    let cfg = viewer_config_from_args();
    match blaze_launch_rt::viewer::start_in(cfg, shared, blaze_core::wait::Monotonic::new()) {
        Ok(handle) => {
            handle.wait();
            std::process::exit(0);
        }
        Err(why) => {
            // Another viewer is already listening on the port: says why and exits with 0.
            let said = format!("{why}\n");
            say(&[said.as_bytes()]);
            std::process::exit(0);
        }
    }
}

/// Ensures the local loopback viewer daemon is running and opens `https://ix.dev/blaze/explore`
/// (or local `/explore` when `BLAZE_EXPLORE_LOCAL=1`) ONLY when `active_viewers == 0`.
fn ensure_viewer_and_open_explore() -> ! {
    let cfg = viewer_config_from_args();
    let mut active = blaze_launch_rt::viewer::probe_active_viewers(cfg.port);
    if active.is_none() {
        if let Ok(exe) = std::env::current_exe() {
            let _ = std::process::Command::new(exe)
                .arg("--viewer")
                .arg("--runs-dir")
                .arg(&cfg.runs_dir)
                .arg("--port")
                .arg(cfg.port.to_string())
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn();
            // Bounded wait (20 * 25ms = 500ms) for the local viewer to bind.
            for _ in 0..20 {
                // A sleep a signal cut short only shortens this bounded wait.
                match nanosleep(Timespec { sec: 0, nsec: 25_000_000 }) {
                    Ok(()) | Err(Errno::Intr) => {}
                    Err(why) => stop(CANNOT_RUN, &format!("the wait for the local viewer to bind could not sleep: {why}")),
                }
                active = blaze_launch_rt::viewer::probe_active_viewers(cfg.port);
                if active.is_some() {
                    break;
                }
            }
        }
    }
    if active == Some(0) {
        let url = if std::env::var_os("BLAZE_EXPLORE_LOCAL").is_some() {
            format!("http://127.0.0.1:{}/explore", cfg.port)
        } else {
            String::from(blaze_launch_rt::viewer::DEFAULT_EXPLORE_URL)
        };
        let _ = blaze_launch_rt::viewer::open_browser_url(&url);
    }
    std::process::exit(0);
}

/// Forces `DT_NEEDED libm.so.6` into the Linux launcher binary so `dlsym(RTLD_DEFAULT, ...)`
/// resolves IEEE-754 math intrinsics (`log2`, `sin`, `cos`, `pow`, `exp`, `fmod`, etc.) just as
/// `libSystem.B.dylib` does on macOS. Referencing a real `libm` symbol (`log2`) through
/// `black_box` from `main` prevents `--as-needed`, `--gc-sections`, and LTO from dropping
/// `libm.so.6`, and ensures `ld.so` maps it at process startup before any test sandbox restricts
/// filesystem access.
#[cfg(target_os = "linux")]
#[inline(never)]
fn retain_libm() {
    #[link(name = "m")]
    unsafe extern "C" {
        fn log2(x: f64) -> f64;
    }
    let f: unsafe extern "C" fn(f64) -> f64 = log2;
    let _ = core::hint::black_box(f);
}

#[used]
static BUNDLE_CAPABILITY: [u8; 32] = blaze_export::bundle::BUNDLE_LAUNCHER_MARKER;

enum BundleReadError {
    Path(Errno),
    Open(Errno),
    Stat(Errno),
    ExecutableSize,
    Read(Errno),
    NotRegular,
    ReadRange,
    Map(Errno),
    PageSize,
    Format(blaze_export::bundle::BundleError),
    PayloadSize,
}

fn write_errno<P: Put + ?Sized>(out: &mut P, operation: &str, errno: Errno) {
    out.str("cannot ");
    out.str(operation);
    out.str(": ");
    out.str(errno.name());
    out.str(" (");
    out.int(errno.raw());
    out.str("): ");
    out.str(errno.what());
}

impl Show for BundleReadError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::Path(errno) => write_errno(out, "prepare executable path", errno),
            Self::Open(errno) => write_errno(out, "open executable", errno),
            Self::Stat(errno) => write_errno(out, "read executable metadata", errno),
            Self::Read(errno) => write_errno(out, "read executable", errno),
            Self::NotRegular => {
                out.str("bundle executable path does not name a regular file");
            }
            Self::ExecutableSize => {
                out.str("bundle executable size is invalid");
            }
            Self::ReadRange => {
                out.str("unexpected end of bundle executable");
            }
            Self::Map(errno) => write_errno(out, "mmap bundle executable", errno),
            Self::PageSize => {
                out.str("cannot query host page size for bundle mapping");
            }
            Self::Format(ref why) => {
                why.show(out);
            }
            Self::PayloadSize => {
                out.str("bundle payload exceeds the bundle archive size limit");
            }
        }
    }
}

fn read_bundle_at(fd: Fd, mut at: u64, mut out: &mut [core::mem::MaybeUninit<u8>]) -> Result<(), BundleReadError> {
    while !out.is_empty() {
        match blaze_sys::posix::io::pread_uninit(fd, out, at) {
            Ok(0) => return Err(BundleReadError::ReadRange),
            Ok(n) => {
                at += n as u64;
                out = &mut out[n..];
            }
            Err(Errno::Intr) => continue,
            Err(why) => return Err(BundleReadError::Read(why)),
        }
    }
    Ok(())
}

fn bundle_marker_cache_dir(buf: &mut [u8; 4096]) -> Option<usize> {
    let mut at = 0usize;
    if let Some(home) = std::env::var_os("HOME") {
        let h = home.as_os_str().as_bytes();
        let suffix = b"/.blaze/bundle-verified";
        if !h.is_empty() && h.len() + suffix.len() < buf.len() {
            buf[..h.len()].copy_from_slice(h);
            at = h.len();
            buf[at..at + suffix.len()].copy_from_slice(suffix);
            at += suffix.len();
            return Some(at);
        }
    }
    let tmp = b"/tmp/blaze-bundle-verified-";
    let uid = blaze_sys::posix::thread::geteuid();
    let uid_hex = blaze_hex::encode_array::<4, 8>(&uid.to_be_bytes());
    if tmp.len() + uid_hex.len() < buf.len() {
        buf[..tmp.len()].copy_from_slice(tmp);
        at = tmp.len();
        buf[at..at + uid_hex.len()].copy_from_slice(&uid_hex);
        at += uid_hex.len();
        return Some(at);
    }
    None
}

fn force_verify_bundle_requested() -> bool {
    if std::env::var_os("BLAZE_VERIFY_BUNDLE")
        .is_some_and(|v| !v.is_empty() && v.as_os_str().as_bytes() != b"0")
    {
        return true;
    }
    std::env::args_os().skip(1).any(|arg| arg.as_os_str().as_bytes() == b"--verify-bundle")
}

fn read_bundle(
    exe: &Path,
) -> Result<Option<(blaze_launch_rt::run_mode::MmapBundleSlice, blaze_launch_rt::run_mode::VerifiedBundleProof)>, BundleReadError> {
    use blaze_launch_rt::run_mode::{BundleStamp, MmapBundleSlice, VerifiedBundleProof};
    use blaze_sys::posix::{io, proc};

    // SAFETY: this byte is inside the static. Read the value patched into the
    // executable by the bundler, even under constant folding and dead stripping.
    let marker = unsafe { core::ptr::read_volatile(&BUNDLE_CAPABILITY[31]) };
    if marker != blaze_export::bundle::BUNDLE_REQUIRED_BYTE {
        return Ok(None);
    }

    let mut path = [0u8; 4096];
    let path = blaze_sys::Path::in_buffer(exe.as_os_str().as_bytes(), &mut path)
        .map_err(BundleReadError::Path)?;
    let flags = io::OpenFlags::READ.with(io::OpenFlags::CLOSE_ON_EXEC).with(io::OpenFlags::NONBLOCK);
    let file = io::open(path, flags, 0).map_err(BundleReadError::Open)?;
    let status = proc::stat_fd(file.fd()).map_err(BundleReadError::Stat)?;
    if status.st_mode & proc::S_IFMT != proc::S_IFREG {
        return Err(BundleReadError::NotRegular);
    }
    let file_len = u64::try_from(status.st_size)
        .map_err(|_| BundleReadError::ExecutableSize)?;
    let Some(trailer) = blaze_export::bundle::locate(file_len, true, |at, out| {
        // SAFETY: MaybeUninit<u8> has the same layout as u8. Every bit pattern
        // written by pread is valid for u8 and the slice is exclusively borrowed.
        let out = unsafe { core::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), out.len()) };
        read_bundle_at(file.fd(), at, out)
    })
        .map_err(|why| match why {
            blaze_export::bundle::LocateError::Read(why) => why,
            blaze_export::bundle::LocateError::Format(why) => BundleReadError::Format(why),
        })?
    else {
        return Err(BundleReadError::Format(blaze_export::bundle::BundleError::MissingTrailer));
    };
    let payload_len = usize::try_from(trailer.payload_len)
        .map_err(|_| BundleReadError::PayloadSize)?;
    if payload_len > blaze_launch::bundle_archive::MOST_ARCHIVE_BYTES {
        return Err(BundleReadError::PayloadSize);
    }
    let page = blaze_launch_rt::sys::page().map_err(|_| BundleReadError::PageSize)?;
    // Zero-copy read-only private `mmap` directly from the executable's page cache (Rule 51).
    let slice = MmapBundleSlice::map_fd(file.fd(), trailer.payload_offset, payload_len, page)
        .map_err(BundleReadError::Map)?;
    let stamp = blaze_core::boot::system().ok().map(|boot| BundleStamp {
        boot_id: boot.0,
        dev: status.st_dev as u64,
        ino: status.st_ino,
        size: file_len,
        mtime_sec: status.st_mtime,
        mtime_nsec: status.st_mtime_nsec,
        payload_offset: trailer.payload_offset,
        payload_len: trailer.payload_len,
        digest_prefix: trailer.digest_prefix,
    });
    let mut cache_buf = [0u8; 4096];
    let cache_dir = bundle_marker_cache_dir(&mut cache_buf).map(|n| &cache_buf[..n]);
    let force_verify = force_verify_bundle_requested();
    let (proof, _outcome) = VerifiedBundleProof::verify_or_reuse_boot_marker(
        &slice,
        &trailer,
        stamp,
        cache_dir,
        force_verify,
    )
    .map_err(BundleReadError::Format)?;
    Ok(Some((slice, proof)))
}

fn start_bundle(
    bundle: blaze_launch_rt::run_mode::MmapBundleSlice,
    proof: blaze_launch_rt::run_mode::VerifiedBundleProof,
    exe: &Path,
    os: &'static blaze_core::Os,
    shared: blaze_own::SharedAlloc<'static>,
) -> ! {
    use blaze_launch_rt::run_mode::{self, EntryForm, Handed, HostTableAt};

    let failed = |why: run_mode::RunModeError| -> ! {
        let mut text = blaze_own::FixedString::<8192>::new();
        text.str("JIT bundle ")
            .show(blaze_own::OsStr::from_bytes(exe.as_os_str().as_bytes()))
            .str(" could not start: ");
        match why {
            run_mode::RunModeError::BootImage { why } => {
                text.str(why);
            }
            error => {
                text.put_display(&error);
            }
        }
        match text.text() {
            Ok(text) => stop(CANNOT_RUN, text),
            Err(blaze_own::Overflow { .. }) => stop(CANNOT_RUN, "JIT bundle startup diagnostic exceeds the text limit"),
        }
    };
    let start = match run_mode::bundle_start(&bundle, &proof) {
        Ok(start) => start,
        Err(why) => failed(why),
    };
    let run = |handed| -> ! {
        match run_mode::run_bundle(bundle, proof, start, handed, shared) {
            Ok(never) => match never {},
            Err(why) => failed(why),
        }
    };
    match start.form {
        EntryForm::Unit => run(Handed::Unit),
        EntryForm::CMain => run(Handed::CMain),
        EntryForm::Hosted => {
            let grants = match blaze_launch::grants::parse(b"") {
                Ok(grants) => grants,
                Err(why) => {
                    let mut text = blaze_own::FixedString::<1024>::new();
                    text.str("JIT bundle grants are invalid: ").debug(&why);
                    match text.text() {
                        Ok(text) => stop(CANNOT_RUN, text),
                        Err(blaze_own::Overflow { .. }) => stop(CANNOT_RUN, "JIT bundle grants diagnostic exceeds the text limit"),
                    }
                }
            };
            let host = make_host(os, &grants, shared);
            let table = host.table();
            // SAFETY: the host and table remain live in this block until the process exits.
            let at = unsafe { HostTableAt::new(core::ptr::NonNull::from(&table).cast()) };
            run(Handed::Hosted(at))
        }
        EntryForm::Comptime => stop(CANNOT_RUN, "a JIT bundle cannot start a compile-time entry"),
    }
}

pub(crate) fn main() {
    #[cfg(target_os = "linux")]
    retain_libm();
    // Before any thread and any wait: a stub's wait and the control thread's use direct
    // system calls, which keep no per-thread state (THREADS.md D6; blaze_launch_rt::stub_wait).
    blaze_core::wait::choose(blaze_core::wait::Waits::Direct);
    // An entry that takes no grant yet (a plain `fn main`), and the one heap here that must be
    // shared across threads and freed: a frame is neither, so this stays the global heap's
    // handle until the launcher's entry is handed one (lane H3's report).
    let shared = blaze_own::SharedAlloc::global();
    // The root of real-OS authority, taken once here, in the entry, and handed down: only a
    // hosted program's world is made with it (`make_host`); taking it costs nothing.
    let os = blaze_core::Os::process();
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(why) => stop(CANNOT_RUN, &format!("this process's own path does not read: {why}")),
    };
    match read_bundle(&exe) {
        Ok(Some((bundle, proof))) => start_bundle(bundle, proof, &exe, os, shared),
        Ok(None) => {}
        Err(why) => {
            let mut text = blaze_own::FixedString::<8192>::new();
            text.str("JIT bundle check of ")
                .show(blaze_own::OsStr::from_bytes(exe.as_os_str().as_bytes()))
                .str(" failed: ").show(&why);
            match text.text() {
                Ok(text) => stop(CANNOT_RUN, text),
                Err(blaze_own::Overflow { .. }) => stop(CANNOT_RUN, "JIT bundle check diagnostic exceeds the text limit"),
            }
        }
    }
    if let Some(fd) = std::env::var_os("BLAZE_LAUNCH_FD") {
        run_mode(fd, os, shared);
    }
    if !has_patched_stub_slot()
        && let Some(first) = std::env::args().nth(1)
    {
        if first == "--viewer" {
            run_viewer_daemon(shared);
        } else if first == "--open-explore" {
            ensure_viewer_and_open_explore();
        }
    }
    // Kept for a restart in place; set once, here.
    let _ = STARTED_FROM.set(exe.clone()); // clone: the path, once a process
    let side = match sidecar(&exe) {
        Ok(found) => found,
        Err(why) => stop(CANNOT_RUN, &why),
    };
    let (socket_path, program) = match side {
        Sidecar::Daemon { socket, program } => (socket, program),
        Sidecar::JitExec { blaze, raw_manifest } => {
            exec_jit_built(&blaze, &exe, &raw_manifest);
        }
        Sidecar::Run { socket, bin, owner: (owner_suite, owner_row), store, entry, native, image, image_digest, image_gen } => {
            use blaze_launch_rt::run_mode::{self, Dlsym, End, EntryForm, Folder, Handed, LauncherOwn, STOPPED, Start};

            let start = match Start::parse(entry.as_encoded_bytes()) {
                Ok(start) => start,
                Err(why) => stop(CANNOT_RUN, &why.to_string()),
            };
            let handed = match start.form {
                EntryForm::Unit => Handed::Unit,
                EntryForm::CMain => Handed::CMain,
                EntryForm::Hosted | EntryForm::Comptime => {
                    stop(CANNOT_RUN, "sidecar `mode=run` supports `unit` and `c-main` entries only")
                }
            };
            let native = match native {
                None => None,
                Some(raw) => match run_mode::parse_native_start(raw.as_encoded_bytes()) {
                    Ok(start) => Some(start),
                    Err(why) => stop(CANNOT_RUN, &format!("sidecar `native`: {why}")),
                },
            };
            let mut stream = match UnixStream::connect(&socket) {
                Ok(stream) => stream,
                Err(why) => stop(
                    CANNOT_RUN,
                    &format!(
                        "{} runs under blaze's launcher, and nothing serves its code at {}: {why}",
                        exe.display(),
                        socket.display()
                    ),
                ),
            };
            let [b0, b1, b2, b3] = bin.to_le_bytes();
            let [s0, s1, s2, s3] = owner_suite.to_le_bytes();
            let [r0, r1, r2, r3] = owner_row.to_le_bytes();
            let [g0, g1, g2, g3] = image_gen.to_le_bytes();
            let hello = [b0, b1, b2, b3, s0, s1, s2, s3, r0, r1, r2, r3, g0, g1, g2, g3];
            if let Err(why) = stream.write_all(&hello) {
                stop(
                    CANNOT_RUN,
                    &format!("{} could not identify bin {bin} to {}: {why}", exe.display(), socket.display()),
                );
            }
            // The test-bin parent supplies the explicit digest alongside the image path so
            // `run_mode` authenticates the mapped bytes without overloading the filename.
            // SAFETY: single-threaded before `run_mode::run` spawns the control thread or runs
            // guest code; `run_mode::run` reads and immediately `unsetenv`s both
            // `BLAZE_LAUNCH_IMAGE` and `BLAZE_LAUNCH_IMAGE_DIGEST`.
            let boot_env: [(&str, Option<&OsStr>); 2] = [
                (blaze_launch::WARM_BOOT_IMAGE_ENV, image.as_deref().map(Path::as_os_str)),
                (
                    blaze_launch::WARM_BOOT_IMAGE_DIGEST_ENV,
                    image_digest.as_ref().map(|bytes| OsStr::from_bytes(bytes)),
                ),
            ];
            for (key, value) in boot_env {
                unsafe {
                    match value {
                        Some(val) => env::set_var(key, val),
                        None => env::remove_var(key),
                    }
                }
            }
            let fd: OwnedFd = stream.into();
            let store_bytes = store.into_os_string().into_vec();
            let folder = Folder::new(&store_bytes);
            match run_mode::run(
                fd,
                &folder,
                start.entry,
                native,
                handed,
                LauncherOwn::new(Dlsym),
                End::Exit,
                shared,
            ) {
                Ok(status) => stop(STOPPED, &format!("the run returned status {status} where it ends the process (End::Exit)")),
                Err(why) => stop(STOPPED, &why.to_string()),
            }
        }
    };
    let socket = match UnixStream::connect(&socket_path) {
        Ok(socket) => socket,
        Err(why) => stop(
            CANNOT_RUN,
            &format!(
                "{} runs under blaze's launcher, and nothing serves its code at {}: {why}. Run it with \
                 `blaze run`",
                exe.display(),
                socket_path.display()
            ),
        ),
    };
    let driver = match Driver::new(Config::PROGRAM) {
        Ok(driver) => driver,
        Err(why) => stop(CANNOT_RUN, &format!("the launcher could not map its code area: {why}")),
    };
    let area = match usize::try_from(Config::PROGRAM.area) {
        Ok(len) => driver.base()..driver.base() + len,
        Err(_) => stop(CANNOT_RUN, "the launcher's code area does not fit this machine's addresses"),
    };
    // SAFETY: the launcher's main thread, before the control thread starts and before any
    // program code runs; nothing else installs a SIGSEGV or SIGBUS action.
    if let Err(why) = unsafe { blaze_launch_rt::signals::install(&RETIRED, area) } {
        stop(CANNOT_RUN, &format!("the launcher could not install its fault handler: {why}"));
    }
    let shared = driver.shared();
    blaze_launch_rt::table::register_exit_quiesce();
    let force_main = env::var_os("BLAZE_JIT_MAIN_THREAD").is_some_and(|v| v == "1");
    let (ready, start) = blaze_launch_rt::ready();
    // The control thread: the one writer of code, for the life of the process. It is never
    // joined: the process ends through the program's `main` or an `exit` of its own.
    let control = std::thread::Builder::new().name("blaze-launch".to_owned()).spawn(move || {
        // A fault here with no program action runs the launcher's own std handler, which
        // names this thread (blaze-launch-rt signals.rs, step 3).
        if let Err(why) = blaze_launch_rt::signals::launcher_thread() {
            stop(CANNOT_RUN, &format!("the launcher's control thread could not be marked: {why}"));
        }
        let mut records = match Loaded::new() {
            Ok(records) => records,
            Err(why) => stop(CANNOT_RUN, &format!("the launcher could not map the program's data: {why}")),
        };
        let (_driver, served) = blaze_launch_rt::run(driver, socket, None, program, &mut records, ready, restart);
        if let Err(why) = served {
            stop(101, &format!("the launcher stopped serving code: {why}"));
        }
    });
    if let Err(why) = control {
        stop(CANNOT_RUN, &format!("the launcher's control thread did not start: {why}"));
    }
    // The wait: for the word to start the program (its statics are defined), or for why it
    // cannot; it ends when the other side answers or its socket closes.
    let start = match start.recv() {
        Ok(Ok(start)) => start,
        Ok(Err(why)) => stop(CANNOT_RUN, &format!("{} cannot start: {why}", exe.display())),
        Err(_) => stop(CANNOT_RUN, "the launcher's control thread ended before the program could start"),
    };

    // The program's arguments, as `main` takes them: this process's, leaked for its life.
    // alloc: the program's `argv`, once
    let args: Vec<*const c_char> = std::env::args_os()
        .map(|it| match CString::new(it.into_vec()) {
            Ok(it) => it.into_raw().cast_const(),
            // The kernel hands a process its arguments as C strings: none holds a NUL.
            Err(_) => stop(CANNOT_RUN, "an argument of this process has a NUL in it"),
        })
        .chain([core::ptr::null()])
        .collect();
    let argc = (args.len() - 1) as c_int;
    let argv = args.leak().as_ptr();
    // SAFETY: reads the C library's pointer to the environment, as a program's start does.
    let envp = unsafe { environ };

    struct SendEnv(*const *const c_char, *const *const c_char);
    // SAFETY: `argv` (leaked process argv) and `envp` (process environ) live for the entire
    // process while the caller waits in `run_with_jit_stack`.
    unsafe impl Send for SendEnv {}

    let _exit_quiesce = shared.arm_exit_quiesce();
    let shared_ref = &shared;
    let start_ref = &start;
    let send_env = SendEnv(argv, envp);
    let status = match blaze_launch_rt::run_mode::run_with_jit_stack(!force_main, move || {
        let SendEnv(argv_ptr, envp_ptr) = send_env;
        let me = match blaze_launch_rt::threads::adopt(shared_ref) {
            Ok(me) => me,
            Err(errno) => stop(CANNOT_RUN, &format!("pthread_key_create failed with errno {errno}")),
        };
        for init in &start_ref.inits {
            // SAFETY: `init` is the address of a static of the program's initializer section,
            // which the launcher placed and never unmaps: one word, the address of a function
            // (its entry thunk) that takes what the system's loader passes an initializer.
            let function: extern "C" fn(c_int, *const *const c_char, *const *const c_char) =
                unsafe { core::mem::transmute((*init as *const usize).read()) };
            function(argc, argv_ptr, envp_ptr);
        }
        // SAFETY: `start_ref.entry` is the entry slot's thunk, in a mapping that is never unmapped:
        // the program's C `main`, compiled when this first call fires its stub.
        let entry: extern "C" fn(c_int, *const *const c_char) -> c_int =
            unsafe { core::mem::transmute(start_ref.entry) };
        let status = entry(argc, argv_ptr);
        // Keep the entry thread registered as a mutator to the end: `exit` runs the program's
        // `atexit` functions, which are its code.
        core::mem::forget(me);
        status
    }) {
        Ok(status) => status,
        Err(why) => stop(CANNOT_RUN, &format!("the launcher could not start the 64 MiB JIT entry thread: {why}")),
    };
    #[cfg(target_os = "macos")]
    {
        blaze_sys::posix::signal::exit(status)
    }
    #[cfg(not(target_os = "macos"))]
    {
        std::process::exit(status)
    }
}
