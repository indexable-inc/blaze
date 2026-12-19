//! blaze's launcher: the standalone bundle runner (`MmapBundleSlice` + `run_mode::run_bundle`),
//! `mode=jit-exec` entry stub, `blaze test` subprocess/sandbox launcher (`BLAZE_LAUNCH_FD=3` /
//! `mode=run`), and `--viewer` telemetry UI host.
//!
//! Default `blaze run` / `blaze jit-exec` executes directly in 1 process via
//! `blaze_launch_rt::run_mode::run_in_process` with zero Unix-socket IPC. Standalone
//! `--bundle=all` and `--bundle=hot` binaries boot here via `read_bundle` -> `start_bundle`.

// The launcher's own messages go to its stderr, as a loader's do: it has no other channel.
use crate::comptime;

use std::ffi::{CStr, CString, OsStr, OsString, c_char};
use std::io::{IsTerminal as _, Read as _, Write};
use std::os::fd::OwnedFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use blaze_launch::wire::run::{COMPLETION_FRAME_MAX, COMPLETION_PREFIX, PANIC_PAYLOAD_MAX, PanicPayload, TestCompletion};
use blaze_launch_rt::run_mode::{Bind, BindError, Dlsym, End, STOPPED};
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

#[cfg(target_os = "linux")]
fn proc_self_exe() -> &'static CStr {
    CStr::from_bytes_with_nul(b"/proc/self/exe\0")
        .unwrap_or_else(|_| stop(CANNOT_RUN, "invalid procfs executable path"))
}

/// The guest policy is already active at startup. Read only the launch protocol directly,
/// then remove it before user code runs, without granting the guest env or env-write.
///
/// # Safety
/// Called only on the initial thread, before any other thread can access the environment.
unsafe fn take_launch_var(name: &CStr) -> Option<OsString> {
    use blaze_sys::posix::proc::{getenv, unsetenv};

    // SAFETY: name is NUL-terminated, and the process is single-threaded.
    let raw = unsafe { getenv(name.as_ptr()) };
    if raw.is_null() {
        return None;
    }
    // SAFETY: copy the NUL-terminated value before unsetenv invalidates the pointer.
    let value = OsString::from_vec(unsafe { CStr::from_ptr(raw) }.to_bytes().to_vec());
    // SAFETY: the caller guarantees exclusive access to the process environment.
    if unsafe { unsetenv(name.as_ptr()) } != 0 {
        stop(CANNOT_RUN, "could not clear the private program settings");
    }
    Some(value)
}

fn report_error(why: &str) {
    use blaze_own::{DropWith, LinearGuard, SharedAlloc, cap::String};
    use blaze_report::frame::{self, Caps, Choice};

    let alloc = SharedAlloc::global().local();
    let caps = if std::io::stderr().is_terminal() {
        let mut vars = LinearGuard::new(blaze_own::cap::Vec::new(), |vars| vars.drop_with(alloc));
        with alloc = alloc {
            vars.extend_from_iter(std::env::vars_os());
        }
        let var = |key: &str| vars.iter().find(|(k, _)| k == key).and_then(|(_, v)| v.to_str());
        let width = blaze_sys::tty::get_winsize(STDERR).ok().map(|size| size.cols);
        if var("BLAZE_UI") == Some("plain") || var("TF_BUILD").is_some() {
            Caps::LINES
        } else {
            frame::detect(&var, true, width, Choice::Auto)
        }
    } else {
        Caps::LINES
    };
    let mut out = LinearGuard::new(String::new(), |text| text.drop_with(alloc));
    with alloc = alloc {
        frame::message(&mut out, blaze_report::Severity::Error, why, &[], caps);
    }
    say(&[out.as_bytes()]);
}

/// Writes diagnostics to stderr, retrying interrupted writes and stopping on a hard error.
fn say(parts: &[&[u8]]) {
    for part in parts {
        let mut rest: &[u8] = part;
        while !rest.is_empty() {
            match retry_intr(|| write(STDERR, rest)) {
                Ok(0) => return,
                Ok(wrote) => rest = rest.get(wrote..).unwrap_or(&[]),
                Err(_) => return,
            }
        }
    }
}

/// Says `why` and ends the process with `status`.
fn stop(status: i32, why: &str) -> ! {
    // The process ends below whether or not its last words could be written.
    report_error(why);
    std::process::exit(status)
}

/// [`stop`] for a run whose program already ran: says `why`, flushes stdio and leaves by
/// `_exit`, so dyld TLS destructors cannot try JIT stub resolution after the control thread
/// stopped.
fn stop_now(status: i32, why: &str) -> ! {
    // The process ends below whether or not its last words could be written.
    report_error(why);
    finish_now(status)
}

fn finish_now(status: i32) -> ! {
    // SAFETY: flushes every C stdio stream; it takes no memory of ours.
    if unsafe { blaze_sys::posix::io::fflush(core::ptr::null_mut()) } != 0 {
        say(&[b"blaze: failed to flush C stdio before exit\n"]);
    }
    exit_now(status)
}

/// What a sidecar says.
enum Sidecar {
    /// `mode=run` stub sidecar (e.g. `blaze test` `CARGO_BIN_EXE_*` launcher stubs): connects to
    /// `socket`, writes the 16-byte little-endian `[bin, owner_suite, owner_row, image_gen]`
    /// handshake, optionally maps a content-addressed `BZEX01` warm-boot image,
    /// then speaks the `run_mode` wire protocol (`blaze_launch::wire::run`)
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
/// Refuses empty paths or paths containing embedded NUL bytes.
fn hex_path(hex: &str) -> Option<PathBuf> {
    let mut buf = [0u8; 4096];
    let len = blaze_hex::decode_into(hex.as_bytes(), &mut buf).ok()?;
    let bytes = buf.get(..len)?;
    if bytes.is_empty() || bytes.contains(&0) {
        return None;
    }
    Some(PathBuf::from(OsStr::from_bytes(bytes)))
}

/// Strips control delimiters (`\n`, `\r`, `\0`) so `argv[0]` cannot inject extra key=value lines
/// into the line-oriented telemetry `.meta` file.
fn sanitize_meta_value(raw: &str) -> String {
    raw.chars()
        .map(|c| if matches!(c, '\n' | '\r' | '\0') { ' ' } else { c })
        .collect()
}

fn write_meta_file_nofollow(path: &Path, content: &[u8]) -> std::io::Result<()> {
    use blaze_sys::posix::io::{OpenFlags, ftruncate, open};
    use blaze_sys::posix::proc;
    use std::os::fd::FromRawFd as _;

    let name = CString::new(path.as_os_str().as_bytes())
        .map_err(|why| std::io::Error::new(std::io::ErrorKind::InvalidInput, why))?;
    let cpath = blaze_sys::Path::new(&name);
    let flags = OpenFlags::WRITE
        | OpenFlags::CLOSE_ON_EXEC
        | OpenFlags::NO_FOLLOW
        | OpenFlags::NONBLOCK
        | OpenFlags::NO_CONTROLLING_TTY;
    let error = |why: Errno| std::io::Error::from_raw_os_error(i32::from(why.raw()));
    // Validate an existing inode (regular file, single link) before truncating it.
    let fd = match retry_intr(|| open(cpath, flags | OpenFlags::CREATE | OpenFlags::EXCLUSIVE, 0o600)) {
        Ok(fd) => fd,
        Err(Errno::Exist) => {
            let fd = retry_intr(|| open(cpath, flags, 0)).map_err(error)?;
            let status = retry_intr(|| proc::stat_fd(fd.fd())).map_err(error)?;
            if status.st_mode & proc::S_IFMT != proc::S_IFREG || status.st_nlink != 1 {
                return Err(std::io::ErrorKind::InvalidData.into());
            }
            retry_intr(|| ftruncate(fd.fd(), 0)).map_err(error)?;
            fd
        }
        Err(why) => return Err(error(why)),
    };
    // SAFETY: `into_raw` transfers ownership of the newly opened descriptor to `File`.
    let mut file = unsafe { std::fs::File::from_raw_fd(fd.into_raw()) };
    file.write_all(content)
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

const _: () = assert!(
    core::mem::size_of::<StubSlotBytes>() == STUB_SLOT_SIZE
        && core::mem::align_of::<StubSlotBytes>() == 1
);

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

fn embedded_stub_slot() -> &'static [u8] {
    // Pass the slot pointer through `black_box` so LLVM cannot constant-fold the initial bytes
    // even under LTO.
    let ptr: *const StubSlotBytes = core::hint::black_box(EMBEDDED_STUB_SLOT.0.get().cast_const());
    // SAFETY: `EMBEDDED_STUB_SLOT` is a `'static`, 4096-byte aligned `StubSlotBytes` of exactly
    // `STUB_SLOT_SIZE` initialized `u8` bytes (verified by the const assert above) and is never
    // mutated at runtime.
    unsafe { core::slice::from_raw_parts(ptr.cast::<u8>(), STUB_SLOT_SIZE) }
}

/// Returns `true` when this binary carries a patched `EMBEDDED_STUB_SLOT` (a `CARGO_BIN_EXE_*`
/// stub or default `blaze build` JIT executable), so user flags like `--viewer` are forwarded to
/// the program instead of intercepted by `blaze-launcher`'s own helper flags.
fn has_patched_stub_slot() -> bool {
    let slot = embedded_stub_slot();
    slot.get(..16) == Some(STUB_SLOT_MAGIC.as_slice()) && slot.get(16..32) == Some(STUB_SLOT_PATCHED.as_slice())
}

fn parse_owner_field(label: &str, raw: &str) -> Result<(u32, u32), String> {
    let invalid = || format!("invalid test owner in `{label}`. Run `blaze test` again.");
    let (suite, row) = raw.split_once(':').ok_or_else(invalid)?;
    let parse = |field: &str, value: &str| {
        value.parse::<u32>().map_err(|why| format!("invalid test owner {field} in `{label}`: {why}. Run `blaze test` again."))
    };
    Ok((parse("suite", suite)?, parse("row", row)?))
}

/// Linux std routes current_exe through the guest's read_link policy. Only resolve
/// the running executable here. macOS already asks dyld for this path directly.
fn launcher_path() -> std::io::Result<PathBuf> {
    #[cfg(target_os = "linux")]
    {
        let mut buf = [0u8; 4096];
        let len = retry_intr(|| {
            blaze_sys::posix::io::readlink(blaze_sys::Path::new(proc_self_exe()), &mut buf)
                .map(|exe| exe.len())
        })
        .map_err(|why| std::io::Error::from_raw_os_error(i32::from(why.raw())))?;
        let path = buf.get(..len).ok_or(std::io::ErrorKind::InvalidData)?;
        Ok(PathBuf::from(OsStr::from_bytes(path)))
    }
    #[cfg(target_os = "macos")]
    {
        std::env::current_exe()
    }
}

fn sidecar_path_for(exe: &Path) -> PathBuf {
    let mut path = exe.as_os_str().to_owned();
    path.push(".blaze-program");
    PathBuf::from(path)
}

/// Private startup reads only. The public runtime receives a file, never the
/// ability to open a caller-selected path outside the guest filesystem policy.
fn open_launch_file(path: &Path) -> std::io::Result<std::fs::File> {
    use blaze_sys::posix::io::{OpenFlags, open};
    use blaze_sys::posix::proc;
    use std::os::fd::FromRawFd as _;

    let path = CString::new(path.as_os_str().as_bytes())
        .map_err(|why| std::io::Error::new(std::io::ErrorKind::InvalidInput, why))?;
    let flags = OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK;
    let fd = retry_intr(|| open(blaze_sys::Path::new(&path), flags, 0))
        .map_err(|why| std::io::Error::from_raw_os_error(i32::from(why.raw())))?;
    let status = retry_intr(|| proc::stat_fd(fd.fd()))
        .map_err(|why| std::io::Error::from_raw_os_error(i32::from(why.raw())))?;
    if status.st_mode & proc::S_IFMT != proc::S_IFREG {
        return Err(std::io::ErrorKind::InvalidData.into());
    }
    // SAFETY: into_raw transfers the newly opened descriptor to its sole owner.
    Ok(unsafe { std::fs::File::from_raw_fd(fd.into_raw()) })
}

fn open_boot_image(path: &Path) -> std::fs::File {
    open_launch_file(path).unwrap_or_else(|why| {
        stop(CANNOT_RUN, &format!("could not open the cached program: {why}"))
    })
}

/// Only the configuration adjacent to the current executable is a loader input.
fn read_config(exe: &Path) -> std::io::Result<String> {
    let file = open_launch_file(&sidecar_path_for(exe))?;
    let mut text = String::new();
    // Bound the read itself, including a file growing after the metadata check.
    file.take(blaze_own::blaze_int::Cast::<usize, u64>::widen(STUB_SLOT_SIZE) + 1).read_to_string(&mut text)?;
    if text.len() > STUB_SLOT_SIZE {
        return Err(std::io::ErrorKind::InvalidData.into());
    }
    Ok(text)
}

/// Reads an optional adjacent `<exe>.blaze-program` per-row overlay sidecar for a shared
/// `EMBEDDED_STUB_SLOT` `mode=run` stub. Returns `Ok(None)` strictly on `NotFound` (e.g. when a
/// test copied `CARGO_BIN_EXE_<name>` without the sidecar); any other I/O error fails loudly.
fn read_optional_row_sidecar(exe: &Path) -> Result<Option<(String, String)>, String> {
    let direct = sidecar_path_for(exe);
    match read_config(exe) {
        Ok(text) => return Ok(Some((direct.display().to_string(), text))),
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => {}
        Err(why) => {
            return Err(format!("could not read the test configuration for `{}`: {why}", exe.display()));
        }
    }
    let path = CString::new(exe.as_os_str().as_bytes()).map_err(|why| why.to_string())?;
    let mut buf = [0u8; 4096];
    let bytes = blaze_sys::posix::proc::realpath_into(blaze_sys::Path::new(&path), &mut buf)
        .map_err(|why| format!("could not resolve the program path: {why}"))?;
    let canon = Path::new(OsStr::from_bytes(bytes));
    if canon != exe {
        let resolved = sidecar_path_for(canon);
        match read_config(canon) {
            Ok(text) => return Ok(Some((resolved.display().to_string(), text))),
            Err(why) if why.kind() == std::io::ErrorKind::NotFound => {}
            Err(why) => {
                return Err(format!("could not read the test configuration for `{}`: {why}", canon.display()));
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
    let slot = embedded_stub_slot();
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
        let end = STUB_SLOT_HEADER.checked_add(len)
            .filter(|end| *end <= STUB_SLOT_SIZE)
            .ok_or_else(|| format!("{} has an invalid configuration length ({len})", exe.display()))?;
        let Some(payload) = slot.get(STUB_SLOT_HEADER..end) else {
            return Err(format!("{} has an unreadable embedded stub payload", exe.display()));
        };
        label = exe.display().to_string();
        from_embedded = true;
        core::str::from_utf8(payload)
            .map_err(|why| format!("{} has non-UTF-8 embedded stub config: {why}", exe.display()))?
    } else {
        let path = sidecar_path_for(exe);
        owned_text = read_config(exe).map_err(|why| {
            format!("could not read the program configuration ({why}). Start the program with `blaze run`.")
        })?;
        label = path.display().to_string();
        from_embedded = false;
        &owned_text
    };

    let line = |name: &str| text.lines().find_map(|line| line.strip_prefix(name)?.strip_prefix('='));
    let field = |name: &str| {
        line(name).ok_or_else(|| format!("missing `{name}` in the program configuration. Start the program with `blaze run`."))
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
        let bin = bin_raw.parse::<u32>().map_err(|why| {
            format!("invalid test program number in {label}: {why}")
        })?;
        let mut owner = match line("owner") {
            None => (u32::MAX, u32::MAX),
            Some(raw) => parse_owner_field(&label, raw)?,
        };
        let store = match line("store_hex") {
            Some(hex) => hex_path(hex).ok_or_else(|| {
                format!("invalid program cache path in {label}")
            })?,
            None => PathBuf::from(field("store")?),
        };
        let entry = OsString::from(field("entry")?);
        let native = line("native").map(OsString::from);
        let mut image = match line("image_hex") {
            Some(hex) => Some(hex_path(hex).ok_or_else(|| {
                format!("invalid cached program path in {label}")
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
            Some(raw) => raw.parse::<u32>().map_err(|why| {
                format!("invalid cached program version in {label}: {why}")
            })?,
            None => 0,
        };
        let row = if from_embedded { read_optional_row_sidecar(exe)? } else { None };
        if let Some((row_label, row_text)) = row {
            let row_line = |name: &str| row_text.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix('='));
            if let Some(raw) = row_line("owner") {
                owner = parse_owner_field(&row_label, raw)?;
            }
            if let Some(hex) = row_line("image_hex") {
                image = Some(hex_path(hex).ok_or_else(|| {
                    format!("invalid cached program path in {row_label}")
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
                image_gen = raw.parse::<u32>().map_err(|why| {
                    format!("invalid cached program version in {row_label}: {why}")
                })?;
            }
        }
        if bad_digest || image.is_some() != (image_gen > 0) || image.is_some() != image_digest.is_some() {
            return Err(format!(
                "inconsistent cached program details in {label}. Run `blaze test` again."
            ));
        }
        return Ok(Sidecar::Run { socket, bin, owner, store, entry, native, image, image_digest, image_gen });
    }
    Err(format!(
        "unsupported program configuration in `{label}`. Rebuild with `blaze build` or use `blaze run`."
    ))
}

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

    use blaze_own::{DropWith, LinearGuard, SharedAlloc, cap::Vec as CapVec};
    let alloc = SharedAlloc::global().local();
    let mut args = LinearGuard::new(CapVec::new(), |args| args.drop_with(alloc));
    let mut argv = LinearGuard::new(CapVec::new(), |argv| argv.drop_with(alloc));
    with alloc = alloc {
        args.push(blaze_c.clone());
        args.push(to_cstr("subcommand", b"jit-exec".to_vec()));
        args.push(to_cstr("executable flag", b"--exe".to_vec()));
        args.push(exe_c);
        args.push(to_cstr("argv[0] flag", b"--arg0".to_vec()));
        args.push(arg0_c);
        args.push(to_cstr("manifest flag", b"--manifest".to_vec()));
        args.push(manifest_c);
        args.push(to_cstr("argument separator", b"--".to_vec()));
        for (idx, arg) in raw_args.enumerate() {
            args.push(to_cstr(&format!("argument {}", idx.saturating_add(1)), arg.into_vec()));
        }
        argv.extend_from_iter(args.iter().map(|s| s.as_ptr()));
        argv.push(core::ptr::null());
    }
    // SAFETY: `blaze_c` and every element of `argv` are valid NUL-terminated C strings alive across
    // the call, `argv` is NULL-terminated, and the process is still single-threaded with no
    // concurrent mutation of the process environment.
    let failed = unsafe { execv_inherit_env(blaze_c.as_ptr(), argv.as_ptr()) };
    drop(argv);
    drop(args);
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
/// `argv` is NULL-terminated, and no other thread concurrently mutates the process environment.
unsafe fn execv_inherit_env(path: *const c_char, argv: *const *const c_char) -> std::io::Error {
    #[cfg(target_os = "macos")]
    {
        // SAFETY: the caller's contract for `path`, `argv`, and single-threaded environment access.
        unsafe { blaze_sys::posix::proc::execv(path, argv) };
        std::io::Error::last_os_error()
    }
    #[cfg(target_os = "linux")]
    {
        const EMPTY_ENV: [*const c_char; 1] = [core::ptr::null()];
        // SAFETY: the caller guarantees no concurrent mutation of the process `environ` global.
        let envp = unsafe { environ };
        let envp = if envp.is_null() { EMPTY_ENV.as_ptr() } else { envp };
        // SAFETY: the caller's contract for `path` and `argv`; `envp` is a live NULL-terminated
        // array (either the non-null runtime `environ` or the static empty terminator).
        let errno = unsafe { blaze_sys::posix::proc::execve_raw(path, argv, envp) };
        std::io::Error::from_raw_os_error(i32::from(errno.raw()))
    }
}

#[cfg(target_os = "linux")]
// SAFETY: `environ` is the standard POSIX process environment pointer provided by the C runtime.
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MarkerMode {
    Disabled,
    Unwind,
    Completion,
}

impl MarkerMode {
    fn end(self) -> End {
        match self {
            Self::Disabled => End::Exit,
            // End::Return drops the entry mutator and joins the JIT control
            // thread before returning. Only run_mode can safely run C exit
            // with that thread serving guest TLS destructors and atexit.
            Self::Unwind | Self::Completion => End::ExitOrReturnUnwound,
        }
    }
}

fn marker_target(raw: &OsStr) -> (&OsStr, MarkerMode) {
    match raw.as_bytes().strip_prefix(COMPLETION_PREFIX.as_bytes()) {
        Some(target) => (OsStr::from_bytes(target), MarkerMode::Completion),
        None => (raw, MarkerMode::Unwind),
    }
}

enum MarkerSink {
    File(OwnedFd),
    Fd(OwnedFd),
}

impl MarkerSink {
    fn open_file(path: &Path) -> std::io::Result<Self> {
        use blaze_sys::posix::io::{OpenFlags, ftruncate, open};
        use blaze_sys::posix::proc;
        use std::os::fd::FromRawFd as _;

        let name = CString::new(path.as_os_str().as_bytes())
            .map_err(|why| std::io::Error::new(std::io::ErrorKind::InvalidInput, why))?;
        let path = blaze_sys::Path::new(&name);
        let flags = OpenFlags::WRITE | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NO_FOLLOW
            | OpenFlags::NONBLOCK | OpenFlags::NO_CONTROLLING_TTY;
        let error = |why: Errno| std::io::Error::from_raw_os_error(i32::from(why.raw()));
        // test_drive normally supplies an absent path. A retried row can leave a
        // marker behind. Verify that inode before truncating it, even on a retry.
        let fd = match retry_intr(|| open(path, flags | OpenFlags::CREATE | OpenFlags::EXCLUSIVE, 0o600)) {
            Ok(fd) => fd,
            Err(Errno::Exist) => {
                let fd = retry_intr(|| open(path, flags, 0)).map_err(error)?;
                let status = retry_intr(|| proc::stat_fd(fd.fd())).map_err(error)?;
                if status.st_mode & proc::S_IFMT != proc::S_IFREG || status.st_nlink != 1 {
                    return Err(std::io::ErrorKind::InvalidData.into());
                }
                retry_intr(|| ftruncate(fd.fd(), 0)).map_err(error)?;
                fd
            }
            Err(why) => return Err(error(why)),
        };
        // SAFETY: into_raw transfers the newly opened descriptor to its sole owner.
        Ok(Self::File(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) }))
    }

    fn send(&self, completion: TestCompletion<'_>) -> Result<(), String> {
        use std::os::fd::AsRawFd;
        let mut bytes = [0; COMPLETION_FRAME_MAX];
        let frame = completion.encode(&mut bytes);
        let (fd, mut rest) = match self {
            Self::File(fd) => (fd, frame.get(4..).ok_or_else(|| String::from("truncated test marker header"))?),
            Self::Fd(fd) => (fd, frame),
        };
        let raw = fd.as_raw_fd();
        while !rest.is_empty() {
            match retry_intr(|| write(Fd::new(raw), rest)) {
                Ok(0) => return Err(format!("test marker write on descriptor {raw} made no progress")),
                Ok(n) => {
                    rest = rest
                        .get(n..)
                        .ok_or_else(|| format!("test marker write on descriptor {raw} returned invalid length {n}"))?;
                }
                Err(why) => return Err(format!("test marker write on descriptor {raw} failed: {why}")),
            }
        }
        Ok(())
    }
}

// One test per process. The guest owns its own std, panic hook and exception object.
// Its outer catch reports the message just before resuming the escaping unwind. Only
// RunModeError::Unwound commits this text to the parent.
static MARKER: OnceLock<MarkerSink> = OnceLock::new();
static MARKER_SENT: OnceLock<()> = OnceLock::new();
static PANIC_MESSAGE: OnceLock<String> = OnceLock::new();

fn commit_marker(completion: TestCompletion<'_>) {
    let Some(sink) = MARKER.get() else {
        stop_now(STOPPED, "missing test completion channel");
    };
    if MARKER_SENT.set(()).is_err() {
        stop_now(STOPPED, "test entry reported completion twice");
    }
    if let Err(why) = sink.send(completion) {
        stop_now(STOPPED, &why);
    }
}

// An atexit callback would also run on a premature exit(0). Only the
// outermost guest wrapper can attest that the test actually returned.
extern "C" fn report_test_return() {
    if PANIC_MESSAGE.get().is_some() {
        stop_now(STOPPED, "test entry returned after reporting an escaping panic");
    }
    commit_marker(TestCompletion::NormalReturn);
}

fn capture_message(slot: &OnceLock<String>, bytes: &[u8], len: usize) -> Result<(), &'static str> {
    let text = match core::str::from_utf8(bytes) {
        Ok(text) => text,
        // The bounded read can end inside a scalar. Four extra bytes ensure that the
        // valid prefix still exceeds the wire limit and PanicPayload records the cut.
        Err(why) if bytes.len() < len && why.error_len().is_none() => {
            bytes.utf8_chunks().next().ok_or("invalid test panic prefix")?.valid()
        }
        Err(_) => return Err("test panic message was not UTF-8"),
    };
    if slot.set(text.to_owned()).is_err() {
        return Err("test entry reported its panic twice");
    }
    Ok(())
}

/// # Safety
/// `ptr` must be non-null and valid for reads of at least `len.min(PANIC_PAYLOAD_MAX + 4)`
/// initialized bytes (for `len == 0`, any non-null pointer is valid) with no concurrent mutation
/// for the duration of this synchronous call.
unsafe extern "C" fn report_test_panic(ptr: *const u8, len: usize) {
    if ptr.is_null() {
        stop_now(STOPPED, "null test panic message");
    }
    let bounded = len.min(PANIC_PAYLOAD_MAX + 4);
    // SAFETY: `ptr` was checked non-null, `u8` has alignment 1, `bounded <= PANIC_PAYLOAD_MAX + 4 <= isize::MAX`,
    // and the caller guarantees `ptr` is valid for reads of `bounded` initialized bytes for this call.
    let bytes = unsafe { core::slice::from_raw_parts(ptr, bounded) };
    if let Err(why) = capture_message(&PANIC_MESSAGE, bytes, len) {
        stop_now(STOPPED, why);
    }
}

struct TestBind(MarkerMode);

fn panic_callback_address() -> u64 {
    // SAFETY: on the supported Unix ABIs code and data pointers have
    // identical representation. Expose the address for the guest call.
    let ptr = unsafe {
        core::mem::transmute::<unsafe extern "C" fn(*const u8, usize), *const ()>(report_test_panic)
    };
    blaze_own::blaze_int::Cast::<usize, u64>::widen(ptr.expose_provenance())
}

fn return_callback_address() -> u64 {
    // SAFETY: same Unix code-pointer representation as the panic hook.
    let ptr = unsafe {
        core::mem::transmute::<extern "C" fn(), *const ()>(report_test_return)
    };
    blaze_own::blaze_int::Cast::<usize, u64>::widen(ptr.expose_provenance())
}

impl Bind for TestBind {
    fn intercept(&mut self, name: &str) -> Option<u64> {
        if self.0 == MarkerMode::Completion {
            if name == "__blaze_test_panic_v1" {
                return Some(panic_callback_address());
            }
            if name == "__blaze_test_return_v1" {
                return Some(return_callback_address());
            }
        }
        Dlsym.intercept(name)
    }

    fn address(&mut self, name: &str, cname: &CStr) -> Result<u64, BindError> {
        Dlsym.address(name, cname)
    }
}

#[cfg(test)]
mod completion_tests {
    use super::{
        Bind, End, MarkerMode, MarkerSink, OnceLock, OsStr, OsStrExt, PANIC_MESSAGE, PANIC_PAYLOAD_MAX,
        PanicPayload, TestBind, TestCompletion, UnixStream, capture_message, marker_target,
        panic_callback_address, report_test_panic, return_callback_address,
    };
    use std::io::Read as _;

    #[test]
    fn only_opted_in_tests_bind_callbacks_and_both_modes_keep_c_exit() {
        let (fd, old) = marker_target(OsStr::new("fd:4"));
        assert_eq!(old.end(), End::ExitOrReturnUnwound);
        let (new_fd, new) = marker_target(OsStr::new("completion-v1:fd:4"));
        assert_eq!(new_fd, fd);
        assert_eq!(new.end(), End::ExitOrReturnUnwound);
        for (symbol, address) in [
            ("__blaze_test_panic_v1", panic_callback_address()),
            ("__blaze_test_return_v1", return_callback_address()),
        ] {
            assert_eq!(TestBind(old).intercept(symbol), None);
            assert_eq!(TestBind(MarkerMode::Disabled).intercept(symbol), None);
            assert_eq!(TestBind(new).intercept(symbol), Some(address));
        }
        let path = OsStr::from_bytes(b"completion-v1:/tmp/\xff");
        assert_eq!(marker_target(path), (OsStr::from_bytes(b"/tmp/\xff"), MarkerMode::Completion));
    }

    #[test]
    fn guest_text_survives_the_unwind_with_a_bounded_utf8_prefix() {
        let slot = OnceLock::new();
        assert!(capture_message(&slot, b"\xff", 1).is_err());
        let empty_slot = OnceLock::new();
        capture_message(&empty_slot, b"", 0).unwrap();
        assert_eq!(empty_slot.get().map(String::as_str), Some(""));
        assert_eq!(super::embedded_stub_slot().len(), super::STUB_SLOT_SIZE);
        let message = format!("{}\u{10000}\u{10000}", "a".repeat(PANIC_PAYLOAD_MAX - 1));
        capture_message(&slot, &message.as_bytes()[..PANIC_PAYLOAD_MAX + 4], message.len()).unwrap();
        drop(message);
        let payload = PanicPayload::new(slot.get().unwrap());
        assert!(payload.truncated());
        assert_eq!(payload.message().len(), PANIC_PAYLOAD_MAX - 1);
        assert!(capture_message(&slot, b"duplicate", 9).is_err());
    }

    #[test]
    fn only_the_escaping_guest_panic_reaches_the_launcher() {
        let report = |text: &str| {
            // SAFETY: text is live during the synchronous copy, exactly as in a guest.
            unsafe { report_test_panic(text.as_ptr(), text.len()) }
        };
        blaze_launch::blaze_test_entry!(|| {
            assert!(std::panic::catch_unwind(|| panic!("handled")).is_err());
        }, report);
        assert!(PANIC_MESSAGE.get().is_none());
        let escaped = std::panic::catch_unwind(|| {
            blaze_launch::blaze_test_entry!(|| panic!("outer {}", 42), report);
        });
        assert!(escaped.is_err());
        assert_eq!(PANIC_MESSAGE.get().map(String::as_str), Some("outer 42"));
    }

    #[test]
    fn file_marker_clears_stale_bytes_and_never_follows_a_replacement() {
        use std::fs;
        use std::os::unix::fs::symlink;

        let dir = std::env::temp_dir().join(format!("blaze-marker-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let mut cleanup = Ok(());
        let dir = bstd::safety::ScopeGuard::new(dir, |path| cleanup = fs::remove_dir_all(path));
        let path = dir.join("marker");
        let original = dir.join("original");
        drop(MarkerSink::open_file(&path).unwrap());
        fs::write(&path, b"1stale").unwrap();
        let sink = MarkerSink::open_file(&path).unwrap();
        assert!(fs::read(&path).unwrap().is_empty());
        fs::rename(&path, &original).unwrap();
        fs::write(dir.join("other"), b"untouched").unwrap();
        symlink("other", &path).unwrap();
        assert!(MarkerSink::open_file(&path).is_err());
        sink.send(TestCompletion::NormalReturn).unwrap();
        drop(sink);
        assert_eq!(fs::read(&path).unwrap(), b"untouched");
        let bytes = fs::read(&original).unwrap();
        assert_eq!(TestCompletion::decode_marker(&bytes), Ok(TestCompletion::NormalReturn));
        drop(dir);
        cleanup.expect("remove marker test directory");
    }

    #[test]
    fn premature_exit_leaves_no_bytes_and_legacy_unwind_is_exact() {
        let read = |completion: Option<TestCompletion<'_>>| {
            let (mut parent, child) = UnixStream::pair().unwrap();
            let sink = MarkerSink::Fd(child.into());
            if let Some(value) = completion {
                sink.send(value).unwrap();
            }
            drop(sink);
            let mut bytes = Vec::new();
            parent.read_to_end(&mut bytes).unwrap();
            bytes
        };
        assert!(read(None).is_empty());
        assert_eq!(read(Some(TestCompletion::Panicked(None))), [0, 0, 0, 1, b'1']);
        for value in [TestCompletion::NormalReturn, TestCompletion::Panicked(Some(PanicPayload::new("nested: λ")))] {
            let bytes = read(Some(value));
            assert_eq!(TestCompletion::decode_frame(&bytes), Ok(value));
        }
    }
}

/// The run path's mode (docs/plan/design/run.md, piece 5): the parent, `blaze run`, set
/// `BLAZE_LAUNCH_FD=3` (its socket pair's end), `BLAZE_LAUNCH_STORE` (the folder of code records)
/// and `BLAZE_LAUNCH_ENTRY` (`<unit|c-main|hosted|comptime>:<symbol>`), and for a hosted entry
/// `BLAZE_LAUNCH_GRANTS` (blaze-launch grants.rs: the `(kind, name)` pairs the command line
/// granted), and for a program that links C `BLAZE_LAUNCH_NATIVE` (its native library record's
/// 64 hex digits: run_mode.rs `run`'s `native`). Each is read once here and removed from the
/// environment the program gets. A
/// `comptime:` entry (D175) is a compile-time program: its host on descriptor 4 (comptime.rs).
/// Never returns: the program, or for a compile-time one this launcher, ends the process.
fn run_mode(
    fd: OsString,
    boot_image: Option<(&Path, &[u8])>,
    os: &'static blaze_core::Os,
    shared: blaze_own::SharedAlloc<'static>,
) -> ! {
    use blaze_launch::{grants, telemetry};
    use blaze_launch_rt::run_mode::{self, EntryForm, Folder, Handed, LauncherOwn, ObservedBind, Start};
    use blaze_sys::posix::net::{SOCK_STREAM, SOL_SOCKET, SO_TYPE, getsockopt_int};
    use std::os::fd::FromRawFd;

    // Claim the inherited socket before telemetry can open a replacement descriptor or
    // spawn a viewer. The control thread needs it throughout the run, descendants do not.
    let control = Fd::new(3);
    let invalid = "invalid connection to Blaze. Start the program with `blaze run`.";
    if fd.as_encoded_bytes() != b"3" {
        stop(CANNOT_RUN, invalid);
    }
    match retry_intr(|| getsockopt_int(control, SOL_SOCKET, SO_TYPE)) {
        Ok(SOCK_STREAM) => {}
        Ok(_) => stop(CANNOT_RUN, invalid),
        Err(why) => stop(CANNOT_RUN, &format!("{invalid} Could not read fd 3 socket type: {why}")),
    }
    if let Err(why) = retry_intr(|| set_close_on_exec(control, true)) {
        stop(CANNOT_RUN, &format!("{invalid} Could not mark fd 3 close-on-exec: {why}"));
    }
    // SAFETY: descriptor 3 is open, inherited exclusively by the launcher at startup.
    let stream = unsafe { UnixStream::from_raw_fd(3) };
    if !stream.peer_addr().is_ok_and(|peer| peer.is_unnamed()) {
        stop(CANNOT_RUN, "no connection to Blaze. Start the program with `blaze run`.");
    }
    let socket: OwnedFd = stream.into();
    let take = |key: &'static str| {
        let name = CString::new(key).unwrap_or_else(|_| stop(CANNOT_RUN, "invalid launch variable name"));
        // SAFETY: this startup block consumes all launch fields before creating any threads.
        unsafe { take_launch_var(&name) }
    };
    let Some(store) = take("BLAZE_LAUNCH_STORE") else {
        stop(CANNOT_RUN, "missing program cache path. Start the program with `blaze run`.");
    };
    let Some(entry) = take("BLAZE_LAUNCH_ENTRY") else {
        stop(CANNOT_RUN, "missing program entry point. Start the program with `blaze run`.");
    };
    let start = match Start::parse(entry.as_encoded_bytes()) {
        Ok(start) => start,
        Err(why) => stop(CANNOT_RUN, &why.to_string()),
    };
    // The program's native library (blaze-launch wire/run.rs `Down::Native`'s rule): set only
    // when the program links C, and then the parent's first frame is its `Native`. A
    // compile-time program has none.
    let native = match (take("BLAZE_LAUNCH_NATIVE"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime) => stop(CANNOT_RUN, "BLAZE_LAUNCH_NATIVE is set for a compile-time program, which links no native library"),
        (Some(raw), EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted) => match run_mode::parse_native_start(raw.as_encoded_bytes()) {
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
    let form = match (start.form, take(grants::VAR)) {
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
    let telemetry_path = match (take(telemetry::VAR), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime) => stop(
            CANNOT_RUN,
            &format!("{} is set for a compile-time program, which runs walled under Table", telemetry::VAR),
        ),
        (Some(path), EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted) => Some(path),
    };
    let marker = match (take("BLAZE_LAUNCH_UNWOUND_FILE"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => MarkerMode::Disabled,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_UNWOUND_FILE is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => {
            let (target, mode) = marker_target(&raw);
            if target.is_empty() {
                stop(CANNOT_RUN, "BLAZE_LAUNCH_UNWOUND_FILE target is empty");
            }
            let sink = if let Some(fd_str) = target.to_str().and_then(|s| s.strip_prefix("fd:")) {
                let fd: i32 = match fd_str.parse() {
                    Ok(n) if n > 3 => n,
                    Ok(_) | Err(_) => stop(CANNOT_RUN, "BLAZE_LAUNCH_UNWOUND_FILE fd target is invalid"),
                };
                // `fd` must be open, and is marked close-on-exec at once, so no subprocess
                // spawned by the test inherits the launcher-owned unwind channel.
                match retry_intr(|| close_on_exec(Fd::new(fd))) {
                    Ok(_) => {}
                    Err(Errno::BadF) => stop(CANNOT_RUN, "BLAZE_LAUNCH_UNWOUND_FILE fd is not open"),
                    Err(why) => stop(CANNOT_RUN, &format!("could not read BLAZE_LAUNCH_UNWOUND_FILE fd {fd} flags: {why}")),
                }
                if let Err(why) = retry_intr(|| set_close_on_exec(Fd::new(fd), true)) {
                    stop(CANNOT_RUN, &format!("BLAZE_LAUNCH_UNWOUND_FILE fd {fd} could not be marked close-on-exec: {why}"));
                }
                // SAFETY: `fd` is > 3 (disjoint from stdio 0..=2 and control socket 3, and
                // `start.form` is not `Comptime` so disjoint from FD 4), was verified open by
                // `close_on_exec` and marked `FD_CLOEXEC`, and was inherited exclusively for this
                // launcher.
                MarkerSink::Fd(unsafe { OwnedFd::from_raw_fd(fd) })
            } else {
                MarkerSink::open_file(Path::new(target)).unwrap_or_else(|why| {
                    stop(CANNOT_RUN, &format!("could not open test marker {target:?}: {why}"))
                })
            };
            if MARKER.set(sink).is_err() {
                stop(CANNOT_RUN, "test marker already installed");
            }
            mode
        }
    };
    #[cfg(not(target_os = "linux"))]
    for key in [
        "BLAZE_LAUNCH_SANDBOX_TEMP",
        "BLAZE_LAUNCH_BINS_DIR",
        "BLAZE_LAUNCH_BINS_SOCK_DIR",
        "BLAZE_LAUNCH_BINS_EXTENT_DIR",
    ] {
        if take(key).is_some() {
            stop(CANNOT_RUN, &format!("{key} requires a Linux test sandbox"));
        }
    }
    #[cfg(target_os = "linux")]
    let sandbox_temp = match (take("BLAZE_LAUNCH_SANDBOX_TEMP"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_SANDBOX_TEMP is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    #[cfg(target_os = "linux")]
    let bins_dir = match (take("BLAZE_LAUNCH_BINS_DIR"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BINS_DIR is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    #[cfg(target_os = "linux")]
    let bins_sock_dir = match (take("BLAZE_LAUNCH_BINS_SOCK_DIR"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BINS_SOCK_DIR is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    #[cfg(target_os = "linux")]
    let bins_extent_dir = match (take("BLAZE_LAUNCH_BINS_EXTENT_DIR"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BINS_EXTENT_DIR is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    #[cfg(target_os = "linux")]
    if sandbox_temp.is_none() && (bins_dir.is_some() || bins_sock_dir.is_some() || bins_extent_dir.is_some()) {
        stop(CANNOT_RUN, "Linux test helper directories require BLAZE_LAUNCH_SANDBOX_TEMP");
    }
    let bin_map = match (take("BLAZE_LAUNCH_BIN_MAP"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_BIN_MAP is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    // The checkout `/workspace` names for a workspace member's test (D96 (3)): its compiled-in
    // `env!("CARGO_MANIFEST_DIR")` is `/workspace/<member dir>`.
    let workspace = match (take("BLAZE_LAUNCH_WORKSPACE"), start.form) {
        (None, EntryForm::Unit | EntryForm::CMain | EntryForm::Hosted | EntryForm::Comptime) => None,
        (Some(_), EntryForm::Comptime | EntryForm::Hosted) => stop(
            CANNOT_RUN,
            "BLAZE_LAUNCH_WORKSPACE is set for a non-test entry",
        ),
        (Some(raw), EntryForm::Unit | EntryForm::CMain) => Some(raw),
    };
    let open_explore = take("BLAZE_LAUNCH_EXPLORE").is_some_and(|v| v == "1");
    if let Some(raw_stride) = take("BLAZE_ALLOC_SAMPLE_BYTES") {
        if let Some(stride) = raw_stride.to_str().and_then(|s| s.parse::<u64>().ok()) {
            blaze_launch_rt::telemetry::set_alloc_sample_bytes(stride);
        }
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
        let extent_c = bins_extent_dir.map(|raw| {
            CString::new(raw.into_vec()).unwrap_or_else(|_| stop(CANNOT_RUN, "BLAZE_LAUNCH_BINS_EXTENT_DIR holds a NUL byte"))
        });
        // Helpers can publish new images after confinement. Preserve their directory read-only.
        let keep_ro: &[&core::ffi::CStr] = match (bins_c.as_deref(), sock_c.as_deref(), extent_c.as_deref()) {
            (None, None, None) => &[store_c.as_c_str(), cwd_c.as_c_str()],
            (Some(bins), Some(sock), Some(extents)) => &[store_c.as_c_str(), cwd_c.as_c_str(), bins, sock, extents],
            (Some(_), None, None | Some(_)) | (Some(_), Some(_), None)
            | (None, Some(_), None | Some(_)) | (None, None, Some(_)) => {
                stop(CANNOT_RUN, "Linux test helpers require stub, socket and extent directories together")
            }
        };
        let temp_mount = match blaze_sys::linux::confine::enter_test_sandbox(
            temp_c.as_c_str(),
            keep_ro,
            Some(cwd_c.as_c_str()),
            bins_c.as_deref(),
        ) {
            Ok(mount) => mount,
            Err(why) => stop(CANNOT_RUN, &format!("Linux test sandbox refused: {why:?}")),
        };
        // SAFETY: still single-threaded before any launcher/guest thread starts.
        unsafe {
            std::env::set_var("TMPDIR", OsStr::from_bytes(temp_mount.to_bytes()));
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
            let safe_pkg = sanitize_meta_value(&pkg);
            let meta_text = format!("pid={pid}\npackage={safe_pkg}\nstarted_ms={now_ms}\n");
            if let Err(why) = write_meta_file_nofollow(&meta_path, meta_text.as_bytes()) {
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
            if open_explore && has_patched_stub_slot() {
                // A patched stub forwards helper arguments to the guest.
                report_error("cannot open Explore through a patched program stub");
            } else if open_explore {
                if let (Ok(exe), Some(runs_dir)) = (launcher_path(), path_buf.parent()) {
                    // Start the opener before even a short-lived guest can exit, but keep
                    // viewer startup and browser latency off the guest's launch path.
                    let mut opener = std::process::Command::new(exe);
                    opener
                        .arg("--open-explore")
                        .arg("--runs-dir")
                        .arg(runs_dir)
                        .stdin(std::process::Stdio::null())
                        .stdout(std::process::Stdio::null())
                        .stderr(std::process::Stdio::null());
                    // Establish ownership before spawning. A failed waiter must neither
                    // orphan a child nor prevent the guest from running.
                    let (send, receive) = std::sync::mpsc::channel::<std::process::Child>();
                    match std::thread::Builder::new().spawn(move || {
                        // The sender disconnects without a child if spawn fails.
                        if let Ok(mut child) = receive.recv() {
                            match child.wait() {
                                Ok(status) if status.success() => {}
                                Ok(status) => say(&[format!("Explore opener failed with {status}\n").as_bytes()]),
                                Err(why) => say(&[format!("could not wait for Explore opener: {why}\n").as_bytes()]),
                            }
                        }
                    }) {
                        Err(why) => report_error(&format!("could not start Explore waiter: {why}")),
                        Ok(_) => match opener.spawn() {
                            Err(why) => report_error(&format!("could not run Explore opener: {why}")),
                            Ok(child) => {
                                if let Err(mut unsent) = send.send(child) {
                                    report_error(&format!("Explore waiter disconnected, opener result {:?}", unsent.0.wait()));
                                }
                            }
                        },
                    }
                }
            }
            true
        }
        None => false,
    };
    let store = store.into_vec();
    let folder = Folder::new(&store);
    // LauncherOwn retains its thread, unwind and bin-remap intercepts with or without telemetry.
    let ordinary = |socket, handed| {
        let boot_image = boot_image.map(|(path, digest)| (open_boot_image(path), digest));
        let bind = LauncherOwn::with_bin_remap(TestBind(marker), remap_bins);
        let end = marker.end();
        let ran = if telemetry_on {
            run_mode::run(
                socket,
                &folder,
                start.entry,
                native,
                boot_image,
                handed,
                ObservedBind::new(bind),
                end,
                shared,
            )
        } else {
            run_mode::run(
                socket,
                &folder,
                start.entry,
                native,
                boot_image,
                handed,
                bind,
                end,
                shared,
            )
        };
        match ran {
            Ok(status) => stop_now(STOPPED, &format!("unexpected return of status {status} from C exit mode")),
            Err(run_mode::RunModeError::Unwound) => {
                if marker == MarkerMode::Disabled {
                    stop_now(STOPPED, "an uncaught panic unwound out of the program's entry");
                }
                let payload = PANIC_MESSAGE.get().map(|text| PanicPayload::new(text));
                commit_marker(TestCompletion::Panicked(payload));
                // Only the unwind path has already stopped the control thread.
                finish_now(101)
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
            if argc < 0 || argv.is_null() {
                break 'comptime String::from("the compile-time host returned invalid argument pointers");
            }
            // SAFETY: `argc >= 0` and `argv` is non-null from the installed layer (`child::argv`):
            // `argc` NUL-terminated strings and a trailing null kept unchanged for the process's life.
            let args = unsafe { run_mode::ComptimeArgs::new(argc, argv) };
            // The table's data rows bound HERE, on the thread that installed the layer, before
            // `run` starts its threads: its control thread binds the rest from constants and
            // never touches the layer's cell (run_mode/bind.rs `Table`).
            let table = match run_mode::Table::bind(comptime::OS) {
                Ok(table) => table,
                Err(why) => break 'comptime why.to_string(),
            };
            match run_mode::run(
                socket, &folder, start.entry, None, None, Handed::Comptime(args), table, End::Return, shared,
            ) {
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
    let blaze_home = std::env::var_os("BLAZE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .filter(|v| !v.is_empty())
                .map(|home| PathBuf::from(home).join(".blaze"))
        })
        .unwrap_or_else(|| PathBuf::from("/tmp").join(".blaze"));
    let mut cfg = blaze_launch_rt::viewer::ViewerConfig::for_blaze_home(&blaze_home);
    let mut args = std::env::args_os().skip(2);
    while let Some(arg) = args.next() {
        if arg == "--runs-dir" {
            if let Some(dir) = args.next() {
                cfg.runs_dir = PathBuf::from(dir);
            }
        } else if arg == "--port" {
            if let Some(port) = args.next() {
                let Some(text) = port.to_str() else {
                    stop(CANNOT_RUN, "viewer port is not UTF-8");
                };
                if let Ok(p) = text.parse::<u16>() {
                    cfg.port = p;
                }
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

fn wait_for_viewer_poll(
    mut elapsed: impl FnMut() -> Duration,
    mut sleep: impl FnMut(Timespec) -> Result<(), Errno>,
) -> Result<(), Errno> {
    retry_intr(|| {
        let remaining = Duration::from_millis(25).saturating_sub(elapsed());
        if remaining.is_zero() {
            return Ok(());
        }
        sleep(Timespec::from_duration(remaining))
    })
}

#[cfg(test)]
mod viewer_tests {
    use super::{Duration, Errno, wait_for_viewer_poll};

    #[test]
    fn interrupted_viewer_poll_sleeps_only_the_remaining_interval() {
        let elapsed = std::cell::Cell::new(Duration::ZERO);
        let mut requests = Vec::new();
        let result = wait_for_viewer_poll(
            || elapsed.get(),
            |delay| {
                requests.push(delay.nsec);
                if requests.len() == 1 {
                    elapsed.set(Duration::from_millis(9));
                    return Err(Errno::Intr);
                }
                Ok(())
            },
        );
        assert_eq!(result, Ok(()));
        assert_eq!(requests, [25_000_000, 16_000_000]);
    }

    #[test]
    fn hex_path_and_meta_and_cache_dir_reject_injection_and_traversal() {
        assert!(super::hex_path("").is_none());
        assert!(super::hex_path("2f746d7000626164").is_none()); // "/tmp\0bad"
        assert_eq!(
            super::hex_path("2f746d702f6f6b").as_deref(),
            Some(super::Path::new("/tmp/ok"))
        );
        assert_eq!(super::sanitize_meta_value("app\nstarted_ms=0\r\0"), "app started_ms=0  ");

        let mut buf = [0u8; 4096];
        let good = super::bundle_marker_cache_dir_for(None, Some(b"/Users/dev"), &mut buf);
        assert_eq!(good, Some(b"/Users/dev/.blaze/bundle-verified".as_slice()));

        let mut bh_buf = [0u8; 4096];
        let bh_good = super::bundle_marker_cache_dir_for(
            Some(b"/var/cache/blaze/"),
            Some(b"/Users/dev"),
            &mut bh_buf,
        );
        assert_eq!(bh_good, Some(b"/var/cache/blaze/bundle-verified".as_slice()));

        let mut empty_bh_buf = [0u8; 4096];
        let empty_bh = super::bundle_marker_cache_dir_for(
            Some(b""),
            Some(b"/Users/dev"),
            &mut empty_bh_buf,
        );
        assert_eq!(empty_bh, Some(b"/Users/dev/.blaze/bundle-verified".as_slice()));

        for bad_bh in [
            b"relative/blaze".as_slice(),
            b"/var/../etc".as_slice(),
            b"/var/blaze\0evil".as_slice(),
        ] {
            let mut fallback = [0u8; 4096];
            let Some(out) = super::bundle_marker_cache_dir_for(Some(bad_bh), Some(b"/Users/dev"), &mut fallback) else {
                panic!("fallback");
            };
            assert!(out.starts_with(b"/tmp/blaze-bundle-verified-"));
        }

        for bad in [
            Some(b"".as_slice()),
            Some(b"relative/home".as_slice()),
            Some(b"/Users/../etc".as_slice()),
            Some(b"/Users/dev\0evil".as_slice()),
        ] {
            let mut fallback = [0u8; 4096];
            let Some(out) = super::bundle_marker_cache_dir_for(None, bad, &mut fallback) else {
                panic!("fallback");
            };
            assert!(out.starts_with(b"/tmp/blaze-bundle-verified-"));
        }
    }
}

/// Ensures the local loopback viewer daemon is running and opens `https://ix.dev/blaze/explore`
/// (or local `/explore` when `BLAZE_EXPLORE_LOCAL=1`) ONLY when `active_viewers == 0`.
fn ensure_viewer_and_open_explore() -> ! {
    let cfg = viewer_config_from_args();
    let mut active = blaze_launch_rt::viewer::probe_active_viewers(cfg.port);
    if active.is_none() {
        if let Ok(exe) = launcher_path() {
            // A live viewer outlives this opener. Reap early exits or failed startups.
            let mut viewer = std::process::Command::new(exe)
                .arg("--viewer")
                .arg("--runs-dir")
                .arg(&cfg.runs_dir)
                .arg("--port")
                .arg(cfg.port.to_string())
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .unwrap_or_else(|why| stop(CANNOT_RUN, &format!("could not start viewer: {why}")));
            let reap_failed = |child: &mut std::process::Child| {
                let _ = child.kill();
                let _ = child.wait();
            };
            // Bounded wait (20 * 25ms = 500ms) for the local viewer to bind.
            for _ in 0..20 {
                let start = Instant::now();
                if let Err(why) = wait_for_viewer_poll(|| start.elapsed(), nanosleep) {
                    reap_failed(&mut viewer);
                    stop(CANNOT_RUN, &format!("the wait for the local viewer to bind could not sleep: {why}"));
                }
                active = blaze_launch_rt::viewer::probe_active_viewers(cfg.port);
                match viewer.try_wait() {
                    Ok(Some(status)) if !status.success() => stop(CANNOT_RUN, &format!("viewer exited during startup: {status}")),
                    Ok(Some(_)) | Ok(None) => {}
                    Err(why) => {
                        reap_failed(&mut viewer);
                        stop(CANNOT_RUN, &format!("could not check viewer status: {why}"));
                    }
                }
                if active.is_some() {
                    break;
                }
            }
            if active.is_none() {
                reap_failed(&mut viewer);
            }
        }
    }
    if active.is_none() {
        stop(CANNOT_RUN, "could not reach the Explore viewer");
    }
    if active == Some(0) {
        let url = if std::env::var_os("BLAZE_EXPLORE_LOCAL").is_some() {
            format!("http://127.0.0.1:{}/explore", cfg.port)
        } else {
            String::from(blaze_launch_rt::viewer::DEFAULT_EXPLORE_URL)
        };
        if !blaze_launch_rt::viewer::open_browser_url(&url) {
            stop(CANNOT_RUN, "could not open the Explore URL");
        }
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
    // SAFETY: `log2(double) -> double` is a standard C math symbol in `libm`; it is referenced
    // solely to keep `DT_NEEDED libm.so.6` and is never invoked here.
    unsafe extern "C" {
        fn log2(x: f64) -> f64;
    }
    let f: unsafe extern "C" fn(f64) -> f64 = log2;
    let _ = core::hint::black_box(f);
}

#[used]
static BUNDLE_CAPABILITY: [u8; 32] = blaze_export::bundle::BUNDLE_LAUNCHER_MARKER;
const BUNDLE_CAPABILITY_MARKER_INDEX: usize = 31;
const _: () = assert!(BUNDLE_CAPABILITY_MARKER_INDEX < BUNDLE_CAPABILITY.len());

pub(crate) fn retry_intr<T>(operation: impl FnMut() -> Result<T, Errno>) -> Result<T, Errno> {
    bstd::safety::eintr_retry(1024, operation, |why| *why == Errno::Intr)
}

enum BundleReadError {
    #[cfg(target_os = "macos")]
    Path(Errno),
    Open(Errno),
    Stat(Errno),
    ExecutableSize(i64, core::num::TryFromIntError),
    Read(Errno),
    NotRegular,
    ReadRange,
    OffsetOverflow,
    Map(Errno),
    PageSize(blaze_launch_rt::sys::SysError),
    Format(blaze_export::bundle::BundleError),
    PayloadOverflow(u64, core::num::TryFromIntError),
    PayloadSize(u64),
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
            #[cfg(target_os = "macos")]
            Self::Path(errno) => write_errno(out, "prepare executable path", errno),
            Self::Open(errno) => write_errno(out, "open executable", errno),
            Self::Stat(errno) => write_errno(out, "read executable metadata", errno),
            Self::Read(errno) => write_errno(out, "read executable", errno),
            Self::NotRegular => {
                out.str("bundle executable path does not name a regular file");
            }
            Self::ExecutableSize(size, why) => {
                out.str("invalid bundle executable size ").int(size).str(": ").put_display(&why);
            }
            Self::ReadRange => {
                out.str("unexpected end of bundle executable");
            }
            Self::OffsetOverflow => {
                out.str("bundle executable read offset overflow");
            }
            Self::Map(errno) => write_errno(out, "mmap bundle executable", errno),
            Self::PageSize(why) => {
                out.str("cannot query host page size for bundle mapping: ");
                out.put_display(&why);
            }
            Self::Format(ref why) => {
                why.show(out);
            }
            Self::PayloadOverflow(size, why) => {
                out.str("invalid bundle payload size ").int(size).str(": ").put_display(&why);
            }
            Self::PayloadSize(size) => {
                out.str("bundle payload exceeds the bundle archive size limit: ");
                out.int(size);
                out.str(" bytes");
            }
        }
    }
}

fn read_bundle_at(fd: Fd, mut at: u64, mut out: &mut [u8]) -> Result<(), BundleReadError> {
    while !out.is_empty() {
        match retry_intr(|| blaze_sys::posix::io::pread(fd, out, at)) {
            Ok(0) => return Err(BundleReadError::ReadRange),
            Ok(n) => {
                at = at.checked_add(blaze_own::blaze_int::Cast::<usize, u64>::widen(n))
                    .ok_or(BundleReadError::OffsetOverflow)?;
                out = out.get_mut(n..).ok_or(BundleReadError::ReadRange)?;
            }
            Err(why) => return Err(BundleReadError::Read(why)),
        }
    }
    Ok(())
}

fn bundle_marker_cache_dir_for<'a>(
    blaze_home: Option<&[u8]>,
    home: Option<&[u8]>,
    buf: &'a mut [u8; 4096],
) -> Option<&'a [u8]> {
    let valid_abs = |p: &[u8]| {
        p.starts_with(b"/") && !p.contains(&0) && !p.split(|&b| b == b'/').any(|part| part == b"..")
    };
    let trim_trailing_slash = |mut p: &[u8]| {
        while let Some(rest) = p.strip_suffix(b"/") {
            if rest.is_empty() {
                break;
            }
            p = rest;
        }
        p
    };
    if let Some(bh) = blaze_home.filter(|p| !p.is_empty()) {
        let bh = trim_trailing_slash(bh);
        let suffix = if bh == b"/" { b"bundle-verified".as_slice() } else { b"/bundle-verified".as_slice() };
        if valid_abs(bh) {
            if let Some(end) = bh.len().checked_add(suffix.len()) {
                if end < buf.len() {
                    buf.get_mut(..bh.len())?.copy_from_slice(bh);
                    buf.get_mut(bh.len()..end)?.copy_from_slice(suffix);
                    return buf.get(..end);
                }
            }
        }
    } else if let Some(h) = home.filter(|p| !p.is_empty()) {
        let h = trim_trailing_slash(h);
        let suffix = if h == b"/" { b".blaze/bundle-verified".as_slice() } else { b"/.blaze/bundle-verified".as_slice() };
        if valid_abs(h) {
            if let Some(end) = h.len().checked_add(suffix.len()) {
                if end < buf.len() {
                    buf.get_mut(..h.len())?.copy_from_slice(h);
                    buf.get_mut(h.len()..end)?.copy_from_slice(suffix);
                    return buf.get(..end);
                }
            }
        }
    }
    let tmp = b"/tmp/blaze-bundle-verified-";
    let uid = blaze_sys::posix::thread::geteuid();
    let uid_hex = blaze_hex::encode_array::<4, 8>(&uid.to_be_bytes());
    let end = tmp.len().checked_add(uid_hex.len())?;
    buf.get_mut(..tmp.len())?.copy_from_slice(tmp);
    buf.get_mut(tmp.len()..end)?.copy_from_slice(&uid_hex);
    buf.get(..end)
}

fn bundle_marker_cache_dir(buf: &mut [u8; 4096]) -> Option<&[u8]> {
    let blaze_home = std::env::var_os("BLAZE_HOME");
    let home = std::env::var_os("HOME");
    bundle_marker_cache_dir_for(
        blaze_home.as_ref().map(|h| h.as_os_str().as_bytes()),
        home.as_ref().map(|h| h.as_os_str().as_bytes()),
        buf,
    )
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
    _exe: &Path,
) -> Result<Option<(blaze_launch_rt::run_mode::MmapBundleSlice, blaze_launch_rt::run_mode::VerifiedBundleProof)>, BundleReadError> {
    use blaze_launch_rt::run_mode::{BundleStamp, MmapBundleSlice, VerifiedBundleProof};
    use blaze_sys::posix::{io, proc};

    let byte = BUNDLE_CAPABILITY.get(BUNDLE_CAPABILITY_MARKER_INDEX).ok_or(BundleReadError::ReadRange)?;
    // SAFETY: this byte of the static array is initialized and live. Volatile
    // read observes the byte patched offline by the bundler without constant folding.
    let marker = unsafe { core::ptr::read_volatile(byte) };
    if marker != blaze_export::bundle::BUNDLE_REQUIRED_BYTE {
        return Ok(None);
    }

    // A package upgrade may already have replaced or unlinked the pathname.
    // Linux keeps the running executable available through procfs.
    #[cfg(target_os = "linux")]
    let path = blaze_sys::Path::new(proc_self_exe());
    #[cfg(target_os = "macos")]
    let mut path = [0u8; 4096];
    #[cfg(target_os = "macos")]
    let path = blaze_sys::Path::in_buffer(_exe.as_os_str().as_bytes(), &mut path)
        .map_err(BundleReadError::Path)?;
    let flags = io::OpenFlags::READ.with(io::OpenFlags::CLOSE_ON_EXEC).with(io::OpenFlags::NONBLOCK);
    let file = retry_intr(|| io::open(path, flags, 0)).map_err(BundleReadError::Open)?;
    let status = retry_intr(|| proc::stat_fd(file.fd())).map_err(BundleReadError::Stat)?;
    if status.st_mode & proc::S_IFMT != proc::S_IFREG {
        return Err(BundleReadError::NotRegular);
    }
    let file_len = u64::try_from(status.st_size)
        .map_err(|why| BundleReadError::ExecutableSize(status.st_size, why))?;
    let Some(trailer) = blaze_export::bundle::locate(file_len, true, |at, out| {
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
        .map_err(|why| BundleReadError::PayloadOverflow(trailer.payload_len, why))?;
    if payload_len > blaze_launch::bundle_archive::MOST_ARCHIVE_BYTES {
        return Err(BundleReadError::PayloadSize(trailer.payload_len));
    }
    let page = blaze_launch_rt::sys::page().map_err(BundleReadError::PageSize)?;
    // Zero-copy read-only private `mmap` directly from the executable's page cache (Rule 51).
    let slice = MmapBundleSlice::map_fd(file.fd(), trailer.payload_offset, payload_len, page)
        .map_err(BundleReadError::Map)?;
    let stamp = blaze_core::boot::system().ok().map(|boot| BundleStamp {
        boot_id: boot.0,
        #[cfg(target_os = "linux")]
        dev: status.st_dev,
        // Match the runtime's sign-extended Darwin dev_t bit pattern in the cache key.
        #[cfg(target_os = "macos")]
        dev: u64::from_ne_bytes(i64::from(status.st_dev).to_ne_bytes()),
        ino: status.st_ino,
        size: file_len,
        mtime_sec: status.st_mtime,
        mtime_nsec: status.st_mtime_nsec,
        payload_offset: trailer.payload_offset,
        payload_len: trailer.payload_len,
        digest_prefix: trailer.digest_prefix,
    });
    let mut cache_buf = [0u8; 4096];
    let cache_dir = bundle_marker_cache_dir(&mut cache_buf);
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
            // SAFETY: `table` is made by `host`, a `Hosting` of this process; both stay live and
            // unmoved in this block until the process exits because `run` returns `!`.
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
    let exe = match launcher_path() {
        Ok(exe) => exe,
        Err(why) => stop(CANNOT_RUN, &format!("could not locate the executable: {why}")),
    };
    // Both bundle scopes boot before any EMBEDDED_STUB_SLOT configuration is consulted.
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
    let launch_fd_env = CStr::from_bytes_with_nul(b"BLAZE_LAUNCH_FD\0")
        .unwrap_or_else(|_| stop(CANNOT_RUN, "invalid launch fd variable"));
    // SAFETY: no threads have started and the guest has not been entered. Even a
    // sidecar-launched helper must discard ambient image coordinates.
    let (fd, image, digest) = unsafe {
        (
            take_launch_var(launch_fd_env),
            take_launch_var(blaze_launch::WARM_BOOT_IMAGE_ENV_C),
            take_launch_var(blaze_launch::WARM_BOOT_IMAGE_DIGEST_ENV_C),
        )
    };
    if let Some(fd) = fd {
        let boot_image = match (image.as_deref(), digest.as_deref()) {
            (Some(path), Some(hash)) => Some((Path::new(path), hash.as_bytes())),
            (None, None) => None,
            (None, Some(_)) | (Some(_), None) => stop(CANNOT_RUN, "incomplete cached program. Rebuild with `blaze build`."),
        };
        run_mode(fd, boot_image, os, shared);
    }
    let helper = if has_patched_stub_slot() { None } else { std::env::args_os().nth(1) };
    if let Some(first) = helper {
        if first == "--viewer" {
            run_viewer_daemon(shared);
        } else if first == "--open-explore" {
            ensure_viewer_and_open_explore();
        } else if first == "bootstrap" {
            crate::bootstrap::run_from_cli(shared);
        }
    }
    let side = match sidecar(&exe) {
        Ok(found) => found,
        Err(why) => stop(CANNOT_RUN, &why),
    };
    match side {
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
                    stop(CANNOT_RUN, "this test program has an unsupported entry point")
                }
            };
            let native = match native {
                None => None,
                Some(raw) => match run_mode::parse_native_start(raw.as_encoded_bytes()) {
                    Ok(start) => Some(start),
                    Err(why) => stop(CANNOT_RUN, &format!("invalid native library configuration: {why}")),
                },
            };
            let mut stream = match UnixStream::connect(&socket) {
                Ok(stream) => stream,
                Err(why) => stop(
                    CANNOT_RUN,
                    &format!(
                        "could not start `{}` through `{}` ({why}). Run `blaze test` again.",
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
            // Hand the runtime only the open file and its expected digest.
            let boot_image = image.as_deref().zip(image_digest.as_ref()).map(|(path, digest)| {
                (open_boot_image(path), digest.as_slice())
            });
            let fd: OwnedFd = stream.into();
            let store_bytes = store.into_os_string().into_vec();
            let folder = Folder::new(&store_bytes);
            match run_mode::run(
                fd,
                &folder,
                start.entry,
                native,
                boot_image,
                handed,
                LauncherOwn::new(Dlsym),
                End::Exit,
                shared,
            ) {
                Ok(status) => stop(STOPPED, &format!("the run returned status {status} where it ends the process (End::Exit)")),
                Err(why) => stop(STOPPED, &why.to_string()),
            }
        }
    }
}
