//! Multi-call fact shim (`cargo`, `pkg-config`, `pkgconf`, `rustc`, `sw_vers`) for confined
//! native build scripts (`blaze_build_script::fact_shim::PROGRAMS`).
//!
//! Answers only from the pins file, static probe table, or parent `ProbeRpcServer` that blaze's
//! native runner prepared for the run and refuses anything else with exit 127 naming the program
//! and its arguments; it never runs the host machine's tools.
//!
//! Lives in its own minimal crate so building `blaze-fact-shim` depends only on
//! `blaze-build-script`, `blaze-core`, `blaze-hex`, `blaze-ids`, `blaze-own`, and `blaze-sys`
//! (zero `blaze-cli`, `blaze-proc-macro`, `blaze-http`, `rustls`, or `ring`).

#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::host_glue]
#![forbid(unsafe_code)]

mod print_cfg;

#[cfg(unix)]
use core::time::Duration;
#[cfg(unix)]
use std::{
    io::Read as _,
    os::{
        fd::AsRawFd as _,
        unix::fs::{FileTypeExt as _, OpenOptionsExt as _, PermissionsExt as _},
    },
};
use std::{
    io::{self, Write as _},
    path::{Path, PathBuf},
};

use blaze_build_script::{
    fact_shim::{
        self, FOLDER_VAR, LOG_DIR, LOG_FILE, PINS_FILE, PROBES_FILE, REFUSED_CODE, RPC_DIR,
        RPC_READY_FILE, RpcReady, SHIM_NAME,
    },
    guarded::{GuardedString, GuardedVec},
    probe::Table,
    probe_ask::{self, Ask, Snippet},
};
#[cfg(unix)]
use blaze_build_script::{
    fact_shim::{MAX_RPC_ENV, MAX_RPC_RES_BYTES, RPC_REQ_FIFO, RUSTC_PROBE_PREFIX},
    probe_check,
};
#[cfg(unix)]
use blaze_core::wait::{Clock as _, Deadline, Monotonic, Waited, readable};
use blaze_ids::ContentId;
use blaze_own::blaze_int::Cast;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, FixedVec, Heap, LinearGuard};
#[cfg(unix)]
use blaze_sys::{
    Fd,
    posix::{
        io::{OpenFlags, PollEvents, PollFd},
        proc::{make_fifo, stat_fd},
    },
};

/// Receipt prefix for versioned pkg-config reply digests in the native fact log.
pub const REPLY_V1: &str = "pkg-config-reply-v1\n";

const PROBE_READ_LIMIT: usize = 4 * 1024 * 1024;
const MAX_FACT_FILE_BYTES: usize = 64 * 1024 * 1024;
/// Maximum byte length accepted for a `rustc` probe snippet (stdin or file).
pub const MAX_PROBE_SNIPPET_BYTES: u64 = Cast::<usize, u64>::widen(PROBE_READ_LIMIT);
#[cfg(unix)]
const RPC_DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);
#[cfg(unix)]
const NONBLOCK_CLOEXEC: core::ffi::c_int = core::ffi::c_int::from_ne_bytes(
    OpenFlags::NONBLOCK.with(OpenFlags::CLOSE_ON_EXEC).bits().to_ne_bytes(),
);

/// Returns whether `subject` is a `pkg-config` fact subject.
pub fn pkg_config(subject: &str) -> bool {
    subject.split('\n').next() == Some("pkg-config")
}

/// Content digest of a fact-shim reply `(code, stdout, stderr)`.
pub fn reply_digest(code: i32, stdout: &[u8], stderr: &[u8]) -> ContentId {
    // Keep v1 receipts byte-identical. Saturating either delimiter would
    // make distinct stdout/stderr splits share the same hash input.
    let (Ok(out_len), Ok(err_len)) = (u32::try_from(stdout.len()), u32::try_from(stderr.len())) else {
        let mut hash = blaze_ids::Hasher::new("blaze build-script spawn reply wide 1");
        hash.update(&code.to_le_bytes());
        for part in [stdout, stderr] {
            hash.update(&Cast::<usize, u64>::widen(part.len()).to_le_bytes()).update(part);
        }
        return hash.finish();
    };
    let mut hash = blaze_ids::Hasher::new(blaze_build_script::c_tasks_probe::REPLY_DOMAIN);
    hash.update(&code.to_le_bytes());
    for (len, part) in [(out_len, stdout), (err_len, stderr)] {
        hash.update(&len.to_le_bytes()).update(part);
    }
    hash.finish()
}

/// Formats a `rustc` probe receipt subject (`rustc\narg1\narg2...`).
pub fn format_rustc_subject(args: &[&str]) -> std::string::String {
    let mut subject = std::string::String::from("rustc");
    for arg in args {
        subject.push('\n');
        subject.push_str(arg);
    }
    subject
}

/// Creates a `0600` POSIX FIFO at `path`.
#[cfg(unix)]
pub fn make_fifo_path(path: &str) -> io::Result<()> {
    let cstr = std::ffi::CString::new(path.as_bytes())
        .map_err(|cause| io::Error::new(io::ErrorKind::InvalidInput, cause))?;
    make_fifo(blaze_sys::Path::new(&cstr), 0o600)
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    if let Err(cause) = std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600)) {
        if let Err(cleanup) = std::fs::remove_file(path) {
            return Err(io::Error::new(cause.kind(), format!("setting FIFO permissions: {cause}, removing {path}: {cleanup}")));
        }
        return Err(cause);
    }
    Ok(())
}

/// Opens a POSIX FIFO `O_RDWR | O_NONBLOCK`.
#[cfg(unix)]
pub fn open_fifo_rw_nonblock(path: &str) -> io::Result<std::fs::File> {
    open_fifo(Path::new(path), std::fs::OpenOptions::new().read(true).write(true))
}

#[cfg(unix)]
fn open_fifo(path: &Path, options: &mut std::fs::OpenOptions) -> io::Result<std::fs::File> {
    let file = options.custom_flags(NONBLOCK_CLOEXEC).open(path)?;
    if !file.metadata()?.file_type().is_fifo() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    Ok(file)
}

/// Probe input retained while the parent decodes and answers the request.
pub struct ProbeBytes<'a>(LinearGuard<(CapVec<u8>, Alloc<'a>), fn((CapVec<u8>, Alloc<'a>))>);

impl ProbeBytes<'_> {
    /// The exact file contents, without a terminator.
    pub fn as_slice(&self) -> &[u8] {
        self.0.0.as_slice()
    }
}

impl core::fmt::Debug for ProbeBytes<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ProbeBytes").field("len", &self.as_slice().len()).finish()
    }
}

/// Reads a regular file up to `cap` bytes into `alloc`, refusing larger inputs with `InvalidData`.
pub fn read_file_capped<'a>(path: &Path, cap: usize, alloc: Alloc<'a>) -> io::Result<ProbeBytes<'a>> {
    let file = open_regular(path)?;
    let mut out = ProbeBytes(LinearGuard::new((CapVec::new(), alloc), |(bytes, alloc)| bytes.drop_with(alloc)));
    read_probe(file, cap, &mut out.0.0, alloc)?;
    Ok(out)
}

/// Reads a regular file up to [`MAX_PROBE_SNIPPET_BYTES`] into `alloc`, refusing larger inputs
/// with `InvalidData`.
pub fn read_file_bounded<'a>(path: &Path, alloc: Alloc<'a>) -> io::Result<ProbeBytes<'a>> {
    read_file_capped(path, PROBE_READ_LIMIT, alloc)
}

fn open_regular(path: &Path) -> io::Result<std::fs::File> {
    open_regular_with(path, std::fs::OpenOptions::new().read(true))
}

fn open_regular_with(path: &Path, options: &mut std::fs::OpenOptions) -> io::Result<std::fs::File> {
    // A blocking open on a FIFO would never reach the regular-file check.
    #[cfg(unix)]
    options.custom_flags(NONBLOCK_CLOEXEC);
    let file = options.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    Ok(file)
}

fn read_bounded(mut reader: impl io::Read, mut remaining: usize, mut append: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<()> {
    let mut buf = [0u8; 8192];
    loop {
        let n = match reader.read(&mut buf) {
            Ok(0) => return Ok(()),
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        remaining = remaining.checked_sub(n).ok_or(io::ErrorKind::InvalidData)?;
        append(buf.get(..n).ok_or(io::ErrorKind::InvalidData)?)?;
    }
}

fn read_probe(reader: impl io::Read, cap: usize, out: &mut CapVec<u8>, alloc: Alloc<'_>) -> io::Result<()> {
    read_bounded(reader, cap, |chunk| {
        (with alloc = alloc { out.try_extend_from_slice(chunk) })
            .map_err(|error| io::Error::new(io::ErrorKind::OutOfMemory, error))
    })
}

#[cfg(unix)]
fn stdout_is_read() -> io::Result<bool> {
    const S_IFMT: u32 = 0o170000;
    const S_IFCHR: u32 = 0o020000;
    let st = stat_fd(Fd::new(1))
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    Ok((u32::from(st.st_mode) & S_IFMT) != S_IFCHR)
}

/// Typed failure reading or decoding `<folder>/rpc/ready`.
#[derive(Debug)]
pub enum RpcReadyError {
    /// Reading `<folder>/rpc/ready` failed.
    Read { path: PathBuf, source: io::Error },
    /// Decoding `<folder>/rpc/ready` bytes failed.
    Decode { path: PathBuf, source: fact_shim::ShimError },
}

impl core::fmt::Display for RpcReadyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Read { path, source } => write!(f, "{}: {source}", path.display()),
            Self::Decode { path, source } => write!(f, "{}: {source}", path.display()),
        }
    }
}

/// Reads and decodes `<folder>/rpc/ready` written by the parent `ProbeRpcServer`, returning
/// `Ok(None)` when dynamic probe RPC is not enabled for this run.
pub fn load_rpc_ready(folder: &Path) -> Result<Option<RpcReady>, RpcReadyError> {
    let path = folder.join(RPC_DIR).join(RPC_READY_FILE);
    // The v1 readiness record is 48 bytes. Keep it inline and finish the bounded
    // read even on malformed input so I/O errors still precede decode errors.
    let mut bytes = FixedVec::<u8, 64>::new();
    let mut fits = Ok(());
    let read = open_regular(&path).and_then(|file| {
        read_bounded(file, MAX_FACT_FILE_BYTES, |chunk| {
            if bytes.try_extend(chunk.iter().copied()).is_err() {
                fits = Err(fact_shim::ShimError::RpcReady);
            }
            Ok(())
        })
    });
    match read {
        Ok(()) => fits.and_then(|()| fact_shim::decode_rpc_ready(bytes.as_slice()))
            .map(Some)
            .map_err(|source| RpcReadyError::Decode { path, source }),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(source) => Err(RpcReadyError::Read { path, source }),
    }
}

#[cfg(unix)]
fn collect_probe_env<'s>(
    snippet: &'s [u8],
    env_pairs: &mut CapVec<(&'s str, std::string::String)>,
    alloc: Alloc<'_>,
) -> Result<(), std::string::String> {
    let Some(names) = (with alloc = alloc { probe_check::needed_env_names(snippet) }) else {
        return Err(format!("probe exceeds {} quoted names", probe_check::MOST_NAMES));
    };
    let bootstrap: &'s str = "RUSTC_BOOTSTRAP";
    for name in core::iter::once(bootstrap).chain(names.iter().copied().filter(|name| *name != bootstrap)) {
        match std::env::var(name) {
            Ok(value) => {
                if env_pairs.len() >= MAX_RPC_ENV {
                    return Err(format!("probe exceeds {MAX_RPC_ENV} environment variables"));
                }
                with alloc = alloc {
                    env_pairs.try_push((name, value)).map_err(|error| error.why.to_string())?;
                }
            }
            Err(std::env::VarError::NotPresent) => {}
            Err(std::env::VarError::NotUnicode(_)) => return Err(format!("{name} is not UTF-8")),
        }
    }
    env_pairs.sort_unstable_by(|a, b| a.0.cmp(b.0));
    Ok(())
}

/// Sends one `rustc` probe request from a confined `blaze-fact-shim` child to the parent
/// `ProbeRpcServer` over `<folder>/rpc/` with bounded `blaze_core::wait::readable` waits.
#[cfg(unix)]
pub fn rpc_ask_rustc_probe<'a>(
    folder: &Path,
    ready: &RpcReady,
    args: &[&str],
    snippet: &[u8],
    alloc: Alloc<'a>,
) -> fact_shim::Reply<'a> {
    let raw_subject = GuardedString::from_str_in(&format_rustc_subject(args), alloc);
    let fail = |why: &str| -> fact_shim::Reply<'a> {
        let mut stderr = GuardedString::new_in(alloc);
        blaze_own::format_into!(
            &mut stderr,
            "{SHIM_NAME}: `{}` probe RPC failed (rule 3): {why}\n",
            raw_subject.as_str().replace('\n', " ")
        );
        fact_shim::Reply {
            code: REFUSED_CODE,
            stdout: GuardedString::new_in(alloc),
            stderr,
            answered: false,
            subject: GuardedString::from_str_in(raw_subject.as_str(), alloc),
        }
    };

    let rpc_dir = folder.join(RPC_DIR);
    let mut req_bytes = GuardedVec::new_in(alloc);
    with alloc = alloc {
        let mut env_owned = LinearGuard::new(CapVec::new(), |pairs| pairs.drop_with(alloc));
        if let Err(why) = collect_probe_env(snippet, &mut env_owned, alloc) {
            return fail(&why);
        }
        let stdout_read = match stdout_is_read() {
            Ok(read) => read,
            Err(e) => return fail(&format!("inspecting stdout: {e}")),
        };
        let mut env_refs = LinearGuard::new(CapVec::new(), |pairs| pairs.drop_with(alloc));
        if let Err(e) = env_refs.try_extend_from_iter(env_owned.iter().map(|(k, v)| (*k, v.as_str()))) {
            return fail(&format!("collecting environment references: {e}"));
        }
        if let Err(e) = fact_shim::encode_probe_rpc_request(
            &ready.token,
            stdout_read,
            args,
            env_refs.as_slice(),
            snippet,
            &mut req_bytes,
        ) {
            return fail(&format!("encoding request: {e}"));
        }
    }

    let fail_and_remove = |why: &str, paths: &[&Path]| {
        let mut reply = fail(why);
        for path in paths {
            if let Err(e) = std::fs::remove_file(path) {
                // The parent also removes requests after reading them.
                if e.kind() != io::ErrorKind::NotFound {
                    blaze_own::format_into!(&mut reply.stderr, "{SHIM_NAME}: removing {}: {e}\n", path.display());
                }
            }
        }
        reply
    };

    // Reserve a unique request id via O_CREAT|O_EXCL so concurrent shims never collide.
    let pid = std::process::id();
    let mut chosen_id: Option<std::string::String> = None;
    let mut req_path = std::path::PathBuf::new();
    for seq in 0u32..64 {
        let candidate = format!("{pid}-{seq}");
        let path = rpc_dir.join(format!("q-{candidate}.req"));
        let mut options = std::fs::OpenOptions::new();
        options
            .mode(0o600)
            .custom_flags(core::ffi::c_int::from_ne_bytes(OpenFlags::CLOSE_ON_EXEC.bits().to_ne_bytes()));
        match options.write(true).create_new(true).open(&path) {
            Ok(mut f) => {
                if let Err(e) = f.write_all(req_bytes.as_slice()) {
                    return fail_and_remove(&format!("writing {}: {e}", path.display()), &[&path]);
                }
                req_path = path;
                chosen_id = Some(candidate);
                break;
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return fail(&format!("creating {}: {e}", path.display())),
        }
    }
    let Some(id) = chosen_id else {
        return fail("exhausted unique probe RPC request slots");
    };

    let reply_fifo_path = rpc_dir.join(format!("r-{id}.fifo"));
    let reply_fifo_str = match reply_fifo_path.to_str() {
        Some(s) => s,
        None => return fail_and_remove("reply FIFO path is not UTF-8", &[&req_path]),
    };
    if let Err(e) = make_fifo_path(reply_fifo_str) {
        return fail_and_remove(&format!("creating reply FIFO {reply_fifo_str}: {e}"), &[&req_path]);
    }
    let fail_pending = |why: &str| fail_and_remove(why, &[&reply_fifo_path, &req_path]);
    // Open reply FIFO O_RDWR|O_NONBLOCK BEFORE ringing the parent doorbell so:
    // (1) parent's O_WRONLY|O_NONBLOCK open never races with ENXIO, and
    // (2) macOS/BSD poll(POLLIN) never returns spurious POLLHUP while waiting for the parent.
    let mut reply_fifo = match open_fifo_rw_nonblock(reply_fifo_str) {
        Ok(f) => f,
        Err(e) => return fail_pending(&format!("opening reply FIFO {reply_fifo_str}: {e}")),
    };

    let mut doorbell = GuardedVec::new_in(alloc);
    if let Err(e) = fact_shim::encode_rpc_doorbell(&ready.token, &id, &mut doorbell) {
        return fail_pending(&format!("encoding doorbell: {e}"));
    }
    let req_fifo_path = rpc_dir.join(RPC_REQ_FIFO);
    let ring = open_fifo(&req_fifo_path, std::fs::OpenOptions::new().write(true))
        .and_then(|mut f| write_record(&mut f, doorbell.as_slice()));
    match ring {
        Ok(n) if n == doorbell.len() => {}
        Ok(_) => return fail_pending("short write to probe RPC doorbell FIFO"),
        Err(e) => return fail_pending(&format!("ringing {}: {e}", req_fifo_path.display())),
    }

    let timeout = Duration::from_millis(ready.timeout_ms).min(RPC_DEFAULT_TIMEOUT);
    let clock = Monotonic::new();
    let deadline = Deadline::after(clock.now(), timeout);
    let res_path = rpc_dir.join(format!("a-{id}.res"));
    let mut wake_byte = [0u8; 1];
    loop {
        match reply_fifo.read(&mut wake_byte) {
            Ok(1) if wake_byte == [b'!'] => break,
            Ok(0) => {}
            Ok(_) => {
                return fail_and_remove("invalid probe RPC reply wake byte", &[&reply_fifo_path, &req_path, &res_path]);
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return fail_pending(&format!("reading reply FIFO: {e}")),
        }
        let mut fds = [PollFd::new(Fd::new(reply_fifo.as_raw_fd()), PollEvents::IN)];
        match readable("blaze-fact-shim waiting for parent probe RPC reply", &mut fds, Some(deadline), &clock) {
            Ok(Waited::Ready(_)) => {
                let found = fds[0].found();
                if found.contains(PollEvents::ERR) || found.contains(PollEvents::NVAL) {
                    return fail_pending("reply FIFO reported poll error");
                }
                continue;
            }
            Ok(Waited::Deadline) => {
                return fail_pending(&format!("timed out after {} ms waiting for parent ProbeChecker", timeout.as_millis()));
            }
            Err(e) => return fail_pending(&format!("waiting on reply FIFO: {e}")),
        }
    }
    drop(reply_fifo);
    if let Err(e) = std::fs::remove_file(&reply_fifo_path) {
        return fail_and_remove(&format!("removing reply FIFO {reply_fifo_str}: {e}"), &[&res_path]);
    }
    let mut res_bytes = LinearGuard::new(CapVec::new(), |bytes| bytes.drop_with(alloc));
    let read = open_regular(&res_path).and_then(|file| {
        read_probe(file, MAX_RPC_RES_BYTES, &mut res_bytes, alloc)
    });
    if let Err(e) = read {
        return fail_and_remove(&format!("reading {}: {e}", res_path.display()), &[&res_path]);
    }
    if let Err(e) = std::fs::remove_file(&res_path) {
        return fail(&format!("removing {}: {e}", res_path.display()));
    }
    let resp = match fact_shim::decode_probe_rpc_response(res_bytes.as_slice()) {
        Ok(resp) => resp,
        Err(e) => return fail(&format!("decoding response: {e}")),
    };
    if !resp.answered
        && (resp.code != REFUSED_CODE || !resp.stdout.is_empty() || resp.probe_key != [0; 32] || resp.digest != [0; 32])
    {
        return fail("invalid probe RPC refusal");
    }
    let stdout = match core::str::from_utf8(resp.stdout) {
        Ok(s) => GuardedString::from_str_in(s, alloc),
        Err(e) => return fail(&format!("decoding probe stdout: {e}")),
    };
    let stderr = match core::str::from_utf8(resp.stderr) {
        Ok(s) => GuardedString::from_str_in(s, alloc),
        Err(e) => return fail(&format!("decoding probe stderr: {e}")),
    };
    let subject = if resp.answered {
        if reply_digest(resp.code, resp.stdout, resp.stderr).0 != resp.digest {
            return fail("probe response does not match its receipt digest");
        }
        let mut key_hex_buf = [0u8; 64];
        let mut dig_hex_buf = [0u8; 64];
        let key_hex = blaze_hex::encode_array_str(&resp.probe_key, &mut key_hex_buf);
        let dig_hex = blaze_hex::encode_array_str(&resp.digest, &mut dig_hex_buf);
        let mut subject = GuardedString::new_in(alloc);
        blaze_own::format_into!(&mut subject, "{RUSTC_PROBE_PREFIX}{key_hex}\n{dig_hex}");
        subject
    } else {
        raw_subject
    };
    fact_shim::Reply { code: resp.code, stdout, stderr, answered: resp.answered, subject }
}

/// Refuses dynamic probe RPC loudly on non-Unix OSes where POSIX FIFOs are unavailable (rule 3).
#[cfg(not(unix))]
pub fn rpc_ask_rustc_probe<'a>(
    _folder: &Path,
    _ready: &RpcReady,
    args: &[&str],
    _snippet: &[u8],
    alloc: Alloc<'a>,
) -> fact_shim::Reply<'a> {
    let raw_subject = GuardedString::from_str_in(&format_rustc_subject(args), alloc);
    let mut stderr = GuardedString::new_in(alloc);
    blaze_own::format_into!(
        &mut stderr,
        "{SHIM_NAME}: `{}` probe RPC failed (rule 3): POSIX FIFO probe RPC is not supported on this OS\n",
        raw_subject.as_str().replace('\n', " ")
    );
    fact_shim::Reply {
        code: REFUSED_CODE,
        stdout: GuardedString::new_in(alloc),
        stderr,
        answered: false,
        subject: raw_subject,
    }
}

/// The shim binary's body: answer `argv` from the run's pins file (the folder in
/// [`FOLDER_VAR`]), probe table, or parent `ProbeRpcServer`, log the question, print, and
/// return the exit code. Every failure is a refusal with [`REFUSED_CODE`] naming the program
/// and why; it never runs the machine's tool.
pub fn shim_main(heap: &Heap) -> i32 {
    let alloc = heap.alloc();
    let mut argv = LinearGuard::new(CapVec::new(), |args| args.drop_with(alloc));
    for arg in std::env::args_os() {
        let Ok(arg) = arg.into_string() else { return say_refused("an argument is not UTF-8") };
        with alloc = alloc {
            if let Err(error) = argv.try_push(arg) {
                return say_refused(format_args!("collecting arguments: {}", error.why));
            }
        }
    }
    let Some((argv0, rest)) = argv.as_slice().split_first() else { return say_refused("no argv[0]") };
    let mut args = LinearGuard::new(CapVec::new(), |args| args.drop_with(alloc));
    with alloc = alloc {
        if let Err(error) = args.try_extend_from_iter(rest.iter().map(|arg| arg.as_str())) {
            return say_refused(format_args!("collecting argument references: {error}"));
        }
    }
    let Some(folder) = std::env::var_os(FOLDER_VAR) else {
        return say_refused(format_args!("`{argv0}`: no {FOLDER_VAR}: started outside blaze's native runner"));
    };
    let folder = std::path::PathBuf::from(folder);
    let say_err = |label: &str, msg: &str| -> i32 {
        if label.is_empty() {
            say_refused(format_args!("`{argv0}`: {msg}"))
        } else {
            say_refused(format_args!("`{argv0}`: {label}: {msg}"))
        }
    };
    let say_rpc_error = |err: RpcReadyError| say_refused(format_args!("`{argv0}`: {err}"));
    let pins_path = folder.join(PINS_FILE);
    let pins_bytes = match read_file_capped(&pins_path, MAX_FACT_FILE_BYTES, alloc) {
        Ok(bytes) => bytes,
        Err(e) => return say_err(&pins_path.to_string_lossy(), &e.to_string()),
    };
    let text = match core::str::from_utf8(pins_bytes.as_slice()) {
        Ok(text) => text,
        Err(e) => return say_err(&pins_path.to_string_lossy(), &e.to_string()),
    };
    let pins = match fact_shim::decode_pins(text) {
        Ok(pins) => pins,
        Err(e) => return say_err("", &e.to_string()),
    };
    let mut reply = if fact_shim::program_name(argv0) == "rustc" {
        match probe_ask::classify(&args, alloc) {
            Ok(Ask::Compile(compile)) => {
                let probes_path = folder.join(PROBES_FILE);
                let probes_bytes = match read_file_capped(&probes_path, MAX_FACT_FILE_BYTES, alloc) {
                    Ok(bytes) => bytes,
                    Err(e) => return say_err(&probes_path.to_string_lossy(), &e.to_string()),
                };
                let probes = with alloc = alloc { fact_shim::decode_probes(probes_bytes.as_slice()) };
                let (probe_host, probe_rows) = match probes {
                    Ok(decoded) => decoded,
                    Err(e) => return say_err("", &e.to_string()),
                };
                let mut snippet = LinearGuard::new(CapVec::new(), |bytes| bytes.drop_with(alloc));
                let (label, read) = match compile.input {
                    Snippet::Stdin => ("reading probe stdin", read_probe(io::stdin().lock(), PROBE_READ_LIMIT, &mut snippet, alloc)),
                    Snippet::File(path) => (path, open_regular(Path::new(path)).and_then(|file| {
                        read_probe(file, PROBE_READ_LIMIT, &mut snippet, alloc)
                    })),
                };
                if let Err(e) = read {
                    return say_err(label, &e.to_string());
                }
                let rpc_ready = match load_rpc_ready(&folder) {
                    Ok(ready) => ready,
                    Err(err) => return say_rpc_error(err),
                };
                let bootstrap_gated = std::env::var_os("RUSTC_BOOTSTRAP").is_some_and(|v| v == "-1");
                if let Some(ready) = rpc_ready.as_ref().filter(|_| bootstrap_gated) {
                    rpc_ask_rustc_probe(&folder, ready, &args, snippet.as_slice(), alloc)
                } else {
                    let static_reply = fact_shim::ask_rustc_probe(
                        &args,
                        snippet.as_slice(),
                        probe_host,
                        &Table { rows: probe_rows.as_slice() },
                        alloc,
                    );
                    if static_reply.answered {
                        static_reply
                    } else if let Some(ready) = rpc_ready {
                        rpc_ask_rustc_probe(&folder, &ready, &args, snippet.as_slice(), alloc)
                    } else {
                        static_reply
                    }
                }
            }
            // The parent only knows its installed targets and restricts print flags.
            // Always use the script's pinned cfg projection, even with a live checker.
            Ok(Ask::Print { what: "cfg", target }) => print_cfg::answer(&folder, &args, target, alloc),
            Ok(Ask::Print { .. }) => match load_rpc_ready(&folder) {
                Ok(Some(ready)) => rpc_ask_rustc_probe(&folder, &ready, &args, b"", alloc),
                Ok(None) => fact_shim::ask(argv0, &args, pins.as_ref(), alloc),
                Err(err) => return say_rpc_error(err),
            },
            Ok(Ask::Version { .. }) | Err(_) => fact_shim::ask(argv0, &args, pins.as_ref(), alloc),
        }
    } else {
        fact_shim::ask(argv0, &args, pins.as_ref(), alloc)
    };
    let printed = (|| -> io::Result<()> {
        let mut stdout = io::stdout().lock();
        stdout.write_all(reply.stdout.as_bytes())?;
        stdout.flush()?;
        let mut stderr = io::stderr().lock();
        stderr.write_all(reply.stderr.as_bytes())?;
        stderr.flush()
    })();
    if printed.is_err() {
        reply.answered = false;
    } else if reply.answered && pkg_config(reply.subject.as_str()) {
        let digest = reply_digest(reply.code, reply.stdout.as_bytes(), reply.stderr.as_bytes());
        let mut subject = GuardedString::new_in(alloc);
        blaze_own::format_into!(&mut subject, "{REPLY_V1}{digest:x}\n{}", reply.subject.as_str());
        reply.subject = subject;
    }
    let mut entry = GuardedVec::new_in(alloc);
    fact_shim::log_entry(&reply, &mut entry);
    let log = folder.join(LOG_DIR).join(LOG_FILE);
    // One write of a whole entry with O_APPEND: entries of concurrent questions never mix.
    let logged = open_regular_with(&log, std::fs::OpenOptions::new().append(true))
        .and_then(|mut file| write_record(&mut file, &entry));
    if matches!(logged, Ok(written) if written != entry.len()) {
        return say_refused("short write to the native fact receipt log");
    }
    if let Err(e) = logged {
        return say_refused(format_args!("`{argv0}`: its log {}: {e}", log.display()));
    }
    if let Err(e) = printed {
        return say_err("printing reply", &e.to_string());
    }
    reply.code
}

// Retry only when no bytes were written. A second write after partial
// progress could interleave this record with another shim's record.
fn write_record(writer: &mut impl io::Write, record: &[u8]) -> io::Result<usize> {
    loop {
        match writer.write(record) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Ok(n) => return Ok(n),
            Err(e) => return Err(e),
        }
    }
}

fn say_refused(why: impl core::fmt::Display) -> i32 {
    let _ = writeln!(std::io::stderr(), "{SHIM_NAME}: refused (D112 interim, rule 3): {why}");
    REFUSED_CODE
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interrupted_read_preserves_the_remaining_budget() {
        struct Input(u8);
        impl io::Read for Input {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                self.0 += 1;
                match self.0 {
                    1 | 3 => {
                        buf[0] = self.0;
                        Ok(1)
                    }
                    2 => Err(io::Error::from(io::ErrorKind::Interrupted)),
                    _ => Ok(0),
                }
            }
        }
        let mut bytes = FixedVec::<u8, 2>::new();
        read_bounded(Input(0), 2, |chunk| {
            bytes.try_extend(chunk.iter().copied()).expect("within read budget");
            Ok(())
        }).expect("interrupted read");
        let error = read_bounded(Input(0), 2, |_| Err(io::ErrorKind::OutOfMemory.into()))
            .expect_err("append refused");
        assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
        assert_eq!(bytes.as_slice(), &[1, 3]);
    }

    #[test]
    fn bounded_reader_refuses_before_appending_an_over_limit_chunk() {
        let alloc = Heap::process().alloc();
        let input = [0x5au8; 8193];
        let mut bytes = LinearGuard::new(CapVec::new(), |bytes| bytes.drop_with(alloc));
        read_probe(input.as_slice(), input.len(), &mut bytes, alloc).expect("exact limit");
        assert_eq!(bytes.as_slice(), input.as_slice());
        bytes.clear();
        let err = read_probe(input.as_slice(), input.len() - 1, &mut bytes, alloc)
            .expect_err("one byte too many");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert_eq!(bytes.as_slice(), &input[..8192]);
    }

    #[test]
    fn fact_shim_answers_rustc_print_target_features() {
        let alloc = Heap::process().alloc();
        let pins = blaze_build_script::facts::Pins {
            clang_version_text: "clang version 23.1.4\nTarget: aarch64-unknown-linux-gnu\n",
            macos_product_version: "",
            macos_build_version: "",
        };
        let reply = fact_shim::ask(
            "rustc",
            &["--print", "target-features", "--target", "aarch64-unknown-linux-gnu"],
            Some(&pins),
            alloc,
        );
        assert!(reply.answered);
        assert_eq!(reply.code, 0);
        assert!(reply.stdout.as_str().contains("Features supported by rustc for this target:"));
        assert!(reply.stdout.as_str().contains("    aes\n"));
        assert!(reply.stdout.as_str().contains("    sha2\n"));

        let probe_reply = fact_shim::ask_rustc_probe(
            &["--print", "target-features", "--target", "x86_64-unknown-linux-gnu"],
            b"",
            "aarch64-unknown-linux-gnu",
            &Table::EMPTY,
            alloc,
        );
        assert!(probe_reply.answered);
        assert_eq!(probe_reply.code, 0);
        assert!(probe_reply.stdout.as_str().contains("    avx2\n"));
        assert!(probe_reply.stdout.as_str().contains("    sha\n"));

        // Control: unrecognized target is still refused with exit 127 (Rule 3).
        let refused = fact_shim::ask(
            "rustc",
            &["--print", "target-features", "--target", "bogusarch-unknown-none"],
            Some(&pins),
            alloc,
        );
        assert!(!refused.answered);
        assert_eq!(refused.code, REFUSED_CODE);
    }

    #[test]
    fn open_regular_refuses_directories() {
        let err = open_regular(&std::env::temp_dir()).expect_err("directory is not a regular file");
        #[cfg(unix)]
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
        #[cfg(not(unix))]
        assert!(matches!(err.kind(), io::ErrorKind::InvalidInput | io::ErrorKind::PermissionDenied));
    }
}
