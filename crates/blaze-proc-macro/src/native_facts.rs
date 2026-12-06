#![blaze::host_glue]
//! D112 interim, brief N7 (main's ruling 2026-11-16): a native build script's machine probes
//! are answered from the command's fact pins by the multi-call fact shim
//! ([`blaze_build_script::fact_shim`]), the same pins the wasm path answers from
//! (`SpawnSetting.pins`, [`crate::fact_pins`]): one seam, both runners.
//!
//! - [`place_shim`]: at the command's edge, the shim binary (`blaze-fact-shim`, beside the
//!   `blaze` binary) copied once into the command's native work folder, where every run finds
//!   it ([`placed_shim`]); a run with no shim there is refused by name, never run without it.
//! - [`prepare`]: each run gets its own copy of the shim, the `bin/<program>` links to it,
//!   the pins file, and the writable `log/`.
//! - [`reads`]: after the run, each question the shim logged as one of the run's reads (its
//!   subject in `facts::subject`'s form). A pkg-config receipt carries the digest of the reply
//!   the shim delivered. Other probes derive it here from the pins ([`crate::fact_pins::fact_now`]),
//!   so whatever checks a script record's reads against today's facts
//!   ([`crate::fact_pins::read_now`] with the command's pins) treats both runners alike.
//! - [`shim_main`]: the shim binary's whole body.
//!
//! Interim (D112): native runs and their records stay local; the shim goes when native scripts
//! run in the deterministic sandbox. Plain `std::fs` here, as native_unit's folders: these are
//! the native runner's own folders on this machine, never a record's bytes.

#[cfg(unix)]
use core::sync::atomic::{AtomicBool, Ordering};
use core::time::Duration;
#[cfg(unix)]
use std::{
    io::Read as _,
    os::{
        fd::AsRawFd as _,
        unix::fs::{OpenOptionsExt as _, PermissionsExt as _},
    },
};
use std::{
    io::{self, Write as _},
    path::Path,
    sync::Arc,
};

use blaze_build_script::{
    fact_shim::{
        self, BIN_DIR, FOLDER_VAR, LOG_DIR, LOG_FILE, PINS_FILE, PROBES_FILE, PROGRAMS,
        REFUSED_CODE, RPC_DIR, RPC_READY_FILE, RUSTC_PROBE_PREFIX, SHIM_NAME, RpcReady,
    },
    probe::Table,
    probe_ask::{self, Ask, Snippet},
};
#[cfg(unix)]
use blaze_build_script::{
    fact_shim::{
        DOORBELL_QUIT, MAX_PROBE_RPCS, MAX_RPC_ENV, MAX_RPC_REQ_BYTES, MAX_RPC_RES_BYTES,
        ProbeRpcResponse, RPC_REQ_FIFO, RPC_TOKEN_LEN, RpcDoorbell,
    },
    probe_check,
};
#[cfg(unix)]
use blaze_core::wait::{Clock as _, Deadline, Monotonic, Waited, readable};
use blaze_ids::ContentId;
use blaze_own::{AString, Alloc, Heap, String, Vec};
#[cfg(unix)]
use blaze_sys::{
    Fd,
    posix::{
        io::{OpenFlags, PollEvents, PollFd},
        proc::{make_fifo, stat_fd},
    },
};

const MAX_PROBE_SNIPPET_BYTES: u64 = 4 * 1024 * 1024;
#[cfg(unix)]
const MAX_RPC_DOORBELL_BUF: usize = 64 * 1024;
#[cfg(unix)]
const RPC_POLL_SLICE: Duration = Duration::from_millis(250);
#[cfg(unix)]
const RPC_DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);

fn read_file_bounded<'a>(path: &Path, alloc: Alloc<'a>) -> io::Result<blaze_own::AVec<'a, u8>> {
    let file = std::fs::File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    read_bounded(file, alloc)
}

fn write_file(path: &str, bytes: &[u8]) -> io::Result<()> {
    std::fs::write(path, bytes)
}

fn read_bounded<'a>(mut reader: impl io::Read, alloc: Alloc<'a>) -> io::Result<blaze_own::AVec<'a, u8>> {
    let mut out = Vec::new_in(alloc);
    let mut buf = [0u8; 8192];
    loop {
        let n = reader.read(&mut buf)?;
        if n == 0 {
            break;
        }
        if let Some(chunk) = buf.get(..n) {
            out.extend_from_slice(chunk);
        }
        if u64::try_from(out.len()).unwrap_or(u64::MAX) > MAX_PROBE_SNIPPET_BYTES {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
    }
    Ok(out)
}

fn join_parts<'a>(parts: &[&str], alloc: Alloc<'a>) -> AString<'a> {
    let mut out = String::new_in(alloc);
    for part in parts {
        out.push_str(part);
    }
    out
}

#[cfg(unix)]
use crate::script_probes;
use crate::{
    fact_pins::{FactNow, fact_now},
    script_probes::ScriptProbes,
    script_sandbox::{Read, file_answer},
    spawn_route::{FactPins, reply_digest},
};

/// Where the shim is placed under a command's native work folder.
pub const SHIM_IN_WORK: &str = "fact-shim";

/// Local script-read subject for the shim deployed beside blaze. The placement in the
/// command's work folder varies between runs and is never the identity of an input.
pub const IMAGE_SUBJECT: &str = "native-shim-image";

/// The entire read-only pins file the runner gives its shim. A native child can remove a
/// question from its writable log. This coarse witness covers such questions as well.
pub fn pins_digest(pins: Option<&FactPins>, alloc: Alloc<'_>) -> ContentId {
    let mut text = String::new_in(alloc);
    let borrowed = pins.map(FactPins::as_pins);
    fact_shim::encode_pins(borrowed.as_ref(), &mut text);
    file_answer(text.as_bytes())
}

/// The exact image copied for a run, or the image the command would deploy today.
pub fn image_digest(path: &Path) -> std::io::Result<ContentId> {
    Ok(file_answer(&std::fs::read(path)?))
}

const REPLY_V1: &str = "pkg-config-reply-v1\n";

/// Why the fact shim cannot be placed, prepared or read; each names the path.
#[derive(Debug)]
pub enum NativeFactsError {
    /// The shim binary is not where the command looked (it ships beside `blaze`).
    NoShim { path: std::string::String, why: std::string::String },
    /// A folder or file of the run's facts could not be made or read.
    Files { path: std::string::String, why: std::string::String },
    /// The log the shim wrote is malformed.
    Log { path: std::string::String, error: fact_shim::ShimError },
    /// A logged subject is not a fact's (the log was written by something else).
    NotAFact { path: std::string::String, subject: std::string::String },
    /// A versioned entry does not contain an answered pkg-config subject and a full digest.
    Receipt { path: std::string::String, subject: std::string::String },
}

impl core::fmt::Display for NativeFactsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NativeFactsError::NoShim { path, why } => {
                write!(f, "{path}: no fact shim ({why}); a native build script's probes are answered only by it (D112, brief N7): build and install `{SHIM_NAME}` beside `blaze`")
            }
            NativeFactsError::Files { path, why } => write!(f, "{path}: {why} (the native run's fact shim folder, D112)"),
            NativeFactsError::Log { path, error } => write!(f, "{path}: {error}"),
            NativeFactsError::NotAFact { path, subject } => write!(f, "{path}: logged question {subject:?} is not a pinned fact's subject (D112)"),
            NativeFactsError::Receipt { path, subject } => write!(f, "{path}: malformed pkg-config reply receipt {subject:?}"),
        }
    }
}

impl core::error::Error for NativeFactsError {}

fn files(path: &str) -> impl FnOnce(std::io::Error) -> NativeFactsError + '_ {
    move |e| NativeFactsError::Files { path: path.to_owned(), why: e.to_string() }
}

/// Copies the shim binary `from` into `<work>/fact-shim/<digest-hex>/blaze-fact-shim` (content-addressed
/// and immutable once renamed, written to a unique side file first), executable; returns the
/// placed file's real path. Called once per command at its edge so concurrent or upgraded `blaze`
/// commands never overwrite one another's shim image mid-run.
pub fn place_shim(work: &str, from: &str) -> Result<std::string::String, NativeFactsError> {
    let bytes = std::fs::read(Path::new(from)).map_err(|e| NativeFactsError::NoShim { path: from.to_owned(), why: e.to_string() })?;
    let digest = file_answer(&bytes);
    let mut hex_place = [0u8; 2 * 32];
    let hex = blaze_hex::encode_array_str(&digest.0, &mut hex_place);
    let folder = format!("{work}/{SHIM_IN_WORK}/{hex}");
    std::fs::create_dir_all(&folder).map_err(files(&folder))?;
    let path = format!("{folder}/{SHIM_NAME}");
    if std::fs::read(Path::new(&path)).ok().as_deref() != Some(&bytes[..]) {
        let side = format!("{path}.new.{:p}", bytes.as_ptr());
        write_file(&side, &bytes).map_err(files(&side))?;
        #[cfg(unix)]
        std::fs::set_permissions(&side, std::fs::Permissions::from_mode(0o755)).map_err(files(&side))?;
        std::fs::rename(&side, &path).map_err(files(&path))?;
    }
    placed_shim(work, Some(hex))
}

/// The shim [`place_shim`] put under `work` (at its content-addressed `digest_hex`, or directly
/// under `fact-shim` when `None`), by its real path (Seatbelt grants resolved paths).
pub fn placed_shim(work: &str, digest_hex: Option<&str>) -> Result<std::string::String, NativeFactsError> {
    let mid = if digest_hex.is_some() { "/" } else { "" };
    let hex = digest_hex.unwrap_or("");
    let path = format!("{work}/{SHIM_IN_WORK}{mid}{hex}/{SHIM_NAME}");
    let real = std::fs::canonicalize(&path).map_err(|e| NativeFactsError::NoShim { path: path.clone(), why: e.to_string() })?;
    real.to_str().map(str::to_owned).ok_or(NativeFactsError::NoShim { path, why: "its real path is not UTF-8".to_owned() })
}

/// One run's facts folder.
#[derive(Clone, Debug)]
pub struct ShimRun {
    /// The shim binary's real path: granted execute.
    pub shim: std::string::String,
    /// The run's private folder under `<work>/facts`: granted read; named by [`FOLDER_VAR`].
    pub folder: std::string::String,
    /// Its `bin/`: first on the script's `PATH`.
    pub bin: std::string::String,
    /// Its `log/`: the one folder of it granted write.
    pub log_dir: std::string::String,
    /// Each `bin/<program>` link: granted execute as well as the shim it resolves to, so the
    /// grant holds whether the sandbox checks the path started or the resolved one.
    pub links: std::vec::Vec<std::string::String>,
    _lease: Arc<std::fs::File>,
}

/// A fresh facts folder for the run keyed `key_hex` under `work`, answering from `pins`
/// (`None`: every question is refused by name) and an empty `rustc` probe table.
pub fn prepare(shim: &str, work: &str, key_hex: &str, pins: Option<&FactPins>, alloc: Alloc<'_>) -> Result<ShimRun, NativeFactsError> {
    prepare_with_probes(shim, work, key_hex, pins, "", &Table::EMPTY, alloc)
}

/// Like [`prepare`], also writing the command's keyed `rustc` probe table (`host` + `table`)
/// into `<folder>/probes` so `blaze-fact-shim` answers `autocfg` / try-compile probes with the
/// exact same sans-IO decider and table as the Wasm runner (Rule 1, Rule 30).
pub fn prepare_with_probes(
    shim: &str,
    work: &str,
    key_hex: &str,
    pins: Option<&FactPins>,
    host: &str,
    table: &Table<'_>,
    alloc: Alloc<'_>,
) -> Result<ShimRun, NativeFactsError> {
    let parent = join_parts(&[work, "/facts"], alloc);
    std::fs::create_dir_all(parent.as_str()).map_err(files(parent.as_str()))?;
    // The child sees this folder on PATH. Keep it stable for a given run key, and hold the
    // lease until reads() has consumed the log. The lock file lies outside the child's grants.
    let lock = blaze_own::format_in!(alloc, "{}/{key_hex}.lock", parent.as_str());
    let lease = std::fs::OpenOptions::new().write(true).create(true).truncate(false).open(lock.as_str()).map_err(files(lock.as_str()))?;
    lease.try_lock().map_err(|error| NativeFactsError::Files { path: lock.as_str().to_owned(), why: error.to_string() })?;
    let name = blaze_own::format_in!(alloc, "{}/{key_hex}", parent.as_str());
    match std::fs::remove_dir_all(name.as_str()) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(files(name.as_str())(error)),
    }
    std::fs::create_dir(name.as_str()).map_err(files(name.as_str()))?;
    let real = std::fs::canonicalize(name.as_str()).map_err(files(name.as_str()))?;
    let folder = real.to_str().ok_or_else(|| NativeFactsError::Files { path: name.as_str().to_owned(), why: "not UTF-8".to_owned() })?.to_owned();
    let snapshot = blaze_own::format_in!(alloc, "{folder}/{SHIM_NAME}");
    // Copy before granting execute. Upgrading the deployed path, even in place, cannot
    // replace the image the run uses. The script may write only to log/ and OUT_DIR.
    std::fs::copy(shim, snapshot.as_str()).map_err(files(shim))?;
    let bin = format!("{folder}/{BIN_DIR}");
    let log_dir = format!("{folder}/{LOG_DIR}");
    std::fs::create_dir_all(&bin).map_err(files(&bin))?;
    std::fs::create_dir_all(&log_dir).map_err(files(&log_dir))?;
    let log = blaze_own::format_in!(alloc, "{log_dir}/{LOG_FILE}");
    std::fs::File::create_new(log.as_str()).map_err(files(log.as_str()))?;
    for program in PROGRAMS {
        let link = format!("{bin}/{program}");
        #[cfg(unix)]
        std::os::unix::fs::symlink(snapshot.as_str(), &link).map_err(files(&link))?;
        #[cfg(not(unix))]
        std::fs::hard_link(snapshot.as_str(), &link).map_err(files(&link))?;
    }
    let mut text = String::new_in(alloc);
    let borrowed = pins.map(FactPins::as_pins);
    fact_shim::encode_pins(borrowed.as_ref(), &mut text);
    let pins_path = format!("{folder}/{PINS_FILE}");
    write_file(&pins_path, text.as_bytes()).map_err(files(&pins_path))?;
    let mut probes_bytes = Vec::new_in(alloc);
    fact_shim::encode_probes(host, table, &mut probes_bytes);
    let probes_path = join_parts(&[folder.as_str(), "/", PROBES_FILE], alloc);
    write_file(probes_path.as_str(), probes_bytes.as_slice()).map_err(files(probes_path.as_str()))?;
    let links = PROGRAMS.iter().map(|program| format!("{folder}/{BIN_DIR}/{program}")).collect();
    Ok(ShimRun { shim: snapshot.as_str().to_owned(), bin, log_dir, links, folder, _lease: Arc::new(lease) })
}

/// One `rustc` probe answered authoritatively by the parent [`ProbeRpcServer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProbeRpcReceipt {
    pub key: ContentId,
    pub digest: ContentId,
    pub code: i32,
}

/// One `rustc` probe refused by the parent [`ProbeRpcServer`] (unmodeled flag, checker
/// `Unknown`, CAS store failure, or RPC protocol violation; Rule 3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProbeRpcRefusal {
    pub subject: std::string::String,
    pub why: std::string::String,
}

/// Parent-side authoritative ledger of every `rustc` probe handled by [`ProbeRpcServer`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProbeRpcReport {
    pub answered: std::vec::Vec<ProbeRpcReceipt>,
    pub refused: std::vec::Vec<ProbeRpcRefusal>,
}

/// Parent-side bounded, authenticated FIFO RPC server that answers dynamic `rustc` try-compile
/// and `--print` probes from confined `HermeticNative` `blaze-fact-shim` children via
/// [`ScriptProbes`] (`BlazeProbeChecker` + `<store>/probes/` CAS) without weakening Seatbelt or
/// Landlock+seccomp (Rules 3, 9, 18, 21).
#[cfg(unix)]
pub struct ProbeRpcServer {
    req_fifo_path: std::string::String,
    req_wake: std::fs::File,
    shutdown: Arc<AtomicBool>,
    handle: Option<std::thread::JoinHandle<Result<ProbeRpcReport, NativeFactsError>>>,
}

#[cfg(not(unix))]
pub struct ProbeRpcServer {
    _private: (),
}

#[cfg(unix)]
fn rpc_token_for(folder: &str, checker_id: &ContentId) -> [u8; RPC_TOKEN_LEN] {
    let mut h = blaze_ids::Hasher::new("blaze native probe rpc token 1");
    h.part(folder.as_bytes()).id(checker_id);
    let digest = h.finish();
    let mut token = [0u8; RPC_TOKEN_LEN];
    token.copy_from_slice(&digest.0[..RPC_TOKEN_LEN]);
    token
}

#[cfg(unix)]
fn make_fifo_path(path: &str) -> io::Result<()> {
    let cstr = std::ffi::CString::new(path.as_bytes()).map_err(|_| io::Error::from(io::ErrorKind::InvalidInput))?;
    make_fifo(blaze_sys::Path::new(&cstr), 0o600)
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600))
}

#[cfg(unix)]
fn open_fifo_rw_nonblock(path: &str) -> io::Result<std::fs::File> {
    let nonblock = OpenFlags::NONBLOCK.bits() as core::ffi::c_int;
    std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .custom_flags(nonblock)
        .open(path)
}

#[cfg(unix)]
fn read_file_capped<'a>(path: &Path, cap: usize, alloc: Alloc<'a>) -> io::Result<blaze_own::AVec<'a, u8>> {
    let file = std::fs::File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let mut out = Vec::new_in(alloc);
    let mut reader = file;
    let mut buf = [0u8; 8192];
    loop {
        let n = reader.read(&mut buf)?;
        if n == 0 {
            break;
        }
        if out.len().saturating_add(n) > cap {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        if let Some(chunk) = buf.get(..n) {
            out.extend_from_slice(chunk);
        }
    }
    Ok(out)
}

fn format_rustc_subject(args: &[&str]) -> std::string::String {
    let mut subject = std::string::String::from("rustc");
    for arg in args {
        subject.push('\n');
        subject.push_str(arg);
    }
    subject
}

#[cfg(unix)]
fn write_rpc_response_and_wake(rpc_dir: &str, id: &str, resp: &ProbeRpcResponse<'_>, alloc: Alloc<'_>) {
    let mut encoded = Vec::new_in(alloc);
    if fact_shim::encode_probe_rpc_response(resp, &mut encoded).is_err() {
        return;
    }
    let res_tmp = format!("{rpc_dir}/a-{id}.res.tmp");
    let res_path = format!("{rpc_dir}/a-{id}.res");
    if std::fs::write(&res_tmp, encoded.as_slice()).is_ok() {
        let _ = std::fs::rename(&res_tmp, &res_path);
    }
    let reply_fifo = format!("{rpc_dir}/r-{id}.fifo");
    let nonblock = OpenFlags::NONBLOCK.bits() as core::ffi::c_int;
    if let Ok(mut f) = std::fs::OpenOptions::new().write(true).custom_flags(nonblock).open(&reply_fifo) {
        let _ = f.write(&[b'!']);
    }
}

#[cfg(unix)]
fn handle_one_probe_rpc(
    rpc_dir: &str,
    id: &str,
    expected_token: &[u8; RPC_TOKEN_LEN],
    host: &str,
    probes: &ScriptProbes,
    report: &mut ProbeRpcReport,
) {
    let Ok(frame) = blaze_mem::Frame::new(blaze_mem::Tag::Other) else {
        let err_msg = format!("{SHIM_NAME}: probe RPC failed: unable to reserve scratch frame\n");
        report.refused.push(ProbeRpcRefusal {
            subject: "rustc\n<probe-rpc>".to_owned(),
            why: "unable to reserve scratch frame".to_owned(),
        });
        let resp = ProbeRpcResponse {
            answered: false,
            code: REFUSED_CODE,
            probe_key: [0; 32],
            digest: [0; 32],
            stdout: b"",
            stderr: err_msg.as_bytes(),
        };
        let heap = Heap::process();
        write_rpc_response_and_wake(rpc_dir, id, &resp, heap.alloc());
        return;
    };
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let req_path = format!("{rpc_dir}/q-{id}.req");
    let raw = match read_file_capped(Path::new(&req_path), MAX_RPC_REQ_BYTES, alloc) {
        Ok(bytes) => {
            let _ = std::fs::remove_file(&req_path);
            bytes
        }
        Err(e) => {
            let _ = std::fs::remove_file(&req_path);
            let why = format!("reading probe RPC request `{req_path}`: {e}");
            let stderr = format!("{SHIM_NAME}: probe RPC refused (rule 3): {why}\n");
            report.refused.push(ProbeRpcRefusal { subject: "rustc\n<probe-rpc>".to_owned(), why });
            let resp = ProbeRpcResponse {
                answered: false,
                code: REFUSED_CODE,
                probe_key: [0; 32],
                digest: [0; 32],
                stdout: b"",
                stderr: stderr.as_bytes(),
            };
            write_rpc_response_and_wake(rpc_dir, id, &resp, alloc);
            return;
        }
    };
    let req = match fact_shim::decode_probe_rpc_request(raw.as_slice(), alloc) {
        Ok(req) if &req.token == expected_token => req,
        Ok(_) => {
            let why = "probe RPC authentication token mismatch".to_owned();
            let stderr = format!("{SHIM_NAME}: probe RPC refused (rule 3): {why}\n");
            report.refused.push(ProbeRpcRefusal { subject: "rustc\n<probe-rpc>".to_owned(), why });
            let resp = ProbeRpcResponse {
                answered: false,
                code: REFUSED_CODE,
                probe_key: [0; 32],
                digest: [0; 32],
                stdout: b"",
                stderr: stderr.as_bytes(),
            };
            write_rpc_response_and_wake(rpc_dir, id, &resp, alloc);
            return;
        }
        Err(e) => {
            let why = format!("decoding probe RPC request: {e}");
            let stderr = format!("{SHIM_NAME}: probe RPC refused (rule 3): {why}\n");
            report.refused.push(ProbeRpcRefusal { subject: "rustc\n<probe-rpc>".to_owned(), why });
            let resp = ProbeRpcResponse {
                answered: false,
                code: REFUSED_CODE,
                probe_key: [0; 32],
                digest: [0; 32],
                stdout: b"",
                stderr: stderr.as_bytes(),
            };
            write_rpc_response_and_wake(rpc_dir, id, &resp, alloc);
            return;
        }
    };

    match script_probes::answer_probe_keyed(
        probes,
        req.args.as_slice(),
        req.snippet,
        host,
        req.env.as_slice(),
        req.stdout_read,
    ) {
        Ok((reply, key)) => {
            let digest = reply_digest(reply.code, &reply.stdout, &reply.stderr);
            report.answered.push(ProbeRpcReceipt { key, digest, code: reply.code });
            let resp = ProbeRpcResponse {
                answered: true,
                code: reply.code,
                probe_key: key.0,
                digest: digest.0,
                stdout: &reply.stdout,
                stderr: &reply.stderr,
            };
            write_rpc_response_and_wake(rpc_dir, id, &resp, alloc);
        }
        Err(err) => {
            let subject = format_rustc_subject(req.args.as_slice());
            let why = err.to_string();
            let stderr = format!("{SHIM_NAME}: `{}` refused (rule 3): {why}\n", subject.replace('\n', " "));
            report.refused.push(ProbeRpcRefusal { subject, why });
            let resp = ProbeRpcResponse {
                answered: false,
                code: REFUSED_CODE,
                probe_key: [0; 32],
                digest: [0; 32],
                stdout: b"",
                stderr: stderr.as_bytes(),
            };
            write_rpc_response_and_wake(rpc_dir, id, &resp, alloc);
        }
    }
}

#[cfg(unix)]
impl ProbeRpcServer {
    /// Starts the bounded parent↔shim probe RPC server inside `<run.folder>/rpc/` before the
    /// confined child process is launched.
    pub fn start(
        run: &ShimRun,
        host: &str,
        probes: ScriptProbes,
        deadline: Duration,
    ) -> Result<ProbeRpcServer, NativeFactsError> {
        let rpc_dir = format!("{}/{RPC_DIR}", run.folder);
        std::fs::create_dir_all(&rpc_dir).map_err(files(&rpc_dir))?;
        std::fs::set_permissions(&rpc_dir, std::fs::Permissions::from_mode(0o700)).map_err(files(&rpc_dir))?;
        let req_fifo_path = format!("{rpc_dir}/{RPC_REQ_FIFO}");
        make_fifo_path(&req_fifo_path).map_err(files(&req_fifo_path))?;
        let req_read = open_fifo_rw_nonblock(&req_fifo_path).map_err(files(&req_fifo_path))?;
        let req_wake = open_fifo_rw_nonblock(&req_fifo_path).map_err(files(&req_fifo_path))?;

        let token = rpc_token_for(&run.folder, &probes.id().0);
        let timeout_ms = u64::try_from(deadline.as_millis().max(1)).unwrap_or(u64::MAX);
        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_thread = Arc::clone(&shutdown);
        let host_owned = host.to_owned();
        let rpc_dir_thread = rpc_dir.clone();
        let server_budget = deadline.saturating_add(Duration::from_secs(5));

        let handle = std::thread::Builder::new()
            .name("blaze-probe-rpc".to_owned())
            .spawn(move || -> Result<ProbeRpcReport, NativeFactsError> {
                let clock = Monotonic::new();
                let abs_deadline = Deadline::after(clock.now(), server_budget);
                let mut report = ProbeRpcReport::default();
                let mut pending: std::vec::Vec<u8> = std::vec::Vec::new();
                let mut read_buf = [0u8; 4096];
                let mut req_file = req_read;
                let mut handled = 0usize;

                'outer: loop {
                    if abs_deadline.passed(clock.now()) {
                        break 'outer;
                    }
                    let slice = Deadline::at(abs_deadline.get().min(clock.now().saturating_add(RPC_POLL_SLICE)));
                    let mut fds = [PollFd::new(Fd::new(req_file.as_raw_fd()), PollEvents::IN)];
                    match readable("native build-script probe RPC doorbell", &mut fds, Some(slice), &clock) {
                        Ok(Waited::Deadline) => {
                            if shutdown_thread.load(Ordering::Acquire) {
                                break 'outer;
                            }
                            continue;
                        }
                        Ok(Waited::Ready(_)) => {}
                        Err(_) => {
                            if shutdown_thread.load(Ordering::Acquire) {
                                break 'outer;
                            }
                            continue;
                        }
                    }
                    loop {
                        match req_file.read(&mut read_buf) {
                            Ok(0) => break,
                            Ok(n) => {
                                if pending.len().saturating_add(n) > MAX_RPC_DOORBELL_BUF {
                                    report.refused.push(ProbeRpcRefusal {
                                        subject: "rustc\n<probe-rpc>".to_owned(),
                                        why: "probe RPC doorbell buffer cap exceeded (rule 18)".to_owned(),
                                    });
                                    break 'outer;
                                }
                                pending.extend_from_slice(&read_buf[..n]);
                            }
                            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                            Err(_) => break 'outer,
                        }
                    }
                    loop {
                        match fact_shim::decode_rpc_doorbell(&pending) {
                            Ok(None) => break,
                            Ok(Some((RpcDoorbell::Quit, consumed))) => {
                                pending.drain(..consumed);
                                break 'outer;
                            }
                            Ok(Some((RpcDoorbell::Probe { token: msg_token, id }, consumed))) => {
                                let id_owned = id.to_owned();
                                pending.drain(..consumed);
                                if msg_token != token {
                                    report.refused.push(ProbeRpcRefusal {
                                        subject: "rustc\n<probe-rpc>".to_owned(),
                                        why: "probe RPC doorbell token mismatch".to_owned(),
                                    });
                                    continue;
                                }
                                handled = handled.saturating_add(1);
                                if handled > MAX_PROBE_RPCS {
                                    let why = format!("probe RPC request cap ({MAX_PROBE_RPCS}) exceeded (rule 18)");
                                    let stderr = format!("{SHIM_NAME}: probe RPC refused: {why}\n");
                                    report.refused.push(ProbeRpcRefusal {
                                        subject: "rustc\n<probe-rpc>".to_owned(),
                                        why,
                                    });
                                    let resp = ProbeRpcResponse {
                                        answered: false,
                                        code: REFUSED_CODE,
                                        probe_key: [0; 32],
                                        digest: [0; 32],
                                        stdout: b"",
                                        stderr: stderr.as_bytes(),
                                    };
                                    write_rpc_response_and_wake(&rpc_dir_thread, &id_owned, &resp, Heap::process().alloc());
                                    continue;
                                }
                                handle_one_probe_rpc(
                                    &rpc_dir_thread,
                                    &id_owned,
                                    &token,
                                    &host_owned,
                                    &probes,
                                    &mut report,
                                );
                            }
                            Err(e) => {
                                report.refused.push(ProbeRpcRefusal {
                                    subject: "rustc\n<probe-rpc>".to_owned(),
                                    why: format!("malformed probe RPC doorbell: {e}"),
                                });
                                break 'outer;
                            }
                        }
                    }
                    if shutdown_thread.load(Ordering::Acquire) {
                        break 'outer;
                    }
                }
                Ok(report)
            })
            .map_err(files(&req_fifo_path))?;

        // Publish `rpc/ready` ONLY after `req.fifo` is open `O_RDWR` and the server thread is running.
        let heap = Heap::process();
        let mut ready_bytes = Vec::new_in(heap.alloc());
        fact_shim::encode_rpc_ready(&RpcReady { token, timeout_ms }, &mut ready_bytes);
        let ready_tmp = format!("{rpc_dir}/{RPC_READY_FILE}.tmp");
        let ready_path = format!("{rpc_dir}/{RPC_READY_FILE}");
        write_file(&ready_tmp, ready_bytes.as_slice()).map_err(files(&ready_tmp))?;
        std::fs::set_permissions(&ready_tmp, std::fs::Permissions::from_mode(0o600)).map_err(files(&ready_tmp))?;
        std::fs::rename(&ready_tmp, &ready_path).map_err(files(&ready_path))?;

        Ok(ProbeRpcServer { req_fifo_path, req_wake, shutdown, handle: Some(handle) })
    }

    fn signal_shutdown(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        let _ = self.req_wake.write(&[DOORBELL_QUIT]);
    }

    /// Signals the server thread to stop, joins it, and returns its authoritative probe ledger.
    pub fn finish(mut self) -> Result<ProbeRpcReport, NativeFactsError> {
        self.signal_shutdown();
        let Some(handle) = self.handle.take() else {
            return Ok(ProbeRpcReport::default());
        };
        match handle.join() {
            Ok(res) => res,
            Err(_) => Err(NativeFactsError::Files {
                path: self.req_fifo_path.clone(),
                why: "probe RPC server thread panicked".to_owned(),
            }),
        }
    }
}

#[cfg(unix)]
impl Drop for ProbeRpcServer {
    fn drop(&mut self) {
        self.signal_shutdown();
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

#[cfg(not(unix))]
impl ProbeRpcServer {
    /// Starts the probe RPC server: POSIX FIFO probe RPC is not yet supported on non-Unix OSes
    /// (refused loudly per rule 3).
    pub fn start(
        run: &ShimRun,
        _host: &str,
        _probes: ScriptProbes,
        _deadline: Duration,
    ) -> Result<ProbeRpcServer, NativeFactsError> {
        Err(NativeFactsError::Files {
            path: run.folder.as_str().to_owned(),
            why: "native probe RPC server requires POSIX FIFOs (Windows named-pipe probe RPC not yet implemented)".to_owned(),
        })
    }

    pub fn finish(self) -> Result<ProbeRpcReport, NativeFactsError> {
        Ok(ProbeRpcReport::default())
    }
}

/// What the run asked: reads in subject order (`None` for an unproved reply), the questions
/// refused, and authoritative parent-answered `rustc` probe receipts.
#[derive(Debug, Default)]
pub struct Asked {
    pub reads: std::vec::Vec<Read>,
    pub refused: std::vec::Vec<std::string::String>,
    pub probes: std::vec::Vec<ProbeRpcReceipt>,
}

fn pkg_config(subject: &str) -> bool {
    subject.split('\n').next() == Some("pkg-config")
}

fn receipt(text: &str) -> Option<(&str, ContentId)> {
    let (hex, subject) = text.split_once('\n')?;
    if !pkg_config(subject) {
        return None;
    }
    let digest = blaze_hex::decode_array::<32>(hex.as_bytes()).ok()?;
    Some((subject, ContentId(digest)))
}

/// The questions `run`'s shim logged, as reads (without dynamic parent probe RPC).
pub fn reads(run: &ShimRun, pins: Option<&FactPins>, alloc: Alloc<'_>) -> Result<Asked, NativeFactsError> {
    reads_with_rpc(run, pins, None, alloc)
}

/// The questions `run`'s shim logged combined with the parent [`ProbeRpcServer`]'s authoritative
/// ledger (`rpc`). Answered `rustc` probes are keyed in `KeyInputs::answers` (`Table::id()` +
/// `ProbeChecker::id()`) and witness the shim image; refused probes always produce `digest: None`
/// even if the script exited 0 or tampered with its log.
pub fn reads_with_rpc(
    run: &ShimRun,
    pins: Option<&FactPins>,
    rpc: Option<&ProbeRpcReport>,
    alloc: Alloc<'_>,
) -> Result<Asked, NativeFactsError> {
    let path = format!("{}/{LOG_FILE}", run.log_dir);
    // prepare() creates an empty log even when no probe runs. A missing log is a failed
    // observation; interpreting it as an empty list would certify a run on missing evidence.
    let log = std::fs::read(Path::new(&path)).map_err(files(&path))?;
    let entries = fact_shim::log_entries(&log, alloc).map_err(|error| NativeFactsError::Log { path: path.clone(), error })?;
    let mut asked = Asked::default();
    let mut saw_image = false;
    for &(answered, logged) in entries.iter() {
        if answered && logged.starts_with(RUSTC_PROBE_PREFIX) {
            // Answered `rustc` try-compile / `--print` probes are keyed in `KeyInputs::answers`
            // (`Table::id()` + `ProbeChecker::id()`); witness the shim image.
            saw_image = true;
            continue;
        }
        let (subject, digest) = if let Some(text) = logged.strip_prefix(REPLY_V1) {
            let (subject, digest) = receipt(text).filter(|_| answered)
                .ok_or_else(|| NativeFactsError::Receipt { path: path.clone(), subject: logged.to_owned() })?;
            saw_image = true;
            (subject, Some(digest))
        } else if !answered || pkg_config(logged) {
            // An older shim logged the question alone. Recomputing its expected answer
            // would certify bytes it never attested to having delivered.
            (logged, None)
        } else {
            let digest = match fact_now(logged, pins, alloc) {
                FactNow::Answer(digest) => digest,
                FactNow::NoPins => None,
                FactNow::NotAFact => return Err(NativeFactsError::NotAFact { path: path.clone(), subject: logged.to_owned() }),
            };
            (logged, digest)
        };
        if !answered {
            asked.refused.push(subject.replace('\n', " "));
        }
        asked.reads.push(Read { subject: subject.to_owned(), digest });
    }
    if let Some(report) = rpc {
        if !report.answered.is_empty() {
            saw_image = true;
            asked.probes.extend(report.answered.iter().cloned());
        }
        for refusal in &report.refused {
            asked.refused.push(refusal.subject.replace('\n', " "));
            asked.reads.push(Read { subject: refusal.subject.clone(), digest: None });
        }
    }
    // A native run whose log is empty still had the shim grant. Only the supervisor
    // supplies this image witness. The CLI requires it even for a run reporting no probes.
    if saw_image || asked.reads.is_empty() {
        let image = image_digest(Path::new(&run.shim)).map_err(files(&run.shim))?;
        asked.reads.push(Read { subject: IMAGE_SUBJECT.to_owned(), digest: Some(image) });
    }
    asked.reads.sort_by(|a, b| a.subject.cmp(&b.subject));
    asked.reads.dedup_by(|a, b| a.subject == b.subject && a.digest == b.digest);
    asked.refused.sort();
    asked.refused.dedup();
    Ok(asked)
}

#[cfg(unix)]
fn stdout_is_read() -> bool {
    const S_IFMT: u32 = 0o170000;
    const S_IFCHR: u32 = 0o020000;
    match stat_fd(Fd::new(1)) {
        Ok(st) => (u32::from(st.st_mode) & S_IFMT) != S_IFCHR,
        Err(_) => true,
    }
}

/// Reads and decodes `<folder>/rpc/ready` written by [`ProbeRpcServer::start`], returning
/// `Ok(None)` when dynamic probe RPC is not enabled for this run.
pub fn load_rpc_ready(folder: &Path) -> Result<Option<RpcReady>, std::string::String> {
    let path = folder.join(RPC_DIR).join(RPC_READY_FILE);
    match std::fs::read(&path) {
        Ok(bytes) => fact_shim::decode_rpc_ready(&bytes)
            .map(Some)
            .map_err(|e| format!("{}: {e}", path.display())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

#[cfg(unix)]
fn collect_probe_env<'a>(
    snippet: &[u8],
    alloc: Alloc<'a>,
) -> blaze_own::AVec<'a, (AString<'a>, AString<'a>)> {
    let mut env_pairs: blaze_own::AVec<'a, (AString<'a>, AString<'a>)> = Vec::new_in(alloc);
    if let Ok(bootstrap) = std::env::var("RUSTC_BOOTSTRAP") {
        env_pairs.push((
            String::from_str_in("RUSTC_BOOTSTRAP", alloc),
            String::from_str_in(&bootstrap, alloc),
        ));
    }
    if !snippet.is_empty()
        && let Some(names) = probe_check::needed_env_names(snippet, alloc)
    {
        for &name in names.iter() {
            if name == "RUSTC_BOOTSTRAP" || env_pairs.len() >= MAX_RPC_ENV {
                continue;
            }
            if let Ok(val) = std::env::var(name) {
                env_pairs.push((String::from_str_in(name, alloc), String::from_str_in(&val, alloc)));
            }
        }
    }
    env_pairs.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    env_pairs
}

/// Sends one `rustc` probe request from a confined `blaze-fact-shim` child to the parent
/// [`ProbeRpcServer`] over `<folder>/rpc/` with bounded `blaze_core::wait::readable` waits.
#[cfg(unix)]
pub fn rpc_ask_rustc_probe<'a>(
    folder: &Path,
    ready: &RpcReady,
    args: &[&str],
    snippet: &[u8],
    alloc: Alloc<'a>,
) -> fact_shim::Reply<'a> {
    let raw_subject = String::from_str_in(&format_rustc_subject(args), alloc);
    let fail = |why: &str| -> fact_shim::Reply<'a> {
        let stderr = blaze_own::format_in!(
            alloc,
            "{SHIM_NAME}: `{}` probe RPC failed (rule 3): {why}\n",
            raw_subject.as_str().replace('\n', " ")
        );
        fact_shim::Reply {
            code: REFUSED_CODE,
            stdout: String::new_in(alloc),
            stderr,
            answered: false,
            subject: String::from_str_in(raw_subject.as_str(), alloc),
        }
    };

    let rpc_dir = folder.join(RPC_DIR);
    let env_owned = collect_probe_env(snippet, alloc);
    let mut env_refs: blaze_own::AVec<'_, (&str, &str)> = Vec::with_capacity_in(env_owned.len(), alloc);
    for (k, v) in env_owned.iter() {
        env_refs.push((k.as_str(), v.as_str()));
    }
    let mut req_bytes = Vec::new_in(alloc);
    if let Err(e) = fact_shim::encode_probe_rpc_request(
        &ready.token,
        stdout_is_read(),
        args,
        env_refs.as_slice(),
        snippet,
        &mut req_bytes,
    ) {
        return fail(&format!("encoding request: {e}"));
    }

    // Reserve a unique request id via O_CREAT|O_EXCL so concurrent shims never collide.
    let pid = std::process::id();
    let mut chosen_id: Option<std::string::String> = None;
    let mut req_path = std::path::PathBuf::new();
    for seq in 0u32..64 {
        let candidate = format!("{pid}-{seq}");
        let path = rpc_dir.join(format!("q-{candidate}.req"));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(mut f) => {
                if let Err(e) = f.write_all(req_bytes.as_slice()) {
                    let _ = std::fs::remove_file(&path);
                    return fail(&format!("writing {}: {e}", path.display()));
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
        None => {
            let _ = std::fs::remove_file(&req_path);
            return fail("reply FIFO path is not UTF-8");
        }
    };
    if let Err(e) = make_fifo_path(reply_fifo_str) {
        let _ = std::fs::remove_file(&req_path);
        return fail(&format!("creating reply FIFO {reply_fifo_str}: {e}"));
    }
    // Open reply FIFO O_RDWR|O_NONBLOCK BEFORE ringing the parent doorbell so:
    // (1) parent's O_WRONLY|O_NONBLOCK open never races with ENXIO, and
    // (2) macOS/BSD poll(POLLIN) never returns spurious POLLHUP while waiting for the parent.
    let mut reply_fifo = match open_fifo_rw_nonblock(reply_fifo_str) {
        Ok(f) => f,
        Err(e) => {
            let _ = std::fs::remove_file(&reply_fifo_path);
            let _ = std::fs::remove_file(&req_path);
            return fail(&format!("opening reply FIFO {reply_fifo_str}: {e}"));
        }
    };

    let mut doorbell = Vec::new_in(alloc);
    if let Err(e) = fact_shim::encode_rpc_doorbell(&ready.token, &id, &mut doorbell) {
        let _ = std::fs::remove_file(&reply_fifo_path);
        let _ = std::fs::remove_file(&req_path);
        return fail(&format!("encoding doorbell: {e}"));
    }
    let req_fifo_path = rpc_dir.join(RPC_REQ_FIFO);
    let nonblock = OpenFlags::NONBLOCK.bits() as core::ffi::c_int;
    let ring = std::fs::OpenOptions::new()
        .write(true)
        .custom_flags(nonblock)
        .open(&req_fifo_path)
        .and_then(|mut f| f.write(doorbell.as_slice()));
    match ring {
        Ok(n) if n == doorbell.len() => {}
        Ok(_) => {
            let _ = std::fs::remove_file(&reply_fifo_path);
            let _ = std::fs::remove_file(&req_path);
            return fail("short write to probe RPC doorbell FIFO");
        }
        Err(e) => {
            let _ = std::fs::remove_file(&reply_fifo_path);
            let _ = std::fs::remove_file(&req_path);
            return fail(&format!("ringing {}: {e}", req_fifo_path.display()));
        }
    }

    let timeout = Duration::from_millis(ready.timeout_ms).min(RPC_DEFAULT_TIMEOUT);
    let clock = Monotonic::new();
    let deadline = Deadline::after(clock.now(), timeout);
    let mut wake_byte = [0u8; 1];
    loop {
        match reply_fifo.read(&mut wake_byte) {
            Ok(n) if n >= 1 => break,
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                let _ = std::fs::remove_file(&reply_fifo_path);
                let _ = std::fs::remove_file(&req_path);
                return fail(&format!("reading reply FIFO: {e}"));
            }
        }
        let mut fds = [PollFd::new(Fd::new(reply_fifo.as_raw_fd()), PollEvents::IN)];
        match readable("blaze-fact-shim waiting for parent probe RPC reply", &mut fds, Some(deadline), &clock) {
            Ok(Waited::Ready(_)) => continue,
            Ok(Waited::Deadline) => {
                let _ = std::fs::remove_file(&reply_fifo_path);
                let _ = std::fs::remove_file(&req_path);
                return fail(&format!("timed out after {} ms waiting for parent ProbeChecker", timeout.as_millis()));
            }
            Err(e) => {
                let _ = std::fs::remove_file(&reply_fifo_path);
                let _ = std::fs::remove_file(&req_path);
                return fail(&format!("waiting on reply FIFO: {e}"));
            }
        }
    }
    drop(reply_fifo);
    let _ = std::fs::remove_file(&reply_fifo_path);

    let res_path = rpc_dir.join(format!("a-{id}.res"));
    let res_bytes = match read_file_capped(&res_path, MAX_RPC_RES_BYTES, alloc) {
        Ok(bytes) => {
            let _ = std::fs::remove_file(&res_path);
            bytes
        }
        Err(e) => {
            let _ = std::fs::remove_file(&res_path);
            return fail(&format!("reading {}: {e}", res_path.display()));
        }
    };
    let resp = match fact_shim::decode_probe_rpc_response(res_bytes.as_slice()) {
        Ok(resp) => resp,
        Err(e) => return fail(&format!("decoding response: {e}")),
    };
    let stdout = match core::str::from_utf8(resp.stdout) {
        Ok(s) => String::from_str_in(s, alloc),
        Err(_) => String::from_str_in(&std::string::String::from_utf8_lossy(resp.stdout), alloc),
    };
    let stderr = match core::str::from_utf8(resp.stderr) {
        Ok(s) => String::from_str_in(s, alloc),
        Err(_) => String::from_str_in(&std::string::String::from_utf8_lossy(resp.stderr), alloc),
    };
    let subject = if resp.answered {
        let mut key_hex_buf = [0u8; 64];
        let mut dig_hex_buf = [0u8; 64];
        let key_hex = blaze_hex::encode_array_str(&resp.probe_key, &mut key_hex_buf);
        let dig_hex = blaze_hex::encode_array_str(&resp.digest, &mut dig_hex_buf);
        join_parts(&[RUSTC_PROBE_PREFIX, key_hex, "\n", dig_hex], alloc)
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
    let raw_subject = String::from_str_in(&format_rustc_subject(args), alloc);
    let stderr = blaze_own::format_in!(
        alloc,
        "{SHIM_NAME}: `{}` probe RPC failed (rule 3): POSIX FIFO probe RPC is not supported on this OS\n",
        raw_subject.as_str().replace('\n', " ")
    );
    fact_shim::Reply {
        code: REFUSED_CODE,
        stdout: String::new_in(alloc),
        stderr,
        answered: false,
        subject: raw_subject,
    }
}

/// The shim binary's body: answer `argv` from the run's pins file (the folder in
/// [`FOLDER_VAR`]), probe table, or parent [`ProbeRpcServer`], log the question, print, and
/// return the exit code. Every failure is a refusal with [`REFUSED_CODE`] naming the program
/// and why; it never runs the machine's tool.
pub fn shim_main(heap: &Heap) -> i32 {
    let alloc = heap.alloc();
    let argv: std::vec::Vec<std::string::String> = match std::env::args_os().map(|a| a.into_string()).collect::<Result<_, _>>() {
        Ok(argv) => argv,
        Err(_) => return say_refused("an argument is not UTF-8"),
    };
    let Some((argv0, rest)) = argv.split_first() else { return say_refused("no argv[0]") };
    let mut args = blaze_own::Vec::new_in(alloc);
    for a in rest {
        args.push(a.as_str());
    }
    let Some(folder) = std::env::var_os(FOLDER_VAR) else {
        return say_refused(&format!("`{argv0}`: no {FOLDER_VAR}: started outside blaze's native runner"));
    };
    let folder = std::path::PathBuf::from(folder);
    let say_err = |label: &str, msg: &str| -> i32 {
        let text = if label.is_empty() {
            join_parts(&["`", argv0, "`: ", msg], alloc)
        } else {
            join_parts(&["`", argv0, "`: ", label, ": ", msg], alloc)
        };
        say_refused(text.as_str())
    };
    let pins_path = folder.join(PINS_FILE);
    let pins_bytes = match std::fs::read(&pins_path) {
        Ok(bytes) => bytes,
        Err(e) => return say_err(&pins_path.to_string_lossy(), &e.to_string()),
    };
    let text = match core::str::from_utf8(&pins_bytes) {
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
                let probes_bytes = match std::fs::read(&probes_path) {
                    Ok(bytes) => bytes,
                    Err(e) => return say_err(&probes_path.to_string_lossy(), &e.to_string()),
                };
                let (probe_host, probe_rows) = match fact_shim::decode_probes(&probes_bytes, alloc) {
                    Ok(decoded) => decoded,
                    Err(e) => return say_err("", &e.to_string()),
                };
                let snippet = match compile.input {
                    Snippet::Stdin => match read_bounded(io::stdin().lock(), alloc) {
                        Ok(bytes) => bytes,
                        Err(e) => return say_err("reading probe stdin", &e.to_string()),
                    },
                    Snippet::File(path) => match read_file_bounded(Path::new(path), alloc) {
                        Ok(bytes) => bytes,
                        Err(e) => return say_err(path, &e.to_string()),
                    },
                };
                let rpc_ready = match load_rpc_ready(&folder) {
                    Ok(ready) => ready,
                    Err(msg) => return say_err("", &msg),
                };
                let bootstrap_gated = std::env::var_os("RUSTC_BOOTSTRAP").is_some_and(|v| v == "-1");
                if bootstrap_gated && let Some(ready) = rpc_ready {
                    rpc_ask_rustc_probe(&folder, &ready, &args, snippet.as_slice(), alloc)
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
            Ok(Ask::Print { .. }) => match load_rpc_ready(&folder) {
                Ok(Some(ready)) => rpc_ask_rustc_probe(&folder, &ready, &args, b"", alloc),
                Ok(None) => fact_shim::ask(argv0, &args, pins.as_ref(), alloc),
                Err(msg) => return say_err("", &msg),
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
        reply.subject = blaze_own::format_in!(alloc, "{REPLY_V1}{digest:x}\n{}", reply.subject.as_str());
    }
    let mut entry = Vec::new_in(alloc);
    fact_shim::log_entry(&reply, &mut entry);
    let log = folder.join(LOG_DIR).join(LOG_FILE);
    // One write of a whole entry with O_APPEND: entries of concurrent questions never mix.
    let logged = std::fs::OpenOptions::new().append(true).open(&log).and_then(|mut file| file.write(&entry));
    if matches!(logged, Ok(written) if written != entry.len()) {
        return say_refused("short write to the native fact receipt log");
    }
    if let Err(e) = logged {
        return say_refused(&format!("`{argv0}`: its log {}: {e}", log.display()));
    }
    if printed.is_err() {
        return REFUSED_CODE;
    }
    reply.code
}

fn say_refused(why: &str) -> i32 {
    let _ = writeln!(std::io::stderr(), "{SHIM_NAME}: refused (D112 interim, rule 3): {why}");
    REFUSED_CODE
}

#[cfg(test)]
mod rustc_probe_tests {
    use super::{IMAGE_SUBJECT, LOG_FILE, PROBES_FILE, prepare_with_probes, reads};
    use blaze_build_script::{
        fact_shim::{self, Reply},
        probe::{Row, Table},
    };
    use blaze_ids::ContentId;
    use blaze_own::{String, Vec};

    #[test]
    fn prepare_with_probes_writes_table_and_reads_accepts_rustc_probe_entries() {
        let alloc = blaze_own::testing::heap().alloc();
        let root = std::env::temp_dir().join(format!("blaze-nf-probes-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("temp dir");
        let fake_shim = root.join("blaze-fact-shim");
        std::fs::write(&fake_shim, b"#!/bin/sh\n").expect("fake shim");
        let work = root.join("work");
        std::fs::create_dir_all(&work).expect("work");

        let rows = [Row { key: ContentId([0xab; 32]), accepted: true }];
        let table = Table { rows: &rows };
        let run = prepare_with_probes(
            fake_shim.to_str().expect("utf8"),
            work.to_str().expect("utf8"),
            "k1",
            None,
            "aarch64-unknown-linux-gnu",
            &table,
            alloc,
        )
        .expect("prepare_with_probes");

        let encoded = std::fs::read(format!("{}/{PROBES_FILE}", run.folder)).expect("read probes");
        let (host, decoded) = fact_shim::decode_probes(&encoded, alloc).expect("decode probes");
        assert_eq!(host, "aarch64-unknown-linux-gnu");
        assert_eq!(decoded.len(), 1);
        assert_eq!(decoded[0].key, ContentId([0xab; 32]));
        assert!(decoded[0].accepted);

        // Append an answered `rustc-probe\n...` log entry and verify `reads` records the shim
        // image witness without failing `NotAFact`.
        let mut entry = Vec::new_in(alloc);
        let reply = Reply {
            code: 0,
            stdout: String::new_in(alloc),
            stderr: String::new_in(alloc),
            answered: true,
            subject: String::from_str_in("rustc-probe\nababababababababababababababababababababababababababababababab", alloc),
        };
        fact_shim::log_entry(&reply, &mut entry);
        std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), entry.as_slice()).expect("write log");

        let asked = reads(&run, None, alloc).expect("reads accepts rustc-probe");
        assert!(asked.refused.is_empty());
        assert_eq!(asked.reads.len(), 1);
        assert_eq!(asked.reads[0].subject, IMAGE_SUBJECT);
        assert!(asked.reads[0].digest.is_some());

        // File-backed `rustc` probe snippets enforce the exact same 4 MiB bound as stdin probes.
        let ok_file = root.join("probe.rs");
        std::fs::write(&ok_file, b"#![no_std]\n").expect("write ok probe");
        let ok_bytes = super::read_file_bounded(&ok_file, alloc).expect("small probe file allowed");
        assert_eq!(ok_bytes.as_slice(), b"#![no_std]\n");

        let huge_file = root.join("huge.rs");
        let f = std::fs::File::create(&huge_file).expect("create huge probe");
        f.set_len(super::MAX_PROBE_SNIPPET_BYTES + 1).expect("set_len huge probe");
        drop(f);
        let err = super::read_file_bounded(&huge_file, alloc).expect_err("over-4MiB probe file must be refused");
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);

        // `cargo metadata` is refused honestly with exit 127 and recorded in `asked.refused`.
        let mut meta_log = Vec::new_in(alloc);
        let refused_meta = fact_shim::ask(
            "/run/bin/cargo",
            &["metadata", "--all-features", "--format-version", "1"],
            None,
            alloc,
        );
        assert_eq!((refused_meta.code, refused_meta.answered), (fact_shim::REFUSED_CODE, false));
        fact_shim::log_entry(&refused_meta, &mut meta_log);
        std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), meta_log.as_slice()).expect("write refused meta log");
        let asked_refused = reads(&run, None, alloc).expect("reads parses refused cargo metadata");
        assert_eq!(asked_refused.refused, ["cargo metadata --all-features --format-version 1"]);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn probe_rpc_server_answers_anyhow_probes_caches_in_cas_and_refuses_unknown() {
        use core::sync::atomic::{AtomicU32, Ordering};
        use core::time::Duration;
        use std::path::Path;
        use std::sync::Arc;

        use blaze_build_script::probe_check::{Cause, CheckerId, Checked, ProbeAnswer, ProbeChecker, Question};
        use blaze_own::Alloc;

        use super::{ProbeRpcServer, load_rpc_ready, reads_with_rpc, rpc_ask_rustc_probe};
        use crate::script_probes::{MemProbeStore, ScriptProbes};

        const HOST: &str = "aarch64-apple-darwin";
        const NIGHTLY: &[u8] = b"#![feature(error_generic_member_access)]\npub fn probe_nightly() {}\n";
        const REJECTED: &[u8] = b"pub fn probe_rejected() { let _: u32 = \"bad\"; }\n";
        const UNKNOWN: &[u8] = b"pub fn probe_unknown() {}\n";

        struct MockChecker {
            id: CheckerId,
            calls: AtomicU32,
        }

        impl ProbeChecker for MockChecker {
            fn id(&self) -> CheckerId {
                self.id
            }

            fn check<'a>(&self, question: &Question<'_, '_>, alloc: Alloc<'a>) -> ProbeAnswer<'a> {
                self.calls.fetch_add(1, Ordering::Relaxed);
                match question {
                    Question::Compile(c) => {
                        assert_eq!(c.target, HOST);
                        assert!(c.line.cfgs.iter().any(|cfg| *cfg == "anyhow_build_probe"));
                        if c.source == NIGHTLY {
                            ProbeAnswer::Checked(Checked { errors: 0, first: None, env_read: Vec::new_in(alloc) })
                        } else if c.source == REJECTED {
                            ProbeAnswer::Checked(Checked {
                                errors: 1,
                                first: Some(String::from_str_in("error[E0308]: mismatched types", alloc)),
                                env_read: Vec::new_in(alloc),
                            })
                        } else {
                            ProbeAnswer::Unknown(Cause::Incomplete {
                                item: String::from_str_in("probe_unknown", alloc),
                                why: String::from_str_in("planted unknown", alloc),
                            })
                        }
                    }
                    Question::Print(_) => ProbeAnswer::Printed(String::from_str_in("unix\n", alloc)),
                }
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let root = std::env::temp_dir().join(format!("blaze-nf-rpc-e2e-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("temp dir");
        let fake_shim = root.join("blaze-fact-shim");
        std::fs::write(&fake_shim, b"#!/bin/sh\n").expect("fake shim");
        let work = root.join("work");
        std::fs::create_dir_all(&work).expect("work");

        let run = prepare_with_probes(
            fake_shim.to_str().expect("utf8"),
            work.to_str().expect("utf8"),
            "anyhow-rpc",
            None,
            HOST,
            &Table::EMPTY,
            alloc,
        )
        .expect("prepare_with_probes");

        let checker = Arc::new(MockChecker { id: CheckerId(ContentId([0x33; 32])), calls: AtomicU32::new(0) });
        let store = Arc::new(MemProbeStore::default());
        let probes = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };

        let server = ProbeRpcServer::start(&run, HOST, probes, Duration::from_secs(30)).expect("start rpc server");
        let folder = Path::new(&run.folder);
        let ready = load_rpc_ready(folder).expect("load ready").expect("ready present");

        let anyhow_args = [
            "--cfg=anyhow_build_probe",
            "--edition=2018",
            "--crate-name=anyhow",
            "--crate-type=lib",
            "--cap-lints=allow",
            "--emit=dep-info,metadata",
            "--out-dir",
            "/tmp/out",
            "probe/nightly.rs",
            "--target",
            HOST,
        ];

        // 1. First anyhow probe -> accepted (exit 0, answered = true).
        let r1 = rpc_ask_rustc_probe(folder, &ready, &anyhow_args, NIGHTLY, alloc);
        assert_eq!((r1.code, r1.answered), (0, true), "stderr={}", r1.stderr.as_str());
        assert!(r1.subject.as_str().starts_with(fact_shim::RUSTC_PROBE_PREFIX));
        assert_eq!(checker.calls.load(Ordering::Relaxed), 1);
        assert_eq!(store.len(), 1);

        // 2. Identical anyhow probe -> hits CAS (0 extra checker calls!).
        let r2 = rpc_ask_rustc_probe(folder, &ready, &anyhow_args, NIGHTLY, alloc);
        assert_eq!((r2.code, r2.answered), (0, true));
        assert_eq!(r2.subject.as_str(), r1.subject.as_str());
        assert_eq!(checker.calls.load(Ordering::Relaxed), 1, "second identical probe must hit CAS");

        // 3. Compile-rejected probe -> exit 1, answered = true, diagnostic on stderr.
        let r3 = rpc_ask_rustc_probe(folder, &ready, &anyhow_args, REJECTED, alloc);
        assert_eq!((r3.code, r3.answered), (1, true));
        assert!(r3.stderr.as_str().contains("E0308"), "{}", r3.stderr.as_str());

        // 4. `--print cfg` probe -> exit 0, answered = true, stdout = "unix\n".
        let r4 = rpc_ask_rustc_probe(folder, &ready, &["--print", "cfg", "--target", HOST], b"", alloc);
        assert_eq!((r4.code, r4.answered, r4.stdout.as_str()), (0, true, "unix\n"));

        // 5. Log answered entries and verify `reads_with_rpc` admits cleanly.
        let mut log_bytes = Vec::new_in(alloc);
        for reply in [&r1, &r2, &r3, &r4] {
            fact_shim::log_entry(reply, &mut log_bytes);
        }
        std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), log_bytes.as_slice()).expect("write log");

        let report = server.finish().expect("finish rpc server");
        assert!(report.refused.is_empty(), "unexpected refusals: {:?}", report.refused);
        assert_eq!(report.answered.len(), 4);
        assert_eq!(report.answered.iter().map(|p| p.code).collect::<std::vec::Vec<_>>(), [0, 0, 1, 0]);
        assert_eq!(report.answered[0].key, report.answered[1].key);
        assert_eq!(report.answered[0].digest, report.answered[1].digest);

        let asked = reads_with_rpc(&run, None, Some(&report), alloc).expect("reads_with_rpc");
        assert!(asked.refused.is_empty());
        assert_eq!(asked.probes.len(), 4);
        assert_eq!(asked.reads.len(), 1);
        assert_eq!(asked.reads[0].subject, IMAGE_SUBJECT);
        assert!(asked.reads[0].digest.is_some());

        // 6. Control: Unknown probe refuses with exit 127 and produces refused + digest: None.
        let run2 = prepare_with_probes(
            fake_shim.to_str().expect("utf8"),
            work.to_str().expect("utf8"),
            "anyhow-rpc-unk",
            None,
            HOST,
            &Table::EMPTY,
            alloc,
        )
        .expect("prepare_with_probes unk");
        let probes2 = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };
        let server2 = ProbeRpcServer::start(&run2, HOST, probes2, Duration::from_secs(30)).expect("start server2");
        let folder2 = Path::new(&run2.folder);
        let ready2 = load_rpc_ready(folder2).expect("load ready2").expect("ready2");
        let r_unk = rpc_ask_rustc_probe(folder2, &ready2, &anyhow_args, UNKNOWN, alloc);
        assert_eq!((r_unk.code, r_unk.answered), (fact_shim::REFUSED_CODE, false));
        let report2 = server2.finish().expect("finish server2");
        assert_eq!(report2.refused.len(), 1);
        // Even with empty log file (tampered child), parent ledger still records refusal + digest: None!
        let asked2 = reads_with_rpc(&run2, None, Some(&report2), alloc).expect("reads_with_rpc unk");
        assert!(!asked2.refused.is_empty());
        assert!(asked2.reads.iter().any(|r| r.subject.starts_with("rustc\n--cfg=anyhow_build_probe") && r.digest.is_none()));

        let _ = std::fs::remove_dir_all(&root);
    }
}
