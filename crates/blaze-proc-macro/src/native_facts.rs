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
    io,
    os::{
        fd::AsRawFd as _,
        unix::fs::{FileTypeExt as _, OpenOptionsExt as _, PermissionsExt as _},
    },
};
use std::{
    fs::write as write_file,
    io::{Read as _, Write as _},
    path::Path,
    sync::Arc,
};

use blaze_build_script::{
    fact_shim::{
        self, BIN_DIR, LOG_DIR, LOG_FILE, PINS_FILE, PROBES_FILE, PROGRAMS,
        RUSTC_PROBE_PREFIX, SHIM_NAME,
    },
    guarded::{GuardedString, GuardedVec},
    probe::Table,
};
#[cfg(unix)]
use blaze_build_script::{
    fact_shim::{
        DOORBELL_QUIT, MAX_PROBE_RPCS, MAX_RPC_REQ_BYTES,
        ProbeRpcResponse, REFUSED_CODE, RPC_DIR, RPC_READY_FILE, RPC_REQ_FIFO, RPC_TOKEN_LEN, RpcDoorbell, RpcReady,
    },
};
#[cfg(unix)]
use blaze_core::wait::{Clock as _, Deadline, Monotonic, Waited, readable};
use blaze_fact_shim::{REPLY_V1, pkg_config};
#[cfg(unix)]
use blaze_fact_shim::{format_rustc_subject, make_fifo_path, open_fifo_rw_nonblock, reply_digest};
pub use blaze_fact_shim::{load_rpc_ready, rpc_ask_rustc_probe, shim_main};
use blaze_ids::ContentId;
use blaze_own::Alloc;
#[cfg(unix)]
use blaze_own::Heap;
#[cfg(unix)]
use blaze_sys::{
    Fd,
    posix::io::{OpenFlags, PollEvents, PollFd},
};

#[cfg(unix)]
const MAX_RPC_DOORBELL_BUF: usize = 64 * 1024;
// Even a two-byte log entry grows into an owned read and possibly a refusal.
const MAX_FACT_LOG_ENTRIES: usize = 65_536;
#[cfg(unix)]
const RPC_POLL_SLICE: Duration = Duration::from_millis(250);

#[cfg(unix)]
use crate::script_probes;
use crate::{
    guarded::{format_scratch, join_parts},
    fact_pins::{FactNow, fact_now},
    script_probes::ScriptProbes,
    script_sandbox::{Read, file_answer},
    spawn_route::FactPins,
};

/// Where the shim is placed under a command's native work folder.
pub const SHIM_IN_WORK: &str = "fact-shim";

/// Local script-read subject for the shim deployed beside blaze. The placement in the
/// command's work folder varies between runs and is never the identity of an input.
pub const IMAGE_SUBJECT: &str = "native-shim-image";

/// The entire read-only pins file the runner gives its shim. A native child can remove a
/// question from its writable log. This coarse witness covers such questions as well.
pub fn pins_digest(pins: Option<&FactPins>, alloc: Alloc<'_>) -> ContentId {
    let mut text = GuardedString::new_in(alloc);
    let borrowed = pins.map(FactPins::as_pins);
    fact_shim::encode_pins(borrowed.as_ref(), &mut text);
    file_answer(text.as_bytes())
}

/// The exact image copied for a run, or the image the command would deploy today.
pub fn image_digest(path: &Path) -> std::io::Result<ContentId> {
    Ok(file_answer(&crate::include_reads::read_artifact(path)?))
}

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
    /// An answered probe or pkg-config entry has malformed receipt fields.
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
            NativeFactsError::Receipt { path, subject } => write!(f, "{path}: malformed fact reply receipt {subject:?}"),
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
    let bytes = crate::include_reads::read_artifact(Path::new(from)).map_err(|e| NativeFactsError::NoShim { path: from.to_owned(), why: e.to_string() })?;
    let digest = file_answer(&bytes);
    let mut hex_place = [0u8; 2 * 32];
    let hex = blaze_hex::encode_array_str(&digest.0, &mut hex_place);
    let folder = format!("{work}/{SHIM_IN_WORK}/{hex}");
    let root = crate::include_reads::open_root(Path::new(work)).map_err(files(work))?;
    let shims = crate::include_reads::ensure_child(&root, SHIM_IN_WORK).map_err(files(&folder))?;
    let dir = crate::include_reads::ensure_child(&shims, hex).map_err(files(&folder))?;
    let path = format!("{folder}/{SHIM_NAME}");
    let current = match crate::include_reads::open_relative(&dir, SHIM_NAME).map_err(files(&path))? {
        Some(file) => {
            let metadata = file.metadata().map_err(files(&path))?;
            crate::include_reads::read_bytes(file, &metadata).map_err(files(&path))? == bytes
        }
        None => false,
    };
    if !current {
        crate::include_reads::stage_file(&dir, std::convert::identity, |temp| {
            temp.write_all(&bytes)?;
            #[cfg(unix)]
            temp.set_permissions(std::fs::Permissions::from_mode(0o755))?;
            Ok((Some(SHIM_NAME.to_owned()), ()))
        }).map_err(files(&path))?;
    }
    placed_shim(work, Some(hex))
}

/// The shim [`place_shim`] put under `work` (at its content-addressed `digest_hex`, or directly
/// under `fact-shim` when `None`), by its real path (Seatbelt grants resolved paths).
pub fn placed_shim(work: &str, digest_hex: Option<&str>) -> Result<std::string::String, NativeFactsError> {
    let mid = if digest_hex.is_some() { "/" } else { "" };
    let hex = digest_hex.unwrap_or("");
    let path = format!("{work}/{SHIM_IN_WORK}{mid}{hex}/{SHIM_NAME}");
    if digest_hex.is_some() && (hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit())) {
        return Err(NativeFactsError::NoShim { path, why: "invalid fact shim digest".to_owned() });
    }
    let failed = |e: std::io::Error| NativeFactsError::NoShim { path: path.clone(), why: e.to_string() };
    let real = std::fs::canonicalize(&path).map_err(failed)?;
    let root = std::fs::canonicalize(work).map_err(failed)?;
    if real != root.join(SHIM_IN_WORK).join(hex).join(SHIM_NAME) {
        return Err(NativeFactsError::NoShim { path, why: "redirected fact shim".to_owned() });
    }
    if digest_hex.is_some() && !blaze_hex::is_encoding(hex, &image_digest(&real).map_err(failed)?.0) {
        return Err(NativeFactsError::NoShim { path, why: "fact shim does not match its digest".to_owned() });
    }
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
    pub links: [std::string::String; PROGRAMS.len()],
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
    if key_hex.is_empty() || !key_hex.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_')) {
        return Err(NativeFactsError::Files { path: key_hex.to_owned(), why: "invalid fact run directory name".to_owned() });
    }
    let parent = with alloc = alloc { join_parts(&[work, "/facts"]) };
    std::fs::create_dir_all(parent.0.as_str()).map_err(files(parent.0.as_str()))?;
    // The child sees this folder on PATH. Keep it stable for a given run key, and hold the
    // lease until reads() has consumed the log. The lock file lies outside the child's grants.
    let lock = format_scratch(alloc, format_args!("{}/{key_hex}.lock", parent.0.as_str()));
    let lease = std::fs::OpenOptions::new().write(true).create(true).truncate(false).open(lock.0.as_str()).map_err(files(lock.0.as_str()))?;
    lease.try_lock().map_err(|error| NativeFactsError::Files { path: lock.0.as_str().to_owned(), why: error.to_string() })?;
    let name = format_scratch(alloc, format_args!("{}/{key_hex}", parent.0.as_str()));
    match std::fs::remove_dir_all(name.0.as_str()) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(files(name.0.as_str())(error)),
    }
    std::fs::create_dir(name.0.as_str()).map_err(files(name.0.as_str()))?;
    let real = std::fs::canonicalize(name.0.as_str()).map_err(files(name.0.as_str()))?;
    let folder = real.to_str().ok_or_else(|| NativeFactsError::Files { path: name.0.as_str().to_owned(), why: "not UTF-8".to_owned() })?.to_owned();
    let snapshot = format_scratch(alloc, format_args!("{folder}/{SHIM_NAME}"));
    // Copy before granting execute. Upgrading the deployed path, even in place, cannot
    // replace the image the run uses. The script may write only to log/ and OUT_DIR.
    let (image, meta) = crate::include_reads::open_artifact(Path::new(shim)).map_err(files(shim))?;
    let mut image = image.take(meta.len().saturating_add(1));
    let mut output = std::fs::File::create_new(snapshot.0.as_str()).map_err(files(snapshot.0.as_str()))?;
    std::io::copy(&mut image, &mut output).map_err(files(snapshot.0.as_str()))?;
    crate::include_reads::verify_unchanged(&image, &meta).map_err(files(shim))?;
    output.set_permissions(meta.permissions()).map_err(files(snapshot.0.as_str()))?;
    drop(output);
    // The deployed path can be modified between command setup and this run.
    let deployed = Path::new(shim);
    if let Some(folder) = deployed.parent() {
        if folder.parent().and_then(Path::file_name) == Some(std::ffi::OsStr::new(SHIM_IN_WORK)) {
            let digest = image_digest(Path::new(snapshot.0.as_str())).map_err(files(snapshot.0.as_str()))?;
            if !folder.file_name().and_then(|name| name.to_str()).map_or(false, |hex| blaze_hex::is_encoding(hex, &digest.0)) {
                return Err(NativeFactsError::NoShim { path: shim.to_owned(), why: "copied fact shim does not match its digest".to_owned() });
            }
        }
    }
    let bin = format!("{folder}/{BIN_DIR}");
    let log_dir = format!("{folder}/{LOG_DIR}");
    std::fs::create_dir_all(&bin).map_err(files(&bin))?;
    std::fs::create_dir_all(&log_dir).map_err(files(&log_dir))?;
    let log = format_scratch(alloc, format_args!("{log_dir}/{LOG_FILE}"));
    std::fs::File::create_new(log.0.as_str()).map_err(files(log.0.as_str()))?;
    let links = PROGRAMS.map(|program| format!("{bin}/{program}"));
    for link in &links {
        #[cfg(unix)]
        std::os::unix::fs::symlink(snapshot.0.as_str(), link).map_err(files(link))?;
        #[cfg(not(unix))]
        std::fs::hard_link(snapshot.0.as_str(), link).map_err(files(link))?;
    }
    let mut text = GuardedString::new_in(alloc);
    let borrowed = pins.map(FactPins::as_pins);
    fact_shim::encode_pins(borrowed.as_ref(), &mut text);
    let pins_path = format!("{folder}/{PINS_FILE}");
    write_file(&pins_path, text.as_bytes()).map_err(files(&pins_path))?;
    let mut probes_bytes = GuardedVec::new_in(alloc);
    fact_shim::encode_probes(host, table, &mut probes_bytes);
    let probes_path = with alloc = alloc { join_parts(&[folder.as_str(), "/", PROBES_FILE]) };
    write_file(probes_path.0.as_str(), probes_bytes.as_slice()).map_err(files(probes_path.0.as_str()))?;
    Ok(ShimRun { shim: snapshot.0.as_str().to_owned(), bin, log_dir, links, folder, _lease: Arc::new(lease) })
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
    for (dest, byte) in token.iter_mut().zip(digest.0) {
        *dest = byte;
    }
    token
}

// Both files are child-writable. Open nonblocking before checking the descriptor
// so a FIFO cannot strand the parent in open() or a subsequent join().
fn read_child_file(path: &str, cap: usize) -> std::io::Result<std::vec::Vec<u8>> {
    let (file, meta) = crate::include_reads::open_artifact(Path::new(path))?;
    if meta.len() > crate::wire_len(cap) {
        return Err(std::io::Error::from(std::io::ErrorKind::InvalidData));
    }
    crate::include_reads::read_bytes(file, &meta)
}

#[cfg(unix)]
fn write_rpc_response_and_wake(rpc_dir: &str, id: &str, resp: &ProbeRpcResponse<'_>, alloc: Alloc<'_>) -> Result<(), NativeFactsError> {
    let mut encoded = GuardedVec::new_in(alloc);
    let res_tmp = format!("{rpc_dir}/a-{id}.res.tmp");
    let res_path = format!("{rpc_dir}/a-{id}.res");
    fact_shim::encode_probe_rpc_response(resp, &mut encoded)
        .map_err(|error| NativeFactsError::Files { path: res_path.clone(), why: error.to_string() })?;
    let mut file = std::fs::File::create_new(&res_tmp).map_err(files(&res_tmp))?;
    file.write_all(encoded.as_slice()).map_err(files(&res_tmp))?;
    std::fs::rename(&res_tmp, &res_path).map_err(files(&res_path))?;
    let reply_fifo = format!("{rpc_dir}/r-{id}.fifo");
    let flags = core::ffi::c_int::try_from(OpenFlags::NONBLOCK.with(OpenFlags::NO_FOLLOW).bits())
        .map_err(|e| NativeFactsError::Files { path: reply_fifo.clone(), why: e.to_string() })?;
    let mut f = std::fs::OpenOptions::new().write(true).custom_flags(flags).open(&reply_fifo).map_err(files(&reply_fifo))?;
    if !f.metadata().map_err(files(&reply_fifo))?.file_type().is_fifo() {
        return Err(NativeFactsError::Files { path: reply_fifo, why: "expected a probe reply FIFO".to_owned() });
    }
    f.write_all(b"!").map_err(files(&reply_fifo))
}

#[cfg(unix)]
fn refuse_rpc(rpc_dir: &str, id: &str, stderr: &str, alloc: Alloc<'_>) -> Result<(), NativeFactsError> {
    let resp = ProbeRpcResponse {
        answered: false,
        code: REFUSED_CODE,
        probe_key: [0; 32],
        digest: [0; 32],
        stdout: b"",
        stderr: stderr.as_bytes(),
    };
    write_rpc_response_and_wake(rpc_dir, id, &resp, alloc)
}

#[cfg(unix)]
fn handle_one_probe_rpc(
    rpc_dir: &str,
    id: &str,
    expected_token: &[u8; RPC_TOKEN_LEN],
    host: &str,
    probes: &ScriptProbes,
    report: &mut ProbeRpcReport,
    refusal_alloc: Alloc<'_>,
) -> Result<(), NativeFactsError> {
    let Ok(frame) = blaze_mem::Frame::new(blaze_mem::Tag::Other) else {
        let err_msg = format!("{SHIM_NAME}: probe RPC failed: unable to reserve scratch frame\n");
        report.refused.push(ProbeRpcRefusal {
            subject: "rustc\n<probe-rpc>".to_owned(),
            why: "unable to reserve scratch frame".to_owned(),
        });
        return refuse_rpc(rpc_dir, id, &err_msg, refusal_alloc);
    };
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut refuse_request = |why: std::string::String| {
        let stderr = format!("{SHIM_NAME}: probe RPC refused (rule 3): {why}\n");
        report.refused.push(ProbeRpcRefusal { subject: "rustc\n<probe-rpc>".to_owned(), why });
        refuse_rpc(rpc_dir, id, &stderr, alloc)
    };
    let req_path = format!("{rpc_dir}/q-{id}.req");
    let read = read_child_file(&req_path, MAX_RPC_REQ_BYTES);
    let raw = match (read, std::fs::remove_file(&req_path)) {
        (Ok(bytes), Ok(())) => bytes,
        (Ok(_), Err(e)) => return refuse_request(format!("removing probe RPC request `{req_path}`: {e}")),
        (Err(e), Ok(())) => return refuse_request(format!("reading probe RPC request `{req_path}`: {e}")),
        (Err(read), Err(remove)) => return refuse_request(format!(
            "reading probe RPC request `{req_path}`: {read}; removing request: {remove}"
        )),
    };
    let req = match fact_shim::decode_probe_rpc_request(raw.as_slice(), alloc) {
        Ok(req) if &req.token == expected_token => req,
        Ok(_) => {
            return refuse_request("probe RPC authentication token mismatch".to_owned());
        }
        Err(e) => {
            return refuse_request(format!("decoding probe RPC request: {e}"));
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
            write_rpc_response_and_wake(rpc_dir, id, &resp, alloc)
        }
        Err(err) => {
            let subject = format_rustc_subject(req.args.as_slice());
            let why = err.to_string();
            let stderr = format!("{SHIM_NAME}: `{}` refused (rule 3): {why}\n", subject.replace('\n', " "));
            report.refused.push(ProbeRpcRefusal { subject, why });
            refuse_rpc(rpc_dir, id, &stderr, alloc)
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
        let timeout_ms = u64::try_from(deadline.as_millis().max(1)).map_err(|e| NativeFactsError::Files {
            path: req_fifo_path.clone(),
            why: format!("probe RPC timeout {deadline:?} exceeds the wire format: {e}"),
        })?;
        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_thread = Arc::clone(&shutdown);
        let host_owned = host.to_owned();
        let rpc_dir_thread = rpc_dir.clone();
        let server_budget = deadline.saturating_add(Duration::from_secs(5));

        let heap = Heap::process();
        let handle = std::thread::Builder::new()
            .name("blaze-probe-rpc".to_owned())
            .spawn(move || -> Result<ProbeRpcReport, NativeFactsError> {
                let clock = Monotonic::new();
                let abs_deadline = Deadline::after(clock.now(), server_budget);
                let check_deadline = || {
                    if abs_deadline.passed(clock.now()) {
                        return Err(NativeFactsError::Files {
                            path: rpc_dir_thread.clone(), why: "probe RPC deadline exceeded".to_owned(),
                        });
                    }
                    Ok(())
                };
                let mut report = ProbeRpcReport::default();
                let mut pending = GuardedVec::new_in(heap.alloc());
                let mut read_buf = [0u8; 4096];
                let mut req_file = req_read;
                let mut handled = 0usize;

                'outer: loop {
                    check_deadline()?;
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
                        Err(error) => return Err(NativeFactsError::Files { path: rpc_dir_thread.clone(), why: error.to_string() }),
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
                                let chunk = read_buf.get(..n).ok_or_else(|| NativeFactsError::Files {
                                    path: rpc_dir_thread.clone(), why: "invalid probe FIFO read length".to_owned(),
                                })?;
                                pending.extend_from_slice(chunk);
                            }
                            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                            Err(e) if e.kind() == io::ErrorKind::Interrupted => check_deadline()?,
                            Err(error) => return Err(files(&rpc_dir_thread)(error)),
                        }
                    }
                    let mut remaining = pending.as_slice();
                    loop {
                        match fact_shim::decode_rpc_doorbell(remaining) {
                            Ok(None) => break,
                            Ok(Some((RpcDoorbell::Quit, consumed))) => {
                                if !shutdown_thread.load(Ordering::Acquire) || consumed != remaining.len() {
                                    return Err(NativeFactsError::Files { path: rpc_dir_thread.clone(), why: "unexpected probe shutdown frame".to_owned() });
                                }
                                pending.clear();
                                break 'outer;
                            }
                            Ok(Some((RpcDoorbell::Probe { token: msg_token, id }, consumed))) => {
                                check_deadline()?;
                                remaining = remaining.get(consumed..).ok_or_else(|| NativeFactsError::Files {
                                    path: rpc_dir_thread.clone(), why: "invalid probe doorbell length".to_owned(),
                                })?;
                                if msg_token != token {
                                    report.refused.push(ProbeRpcRefusal {
                                        subject: "rustc\n<probe-rpc>".to_owned(),
                                        why: "probe RPC doorbell token mismatch".to_owned(),
                                    });
                                    break 'outer;
                                }
                                handled = handled.saturating_add(1);
                                if handled > MAX_PROBE_RPCS {
                                    let why = format!("probe RPC request cap ({MAX_PROBE_RPCS}) exceeded (rule 18)");
                                    let stderr = format!("{SHIM_NAME}: probe RPC refused: {why}\n");
                                    report.refused.push(ProbeRpcRefusal {
                                        subject: "rustc\n<probe-rpc>".to_owned(),
                                        why,
                                    });
                                    refuse_rpc(&rpc_dir_thread, id, &stderr, heap.alloc())?;
                                    break 'outer;
                                }
                                handle_one_probe_rpc(
                                    &rpc_dir_thread,
                                    id,
                                    &token,
                                    &host_owned,
                                    &probes,
                                    &mut report,
                                    heap.alloc(),
                                )?;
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
                    let keep = remaining.len();
                    let consumed = pending.len() - keep;
                    pending.copy_within(consumed.., 0);
                    pending.truncate(keep);
                    if shutdown_thread.load(Ordering::Acquire) {
                        break 'outer;
                    }
                }
                if !pending.is_empty() && report.refused.is_empty() {
                    return Err(NativeFactsError::Files { path: rpc_dir_thread, why: "truncated probe doorbell".to_owned() });
                }
                Ok(report)
            })
            .map_err(files(&req_fifo_path))?;

        // Own the join handle before the first fallible publication step.
        let server = ProbeRpcServer { req_fifo_path, req_wake, shutdown, handle: Some(handle) };
        // Publish `rpc/ready` ONLY after `req.fifo` is open `O_RDWR` and the server thread is running.
        let mut ready_bytes = GuardedVec::new_in(heap.alloc());
        fact_shim::encode_rpc_ready(&RpcReady { token, timeout_ms }, &mut ready_bytes);
        let ready_tmp = format!("{rpc_dir}/{RPC_READY_FILE}.tmp");
        let ready_path = format!("{rpc_dir}/{RPC_READY_FILE}");
        write_file(&ready_tmp, ready_bytes.as_slice()).map_err(files(&ready_tmp))?;
        std::fs::set_permissions(&ready_tmp, std::fs::Permissions::from_mode(0o600)).map_err(files(&ready_tmp))?;
        std::fs::rename(&ready_tmp, &ready_path).map_err(files(&ready_path))?;

        Ok(server)
    }

    fn stop_and_join(&mut self) -> Result<ProbeRpcReport, NativeFactsError> {
        let Some(handle) = self.handle.take() else {
            return Ok(ProbeRpcReport::default());
        };
        self.shutdown.store(true, Ordering::Release);
        // A full nonblocking FIFO is already readable. Even after a failed wake,
        // join the server, which also observes shutdown on its next poll slice.
        let wake = match self.req_wake.write_all(&[DOORBELL_QUIT]) {
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => Ok(()),
            result => result,
        };
        let joined = match handle.join() {
            Ok(res) => res,
            Err(_) => Err(NativeFactsError::Files {
                path: self.req_fifo_path.clone(),
                why: "probe RPC server thread panicked".to_owned(),
            }),
        };
        match (wake, joined) {
            (Ok(()), result) => result,
            (Err(wake), Ok(_)) => Err(files(&self.req_fifo_path)(wake)),
            (Err(wake), Err(server)) => Err(NativeFactsError::Files {
                path: self.req_fifo_path.clone(),
                why: format!("probe shutdown wake failed: {wake}; server failed: {server}"),
            }),
        }
    }

    /// Signals the server thread to stop, joins it, and returns its authoritative probe ledger.
    pub fn finish(mut self) -> Result<ProbeRpcReport, NativeFactsError> {
        self.stop_and_join()
    }
}

#[cfg(unix)]
impl Drop for ProbeRpcServer {
    fn drop(&mut self) {
        if let Err(error) = self.stop_and_join() {
            if writeln!(io::stderr(), "probe RPC teardown failed: {error}").is_err() {
                // Drop cannot return a second error if stderr has also closed.
                return;
            }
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

fn receipt(text: &str) -> Option<(&str, ContentId)> {
    let (hex, subject) = text.split_once('\n')?;
    if !pkg_config(subject) {
        return None;
    }
    match blaze_hex::decode_lower_array::<32>(hex.as_bytes()) {
        Ok(digest) => Some((subject, ContentId(digest))),
        Err(_) => None,
    }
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
    let log = read_child_file(&path, fact_shim::MAX_RPC_REQ_BYTES).map_err(files(&path))?;
    if log.iter().filter(|&&byte| byte == 0).nth(MAX_FACT_LOG_ENTRIES).is_some() {
        return Err(NativeFactsError::Files { path, why: format!("fact log exceeds {MAX_FACT_LOG_ENTRIES} entries") });
    }
    let entries = fact_shim::log_entries(&log, alloc).map_err(|error| NativeFactsError::Log { path: path.clone(), error })?;
    let mut asked = Asked::default();
    let mut saw_image = false;
    for &(answered, logged) in entries.iter() {
        if let Some(fields) = logged.strip_prefix(RUSTC_PROBE_PREFIX) {
            // Pinned probes write a key alone. RPC and --print replies append
            // one digest. The parent report remains authoritative for RPC.
            let (key, digest) = match fields.split_once('\n') {
                Some((key, digest)) => (key, Some(digest)),
                None => (fields, None),
            };
            if !answered || blaze_hex::decode_lower_array::<32>(key.as_bytes()).is_err()
                || digest.is_some_and(|hex| blaze_hex::decode_lower_array::<32>(hex.as_bytes()).is_err())
            {
                return Err(NativeFactsError::Receipt { path, subject: logged.to_owned() });
            }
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

#[cfg(test)]
mod rustc_probe_tests {
    use crate::TestValue as _;
    use super::{IMAGE_SUBJECT, LOG_FILE, PROBES_FILE, prepare_with_probes, reads};
    use blaze_build_script::{
        fact_shim::{self, Reply},
        guarded::{GuardedString, GuardedVec},
        probe::{Row, Table},
    };
    use blaze_ids::ContentId;

    #[cfg(unix)]
    #[test]
    fn placed_shim_rejects_mutation_and_redirection() {
        let root = std::env::temp_dir().join(format!("blaze-fact-image-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).required("work");
        let root = root.canonicalize().required("real work");
        let source = root.join("shim");
        std::fs::write(&source, b"abc").required("image");
        let work = root.to_str().required("utf8");
        let from = source.to_str().required("utf8");
        let outside = root.join("outside");
        std::fs::create_dir(&outside).required("decoy");
        let linked = root.join(super::SHIM_IN_WORK);
        std::os::unix::fs::symlink(&outside, &linked).required("redirected folder");
        assert!(super::place_shim(work, from).is_err());
        std::fs::remove_dir(&outside).required("no digest folder created through the link");
        std::fs::remove_file(linked).required("remove redirection");
        let path = super::place_shim(work, from).required("publish");
        let digest = format!("{}", blaze_hex::Hex(&super::file_answer(b"abc").0));
        std::fs::write(&path, b"xyz").required("mutate");
        assert!(super::placed_shim(work, Some(&digest)).is_err());
        std::fs::remove_file(&path).required("remove");
        std::os::unix::fs::symlink(&source, &path).required("link");
        assert!(super::place_shim(work, from).is_err());
        std::fs::remove_dir_all(root).required("cleanup");
    }

    #[test]
    fn prepare_with_probes_writes_table_and_reads_accepts_rustc_probe_entries() {
        let alloc = blaze_own::testing::heap().alloc();
        let root = std::env::temp_dir().join(format!("blaze-nf-probes-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).required("temp dir");
        let fake_shim = root.join("blaze-fact-shim");
        std::fs::write(&fake_shim, b"#!/bin/sh\n").required("fake shim");
        let work = root.join("work");
        std::fs::create_dir_all(&work).required("work");

        let rows = [Row { key: ContentId([0xab; 32]), accepted: true }];
        let table = Table { rows: &rows };
        let run = prepare_with_probes(
            fake_shim.to_str().required("utf8"),
            work.to_str().required("utf8"),
            "k1",
            None,
            "aarch64-unknown-linux-gnu",
            &table,
            alloc,
        )
        .required("prepare_with_probes");

        let encoded = std::fs::read(format!("{}/{PROBES_FILE}", run.folder)).required("read probes");
        let (host, decoded) = with alloc = alloc { fact_shim::decode_probes(&encoded).required("decode probes") };
        assert_eq!(host, "aarch64-unknown-linux-gnu");
        assert_eq!(decoded.len(), 1);
        assert_eq!(decoded[0].key, ContentId([0xab; 32]));
        assert!(decoded[0].accepted);

        // Append an answered `rustc-probe\n...` log entry and verify `reads` records the shim
        // image witness without failing `NotAFact`.
        let mut entry = GuardedVec::new_in(alloc);
        let reply = Reply {
            code: 0,
            stdout: GuardedString::new_in(alloc),
            stderr: GuardedString::new_in(alloc),
            answered: true,
            subject: GuardedString::from_str_in(&format!("rustc-probe\n{:x}", rows[0].key), alloc),
        };
        fact_shim::log_entry(&reply, &mut entry);
        std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), entry.as_slice()).required("write log");

        let asked = reads(&run, None, alloc).required("reads accepts rustc-probe");
        assert!(asked.refused.is_empty());
        assert_eq!(asked.reads.len(), 1);
        assert_eq!(asked.reads[0].subject, IMAGE_SUBJECT);
        assert!(asked.reads[0].digest.is_some());

        let key = rows[0].key;
        let log = format!("{}/{LOG_FILE}", run.log_dir);
        std::fs::write(&log, format!("arustc-probe\n{key:x}\n{key:x}\0")).required("write complete receipt");
        reads(&run, None, alloc).required("key and digest");
        for fields in [format!("{key:x}\n"), format!("{key:x}\n{key:x}\nextra"), "ab".to_owned()] {
            std::fs::write(&log, format!("arustc-probe\n{fields}\0")).required("write malformed receipt");
            assert!(matches!(reads(&run, None, alloc), Err(super::NativeFactsError::Receipt { .. })));
        }

        // File-backed `rustc` probe snippets enforce the exact same 4 MiB bound as stdin probes.
        let ok_file = root.join("probe.rs");
        std::fs::write(&ok_file, b"#![no_std]\n").required("write ok probe");
        let ok_bytes = blaze_fact_shim::read_file_bounded(&ok_file, alloc).required("small probe file allowed");
        assert_eq!(ok_bytes.as_slice(), b"#![no_std]\n");

        let huge_file = root.join("huge.rs");
        let f = std::fs::File::create(&huge_file).required("create huge probe");
        f.set_len(blaze_fact_shim::MAX_PROBE_SNIPPET_BYTES + 1).required("set_len huge probe");
        drop(f);
        let err = blaze_fact_shim::read_file_bounded(&huge_file, alloc).expect_err("over-4MiB probe file must be refused");
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);

        // `cargo metadata` is refused honestly with exit 127 and recorded in `asked.refused`.
        let mut meta_log = GuardedVec::new_in(alloc);
        let refused_meta = fact_shim::ask(
            "/run/bin/cargo",
            &["metadata", "--all-features", "--format-version", "1"],
            None,
            alloc,
        );
        assert_eq!((refused_meta.code, refused_meta.answered), (fact_shim::REFUSED_CODE, false));
        fact_shim::log_entry(&refused_meta, &mut meta_log);
        std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), meta_log.as_slice()).required("write refused meta log");
        let asked_refused = reads(&run, None, alloc).required("reads parses refused cargo metadata");
        assert_eq!(asked_refused.refused, ["cargo metadata --all-features --format-version 1"]);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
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
                            ProbeAnswer::Checked(Checked { errors: 0, first: None, env_read: GuardedVec::new_in(alloc) })
                        } else if c.source == REJECTED {
                            ProbeAnswer::Checked(Checked {
                                errors: 1,
                                first: Some(GuardedString::from_str_in("error[E0308]: mismatched types", alloc)),
                                env_read: GuardedVec::new_in(alloc),
                            })
                        } else {
                            ProbeAnswer::Unknown(Cause::Incomplete {
                                item: GuardedString::from_str_in("probe_unknown", alloc),
                                why: GuardedString::from_str_in("planted unknown", alloc),
                            })
                        }
                    }
                    Question::Print(_) => ProbeAnswer::Printed(GuardedString::from_str_in("unix\n", alloc)),
                }
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let root = std::env::temp_dir().join(format!("blaze-nf-rpc-e2e-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).required("temp dir");
        let fake_shim = root.join("blaze-fact-shim");
        std::fs::write(&fake_shim, b"#!/bin/sh\n").required("fake shim");
        let work = root.join("work");
        std::fs::create_dir_all(&work).required("work");

        let run = prepare_with_probes(
            fake_shim.to_str().required("utf8"),
            work.to_str().required("utf8"),
            "anyhow-rpc",
            None,
            HOST,
            &Table::EMPTY,
            alloc,
        )
        .required("prepare_with_probes");

        let checker = Arc::new(MockChecker { id: CheckerId(ContentId([0x33; 32])), calls: AtomicU32::new(0) });
        let store = Arc::new(MemProbeStore::default());
        let probes = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };

        let server = ProbeRpcServer::start(&run, HOST, probes, Duration::from_secs(30)).required("start rpc server");
        let folder = Path::new(&run.folder);
        let ready = load_rpc_ready(folder).required("load ready").required("ready present");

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
        let mut log_bytes = GuardedVec::new_in(alloc);
        for reply in [&r1, &r2, &r3, &r4] {
            fact_shim::log_entry(reply, &mut log_bytes);
        }
        std::fs::write(format!("{}/{LOG_FILE}", run.log_dir), log_bytes.as_slice()).required("write log");

        let report = server.finish().required("finish rpc server");
        assert!(report.refused.is_empty(), "unexpected refusals: {:?}", report.refused);
        assert_eq!(report.answered.len(), 4);
        assert_eq!(report.answered.iter().map(|p| p.code).collect::<std::vec::Vec<_>>(), [0, 0, 1, 0]);
        assert_eq!(report.answered[0].key, report.answered[1].key);
        assert_eq!(report.answered[0].digest, report.answered[1].digest);

        let asked = reads_with_rpc(&run, None, Some(&report), alloc).required("reads_with_rpc");
        assert!(asked.refused.is_empty());
        assert_eq!(asked.probes.len(), 4);
        assert_eq!(asked.reads.len(), 1);
        assert_eq!(asked.reads[0].subject, IMAGE_SUBJECT);
        assert!(asked.reads[0].digest.is_some());

        // 6. Control: Unknown probe refuses with exit 127 and produces refused + digest: None.
        let run2 = prepare_with_probes(
            fake_shim.to_str().required("utf8"),
            work.to_str().required("utf8"),
            "anyhow-rpc-unk",
            None,
            HOST,
            &Table::EMPTY,
            alloc,
        )
        .required("prepare_with_probes unk");
        let probes2 = ScriptProbes {
            checker: Arc::clone(&checker) as _,
            records: Arc::clone(&store) as _,
        };
        let server2 = ProbeRpcServer::start(&run2, HOST, probes2, Duration::from_secs(30)).required("start server2");
        let folder2 = Path::new(&run2.folder);
        let ready2 = load_rpc_ready(folder2).required("load ready2").required("ready2");
        let r_unk = rpc_ask_rustc_probe(folder2, &ready2, &anyhow_args, UNKNOWN, alloc);
        assert_eq!((r_unk.code, r_unk.answered), (fact_shim::REFUSED_CODE, false));
        let report2 = server2.finish().required("finish server2");
        assert_eq!(report2.refused.len(), 1);
        // Even with empty log file (tampered child), parent ledger still records refusal + digest: None!
        let asked2 = reads_with_rpc(&run2, None, Some(&report2), alloc).required("reads_with_rpc unk");
        assert!(!asked2.refused.is_empty());
        assert!(asked2.reads.iter().any(|r| r.subject.starts_with("rustc\n--cfg=anyhow_build_probe") && r.digest.is_none()));

        let _ = std::fs::remove_dir_all(&root);
    }
}
