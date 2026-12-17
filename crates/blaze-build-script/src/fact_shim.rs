//! D112 interim: the multi-call fact shim, the one seam by which a NATIVE build script's
//! machine probes (`sw_vers -productVersion`, `pkg-config --libs ..`) are answered from the
//! command's fact pins, as the wasm path answers them ([`crate::facts`]). Main's ruling for
//! brief N7 (2026-11-16): a probe is answered from the pins, never by granting the machine's
//! own tool; a question not in the table is refused by name; exec interposition under Seatbelt
//! is not wanted.
//!
//! The native runner (blaze-proc-macro `native_facts`) makes, per run, a folder holding
//! `bin/<program>` for each of [`PROGRAMS`] (links to the one shim binary, first on the
//! script's `PATH`), the [`PINS_FILE`] it writes from the command's pins ([`encode_pins`]),
//! and a writable `log/` where the shim appends each question ([`log_entry`]). The shim
//! (`blaze-fact-shim` crate, re-exported in blaze-proc-macro's `native_facts::shim_main`)
//! dispatches on its `argv[0]`, answers ONLY
//! from that pins file, and exits [`REFUSED_CODE`] naming the program and its arguments on
//! standard error for anything else: it never falls through to the machine's tool. The runner
//! reads the log back ([`log_entries`]) and files each question as one of the run's READS
//! (its subject [`crate::facts::subject`]'s form, its digest worked out again by blaze from
//! the pins), so the record's validity covers exactly the facts the script asked.
//!
//! The list of programs is the facts table's own: the programs [`crate::facts::question`]
//! answers a form of, but the C compilers (a native script runs the pinned clang by its
//! absolute path; a compiler name on `PATH` would shadow nothing the runner sets). `uname` and
//! `xcrun` have no row in the facts table today, so they are not linked: a script spawning
//! them gets the sandbox's refusal as before. A row added to facts.rs is linked by adding its
//! program here (the test below holds every name to a form `question` answers).
//!
//! INTERIM (D112): the shim exists only while native scripts run outside the deterministic
//! sandbox; every record of a native run stays local (marked `host-tool` or not, never offered
//! to a shared cache). Sans-IO: the binary and the runner do the IO.
#![blaze::sans_io]

use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_own::blaze_int::{Cast, Narrowed, idx, len32};
use crate::guarded::{GuardedString, GuardedVec};

use crate::{
    facts::{self, Pins},
    probe::{self, Row, Table},
    probe_ask::{self, Ask, Verdict},
};

/// The programs the shim answers as, by `argv[0]`'s last component. Sorted.
pub const PROGRAMS: [&str; 5] = ["cargo", "pkg-config", "pkgconf", "rustc", "sw_vers"];

/// The shim binary's file name.
pub const SHIM_NAME: &str = "blaze-fact-shim";

/// The variable naming the run's facts folder (the runner sets it in the script's
/// environment; children inherit it).
pub const FOLDER_VAR: &str = "BLAZE_FACT_SHIM_RUN";

/// Under the run's facts folder: the links, the pins file, the probe table file, the log folder,
/// the log, and the bounded parent↔shim probe RPC channel folder (`rpc/`).
pub const BIN_DIR: &str = "bin";
pub const PINS_FILE: &str = "pins";
pub const PROBES_FILE: &str = "probes";
pub const LOG_DIR: &str = "log";
pub const LOG_FILE: &str = "asked";
pub const RPC_DIR: &str = "rpc";
pub const RPC_REQ_FIFO: &str = "req.fifo";
pub const RPC_READY_FILE: &str = "ready";

/// Per-run authentication token length for the parent↔shim probe RPC channel.
pub const RPC_TOKEN_LEN: usize = 16;

/// Doorbell message kind tags written atomically (`<< PIPE_BUF`) to `rpc/req.fifo`.
pub const DOORBELL_PROBE: u8 = b'P';
pub const DOORBELL_QUIT: u8 = b'Q';

/// Explicit bounds for parent↔shim probe RPC messages (Rule 18).
pub const MAX_RPC_REQ_BYTES: usize = 8 * 1024 * 1024;
pub const MAX_RPC_RES_BYTES: usize = 2 * 1024 * 1024;
pub const MAX_RPC_ARGS: usize = 1024;
pub const MAX_RPC_ENV: usize = 256;
pub const MAX_RPC_ID_LEN: usize = 48;
pub const MAX_PROBE_RPCS: usize = 512;

/// Logged subject prefix for an answered `rustc` try-compile probe (keyed by the command's
/// `Table::id()` + `ProbeChecker::id()` in `KeyInputs::answers`, identical to the Wasm runner).
pub const RUSTC_PROBE_PREFIX: &str = "rustc-probe\n";

/// The exit code of a refused question (a shell's "command not found", so a script that
/// checks the code sees no answer).
pub const REFUSED_CODE: i32 = 127;

const PINS_HEAD: &str = "blaze fact pins 1\n";
const NO_PINS: &str = "blaze fact pins none\n";
const FIELDS: [&str; 3] = ["clang_version_text", "macos_product_version", "macos_build_version"];

/// Why the pins file, probe RPC frame, or log cannot be read: each names the part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShimError {
    Utf8 { field: &'static str, at: usize, source: core::str::Utf8Error },
    Length { field: &'static str, source: Narrowed },
    PinsLengthOverflow { field: &'static str },
    /// The pins file does not start with either head.
    PinsHead,
    /// A field of the pins file is missing, out of order, or its length is wrong.
    PinsField { field: &'static str },
    /// Bytes after the last field.
    PinsTrailing,
    /// The probe table file (`probes`) is malformed.
    Probes,
    /// The probe RPC readiness/config file (`rpc/ready`) is malformed.
    RpcReady,
    /// A probe RPC doorbell frame on `rpc/req.fifo` is malformed or has an invalid request id.
    RpcDoorbell,
    /// A probe RPC request file is malformed or exceeds bounds.
    RpcRequest,
    /// A probe RPC response file is malformed or exceeds bounds.
    RpcResponse,
    /// A log entry with no kind byte, no NUL end, or a subject not UTF-8.
    LogEntry { at: usize },
}

impl core::fmt::Display for ShimError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ShimError::Utf8 { field, at, source } => write!(f, "fact shim {field} at byte {at}: {source}"),
            ShimError::Length { field, source } => write!(f, "fact shim {field} length: {source}"),
            ShimError::PinsLengthOverflow { field } => write!(f, "fact shim pin `{field}` length exceeds usize"),
            ShimError::PinsHead => write!(f, "the fact shim's {PINS_FILE} file has no `blaze fact pins` head (D112)"),
            ShimError::PinsField { field } => write!(f, "the fact shim's {PINS_FILE} file: field `{field}` is missing or malformed (D112)"),
            ShimError::PinsTrailing => write!(f, "the fact shim's {PINS_FILE} file has bytes after its last field (D112)"),
            ShimError::Probes => f.write_str("the fact shim's probes file is malformed (D112)"),
            ShimError::RpcReady => f.write_str("the fact shim's rpc/ready file is malformed"),
            ShimError::RpcDoorbell => f.write_str("a probe RPC doorbell frame is malformed"),
            ShimError::RpcRequest => f.write_str("a probe RPC request frame is malformed or exceeds bounds"),
            ShimError::RpcResponse => f.write_str("a probe RPC response frame is malformed or exceeds bounds"),
            ShimError::LogEntry { at } => write!(f, "the fact shim's {LOG_DIR}/{LOG_FILE}: entry at byte {at} is malformed (D112)"),
        }
    }
}

const PROBES_HEAD: &[u8] = b"blaze fact probes 1\n";

fn probe_host(host: &str, count: usize) -> bool {
    // native_facts::prepare uses ("", Table::EMPTY) for a run without probes.
    (host.is_empty() && count == 0) || facts::valid_target(host)
}

/// Encodes `host` and `table` (the sorted keyed `rustc` probe table from `ScriptSetup`) for
/// `blaze-fact-shim` to answer `autocfg` and try-compile probes without host `rustc` (Rule 1).
pub fn encode_probes(host: &str, table: &Table<'_>, out: &mut GuardedVec<'_, u8>) {
    out.extend_from_slice(PROBES_HEAD);
    // The infallible writer's invalid frame is the header alone. The decoder
    // must reject it, never accept a truncated table or a second host line.
    let Ok(count) = u32::try_from(table.rows.len()) else { return };
    if !probe_host(host, table.rows.len()) {
        return;
    }
    out.extend_from_slice(host.as_bytes());
    out.push(b'\n');
    out.extend_from_slice(&count.to_le_bytes());
    for row in table.rows {
        out.extend_from_slice(&row.key.0);
        out.push(u8::from(row.accepted));
    }
}

/// Decodes a `probes` file written by [`encode_probes`].
pub fn decode_probes<'b, 'a>(bytes: &'b [u8]) -> Result<(&'b str, GuardedVec<'a, Row>), ShimError> using alloc: Alloc<'a> {
    let rest = bytes.strip_prefix(PROBES_HEAD).ok_or(ShimError::Probes)?;
    let nl = rest.iter().position(|&b| b == b'\n').ok_or(ShimError::Probes)?;
    let host_bytes = rest.get(..nl).ok_or(ShimError::Probes)?;
    let host = core::str::from_utf8(host_bytes)
        .map_err(|source| ShimError::Utf8 { field: "probe host", at: PROBES_HEAD.len(), source })?;
    let mut body = rest.get(nl + 1..).ok_or(ShimError::Probes)?;
    let count = read_u32(&mut body, ShimError::Probes)?;
    let expected = count.checked_mul(33).ok_or(ShimError::Probes)?;
    if body.len() != expected || !probe_host(host, count) {
        return Err(ShimError::Probes);
    }
    let mut rows: GuardedVec<'a, Row> = GuardedVec::with_capacity(count);
    for mut chunk in body.chunks_exact(33) {
        let key = read_array(&mut chunk, ShimError::Probes)?;
        let accepted = match chunk.first().copied() {
            Some(0) => false,
            Some(1) => true,
            Some(_) | None => return Err(ShimError::Probes),
        };
        let key = ContentId(key);
        // Table::answer binary-searches these rows. Identical repeated pins
        // are harmless, but a conflicting answer must never depend on position.
        if rows.last().is_some_and(|prev| prev.key > key || (prev.key == key && prev.accepted != accepted)) {
            return Err(ShimError::Probes);
        }
        rows.push(Row { key, accepted });
    }
    Ok((host, rows))
}

/// Checks whether a classified `rustc` try-compile invocation is strictly an exit-status-only
/// compiler-capability probe (`autocfg`, `rustix`, `proc-macro2`, `thiserror`, `anyhow`, `eyre`):
/// - `--crate-type` is explicitly `lib` or `rlib` (never `bin`, `cdylib`, `dylib`, `staticlib`,
///   `proc-macro`, or default `bin`),
/// - `--emit` is strictly within `{dep-info, llvm-ir, metadata}` (never `link`, `obj`, `asm`,
///   `llvm-bc`, `mir`, or default `link`),
/// - `-o` is absent or `/dev/null` (never a named output file or `-` stdout),
/// - `--out-dir` is permitted for these metadata/dep-info/llvm-ir probes (`autocfg`, `anyhow`,
///   `thiserror`, `proc-macro2`, and `eyre` all pass `--out-dir <OUT_DIR>` and inspect only exit
///   status, matching `probe_check::DROPPED`),
/// - no `--emit` item specifies a per-kind output path other than `/dev/null`,
/// - `--test` is not requested.
/// Returns `Some(reason)` when the invocation asks for a real artifact the shim does not
/// materialize so it is refused loudly with [`REFUSED_CODE`] instead of returning exit 0 without
/// creating output files (Rule 3).
fn compile_output_refusal(args: &[&str], compile: &probe_ask::Compile<'_, '_>) -> Option<&'static str> {
    if compile.test {
        return Some("`--test` builds a test executable the fact shim does not materialize");
    }
    if compile.crate_types.is_empty()
        || !compile.crate_types.iter().all(|ty| matches!(*ty, "lib" | "rlib"))
    {
        return Some("only exit-status-only `--crate-type=lib|rlib` probes are answered; artifact crate types are not materialized");
    }
    // Allowed emit mask: `dep-info` (bit 1), `llvm-ir` (bit 4), `metadata` (bit 5).
    const ALLOWED_PROBE_EMITS: u8 = (1 << 1) | (1 << 4) | (1 << 5);
    if compile.emits.0 == 0 || (compile.emits.0 & !ALLOWED_PROBE_EMITS) != 0 {
        return Some("only `--emit` within `{dep-info,llvm-ir,metadata}` is answered; linked/object/asm/mir artifacts are not materialized");
    }
    if compile.out.is_some_and(|out| out != "/dev/null") {
        return Some("`-o <path>` requests a named output artifact the fact shim does not materialize");
    }
    let mut i = 0;
    while i < args.len() {
        let Some(&arg) = args.get(i) else { break };
        let emit_val = if let Some(val) = arg.strip_prefix("--emit=") {
            Some(val)
        } else if arg == "--emit" {
            i += 1;
            args.get(i).copied()
        } else {
            None
        };
        if let Some(val) = emit_val {
            for item in val.split(',') {
                if item.split_once('=').is_some_and(|(_, path)| path != "/dev/null") {
                    return Some("`--emit=<kind>=<path>` requests a named output artifact the fact shim does not materialize");
                }
            }
        }
        i += 1;
    }
    None
}

fn refuse_rustc_probe<'a>(args: &[&str], why_parts: &[&str], alloc: Alloc<'a>) -> Reply<'a> {
    let mut subject = GuardedString::from_str_in("rustc", alloc);
    let mut stderr = GuardedString::from_str_in(SHIM_NAME, alloc);
    stderr.push_str(": `rustc");
    for arg in args {
        subject.push('\n');
        subject.push_str(arg);
        stderr.push(' ');
        stderr.push_str(arg);
    }
    stderr.push_str("` refused (D112 interim, rule 3): ");
    for part in why_parts {
        stderr.push_str(part);
    }
    stderr.push('\n');
    Reply { code: REFUSED_CODE, stdout: GuardedString::new_in(alloc), stderr, answered: false, subject }
}

/// Answers a `rustc` probe (`autocfg` / try-compile / version) using the exact same keyed probe
/// machinery ([`probe_ask::classify`] + [`probe_ask::answer`]) as the Wasm runner (Rule 1, Rule 30).
/// Refuses artifact-producing compiles, unknown flags, `--print`, and unanswered probes loudly
/// with [`REFUSED_CODE`] (Rule 3).
pub fn ask_rustc_probe<'a>(
    args: &[&str],
    snippet: &[u8],
    host: &str,
    table: &Table<'_>,
    alloc: Alloc<'a>,
) -> Reply<'a> {
    match probe_ask::classify(args, alloc) {
        Err(refused) => {
            let mut at = GuardedString::new_in(alloc);
            decimal(refused.at, &mut at);
            refuse_rustc_probe(args, &["argument ", at.as_str(), ": ", refused.why.words()], alloc)
        }
        Ok(Ask::Version { verbose }) => {
            let subject = with alloc = alloc { facts::subject(&facts::Fact::RustcVersion { verbose }) };
            let stdout = probe::version(verbose, host, alloc);
            Reply { code: 0, stdout, stderr: GuardedString::new_in(alloc), answered: true, subject }
        }
        Ok(Ask::Print { what: "target-features", target }) => {
            let eff = target.unwrap_or(host);
            match (with alloc = alloc { probe::target_features(eff) }) {
                Some(stdout) => {
                    let subject = with alloc = alloc { facts::subject(&facts::Fact::RustcPrintTargetFeatures { target }) };
                    Reply { code: 0, stdout, stderr: GuardedString::new_in(alloc), answered: true, subject }
                }
                None => refuse_rustc_probe(args, &["`--print target-features` for `", eff, "` is not in the pinned feature table"], alloc),
            }
        }
        Ok(Ask::Print { what, .. }) => {
            refuse_rustc_probe(args, &["`--print ", what, "` is not answered by the keyed probe table"], alloc)
        }
        Ok(Ask::Compile(compile)) => {
            if let Some(why) = compile_output_refusal(args, &compile) {
                return refuse_rustc_probe(args, &[why], alloc);
            }
            let answered = probe_ask::answer(&compile, host, snippet, table);
            let mut hex = [0; 64];
            let key_hex = blaze_hex::encode_array_str(&answered.key.0, &mut hex);
            match answered.verdict {
                Verdict::Accepted(_) => Reply {
                    code: 0,
                    stdout: GuardedString::new_in(alloc),
                    stderr: GuardedString::new_in(alloc),
                    answered: true,
                    subject: probe_subject(key_hex, alloc),
                },
                Verdict::Rejected(rejection) => Reply {
                    code: 1,
                    stdout: GuardedString::new_in(alloc),
                    stderr: rejection.stderr(&compile, snippet, alloc),
                    answered: true,
                    subject: probe_subject(key_hex, alloc),
                },
                Verdict::Unanswered(open) => refuse_rustc_probe(
                    args,
                    &[
                        "try-compile probe ",
                        key_hex,
                        " for `",
                        answered.target,
                        "` is not answered by the pinned probe table (",
                        open.words(),
                        ")",
                    ],
                    alloc,
                ),
            }
        }
    }
}

fn probe_subject<'a>(key_hex: &str, alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut out = GuardedString::with_capacity_in(RUSTC_PROBE_PREFIX.len() + key_hex.len(), alloc);
    out.push_str(RUSTC_PROBE_PREFIX);
    out.push_str(key_hex);
    out
}

/// The pins file's text: [`NO_PINS`] when the command has none (each question is then refused
/// by name), else the head and each field as `<name> <byte length>\n<value>\n`.
pub fn encode_pins(pins: Option<&Pins<'_>>, out: &mut GuardedString<'_>) {
    let Some(pins) = pins else {
        out.push_str(NO_PINS);
        return;
    };
    out.push_str(PINS_HEAD);
    let values = [pins.clang_version_text, pins.macos_product_version, pins.macos_build_version];
    for (name, value) in FIELDS.iter().zip(values) {
        out.push_str(name);
        out.push(' ');
        decimal(value.len(), out);
        out.push('\n');
        out.push_str(value);
        out.push('\n');
    }
}

fn decimal(n: usize, out: &mut GuardedString<'_>) {
    let mut place = 1;
    while place <= n / 10 {
        place *= 10;
    }
    while place != 0 {
        // The remainder is a single decimal digit.
        out.push(char::from(b'0' + Cast::<usize, u8>::truncate(n / place % 10)));
        place /= 10;
    }
}

/// The pins a pins file holds; `None` for the no-pins file.
pub fn decode_pins(text: &str) -> Result<Option<Pins<'_>>, ShimError> {
    if text == NO_PINS {
        return Ok(None);
    }
    let mut rest = text.strip_prefix(PINS_HEAD).ok_or(ShimError::PinsHead)?;
    let mut values: [&str; 3] = [""; 3];
    for (slot, field) in values.iter_mut().zip(FIELDS) {
        let bad = ShimError::PinsField { field };
        let (line, after) = rest.split_once('\n').ok_or(bad)?;
        let (name, len) = line.split_once(' ').ok_or(bad)?;
        if name != field {
            return Err(bad);
        }
        let len = len.parse::<usize>().map_err(|error| {
            if error.kind() == &core::num::IntErrorKind::PosOverflow {
                ShimError::PinsLengthOverflow { field }
            } else {
                bad
            }
        })?;
        *slot = after.get(..len).ok_or(bad)?;
        rest = after.get(len..).and_then(|r| r.strip_prefix('\n')).ok_or(bad)?;
    }
    if !rest.is_empty() {
        return Err(ShimError::PinsTrailing);
    }
    let [clang_version_text, macos_product_version, macos_build_version] = values;
    Ok(Some(Pins { clang_version_text, macos_product_version, macos_build_version }))
}

/// What the shim prints and exits with for one question, and the log's subject.
#[derive(Debug, PartialEq, Eq)]
pub struct Reply<'a> {
    pub code: i32,
    pub stdout: GuardedString<'a>,
    pub stderr: GuardedString<'a>,
    /// Whether it was answered from the pins (else refused with [`REFUSED_CODE`]).
    pub answered: bool,
    /// The question in [`facts::subject`]'s form (a form `question` does not read: the
    /// program's name, then one argument per line).
    pub subject: GuardedString<'a>,
}

/// The program's name as the shim dispatches on it: `argv[0]`'s last component.
pub fn program_name(argv0: &str) -> &str {
    argv0.rsplit('/').next().unwrap_or(argv0)
}

/// The shim's answer to `argv0 args..` from `pins` (the run's pins file, decoded).
pub fn ask<'a>(argv0: &str, args: &[&str], pins: Option<&Pins<'_>>, alloc: Alloc<'a>) -> Reply<'a> {
    let name = program_name(argv0);
    let question = if PROGRAMS.contains(&name) { facts::question(name, args) } else { None };
    let subject = match &question {
        Some(fact) => with alloc = alloc { facts::subject(fact) },
        None => {
            let mut s = GuardedString::from_str_in(name, alloc);
            for arg in args {
                s.push('\n');
                s.push_str(arg);
            }
            s
        }
    };
    let refuse = |why: core::fmt::Arguments<'_>, subject| -> Reply<'a> {
        use core::fmt::Write;
        let mut stderr = GuardedString::from_str_in(SHIM_NAME, alloc);
        stderr.push_str(": `");
        stderr.push_str(name);
        for arg in args {
            stderr.push(' ');
            stderr.push_str(arg);
        }
        stderr.push_str("` refused (D112 interim, rule 3): ");
        if stderr.write_fmt(why).is_err() {
            stderr.push_str(" [could not format refusal]");
        }
        stderr.push('\n');
        Reply { code: REFUSED_CODE, stdout: GuardedString::new_in(alloc), stderr, answered: false, subject }
    };
    let Some(fact) = question else {
        if !PROGRAMS.contains(&name) {
            return refuse(format_args!("`{name}` is not a program the fact shim answers (fact_shim::PROGRAMS)"), subject);
        }
        if name == "cargo" && args.first().copied() == Some("metadata") {
            let mut stderr = GuardedString::from_str_in(SHIM_NAME, alloc);
            stderr.push_str(": `cargo");
            for arg in args {
                stderr.push(' ');
                stderr.push_str(arg);
            }
            stderr.push_str("` refused (D112 interim, rule 3): `cargo metadata` is not supported yet by ");
            stderr.push_str(SHIM_NAME);
            stderr.push('\n');
            return Reply { code: REFUSED_CODE, stdout: GuardedString::new_in(alloc), stderr, answered: false, subject };
        }
        return refuse(format_args!("not a question the pinned facts table answers (blaze_build_script::facts)"), subject);
    };
    let Some(pins) = pins else {
        return refuse(format_args!("no pinned fact: the command gave no fact pins (brief P)"), subject);
    };
    match facts::answer(&fact, pins, alloc) {
        Ok(answer) => Reply { code: answer.code, stdout: answer.stdout, stderr: answer.stderr, answered: true, subject },
        Err(refused) => refuse(format_args!("{refused}"), subject),
    }
}

/// One log entry: `a` (answered) or `r` (refused), the subject, a NUL (an argument holds none).
pub fn log_entry(reply: &Reply<'_>, out: &mut GuardedVec<'_, u8>) {
    out.push(if reply.answered { b'a' } else { b'r' });
    out.extend_from_slice(reply.subject.as_bytes());
    out.push(0);
}

/// The log's entries in the order written: (answered, subject).
pub fn log_entries<'l, 'a>(log: &'l [u8], alloc: Alloc<'a>) -> Result<GuardedVec<'a, (bool, &'l str)>, ShimError> {
    let mut out = GuardedVec::new_in(alloc);
    let mut rest = log;
    while let Some((&tag, body)) = rest.split_first() {
        let bad = ShimError::LogEntry { at: log.len() - rest.len() };
        let answered = match tag {
            b'a' => true,
            b'r' => false,
            _ => return Err(bad),
        };
        let end = body.iter().position(|b| *b == 0).ok_or(bad)?;
        let subject = core::str::from_utf8(body.get(..end).ok_or(bad)?)
            .map_err(|source| ShimError::Utf8 { field: "log subject", at: log.len() - body.len(), source })?;
        out.push((answered, subject));
        rest = body.get(end + 1..).ok_or(bad)?;
    }
    Ok(out)
}

const RPC_READY_HEAD: &[u8] = b"blaze probe rpc ready 1\n";
const RPC_REQ_MAGIC: &[u8] = b"BLZP_REQ1";
const RPC_RES_MAGIC: &[u8] = b"BLZP_RES1";

/// Parent-written RPC readiness config in `<facts.folder>/rpc/ready`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RpcReady {
    pub token: [u8; RPC_TOKEN_LEN],
    pub timeout_ms: u64,
}

/// Encodes [`RpcReady`] into `out`.
pub fn encode_rpc_ready(ready: &RpcReady, out: &mut GuardedVec<'_, u8>) {
    out.extend_from_slice(RPC_READY_HEAD);
    out.extend_from_slice(&ready.token);
    out.extend_from_slice(&ready.timeout_ms.to_le_bytes());
}

/// Decodes [`RpcReady`] written by [`encode_rpc_ready`].
pub fn decode_rpc_ready(bytes: &[u8]) -> Result<RpcReady, ShimError> {
    let mut rest = bytes.strip_prefix(RPC_READY_HEAD).ok_or(ShimError::RpcReady)?;
    if rest.len() != RPC_TOKEN_LEN + 8 {
        return Err(ShimError::RpcReady);
    }
    let token = read_array(&mut rest, ShimError::RpcReady)?;
    let timeout_ms = u64::from_le_bytes(read_array(&mut rest, ShimError::RpcReady)?);
    if timeout_ms == 0 {
        return Err(ShimError::RpcReady);
    }
    Ok(RpcReady { token, timeout_ms })
}

/// Whether `id` is a safe single-component ASCII request identifier (no `/`, no `.`, bounded len).
pub fn valid_rpc_id(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= MAX_RPC_ID_LEN
        && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}

/// One doorbell frame sent atomically (`<< PIPE_BUF`) over `rpc/req.fifo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RpcDoorbell<'b> {
    Probe { token: [u8; RPC_TOKEN_LEN], id: &'b str },
    Quit,
}

/// Encodes a probe doorbell message (`<= 67` bytes, strictly below POSIX 512-byte `PIPE_BUF`).
pub fn encode_rpc_doorbell(token: &[u8; RPC_TOKEN_LEN], id: &str, out: &mut GuardedVec<'_, u8>) -> Result<(), ShimError> {
    if !valid_rpc_id(id) {
        return Err(ShimError::RpcDoorbell);
    }
    let id_len = Cast::<usize, u8>::narrow(id.len()).map_err(|source| ShimError::Length { field: "doorbell id", source })?;
    out.push(DOORBELL_PROBE);
    out.extend_from_slice(token);
    out.push(id_len);
    out.extend_from_slice(id.as_bytes());
    out.push(b'\n');
    Ok(())
}

/// Decodes the next complete doorbell message from the prefix of `buf`, returning
/// `Ok(Some((msg, consumed)))`, `Ok(None)` when more bytes are needed, or `Err(ShimError::RpcDoorbell)`.
pub fn decode_rpc_doorbell(buf: &[u8]) -> Result<Option<(RpcDoorbell<'_>, usize)>, ShimError> {
    let Some(&kind) = buf.first() else {
        return Ok(None);
    };
    if kind == DOORBELL_QUIT {
        return Ok(Some((RpcDoorbell::Quit, 1)));
    }
    if kind != DOORBELL_PROBE {
        return Err(ShimError::RpcDoorbell);
    }
    let header_len = 1 + RPC_TOKEN_LEN + 1;
    if buf.len() < header_len {
        return Ok(None);
    }
    let id_len = usize::from(*buf.get(1 + RPC_TOKEN_LEN).ok_or(ShimError::RpcDoorbell)?);
    if id_len == 0 || id_len > MAX_RPC_ID_LEN {
        return Err(ShimError::RpcDoorbell);
    }
    let total = header_len + id_len + 1;
    if buf.len() < total {
        return Ok(None);
    }
    if buf.get(total - 1) != Some(&b'\n') {
        return Err(ShimError::RpcDoorbell);
    }
    let mut frame = buf.get(1..).ok_or(ShimError::RpcDoorbell)?;
    let token = read_array(&mut frame, ShimError::RpcDoorbell)?;
    let id_bytes = buf.get(header_len..header_len + id_len).ok_or(ShimError::RpcDoorbell)?;
    let id = core::str::from_utf8(id_bytes).map_err(|source| ShimError::Utf8 { field: "doorbell id", at: header_len, source })?;
    if !valid_rpc_id(id) {
        return Err(ShimError::RpcDoorbell);
    }
    Ok(Some((RpcDoorbell::Probe { token, id }, total)))
}

/// Decoded probe RPC request sent by `blaze-fact-shim` to the parent `ProbeRpcServer`.
#[derive(Debug, PartialEq, Eq)]
pub struct ProbeRpcRequest<'a, 'b> {
    pub token: [u8; RPC_TOKEN_LEN],
    pub stdout_read: bool,
    pub args: GuardedVec<'a, &'b str>,
    pub env: GuardedVec<'a, (&'b str, &'b str)>,
    pub snippet: &'b [u8],
}

fn push_bytes_u32(bytes: &[u8], out: &mut GuardedVec<'_, u8>) -> Result<(), ShimError> {
    let len = len32(bytes.len()).map_err(|source| ShimError::Length { field: "request payload", source })?;
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(bytes);
    Ok(())
}

fn read_array<const N: usize>(cur: &mut &[u8], err: ShimError) -> Result<[u8; N], ShimError> {
    let mut bytes = [0; N];
    bytes.copy_from_slice(cur.get(..N).ok_or(err)?);
    *cur = cur.get(N..).ok_or(err)?;
    Ok(bytes)
}

fn read_u32(cur: &mut &[u8], err: ShimError) -> Result<usize, ShimError> {
    Ok(idx(u32::from_le_bytes(read_array(cur, err)?)))
}

fn read_bytes_u32<'b>(cur: &mut &'b [u8], err: ShimError) -> Result<&'b [u8], ShimError> {
    let len = read_u32(cur, err)?;
    let bytes = cur.get(..len).ok_or(err)?;
    *cur = cur.get(len..).ok_or(err)?;
    Ok(bytes)
}

fn read_str_u32<'b>(cur: &mut &'b [u8], total: usize, field: &'static str) -> Result<&'b str, ShimError> {
    let bytes = read_bytes_u32(cur, ShimError::RpcRequest)?;
    let at = total - cur.len() - bytes.len();
    core::str::from_utf8(bytes).map_err(|source| ShimError::Utf8 { field, at, source })
}

/// Encodes a probe RPC request into `out`.
pub fn encode_probe_rpc_request(
    token: &[u8; RPC_TOKEN_LEN],
    stdout_read: bool,
    args: &[&str],
    env: &[(&str, &str)],
    snippet: &[u8],
    out: &mut GuardedVec<'_, u8>,
) -> Result<(), ShimError> {
    if args.len() > MAX_RPC_ARGS || env.len() > MAX_RPC_ENV {
        return Err(ShimError::RpcRequest);
    }
    // Bound all fields before writing anything, including the two counts and
    // each length prefix. The frame cap also bounds each field to u32.
    let mut size = RPC_REQ_MAGIC.len() + RPC_TOKEN_LEN + 1 + 4 + 4;
    for len in args.iter().map(|arg| arg.len())
        .chain(env.iter().flat_map(|(k, v)| [k.len(), v.len()]))
        .chain(core::iter::once(snippet.len()))
    {
        size = size.checked_add(4).and_then(|n| n.checked_add(len)).ok_or(ShimError::RpcRequest)?;
        if size > MAX_RPC_REQ_BYTES {
            return Err(ShimError::RpcRequest);
        }
    }
    out.extend_from_slice(RPC_REQ_MAGIC);
    out.extend_from_slice(token);
    out.push(u8::from(stdout_read));
    let argc = len32(args.len()).map_err(|source| ShimError::Length { field: "arguments", source })?;
    out.extend_from_slice(&argc.to_le_bytes());
    for arg in args {
        push_bytes_u32(arg.as_bytes(), out)?;
    }
    let envc = len32(env.len()).map_err(|source| ShimError::Length { field: "environment", source })?;
    out.extend_from_slice(&envc.to_le_bytes());
    for (k, v) in env {
        push_bytes_u32(k.as_bytes(), out)?;
        push_bytes_u32(v.as_bytes(), out)?;
    }
    push_bytes_u32(snippet, out)
}

/// Decodes a probe RPC request written by [`encode_probe_rpc_request`].
pub fn decode_probe_rpc_request<'a, 'b>(
    bytes: &'b [u8],
    alloc: Alloc<'a>,
) -> Result<ProbeRpcRequest<'a, 'b>, ShimError> {
    if bytes.len() > MAX_RPC_REQ_BYTES {
        return Err(ShimError::RpcRequest);
    }
    let mut cur = bytes.strip_prefix(RPC_REQ_MAGIC).ok_or(ShimError::RpcRequest)?;
    let token = read_array(&mut cur, ShimError::RpcRequest)?;
    let stdout_read = match cur.first().copied() {
        Some(0) => false,
        Some(1) => true,
        Some(_) | None => return Err(ShimError::RpcRequest),
    };
    cur = cur.get(1..).ok_or(ShimError::RpcRequest)?;
    let argc = read_u32(&mut cur, ShimError::RpcRequest)?;
    if argc > MAX_RPC_ARGS || argc > cur.len().saturating_sub(8) / 4 {
        return Err(ShimError::RpcRequest);
    }
    let mut args = GuardedVec::with_capacity_in(argc, alloc);
    for _ in 0..argc {
        args.push(read_str_u32(&mut cur, bytes.len(), "argument")?);
    }
    let envc = read_u32(&mut cur, ShimError::RpcRequest)?;
    if envc > MAX_RPC_ENV || envc > cur.len().saturating_sub(4) / 8 {
        return Err(ShimError::RpcRequest);
    }
    let mut env = GuardedVec::with_capacity_in(envc, alloc);
    for _ in 0..envc {
        let k = read_str_u32(&mut cur, bytes.len(), "environment key")?;
        let v = read_str_u32(&mut cur, bytes.len(), "environment value")?;
        env.push((k, v));
    }
    let snippet = read_bytes_u32(&mut cur, ShimError::RpcRequest)?;
    if !cur.is_empty() {
        return Err(ShimError::RpcRequest);
    }
    Ok(ProbeRpcRequest { token, stdout_read, args, env, snippet })
}

/// Probe RPC response returned by the parent `ProbeRpcServer` to `blaze-fact-shim`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeRpcResponse<'b> {
    pub answered: bool,
    pub code: i32,
    pub probe_key: [u8; 32],
    pub digest: [u8; 32],
    pub stdout: &'b [u8],
    pub stderr: &'b [u8],
}

/// Encodes a [`ProbeRpcResponse`] into `out`.
pub fn encode_probe_rpc_response(resp: &ProbeRpcResponse<'_>, out: &mut GuardedVec<'_, u8>) -> Result<(), ShimError> {
    let header = RPC_RES_MAGIC.len() + 1 + 4 + resp.probe_key.len() + resp.digest.len() + 4 + 4;
    let size = header.checked_add(resp.stdout.len())
        .and_then(|n| n.checked_add(resp.stderr.len())).ok_or(ShimError::RpcResponse)?;
    if size > MAX_RPC_RES_BYTES {
        return Err(ShimError::RpcResponse);
    }
    let out_len = len32(resp.stdout.len()).map_err(|source| ShimError::Length { field: "stdout", source })?;
    let err_len = len32(resp.stderr.len()).map_err(|source| ShimError::Length { field: "stderr", source })?;
    out.extend_from_slice(RPC_RES_MAGIC);
    out.push(u8::from(resp.answered));
    out.extend_from_slice(&resp.code.to_le_bytes());
    out.extend_from_slice(&resp.probe_key);
    out.extend_from_slice(&resp.digest);
    out.extend_from_slice(&out_len.to_le_bytes());
    out.extend_from_slice(resp.stdout);
    out.extend_from_slice(&err_len.to_le_bytes());
    out.extend_from_slice(resp.stderr);
    Ok(())
}

/// Decodes a [`ProbeRpcResponse`] written by [`encode_probe_rpc_response`].
pub fn decode_probe_rpc_response(bytes: &[u8]) -> Result<ProbeRpcResponse<'_>, ShimError> {
    if bytes.len() > MAX_RPC_RES_BYTES {
        return Err(ShimError::RpcResponse);
    }
    let mut cur = bytes.strip_prefix(RPC_RES_MAGIC).ok_or(ShimError::RpcResponse)?;
    let answered = match cur.first().copied() {
        Some(0) => false,
        Some(1) => true,
        Some(_) | None => return Err(ShimError::RpcResponse),
    };
    cur = cur.get(1..).ok_or(ShimError::RpcResponse)?;
    let code = i32::from_le_bytes(read_array(&mut cur, ShimError::RpcResponse)?);
    let probe_key = read_array(&mut cur, ShimError::RpcResponse)?;
    let digest = read_array(&mut cur, ShimError::RpcResponse)?;
    let stdout = read_bytes_u32(&mut cur, ShimError::RpcResponse)?;
    let stderr = read_bytes_u32(&mut cur, ShimError::RpcResponse)?;
    if !cur.is_empty() {
        return Err(ShimError::RpcResponse);
    }
    Ok(ProbeRpcResponse { answered, code, probe_key, digest, stdout, stderr })
}

#[cfg(test)]
mod tests {
    use crate::tests::Required;
    use crate::guarded::{GuardedString, GuardedVec};

    use super::{PROGRAMS, REFUSED_CODE, ShimError, ask, decode_pins, encode_pins, log_entries, log_entry};
    use crate::facts::{Pins, question};

    const PINS: Pins<'static> = Pins { clang_version_text: "clang version 23.1.4\nTarget: arm64-apple-darwin\n", macos_product_version: "27.0.1", macos_build_version: "26A434" };

    /// The pins file round-trips (the clang text holds newlines), the no-pins file reads as
    /// none, and a damaged file is refused naming its field. Prints "pins file: round trip".
    #[test]
    fn the_pins_file_round_trips() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut text = GuardedString::new_in(alloc);
        encode_pins(Some(&PINS), &mut text);
        assert_eq!(decode_pins(text.as_str()), Ok(Some(PINS)));
        let mut none = GuardedString::new_in(alloc);
        encode_pins(None, &mut none);
        assert_eq!(decode_pins(none.as_str()), Ok(None));
        let cut = &text.as_str()[..text.len() - 3];
        assert_eq!(decode_pins(cut), Err(ShimError::PinsField { field: "macos_build_version" }));
        println!("pins file: round trip");
    }

    /// N7: `sw_vers -productVersion` answers the pinned version; with no pins it is refused
    /// with 127 naming the program and its argument; a form the table lacks is refused by name;
    /// the log keeps both kinds with their subjects. Prints "fact shim: sw_vers answered 27.0.1;
    /// no pins: 127 by name".
    #[test]
    fn sw_vers_is_answered_from_the_pins_and_refused_without_them() {
        let alloc = blaze_own::testing::heap().alloc();
        let reply = ask("/run/bin/sw_vers", &["-productVersion"], Some(&PINS), alloc);
        assert_eq!((reply.code, reply.stdout.as_str(), reply.answered), (0, "27.0.1\n", true));
        assert_eq!(reply.subject.as_str(), "sw_vers\n-productVersion");
        let refused = ask("sw_vers", &["-productVersion"], None, alloc);
        assert_eq!((refused.code, refused.answered, refused.stdout.as_str()), (REFUSED_CODE, false, ""));
        assert!(refused.stderr.as_str().contains("`sw_vers -productVersion` refused"), "{}", refused.stderr.as_str());
        let odd = ask("sw_vers", &["-productVersion", "-buildVersion"], Some(&PINS), alloc);
        assert_eq!(odd.code, REFUSED_CODE);
        let uname = ask("uname", &["-r"], Some(&PINS), alloc);
        assert!(uname.stderr.as_str().contains("not a program the fact shim answers"), "{}", uname.stderr.as_str());

        let mut log = GuardedVec::new_in(alloc);
        log_entry(&reply, &mut log);
        log_entry(&refused, &mut log);
        let entries = log_entries(&log, alloc).required("a whole log");
        assert_eq!(&*entries, &[(true, "sw_vers\n-productVersion"), (false, "sw_vers\n-productVersion")]);
        assert_eq!(log_entries(b"xsw_vers\0", alloc).err(), Some(ShimError::LogEntry { at: 0 }));
        assert!(matches!(
            log_entries(b"aok\0rbad\xff\0", alloc).err(),
            Some(ShimError::Utf8 { field: "log subject", at: 5, source }) if source.valid_up_to() == 3
        ));
        println!("fact shim: sw_vers answered 27.0.1; no pins: 127 by name");
    }

    /// The shim's programs are the facts table's own: each is read as a question by
    /// `facts::question` in some form, and no C compiler is among them. Prints "shim programs:
    /// cargo pkg-config pkgconf rustc sw_vers".
    #[test]
    fn every_shim_program_is_a_facts_row() {
        assert!(PROGRAMS.windows(2).all(|w| w[0] <= w[1]));
        for program in PROGRAMS {
            let asked = question(program, &["--version"]).or(question(program, &["-productVersion"]));
            assert!(asked.is_some(), "{program}: no form of it is a pinned fact");
        }
        for compiler in ["cc", "clang", "gcc"] {
            assert!(!PROGRAMS.contains(&compiler));
        }
        println!("shim programs: {}", PROGRAMS.join(" "));
    }

    /// Rule 1 (`no-rustc`): `blaze-fact-shim` answers `rustc -V` / `--version` / `-vV` and
    /// `cargo -V` / `--version` strictly from the pinned toolchain constants (never host `rustc`),
    /// and refuses try-compiles or unknown invocations with exit 127 naming them.
    #[test]
    fn rustc_and_cargo_version_probes_are_answered_and_compiles_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let linux_pins = Pins {
            clang_version_text: "clang version 23.1.4\nTarget: aarch64-unknown-linux-gnu\nThread model: posix\nInstalledDir: /usr/bin\n",
            macos_product_version: "",
            macos_build_version: "",
        };

        // Short `rustc -V` and `rustc --version` match `probe::version(false, ...)`.
        let expected_short = crate::probe::version(false, "", alloc);
        for args in [&["-V"][..], &["--version"][..]] {
            let reply = ask("/run/bin/rustc", args, Some(&linux_pins), alloc);
            assert_eq!((reply.code, reply.answered, reply.stderr.as_str()), (0, true, ""), "{args:?}");
            assert_eq!(reply.stdout.as_str(), expected_short.as_str(), "{args:?}");
            assert_eq!(reply.subject.as_str(), "rustc\n--version");
        }

        // Verbose `rustc -vV` and `--version --verbose` include the host triple from the pins.
        let expected_linux_v = crate::probe::version(true, "aarch64-unknown-linux-gnu", alloc);
        for args in [&["-vV"][..], &["--version", "--verbose"][..]] {
            let reply = ask("rustc", args, Some(&linux_pins), alloc);
            assert_eq!((reply.code, reply.answered, reply.stderr.as_str()), (0, true, ""), "{args:?}");
            assert_eq!(reply.stdout.as_str(), expected_linux_v.as_str(), "{args:?}");
            assert_eq!(reply.subject.as_str(), "rustc\n--version\n--verbose");
        }
        let mac_v = ask("rustc", &["-vV"], Some(&PINS), alloc);
        assert_eq!(mac_v.code, 0);
        assert!(mac_v.stdout.as_str().contains("host: aarch64-apple-darwin\n"), "{}", mac_v.stdout.as_str());

        // Verbose `rustc -vV` with pins lacking a `Target:` line is refused loudly (Rule 75, no ambient #[cfg]).
        let no_host_pins = Pins { clang_version_text: "clang version 23.1.4\n", macos_product_version: "", macos_build_version: "" };
        let missing_host = ask("rustc", &["-vV"], Some(&no_host_pins), alloc);
        assert_eq!((missing_host.code, missing_host.answered), (REFUSED_CODE, false));
        assert!(missing_host.stderr.as_str().contains("Target:"), "{}", missing_host.stderr.as_str());

        // `cargo -V`, `--version`, and `version` match `probe::cargo_version`.
        let expected_cargo = crate::probe::cargo_version(alloc);
        for args in [&["-V"][..], &["--version"][..], &["version"][..]] {
            let reply = ask("/run/bin/cargo", args, Some(&linux_pins), alloc);
            assert_eq!((reply.code, reply.answered, reply.stderr.as_str()), (0, true, ""), "{args:?}");
            assert_eq!(reply.stdout.as_str(), expected_cargo.as_str(), "{args:?}");
            assert_eq!(reply.subject.as_str(), "cargo\n--version");
        }

        // Try-compile and unknown invocations MUST be refused with exit 127 naming them.
        let compile = ask("rustc", &["--crate-type", "lib", "foo.rs"], Some(&linux_pins), alloc);
        assert_eq!((compile.code, compile.answered, compile.stdout.as_str()), (REFUSED_CODE, false, ""));
        assert!(
            compile.stderr.as_str().contains("`rustc --crate-type lib foo.rs` refused"),
            "{}",
            compile.stderr.as_str()
        );
        let stdin_compile = ask("rustc", &["--crate-type=rlib", "-"], Some(&linux_pins), alloc);
        assert_eq!((stdin_compile.code, stdin_compile.answered), (REFUSED_CODE, false));
        let print_cfg = ask("rustc", &["--print", "cfg"], Some(&linux_pins), alloc);
        assert_eq!((print_cfg.code, print_cfg.answered), (REFUSED_CODE, false));
        let cargo_build = ask("cargo", &["build"], Some(&linux_pins), alloc);
        assert_eq!((cargo_build.code, cargo_build.answered), (REFUSED_CODE, false));
        assert!(cargo_build.stderr.as_str().contains("`cargo build` refused"), "{}", cargo_build.stderr.as_str());
    }

    /// `encode_probes`/`decode_probes` round-trip and `ask_rustc_probe` answers `autocfg`-style
    /// try-compiles via `probe_ask::classify` + `probe_ask::answer` (zero host `rustc`, Rule 1).
    #[test]
    fn rustc_probe_table_round_trip_and_autocfg_answers() {
        const HOST: &str = "aarch64-unknown-linux-gnu";
        let alloc = blaze_own::testing::heap().alloc();

        let mut rows = with alloc = alloc { crate::probe::pinned_rows(HOST, crate::pinned::TEMPO) };
        let ships = with alloc = alloc { crate::probe_ask::ships_rows(HOST, ["core", "std"]) };
        rows.extend_from_slice(ships.as_slice());
        rows.sort_unstable_by_key(|row| row.key);
        let table = crate::probe::Table { rows: rows.as_slice() };

        // Round-trip probe table encoding/decoding (and reject truncated/corrupt payloads).
        let mut encoded = GuardedVec::new_in(alloc);
        super::encode_probes(HOST, &table, &mut encoded);
        let (decoded_host, decoded_rows) = (with alloc = alloc { super::decode_probes(encoded.as_slice()) }).required("decode probes");
        assert_eq!(decoded_host, HOST);
        assert_eq!(decoded_rows.len(), table.rows.len());
        assert_eq!((with alloc = alloc { super::decode_probes(&encoded.as_slice()[..encoded.len() - 1]) }).err(), Some(ShimError::Probes));

        let decoded_table = crate::probe::Table { rows: decoded_rows.as_slice() };

        // 1. autocfg empty `#![no_std]` probe -> decided Accepted (exit 0) with `rustc-probe\n` subject.
        let autocfg_empty = super::ask_rustc_probe(
            &["--crate-type=lib", "--emit=llvm-ir", "--crate-name=probe0", "-"],
            b"#![no_std]\n",
            HOST,
            &decoded_table,
            alloc,
        );
        assert_eq!((autocfg_empty.code, autocfg_empty.answered, autocfg_empty.stderr.as_str()), (0, true, ""));
        assert!(autocfg_empty.subject.as_str().starts_with(super::RUSTC_PROBE_PREFIX), "{}", autocfg_empty.subject.as_str());

        // 2. Pinned autocfg probe (`f64::total_cmp` from `pinned::TEMPO`) -> answered from table (exit 0).
        let num_traits = super::ask_rustc_probe(
            &["--crate-type=lib", "--emit=llvm-ir", "--crate-name=probe1", "-"],
            b"pub fn probe() { let _ = 1f64.total_cmp(&2f64); }",
            HOST,
            &decoded_table,
            alloc,
        );
        assert_eq!((num_traits.code, num_traits.answered), (0, true));

        // 3. Removed language feature -> decided Rejected (exit 1, E0557 on stderr, answered = true).
        let bad_feat = super::ask_rustc_probe(
            &["--crate-type=lib", "--emit=metadata", "-"],
            b"#![feature(no_debug)]\n",
            HOST,
            &decoded_table,
            alloc,
        );
        assert_eq!((bad_feat.code, bad_feat.answered), (1, true));
        assert!(bad_feat.stderr.as_str().contains("E0557"), "{}", bad_feat.stderr.as_str());

        // 4. Unanswered try-compile and `--print cfg` are refused loudly with exit 127.
        let unknown = super::ask_rustc_probe(
            &["--crate-type=lib", "--emit=llvm-ir", "-"],
            b"pub fn definitely_unknown_probe_item_xyz() {}",
            HOST,
            &decoded_table,
            alloc,
        );
        assert_eq!((unknown.code, unknown.answered), (REFUSED_CODE, false));
        assert!(unknown.stderr.as_str().contains("not answered by the pinned probe table"), "{}", unknown.stderr.as_str());

        let print_cfg = super::ask_rustc_probe(&["--print", "cfg"], b"", HOST, &decoded_table, alloc);
        assert_eq!((print_cfg.code, print_cfg.answered), (REFUSED_CODE, false));
        assert!(print_cfg.stderr.as_str().contains("--print cfg"), "{}", print_cfg.stderr.as_str());

        // 5. Invocations requesting real output artifacts MUST be refused with exit 127.
        for artifact_args in [
            &["--crate-type=lib", "--emit=metadata", "-o", "/out/libfoo.rmeta", "-"][..],
            &["--crate-type=rlib", "--emit=metadata", "-o", "-", "-"][..],
            &["--crate-type=lib", "-"][..],
            &["--crate-type=lib", "--emit=link", "-"][..],
            &["--crate-type=lib", "--emit=obj", "-"][..],
            &["--crate-type=lib", "--emit=metadata=/out/foo.rmeta", "-"][..],
            &["--crate-type=bin", "--emit=metadata", "-"][..],
        ] {
            let refused = super::ask_rustc_probe(artifact_args, b"#![no_std]\n", HOST, &decoded_table, alloc);
            assert_eq!(
                (refused.code, refused.answered),
                (REFUSED_CODE, false),
                "artifact-requesting invocation must be refused: {artifact_args:?}"
            );
        }

        // Control: `-o /dev/null` and `--out-dir` on exit-status-only metadata/dep-info/llvm-ir
        // probes (`anyhow`, `thiserror`, `autocfg`) are allowed.
        for ok_probe_args in [
            &["--crate-type=rlib", "--emit=metadata", "-o", "/dev/null", "-"][..],
            &["--crate-type=lib", "--emit=metadata", "--out-dir", "/tmp/out", "-"][..],
            &["--crate-type=lib", "--emit=dep-info,metadata", "--out-dir=/tmp/out", "--cfg=anyhow_build_probe", "-"][..],
            &["--crate-type=lib", "--emit=llvm-ir", "--out-dir", "/tmp/out", "-"][..],
        ] {
            let ok = super::ask_rustc_probe(ok_probe_args, b"#![no_std]\n", HOST, &decoded_table, alloc);
            assert_eq!((ok.code, ok.answered), (0, true), "probe args should be accepted: {ok_probe_args:?}");
        }
    }

    #[test]
    fn probe_rpc_wire_codecs_round_trip_and_reject_malformed_frames() {
        let alloc = blaze_own::testing::heap().alloc();
        let token = [0x5au8; super::RPC_TOKEN_LEN];

        // 1. RpcReady round-trip + truncation + zero timeout rejected.
        let ready = super::RpcReady { token, timeout_ms: 45_000 };
        let mut ready_buf = GuardedVec::new_in(alloc);
        super::encode_rpc_ready(&ready, &mut ready_buf);
        assert_eq!(super::decode_rpc_ready(ready_buf.as_slice()), Ok(ready));
        assert_eq!(super::decode_rpc_ready(&ready_buf.as_slice()[..ready_buf.len() - 1]), Err(ShimError::RpcReady));
        let mut zero_timeout = GuardedVec::new_in(alloc);
        super::encode_rpc_ready(&super::RpcReady { token, timeout_ms: 0 }, &mut zero_timeout);
        assert_eq!(super::decode_rpc_ready(zero_timeout.as_slice()), Err(ShimError::RpcReady));

        // 2. Doorbell round-trip (Probe + Quit) + path-traversal id rejected.
        let mut db_buf = GuardedVec::new_in(alloc);
        super::encode_rpc_doorbell(&token, "1234-0", &mut db_buf).required("encode probe doorbell");
        assert!(db_buf.len() < 512, "doorbell must stay strictly under POSIX PIPE_BUF");
        db_buf.push(super::DOORBELL_QUIT);
        let (msg1, used1) = super::decode_rpc_doorbell(db_buf.as_slice()).required("decode probe").required("complete");
        assert_eq!(msg1, super::RpcDoorbell::Probe { token, id: "1234-0" });
        let (msg2, used2) = super::decode_rpc_doorbell(&db_buf.as_slice()[used1..]).required("decode quit").required("complete");
        assert_eq!(msg2, super::RpcDoorbell::Quit);
        assert_eq!(used1 + used2, db_buf.len());
        assert_eq!(super::decode_rpc_doorbell(&db_buf.as_slice()[..used1 - 1]), Ok(None));
        let mut bad_db = GuardedVec::new_in(alloc);
        assert_eq!(super::encode_rpc_doorbell(&token, "../escape", &mut bad_db), Err(ShimError::RpcDoorbell));

        // 3. ProbeRpcRequest round-trip + trailing/truncated bytes rejected.
        let args = ["--cfg=anyhow_build_probe", "--edition=2018", "--crate-type=lib", "--emit=dep-info,metadata", "nightly.rs"];
        let env = [("RUSTC_BOOTSTRAP", "-1")];
        let snippet = b"#![feature(error_generic_member_access)]\n";
        let mut req_buf = GuardedVec::new_in(alloc);
        super::encode_probe_rpc_request(&token, false, &args, &env, snippet, &mut req_buf).required("encode request");
        let req = super::decode_probe_rpc_request(req_buf.as_slice(), alloc).required("decode request");
        assert_eq!(req.token, token);
        assert!(!req.stdout_read);
        assert_eq!(req.args.as_slice(), &args);
        assert_eq!(req.env.as_slice(), &env);
        assert_eq!(req.snippet, snippet);
        assert_eq!(
            super::decode_probe_rpc_request(&req_buf.as_slice()[..req_buf.len() - 1], alloc),
            Err(ShimError::RpcRequest)
        );

        // 4. ProbeRpcResponse round-trip + truncation rejected.
        let resp_in = super::ProbeRpcResponse {
            answered: true,
            code: 1,
            probe_key: [0x11; 32],
            digest: [0x22; 32],
            stdout: b"",
            stderr: b"error[E0554]: `#![feature]` may not be used on the stable release channel\n",
        };
        let mut res_buf = GuardedVec::new_in(alloc);
        super::encode_probe_rpc_response(&resp_in, &mut res_buf).required("encode response");
        let resp_out = super::decode_probe_rpc_response(res_buf.as_slice()).required("decode response");
        assert_eq!(resp_out, resp_in);
        assert_eq!(super::decode_probe_rpc_response(&res_buf.as_slice()[..res_buf.len() - 1]), Err(ShimError::RpcResponse));
    }

    #[test]
    fn cargo_metadata_is_refused_honestly_with_exit_127() {
        let alloc = blaze_own::testing::heap().alloc();
        for args in [
            &["metadata", "--all-features", "--format-version", "1", "--manifest-path", "/work/pkg/Cargo.toml"][..],
            &["metadata", "--no-deps", "--format-version=1"][..],
            &["metadata"][..],
        ] {
            let reply = ask("/run/bin/cargo", args, Some(&PINS), alloc);
            assert_eq!((reply.code, reply.answered), (REFUSED_CODE, false), "must refuse {args:?}");
            assert!(reply.stdout.is_empty());
            assert!(
                reply.stderr.as_str().contains("`cargo metadata` is not supported yet by blaze-fact-shim"),
                "{}",
                reply.stderr.as_str()
            );
        }
    }
}
