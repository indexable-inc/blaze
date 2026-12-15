//! A wasm build script's `rustc` probe answered by blaze's own front end (end-state.md D193
//! point 2; blaze-build-script probe_check.rs, the sans-IO core; handoff p1-probe-checker.txt).
//!
//! The command's setting hands a run [`ScriptProbes`]: the checker (the front end as a probe
//! asks it) and the store of answers by question key. With it, [`ScriptSandbox::checked_probe`]
//! is the `Route::Rustc` arm: the line read and held to what blaze models
//! (`probe_check::read_line`), the snippet's bytes taken from stdin or the script's view, the
//! child's environment by std's `Command` semantics, and `probe_check::answer`, the one place a
//! probe is answered. A refusal of the line names its argument ([`SpawnRefusal::ProbeLine`]);
//! a checker that cannot say stops the script naming the key and the cause
//! ([`SpawnRefusal::ProbeUnknown`]: never an exit the script could read as "not supported").
//!
//! Without it (`Script::probes` `None`, the default until the real checker has answered the
//! ladder of real probes) the pinned table answers, as before.
//!
//! The run's key holds the checker's identity in place of the table's (script.rs `base`): a
//! new front end, a new list of implemented features or new target definitions run the
//! scripts that probe again (rule 21).

use std::{
    ptr,
    sync::{
        Arc,
        atomic::{AtomicPtr, AtomicUsize, Ordering},
    },
};

use blaze_build_script::guarded::GuardedVec;
use blaze_build_script::probe_ask::Snippet;
use blaze_build_script::probe_check::{self, CheckerId, Child, Line, ProbeChecker, ProbeKey, ProbeRecords, Stop as ProbeStop};
use blaze_own::Alloc;

use crate::guarded::Scratch;
use crate::record::{DirStore, FilesError};
use crate::script_sandbox::{Refusal, ScriptSandbox, SpawnRefusal};
use crate::spawn_route::{Decoded, child_env};
use crate::vfs::Stop;

/// What answers a run's `rustc` probes when the command's setting turns the checker on.
#[derive(Clone)]
pub struct ScriptProbes {
    /// The front end as a probe asks it (blaze-cli's checker over the engine's check; a test's
    /// fake).
    pub checker: Arc<dyn ProbeChecker + Send + Sync>,
    /// The answers by question key, written once: the build scripts' records in a command.
    pub records: Arc<dyn ProbeStore + Send + Sync>,
}

impl blaze_own::Share for ScriptProbes {}

impl ScriptProbes {
    /// The checker's identity: what the run's key holds in place of the pinned table's.
    pub fn id(&self) -> CheckerId {
        self.checker.id()
    }
}

/// The store of probe answers, shared by the runs of a command (`&self`: each record is
/// written once, so two runs putting one key put equal bytes or one is refused).
pub trait ProbeStore {
    /// The record under `key`, copied into `alloc`, if one was written.
    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, ProbeStoreError>;
    /// Writes `bytes` under `key`: equal bytes again are no write; other bytes are refused.
    fn put(&self, key: &ProbeKey, bytes: &[u8]) -> Result<(), ProbeStoreError>;
}

/// Why the probe store refused.
#[derive(Debug)]
pub enum ProbeStoreError {
    /// The records' folder refused (record.rs; other bytes under a key among them).
    Files(FilesError),
    /// Another answer is already held under the key (rule 21).
    Twice(ProbeKey),
}

impl core::fmt::Display for ProbeStoreError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProbeStoreError::Files(error) => write!(f, "the probe records: {error}"),
            ProbeStoreError::Twice(key) => write!(f, "another answer is already held under probe {:02x?} (rule 21)", &key.0.0[..8]),
        }
    }
}

/// The build scripts' records (`DirStore::build_scripts`), `probe/<64 hex of the key>`.
impl ProbeStore for DirStore {
    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, ProbeStoreError> {
        let held = self.get_probe(&key.0).map_err(ProbeStoreError::Files)?;
        Ok(held.map(|bytes| GuardedVec::from_slice_in(&bytes, alloc)))
    }

    fn put(&self, key: &ProbeKey, bytes: &[u8]) -> Result<(), ProbeStoreError> {
        self.put_probe(&key.0, bytes).map_err(ProbeStoreError::Files)
    }
}

struct ProbeRow {
    key: ProbeKey,
    bytes: Vec<u8>,
    next: *mut ProbeRow,
}

/// Answers held in memory, for a run without a store folder and for tests; [`Self::len`] is
/// how many records were written.
pub struct MemProbeStore {
    head: AtomicPtr<ProbeRow>,
    count: AtomicUsize,
}

// SAFETY: `ProbeRow` owns `(ProbeKey, Vec<u8>)` and moves across threads via Acquire/Release CAS.
unsafe impl Send for MemProbeStore {}
// SAFETY: Published nodes are immutable until `Drop` frees them under exclusive `&mut self`.
unsafe impl Sync for MemProbeStore {}

impl Default for MemProbeStore {
    fn default() -> Self {
        Self { head: AtomicPtr::new(ptr::null_mut()), count: AtomicUsize::new(0) }
    }
}

impl Drop for MemProbeStore {
    fn drop(&mut self) {
        let mut cur = *self.head.get_mut();
        while !cur.is_null() {
            // SAFETY: `&mut self` guarantees exclusive ownership; every node came from `Box::into_raw`.
            let row = unsafe { Box::from_raw(cur) };
            cur = row.next;
        }
    }
}

impl MemProbeStore {
    /// How many records are held.
    pub fn len(&self) -> usize {
        self.count.load(Ordering::Acquire)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl ProbeStore for MemProbeStore {
    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, ProbeStoreError> {
        let mut cur = self.head.load(Ordering::Acquire);
        while !cur.is_null() {
            // SAFETY: Published nodes live until `self` is dropped.
            let row = unsafe { &*cur };
            if row.key == *key {
                return Ok(Some(GuardedVec::from_slice_in(&row.bytes, alloc)));
            }
            cur = row.next;
        }
        Ok(None)
    }

    fn put(&self, key: &ProbeKey, bytes: &[u8]) -> Result<(), ProbeStoreError> {
        let node = Box::into_raw(Box::new(ProbeRow {
            key: *key,
            bytes: bytes.to_vec(),
            next: ptr::null_mut(),
        }));
        let mut checked_to: *mut ProbeRow = ptr::null_mut();
        loop {
            let head = self.head.load(Ordering::Acquire);
            let mut cur = head;
            while cur != checked_to {
                // SAFETY: Published nodes in `head..checked_to` live until `self` drops.
                let row = unsafe { &*cur };
                if row.key == *key {
                    let equal = row.bytes.as_slice() == bytes;
                    // SAFETY: `node` was never published; reclaim it here.
                    drop(unsafe { Box::from_raw(node) });
                    return if equal { Ok(()) } else { Err(ProbeStoreError::Twice(*key)) };
                }
                cur = row.next;
            }
            // SAFETY: `node` is unlinked and exclusively owned here.
            unsafe { (*node).next = head };
            match self.head.compare_exchange_weak(head, node, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => {
                    self.count.fetch_add(1, Ordering::Release);
                    return Ok(());
                }
                Err(_) => checked_to = head,
            }
        }
    }
}

/// A [`ProbeStore`] as the core's [`ProbeRecords`].
struct Records<'s>(&'s (dyn ProbeStore + Send + Sync));

impl ProbeRecords for Records<'_> {
    type Error = ProbeStoreError;

    fn get<'a>(&self, key: &ProbeKey, alloc: Alloc<'a>) -> Result<Option<GuardedVec<'a, u8>>, ProbeStoreError> {
        self.0.get(key, alloc)
    }

    fn put(&mut self, key: &ProbeKey, bytes: &[u8]) -> Result<(), ProbeStoreError> {
        self.0.put(key, bytes)
    }
}

/// Child exit status and outputs returned by [`answer_probe`].
#[derive(Debug, PartialEq, Eq)]
pub struct ProbeReply {
    pub code: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

/// Typed failure from [`answer_probe`]: preserves every line, checker, and store refusal without
/// ever converting an internal error into a fake compile failure (Rule 3).
#[derive(Debug)]
pub enum ProbeRunError {
    /// No scratch frame could be allocated for answering the probe.
    NoFrame(String),
    /// The `rustc` command line is not modeled by `probe_check::read_line` / `probe_check::probe`.
    Line { at: usize, why: probe_check::Why },
    /// The front-end checker could not conclusively answer the probe (`ProbeAnswer::Unknown`).
    Unknown { key: blaze_ids::ContentId, why: String },
    /// Reading, decoding, or writing the CAS probe record failed.
    Records { key: blaze_ids::ContentId, why: String },
}

impl core::fmt::Display for ProbeRunError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProbeRunError::NoFrame(why) => write!(f, "no frame for the probe's answer: {why}"),
            ProbeRunError::Line { at, why } => write!(f, "rustc probe line refused at arg {at}: {why}"),
            ProbeRunError::Unknown { why, .. } => f.write_str(why),
            ProbeRunError::Records { why, .. } => f.write_str(why),
        }
    }
}

/// Shared front-end probe driver for `ScriptSandbox` (`script_sandbox.rs`), `TracedDriver`
/// (`comptime_script.rs`), and `ProbeRpcServer` (`native_facts.rs`) (Rule 30: one concept, one home).
///
/// Parses `args_text` through `probe_check::read_line`, binds `source` + `host` + `env` through
/// `probe_check::probe`, and answers via `probe_check::answer` backed by `probes.records` (CAS)
/// and `probes.checker` (Blaze front end), returning the child exit/streams alongside the
/// deterministic `ContentId` key of the probe question.
pub fn answer_probe_keyed(
    probes: &ScriptProbes,
    args_text: &[&str],
    source: &[u8],
    host: &str,
    env: &[(&str, &str)],
    stdout_read: bool,
) -> Result<(ProbeReply, blaze_ids::ContentId), ProbeRunError> {
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other).map_err(|error| ProbeRunError::NoFrame(error.to_string()))?;
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let line = probe_check::read_line(args_text, alloc).map_err(|refused| ProbeRunError::Line { at: refused.at, why: refused.why })?;
    let child = Child { host, env, stdout_read };
    let probe = probe_check::probe(line, args_text, source, &child, alloc)
        .map_err(|refused| ProbeRunError::Line { at: refused.at, why: refused.why })?;
    let key = match &probe {
        probe_check::Probe::Asks(question) => question.key(&probes.checker.id()).0,
        probe_check::Probe::Version { verbose, host } => {
            let mut h = blaze_ids::Hasher::new("blaze build-script probe version key 1");
            h.update(&[u8::from(*verbose)]).part(host.as_bytes());
            h.finish()
        }
        probe_check::Probe::Rejected { stderr } => {
            let mut h = blaze_ids::Hasher::new("blaze build-script probe rejected key 1");
            h.part(stderr.as_bytes());
            h.finish()
        }
    };
    let mut records = Records(&*probes.records);
    match probe_check::answer(&probe, &*probes.checker, &mut records, alloc) {
        Ok(exit) => Ok((
            ProbeReply { code: exit.code, stdout: exit.stdout.to_vec(), stderr: exit.stderr.to_vec() },
            key,
        )),
        Err(stop) => {
            let why = stop.to_string();
            match stop {
                ProbeStop::Unknown { key, .. } => Err(ProbeRunError::Unknown { key: key.0, why }),
                ProbeStop::Read { key, .. } | ProbeStop::Write { key, .. } | ProbeStop::Malformed { key, .. } => {
                    Err(ProbeRunError::Records { key: key.0, why })
                }
            }
        }
    }
}

/// Like [`answer_probe_keyed`], returning only the child exit status and output streams.
pub fn answer_probe(
    probes: &ScriptProbes,
    args_text: &[&str],
    source: &[u8],
    host: &str,
    env: &[(&str, &str)],
    stdout_read: bool,
) -> Result<ProbeReply, ProbeRunError> {
    answer_probe_keyed(probes, args_text, source, host, env, stdout_read).map(|(reply, _)| reply)
}

impl ScriptSandbox {
    /// The spawn of `rustc` with `args` (`args_text` the same words) answered through
    /// `probes`: the child's exit code and its two outputs, or the script stopped by name.
    pub(crate) fn checked_probe(&mut self, probes: &ScriptProbes, args_text: &[&str], spawned: &Decoded, args: &[String]) -> Result<(i32, Vec<u8>, Vec<u8>), Stop> {
        let frame = match blaze_mem::Frame::new(blaze_mem::Tag::Other) {
            Ok(frame) => frame,
            Err(error) => return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Fact { program: "rustc".to_owned(), args: args.to_vec(), why: format!("no frame for the probe's answer: {error}") }))),
        };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let line = match probe_check::read_line(args_text, alloc) {
            Ok(line) => line,
            Err(refused) => return Err(self.refuse(Refusal::Spawn(SpawnRefusal::ProbeLine { args: args.to_vec(), at: refused.at, why: refused.why }))),
        };
        let owned_source;
        let source: &[u8] = match &line {
            Line::Compile(compile) => match compile.input {
                Snippet::Stdin => spawned.stdin.as_slice(),
                Snippet::File(path) => {
                    let script_cwd;
                    let cwd = match spawned.cwd.as_deref() {
                        Some(cwd) => cwd,
                        None => {
                            script_cwd = self.script.cwd();
                            &script_cwd
                        }
                    };
                    match self.snippet_file(cwd, path)? {
                        Some(bytes) => {
                            owned_source = bytes;
                            &owned_source
                        }
                        // Not in the script's view: as the table's arm refuses it.
                        None => return Err(self.refuse(Refusal::Spawn(SpawnRefusal::RustcArgs { args: args.to_vec() }))),
                    }
                }
            },
            Line::Version { .. } | Line::Print { .. } => &[],
        };
        let env = child_env(&self.script.env, spawned);
        let reply = with alloc = alloc {
            let mut env_refs = Scratch::with_capacity(env.len());
            env_refs.extend_from_iter(env.iter().map(|(name, value)| (name.as_str(), value.as_str())));
            // Mode 2: the child's standard output is piped to the script, which can read it.
            answer_probe(probes, args_text, source, &self.script.host, env_refs.as_slice(), spawned.modes[0] == 2)
        };
        match reply {
            Ok(reply) => Ok((reply.code, reply.stdout, reply.stderr)),
            Err(ProbeRunError::NoFrame(why)) => {
                Err(self.refuse(Refusal::Spawn(SpawnRefusal::Fact { program: "rustc".to_owned(), args: args.to_vec(), why })))
            }
            Err(ProbeRunError::Line { at, why }) => {
                Err(self.refuse(Refusal::Spawn(SpawnRefusal::ProbeLine { args: args.to_vec(), at, why })))
            }
            Err(ProbeRunError::Unknown { key, why }) => {
                Err(self.refuse(Refusal::Spawn(SpawnRefusal::ProbeUnknown { key, args: args.to_vec(), why })))
            }
            Err(ProbeRunError::Records { key, why }) => {
                Err(self.refuse(Refusal::Spawn(SpawnRefusal::ProbeRecords { key, args: args.to_vec(), why })))
            }
        }
    }
}
