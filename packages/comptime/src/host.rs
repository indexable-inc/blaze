//! THE HOST'S MACHINE: blaze's side of one compile-time run, sans-IO (C5). It reads the guest's
//! frames, answers each call from the [`Grants`] alone, asks its driver for the facts it lacks
//! (a file's bytes, a token-server reply, a routed command's result) as effects, and keeps what
//! keys the record: the read list (blaze-roots), the facts (variables and commands answered)
//! and the refusals, as findings.
//!
//! States: `Starting` (no `Hello` yet), `Running` (waiting for the guest's next call),
//! `Answering` (a call in flight, waiting for the driver's fact), and four ends: `Finished`,
//! `StoppedByFuel`, `StoppedByDeadline`, `Crashed`. Only [`Host::finish`] of a `Finished` run
//! hands out output, and only with the read list checked under the roots ([`Checked`]): a stop
//! or a crash leaves no output, half-written or whole, since the output buffers are reachable
//! through [`Done`] alone.
//!
//! A refusal is never an end: the guest gets the error the real system gives a process that
//! lacks the thing ([`SysError::NotFound`] for a path outside its grants, so a crate that
//! probes goes on as it would), and a [`Finding`] names the path or name and the [`Grant`] that
//! would allow it.
//!
//! The driver's part: open beneath the root, never following a link out of it (blaze-roots
//! lib.rs); deliver a directory's names in any order (the machine sorts and filters them); read
//! the child's retired instructions from the kernel and deliver them as [`Event::Retired`]
//! (where it cannot, its CPU time as [`Event::Cpu`]); kill the child on
//! [`Effect::Kill`].

#![blaze::sans_io]

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};
use blaze_roots::{Checked, Digest, Full, ReadList, ReadListOpts, Refused, RelPath, RootId, RootKind, Seen, listing_digest};

use crate::call::{Answer, Call, CallKind, ClockKind, FileKind, Stream, SysError, Want, Words};
use crate::grant::{EnvValue, Grants, Spawns};
use crate::plant::HostPlant;
use crate::wire::{WireError, WireLimits, read_call, write_answer};
use crate::{len64, wide};

/// A time on the request clock, in nanoseconds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Nanos(pub u64);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostState {
    Starting,
    Running,
    Answering,
    Finished,
    StoppedByFuel,
    StoppedByDeadline,
    Crashed,
}

impl HostState {
    pub fn ended(self) -> bool {
        matches!(self, HostState::Finished | HostState::StoppedByFuel | HostState::StoppedByDeadline | HostState::Crashed)
    }
}

/// Why a run crashed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Crash {
    /// A frame that is not this protocol's.
    Wire(WireError),
    /// The guest speaks another protocol version.
    Protocol { protocol: u32 },
    /// A call its run's kind or its moment does not allow (no `Hello` first, a second `Hello`,
    /// a build script's `Return`, a bridge call from a build script, a bridge `track_*` sent as
    /// a plain bridge call).
    Order { got: CallKind },
    /// The process ended without `Return` or `Exit` (a panic that aborts, a signal).
    Gone,
    /// A proc macro exited instead of returning.
    Exited { code: i32 },
    /// The read list reached a cap of its limits.
    Reads(Full),
    /// The output passed its cap.
    Output { most: u32 },
    /// The run ended on a listing it could not digest (a host bug: names are sorted first).
    Listing,
}

/// The grant a refused call lacked.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Grant {
    /// A mount covering the path (it is outside every root the run was given).
    Mount,
    /// The path cannot be named by any grant (not UTF-8, a NUL, too long, `..` past `/`).
    Unaddressable,
    /// A glob of the package root `root` declaring the path.
    Glob { root: RootId },
    /// The output root: a write anywhere else.
    Write,
    /// The variable in the run's environment.
    Env,
    /// Commands ([`Spawns::CMode`]).
    Spawn,
    /// A second thread.
    Thread,
    /// The network.
    Network,
    /// No grant allows it: a C function the system layer refuses by name ([`Call::Denied`]).
    Never,
}

/// One refusal, as read back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Finding<'h> {
    pub call: CallKind,
    /// The path or name as the guest spelled it.
    pub name: &'h [u8],
    pub grant: Grant,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FactKind {
    /// A variable answered: its name, and its value's digest or `None` for unset.
    Env,
    /// A command answered: its request (program, arguments, environment, directory, each
    /// prefixed with its u32 LE byte length so embedded NULs cannot collide), and the digest
    /// of its status and streams.
    Spawn,
}

/// One fact the run's answers depended on, besides the files of the read list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fact<'h> {
    pub kind: FactKind,
    pub name: &'h [u8],
    pub value: Option<Digest>,
}

/// What the driver found for an [`Effect::Look`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Found<'e> {
    File { bytes: &'e [u8] },
    /// A directory and its names (any order; `.` and `..` left out).
    Dir { names: Words<'e> },
    Absent,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event<'e> {
    /// One frame's body from the guest ([`crate::wire::split_frame`] cut it).
    Frame(&'e [u8]),
    Looked(Found<'e>),
    Bridged { reply: &'e [u8] },
    Spawned { status: i32, stdout: &'e [u8], stderr: &'e [u8] },
    /// The child's CPU time so far, as the kernel accounts it (where retired instructions
    /// cannot be metered).
    Cpu { used_ns: u64 },
    /// The child's retired instructions so far (`ri_instructions`, a `perf_event_open` count).
    Retired { instructions: u64 },
    /// Time passed; nothing else happened.
    Tick,
    /// The process is gone.
    Gone,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EventKind {
    Frame,
    Looked,
    Bridged,
    Spawned,
    Cpu,
    Retired,
    Tick,
    Gone,
}

impl Event<'_> {
    pub fn kind(&self) -> EventKind {
        match self {
            Event::Frame(_) => EventKind::Frame,
            Event::Looked(_) => EventKind::Looked,
            Event::Bridged { .. } => EventKind::Bridged,
            Event::Spawned { .. } => EventKind::Spawned,
            Event::Cpu { .. } => EventKind::Cpu,
            Event::Retired { .. } => EventKind::Retired,
            Event::Tick => EventKind::Tick,
            Event::Gone => EventKind::Gone,
        }
    }
}

/// What the driver must do next.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect<'h> {
    /// Write this frame to the guest.
    Send { frame: &'h [u8] },
    /// Look up `path` (relative, canonical UTF-8) under `root`, then deliver [`Event::Looked`].
    Look { root: RootId, path: &'h [u8] },
    /// Ask the token server, then deliver [`Event::Bridged`].
    Bridge { method: u8, args: &'h [u8] },
    /// Route the command (the C mode), then deliver [`Event::Spawned`].
    Spawn { program: &'h [u8], args: Words<'h>, env: Words<'h>, cwd: &'h [u8] },
    /// Kill the process: the run is over.
    Kill,
}

/// The driver broke the protocol (never the guest: its faults are a [`Crash`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostError {
    /// An event the state does not wait for.
    Unexpected { state: HostState, event: EventKind },
    /// An event delivered before the last effect was taken.
    EffectPending,
}

/// The output root's contents, as the run left them: files and directories by relative path.
#[blaze::linear]
pub struct OutFile {
    pub path: Vec<u8>,
    pub data: Vec<u8>,
    pub dir: bool,
}

impl DropWith<Alloc<'_>> for OutFile {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { path, data, .. } = self;
        (path, data).drop_with(alloc);
    }
}

/// All output buffers share a single grant, transferred intact on successful completion.
#[blaze::linear]
pub struct RunOutput {
    /// A proc macro's output stream (bridge wire), or a build script's standard output.
    pub output: Vec<u8>,
    /// The last bytes of standard error.
    pub log: Vec<u8>,
    /// The output root, sorted by path.
    pub files: Vec<OutFile>,
}

impl DropWith<Alloc<'_>> for RunOutput {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { output, log, files } = self;
        let _streams = LinearGuard::new((output, log), move |pair| pair.drop_with(alloc));
        files.drop_with_each(alloc, alloc);
    }
}

pub(crate) type Guard<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Guard<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let cleanup: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    LinearGuard::new((value, alloc), cleanup)
}

/// A finished run.
pub struct Done<'a> {
    buffers: Guard<'a, RunOutput>,
    /// A build script's exit code.
    pub exit: Option<i32>,
    /// The files read, checked under the roots: what keys the record with [`Done::facts`].
    pub reads: Checked<'a>,
    /// Sorted, each once.
    pub facts: Facts<'a>,
    pub findings: Findings<'a>,
}

impl core::ops::Deref for Done<'_> {
    type Target = RunOutput;

    fn deref(&self) -> &RunOutput {
        &self.buffers.0
    }
}

/// A run that did not finish.
#[derive(Debug)]
pub enum Ended<'a> {
    /// `finish` before an end.
    NotEnded { state: HostState },
    Fuel { instructions: u64, cpu_ns: u64, calls: u32 },
    Deadline { after_ns: u64 },
    Crashed(Crash),
    /// The read list is not under the roots (a path seen two ways: it moved during the run).
    Reads(Refused<'a>),
}

#[derive(Clone, Copy)]
struct Row<K> {
    kind: K,
    at: u32,
    len: u32,
    value: Option<Digest>,
}

// Facts and findings can outlive the host. Keep a single grant per table
// through early stops, failed read checks and transfer to Done.
#[blaze::linear]
struct Table<K> {
    text: Vec<u8>,
    rows: Vec<Row<K>>,
}

type TableGuard<'a, K> = Guard<'a, Table<K>>;

impl<K: Copy> DropWith<Alloc<'_>> for Table<K> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { text, rows } = self;
        (text, rows).drop_with(alloc);
    }
}

fn table<K: Copy>(alloc: Alloc<'_>) -> TableGuard<'_, K> {
    guard(Table { text: Vec::new(), rows: Vec::new() }, alloc)
}

/// Facts, as rows over one text buffer.
pub struct Facts<'a> {
    table: TableGuard<'a, FactKind>,
}

impl<'a> Facts<'a> {
    fn new(alloc: Alloc<'a>) -> Facts<'a> {
        Facts { table: table(alloc) }
    }

    fn push(&mut self, kind: FactKind, name: &[u8], value: Option<Digest>, limits: blaze_roots::Limits) -> Result<(), Full> {
        let text = self.table.0.text.as_slice();
        let pos = match self.table.0.rows.binary_search_by(|row| {
            let row_name = &text[wide(row.at)..wide(row.at) + wide(row.len)];
            (row.kind, row_name, row.value).cmp(&(kind, name, value))
        }) {
            Ok(_) => return Ok(()),
            Err(pos) => pos,
        };
        if self.table.0.rows.len() >= wide(limits.most_entries) {
            return Err(Full::Entries { most: limits.most_entries });
        }
        let Ok(at) = u32::try_from(self.table.0.text.len()) else {
            return Err(Full::Text { most: limits.most_text });
        };
        let Ok(len) = u32::try_from(name.len()) else {
            return Err(Full::Text { most: limits.most_text });
        };
        if at.checked_add(len).is_none_or(|end| end > limits.most_text) {
            return Err(Full::Text { most: limits.most_text });
        }
        with alloc = self.table.1 {
            self.table.0.text.extend_from_slice(name);
            self.table.0.rows.insert_shift(pos, Row { kind, at, len, value });
        }
        Ok(())
    }

    fn name(&self, row: &Row<FactKind>) -> &[u8] {
        &self.table.0.text[wide(row.at)..wide(row.at) + wide(row.len)]
    }

    pub fn iter(&self) -> impl Iterator<Item = Fact<'_>> + '_ {
        self.table.0.rows.iter().map(|row| Fact { kind: row.kind, name: self.name(row), value: row.value })
    }

    pub fn len(&self) -> usize {
        self.table.0.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.table.0.rows.is_empty()
    }

    /// The facts' digest, for the record's key with the read list's.
    pub fn digest(&self) -> Digest {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-comptime facts 1");
        for fact in self.iter() {
            h.update(&[match fact.kind {
                FactKind::Env => 0,
                FactKind::Spawn => 1,
            }]);
            h.update(&len64(fact.name.len()).to_le_bytes());
            h.update(fact.name);
            match fact.value {
                None => h.update(&[0]),
                Some(digest) => h.update(&[1]).update(&digest.0),
            };
        }
        Digest(h.finalize())
    }
}

/// Refusals, in the order they happened.
pub struct Findings<'a> {
    table: TableGuard<'a, (CallKind, Grant)>,
}

impl<'a> Findings<'a> {
    fn new(alloc: Alloc<'a>) -> Findings<'a> {
        Findings { table: table(alloc) }
    }

    fn push(&mut self, call: CallKind, name: &[u8], grant: Grant, limits: blaze_roots::Limits) {
        if self.table.0.rows.len() >= wide(limits.most_entries) {
            return;
        }
        let Ok(at) = u32::try_from(self.table.0.text.len()) else {
            return;
        };
        let Ok(len) = u32::try_from(name.len()) else {
            return;
        };
        if at.checked_add(len).is_none_or(|end| end > limits.most_text) {
            return;
        }
        with alloc = self.table.1 {
            self.table.0.text.extend_from_slice(name);
            self.table.0.rows.push(Row { kind: (call, grant), at, len, value: None });
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = Finding<'_>> + '_ {
        self.table.0.rows.iter().map(|row| Finding {
            call: row.kind.0,
            name: &self.table.0.text[wide(row.at)..wide(row.at) + wide(row.len)],
            grant: row.kind.1,
        })
    }

    pub fn len(&self) -> usize {
        self.table.0.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.table.0.rows.is_empty()
    }
}

/// What `next_effect` hands out next.
#[derive(Clone, Copy)]
enum Out {
    Send,
    Look { root: RootId },
    Bridge { method: u8 },
    /// Ranges in `scratch`: program, arguments, environment, directory.
    Spawn { parts: [(u32, u32); 4] },
    Kill,
}

/// The call in flight.
#[derive(Clone, Copy)]
enum Pending {
    /// `listed`: whether the lookup goes on the read list (false only under a plant).
    Look { root: RootId, want: Want, listed: bool },
    Track { root: RootId, listed: bool },
    Bridge,
    Spawn { parts: [(u32, u32); 4] },
}

pub struct HostOpts<'g, 'a> {
    pub grants: Grants<'g>,
    pub wire: WireLimits = WireLimits::SHIPPED,
    pub alloc: Alloc<'a>,
}

#[blaze::linear]
struct Workspace {
    /// The answer frame being sent.
    send: Vec<u8>,
    /// The relative path, bridge arguments or command of the call in flight.
    scratch: Vec<u8>,
    /// Built answers: listings, word lists, random bytes, a second path.
    spare: Vec<u8>,
}

impl DropWith<Alloc<'_>> for Workspace {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { send, scratch, spare } = self;
        (send, (scratch, spare)).drop_with(alloc);
    }
}

pub struct Host<'g, 'a, P: Planted<HostPlant> = NoPlant> {
    grants: Grants<'g>,
    wire: WireLimits,
    plant: P,
    state: HostState,
    crash: Option<Crash>,
    start: Option<Nanos>,
    now: Nanos,
    calls: u32,
    cpu_ns: u64,
    instructions: u64,
    work: Guard<'a, Workspace>,
    out: Option<Out>,
    pending: Option<Pending>,
    reads: ReadList<'a>,
    facts: Facts<'a>,
    findings: Findings<'a>,
    buffers: Guard<'a, RunOutput>,
    exit: Option<i32>,
    /// Total data bytes across `files`.
    out_bytes: u64,
    random_at: u64,
}

fn len32(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

impl<'g, 'a> Host<'g, 'a, NoPlant> {
    pub fn new(opts: HostOpts<'g, 'a>) -> Host<'g, 'a, NoPlant> {
        Host::new_planted(opts, NoPlant)
    }
}

impl<'g, 'a, P: Planted<HostPlant>> Host<'g, 'a, P> {
    pub fn new_planted(opts: HostOpts<'g, 'a>, plant: P) -> Host<'g, 'a, P> {
        let alloc = opts.alloc;
        Host {
            grants: opts.grants,
            wire: opts.wire,
            plant,
            state: HostState::Starting,
            crash: None,
            start: None,
            now: Nanos(0),
            calls: 0,
            cpu_ns: 0,
            instructions: 0,
            work: guard(Workspace { send: Vec::new(), scratch: Vec::new(), spare: Vec::new() }, alloc),
            out: None,
            pending: None,
            reads: ReadList::new(ReadListOpts { limits: opts.grants.limits, alloc }),
            facts: Facts::new(alloc),
            findings: Findings::new(alloc),
            buffers: guard(RunOutput { output: Vec::new(), log: Vec::new(), files: Vec::new() }, alloc),
            exit: None,
            out_bytes: 0,
            random_at: 0,
        }
    }

    pub fn state(&self) -> HostState {
        self.state
    }

    /// When the run's deadline falls, while it runs.
    pub fn next_deadline(&self) -> Option<Nanos> {
        if self.state.ended() { return None; }
        Some(Nanos(self.start?.0.saturating_add(self.grants.deadline.within_ns)))
    }

    pub fn findings(&self) -> impl Iterator<Item = Finding<'_>> + '_ {
        self.findings.iter()
    }

    pub fn next_effect(&mut self) -> Option<Effect<'_>> {
        let out = self.out.take()?;
        let slice = |(at, len): (u32, u32)| &self.work.0.scratch[wide(at)..wide(at) + wide(len)];
        Some(match out {
            Out::Send => Effect::Send { frame: &self.work.0.send },
            Out::Look { root } => Effect::Look { root, path: &self.work.0.scratch },
            Out::Bridge { method } => Effect::Bridge { method, args: &self.work.0.scratch },
            Out::Spawn { parts } => Effect::Spawn {
                program: slice(parts[0]),
                args: Words(slice(parts[1])),
                env: Words(slice(parts[2])),
                cwd: slice(parts[3]),
            },
            Out::Kill => Effect::Kill,
        })
    }

    pub fn step(&mut self, now: Nanos, event: Event<'_>) -> Result<(), HostError> {
        with alloc = self.buffers.1 { self.advance(now, event) }
    }

    fn advance(&mut self, now: Nanos, event: Event<'_>) -> Result<(), HostError> using alloc: Alloc<'_> {
        if self.state.ended() {
            // Facts about a process already over: nothing is left to do with them.
            return match event {
                Event::Gone | Event::Tick | Event::Cpu { .. } | Event::Retired { .. } => Ok(()),
                Event::Frame(_) | Event::Looked(_) | Event::Bridged { .. } | Event::Spawned { .. } =>
                    Err(HostError::Unexpected { state: self.state, event: event.kind() }),
            };
        }
        if self.out.is_some() {
            return Err(HostError::EffectPending);
        }
        self.start.get_or_insert(now);
        self.now = now;
        if self.next_deadline().is_some_and(|deadline| now >= deadline) {
            self.stop(HostState::StoppedByDeadline);
            return Ok(());
        }
        match (self.state, event) {
            (_, Event::Tick) => Ok(()),
            (_, Event::Gone) => {
                self.crashed(Crash::Gone);
                Ok(())
            }
            (_, Event::Cpu { used_ns }) => {
                self.cpu_ns = used_ns;
                if used_ns > self.grants.fuel.cpu_ns {
                    self.stop(HostState::StoppedByFuel);
                }
                Ok(())
            }
            (_, Event::Retired { instructions }) => {
                self.instructions = instructions;
                if instructions > self.grants.fuel.instructions {
                    self.stop(HostState::StoppedByFuel);
                }
                Ok(())
            }
            (HostState::Starting | HostState::Running, Event::Frame(body)) => {
                self.frame(body);
                Ok(())
            }
            (HostState::Answering, Event::Looked(found)) if matches!(self.pending, Some(Pending::Look { .. } | Pending::Track { .. })) => {
                self.looked(found);
                Ok(())
            }
            (HostState::Answering, Event::Bridged { reply }) if matches!(self.pending, Some(Pending::Bridge)) => {
                self.pending = None;
                self.reply(Answer::Bridge { reply });
                Ok(())
            }
            (HostState::Answering, Event::Spawned { status, stdout, stderr }) if matches!(self.pending, Some(Pending::Spawn { .. })) => {
                self.spawned(status, stdout, stderr);
                Ok(())
            }
            (state, event) => Err(HostError::Unexpected { state, event: event.kind() }),
        }
    }

    /// The run's result: output only from a finished run whose read list is under its roots.
    pub fn finish(self) -> Result<Done<'a>, Ended<'a>> {
        match self.state {
            HostState::Finished => {}
            HostState::StoppedByFuel => {
                return Err(Ended::Fuel { instructions: self.instructions, cpu_ns: self.cpu_ns, calls: self.calls });
            }
            HostState::StoppedByDeadline => {
                let after_ns = self.now.0.saturating_sub(self.start.map_or(0, |s| s.0));
                return Err(Ended::Deadline { after_ns });
            }
            HostState::Crashed => return Err(Ended::Crashed(self.crash.unwrap_or(Crash::Gone))),
            state => return Err(Ended::NotEnded { state }),
        }
        let reads = self.reads.under(&self.grants.roots).map_err(Ended::Reads)?;
        debug_assert!(self.buffers.0.files.windows(2).all(|w| w[0].path.as_slice() < w[1].path.as_slice()));
        Ok(Done { buffers: self.buffers, exit: self.exit, reads, facts: self.facts, findings: self.findings })
    }

    fn stop(&mut self, state: HostState) {
        self.state = state;
        self.pending = None;
        self.out = Some(Out::Kill);
    }

    fn crashed(&mut self, crash: Crash) {
        self.crash = Some(crash);
        self.stop(HostState::Crashed);
    }

    fn finished(&mut self) {
        self.state = HostState::Finished;
        self.pending = None;
        self.out = None;
    }

    /// Queues `answer` as the next frame and waits for the next call.
    fn reply(&mut self, answer: Answer<'_>) using alloc: Alloc<'_> {
        let result = put(&mut self.work.0.send, self.wire, &answer);
        self.sent(result);
    }

    fn refuse(&mut self, call: CallKind, name: &[u8], grant: Grant, error: SysError) using alloc: Alloc<'_> {
        self.findings.push(call, name, grant, self.grants.limits);
        self.reply(Answer::Error(error));
    }

    fn frame(&mut self, body: &[u8]) using alloc: Alloc<'_> {
        let exhausted = self.calls >= self.grants.fuel.calls;
        self.calls = self.calls.saturating_add(1); // Report the attempted call when representable.
        if exhausted {
            self.stop(HostState::StoppedByFuel);
            return;
        }
        let call = match read_call(body, self.wire) {
            Ok(call) => call,
            Err(error) => return self.crashed(Crash::Wire(error)),
        };
        if self.state == HostState::Starting {
            return match call {
                Call::Hello { protocol } if protocol == crate::PROTOCOL => self.reply(Answer::Hello { protocol }),
                Call::Hello { protocol } => self.crashed(Crash::Protocol { protocol }),
                other => self.crashed(Crash::Order { got: other.kind() }),
            };
        }
        let grants = self.grants;
        let kind = call.kind();
        let is_macro = grants.is_macro();
        match call {
            Call::Hello { .. } => self.crashed(Crash::Order { got: kind }),
            Call::Look { path, want } => self.look(kind, path, Some(want)),
            Call::TrackPath { path } if is_macro => self.look(kind, path, None),
            Call::Env { name } => match self.env(kind, name) {
                Ok(value) => self.reply(Answer::Value { value }),
                Err(full) => self.crashed(Crash::Reads(full)),
            },
            Call::TrackEnv { name, .. } if is_macro => {
                // The value the run depends on is the grant's, whatever the macro claims.
                match self.env(kind, name) {
                    Ok(_) => self.reply(Answer::Done),
                    Err(full) => self.crashed(Crash::Reads(full)),
                }
            }
            Call::EnvAll => {
                self.work.0.spare.clear();
                let mut fits = true;
                for grant in grants.env {
                    let digest = match grant.value {
                        EnvValue::Set(value) => {
                            // Continue recording every dependency after the reply fills up.
                            fits = fits && append_word(&mut self.work.0.spare, self.wire, &[grant.name, b"=", value]);
                            Some(Digest(blaze_blake3::hash(value)))
                        }
                        EnvValue::Unset => None,
                    };
                    if let Err(full) = self.facts.push(FactKind::Env, grant.name, digest, grants.limits) {
                        return self.crashed(Crash::Reads(full));
                    }
                }
                if !fits {
                    return self.reply(Answer::Error(SysError::TooLarge));
                }
                let work = &mut self.work.0;
                let result = put(&mut work.send, self.wire, &Answer::Words { words: Words(&work.spare) });
                self.sent(result);
            }
            Call::Args => {
                self.work.0.spare.clear();
                for arg in grants.args {
                    if arg.contains(&0) {
                        return self.reply(Answer::Error(SysError::Invalid));
                    }
                    if !append_word(&mut self.work.0.spare, self.wire, &[arg]) {
                        return self.reply(Answer::Error(SysError::TooLarge));
                    }
                }
                let work = &mut self.work.0;
                let result = put(&mut work.send, self.wire, &Answer::Words { words: Words(&work.spare) });
                self.sent(result);
            }
            Call::Cwd => self.reply(Answer::Value { value: grants.mounts.cwd() }),
            Call::Clock { which } => {
                let ns = if self.plant.has(HostPlant::HostClock) {
                    self.now.0
                } else {
                    match which {
                        ClockKind::Wall => grants.clock.wall_ns,
                        ClockKind::Monotonic => grants.clock.monotonic_ns,
                    }
                };
                self.reply(Answer::Clock { ns });
            }
            Call::Random { len } => {
                // Rejected requests consume neither stream bytes nor scratch space.
                if len > self.wire.most_random || !crate::wire::byte_reply_fits(len, self.wire) {
                    return self.reply(Answer::Error(SysError::TooLarge));
                }
                let Some(end) = self.random_at.checked_add(u64::from(len)) else {
                    return self.reply(Answer::Error(SysError::TooLarge));
                };
                // The stream: BLAKE3's extendable output keyed by the seed, over no input.
                self.work.0.spare.clear();
                self.work.0.spare.resize(wide(len), 0);
                let mut xof = blaze_blake3::Hasher::new_keyed(&grants.seed.0).finalize_xof();
                xof.set_position(self.random_at);
                xof.fill(&mut self.work.0.spare);
                self.random_at = end;
                let work = &mut self.work.0;
                let result = put(&mut work.send, self.wire, &Answer::Random { bytes: &work.spare });
                self.sent(result);
            }
            Call::Write { stream, bytes } => self.write(stream, bytes),
            Call::WriteFile { path, at, bytes } => self.out_op(kind, path, OutOp::Write { at, bytes }),
            Call::SetLen { path, len } => self.out_op(kind, path, OutOp::SetLen { len }),
            Call::CreateDir { path } => self.out_op(kind, path, OutOp::CreateDir),
            Call::Remove { path } => self.out_op(kind, path, OutOp::Remove),
            Call::Rename { from, to } => self.out_op(kind, from, OutOp::Rename { to }),
            // The clock is fixed, so a sleep ends at once and nothing is waited for.
            Call::Sleep { .. } => self.reply(Answer::Done),
            Call::Thread => self.refuse(kind, b"pthread_create", Grant::Thread, SysError::Unsupported),
            Call::Socket => self.refuse(kind, b"socket", Grant::Network, SysError::Unsupported),
            Call::Denied { name } => self.refuse(kind, name, Grant::Never, SysError::Unsupported),
            Call::Spawn { program, args, env, cwd } => match grants.spawns {
                Spawns::None => self.refuse(kind, program, Grant::Spawn, SysError::NotFound),
                Spawns::CMode => {
                    self.work.0.scratch.clear();
                    let mut parts = [(0, 0); 4];
                    for (at, part) in [program, args.as_bytes(), env.as_bytes(), cwd].into_iter().enumerate() {
                        parts[at] = (len32(self.work.0.scratch.len()), len32(part.len()));
                        self.work.0.scratch.extend_from_slice(part);
                    }
                    self.pending = Some(Pending::Spawn { parts });
                    self.out = Some(Out::Spawn { parts });
                    self.state = HostState::Answering;
                }
            },
            // The two bridge methods that reach the world must come as `TrackEnv`/`TrackPath`.
            Call::Bridge { method, args } if is_macro && method > 1 => {
                self.work.0.scratch.clear();
                self.work.0.scratch.extend_from_slice(args);
                self.pending = Some(Pending::Bridge);
                self.out = Some(Out::Bridge { method });
                self.state = HostState::Answering;
            }
            Call::Return { output } if is_macro => {
                if output.len() > wide(grants.output.most_out) {
                    return self.crashed(Crash::Output { most: grants.output.most_out });
                }
                self.buffers.0.output.clear();
                self.buffers.0.output.extend_from_slice(output);
                self.finished();
            }
            Call::Exit { code } if is_macro => self.crashed(Crash::Exited { code }),
            Call::Exit { code } => {
                self.exit = Some(code);
                self.finished();
            }
            Call::Bridge { .. } | Call::TrackEnv { .. } | Call::TrackPath { .. } | Call::Return { .. } => {
                self.crashed(Crash::Order { got: kind })
            }
        }
    }

    fn sent(&mut self, result: Result<(), WireError>) {
        if let Err(error) = result {
            return self.crashed(Crash::Wire(error));
        }
        self.out = Some(Out::Send);
        self.state = HostState::Running;
    }

    /// The variable `name`'s value as the run sees it, recorded as a fact (or a refusal).
    fn env(&mut self, call: CallKind, name: &[u8]) -> Result<Option<&'g [u8]>, Full> {
        let limits = self.grants.limits;
        match self.grants.env_of(name) {
            Some(EnvValue::Set(value)) => {
                self.facts.push(FactKind::Env, name, Some(Digest(blaze_blake3::hash(value))), limits)?;
                Ok(Some(value))
            }
            Some(EnvValue::Unset) => {
                self.facts.push(FactKind::Env, name, None, limits)?;
                Ok(None)
            }
            // Not granted: the real system's answer (unset), the finding printed, and the
            // asked-and-absent fact kept, so granting it later reruns the run (owner, 2026-11-20).
            None => {
                self.findings.push(call, name, Grant::Env, limits);
                self.facts.push(FactKind::Env, name, None, limits)?;
                Ok(None)
            }
        }
    }

    /// A lookup (`want`) or a tracked path (`None`).
    fn look(&mut self, call: CallKind, path: &[u8], want: Option<Want>) using alloc: Alloc<'_> {
        let root = match resolve(self.grants.mounts, path, self.grants.limits.most_path, &mut self.work.0.scratch) {
            Ok(root) => root,
            Err(blaze_roots::Unmounted::Path(_)) => return self.refuse(call, path, Grant::Unaddressable, SysError::NotFound),
            Err(_) => return self.refuse(call, path, Grant::Mount, SysError::NotFound),
        };
        let Some(r) = self.grants.roots.get(root) else {
            return self.refuse(call, path, Grant::Mount, SysError::NotFound);
        };
        if matches!(r.kind, RootKind::Output) {
            return match want {
                Some(want) => self.look_output(want),
                // A macro has no output root; a tracked output is not an input.
                None => self.reply(Answer::Done),
            };
        }
        let admitted = match RelPath::from_bytes(&self.work.0.scratch, u32::MAX) {
            Ok(rel) => r.admits_file(rel) || r.admits_dir(rel),
            Err(_) => return self.refuse(call, path, Grant::Unaddressable, SysError::NotFound),
        };
        if !admitted {
            if !self.plant.has(HostPlant::OutsideAnswered) {
                return self.refuse(call, path, Grant::Glob { root }, SysError::NotFound);
            }
            // The plant: the refusal is recorded, and the path is looked up and answered anyway
            // (kept off the read list, so only the answer shows the bug).
            self.findings.push(call, path, Grant::Glob { root }, self.grants.limits);
        }
        self.pending = Some(match want {
            Some(want) => Pending::Look { root, want, listed: admitted },
            None => Pending::Track { root, listed: admitted },
        });
        self.out = Some(Out::Look { root });
        self.state = HostState::Answering;
    }

    fn looked(&mut self, found: Found<'_>) using alloc: Alloc<'_> {
        let (root, want, listed) = match self.pending.take() {
            Some(Pending::Look { root, want, listed }) => (root, Some(want), listed),
            Some(Pending::Track { root, listed }) => (root, None, listed),
            None | Some(Pending::Bridge | Pending::Spawn { .. }) => return self.crashed(Crash::Order { got: CallKind::Look }),
        };
        let Some(r) = self.grants.roots.get(root) else {
            return self.crashed(Crash::Order { got: CallKind::Look });
        };
        let ignore_globs = self.plant.has(HostPlant::OutsideAnswered);
        let work = &mut self.work.0;
        let Ok(rel) = RelPath::from_bytes(&work.scratch, u32::MAX) else {
            return self.crashed(Crash::Order { got: CallKind::Look });
        };
        // What the globs do not declare is absent to the run: a file at a path only a directory
        // glob reaches, a directory no glob reaches beneath.
        let found = match found {
            Found::File { .. } if !ignore_globs && !r.admits_file(rel) => Found::Absent,
            Found::Dir { .. } if !ignore_globs && !r.admits_dir(rel) => Found::Absent,
            found => found,
        };
        let mut listing_fits = true;
        let wire = self.wire;
        let seen = match found {
            Found::File { bytes } => Ok(Seen::File { digest: Digest(blaze_blake3::hash(bytes)), len: len64(bytes.len()) }),
            Found::Absent => Ok(Seen::Absent),
            // A directory stat'ed or opened as a file is seen to exist, not listed: adding a
            // file under it moves nothing the run saw.
            Found::Dir { .. } if matches!(want, Some(Want::Stat | Want::Read)) => Ok(Seen::Dir),
            Found::Dir { names } => {
                // The names the root admits, sorted and each once, into `spare` as words.
                let grant = alloc;
                let mut kept = LinearGuard::new(Vec::new(), move |v: Vec<&str>| v.drop_with(grant));
                admitted_names(names, r, rel, ignore_globs, &mut kept);
                kept.as_mut_slice().sort_unstable();
                work.spare.clear();
                let unique = kept.iter().copied().enumerate().filter_map(|(i, name)| {
                    if i > 0 && kept[i - 1] == name {
                        return None;
                    }
                    // The digest covers all admitted names, including those past the cap.
                    if listing_fits && want == Some(Want::List) {
                        with alloc = grant {
                            listing_fits = append_word(&mut work.spare, wire, &[name.as_bytes()]);
                        }
                    }
                    Some(name)
                });
                // The public crash code carries no index for the out-of-order name.
                listing_digest(unique).map(|digest| Seen::Listing { digest })
                    .map_err(|blaze_roots::NotSorted { at: _ }| Crash::Listing)
            },
        };
        let pushed = match seen {
            Ok(_) if !listed || self.plant.has(HostPlant::ReadUnlisted) => Ok(()),
            Ok(seen) => self.reads.push(root, rel, seen).map_err(Crash::Reads),
            Err(crash) => Err(crash),
        };
        if let Err(crash) = pushed {
            return self.crashed(crash);
        }
        let answer = match (want, found) {
            (None, _) => Answer::Done,
            (Some(Want::Read), Found::File { bytes }) => Answer::File { bytes },
            (Some(Want::Stat), Found::File { bytes }) => Answer::Stat { kind: FileKind::File, len: len64(bytes.len()) },
            (Some(Want::List), Found::File { .. }) => Answer::Error(SysError::NotADir),
            (Some(Want::Read), Found::Dir { .. }) => Answer::Error(SysError::IsADir),
            (Some(Want::Stat), Found::Dir { .. }) => Answer::Stat { kind: FileKind::Dir, len: 0 },
            (Some(Want::List), Found::Dir { .. }) if !listing_fits => Answer::Error(SysError::TooLarge),
            (Some(Want::List), Found::Dir { .. }) => Answer::Listing { names: Words(&work.spare) },
            (Some(_), Found::Absent) => Answer::Error(SysError::NotFound),
        };
        let result = put(&mut work.send, self.wire, &answer);
        self.sent(result);
    }

    fn spawned(&mut self, status: i32, stdout: &[u8], stderr: &[u8]) using alloc: Alloc<'_> {
        let Some(Pending::Spawn { parts }) = self.pending.take() else {
            return self.crashed(Crash::Order { got: CallKind::Spawn });
        };
        // Each of the four request parts is prefixed with its u32 LE byte length so embedded
        // NULs in `args`/`env` cannot collide across part boundaries.
        let work = &mut self.work.0;
        work.spare.clear();
        for (at, len) in parts {
            work.spare.extend_from_slice(&len.to_le_bytes());
            work.spare.extend_from_slice(&work.scratch[wide(at)..wide(at) + wide(len)]);
        }
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-comptime command answer 1");
        h.update(&status.to_le_bytes()).update(&len64(stdout.len()).to_le_bytes()).update(stdout).update(stderr);
        let digest = Digest(h.finalize());
        if let Err(full) = self.facts.push(FactKind::Spawn, &work.spare, Some(digest), self.grants.limits) {
            return self.crashed(Crash::Reads(full));
        }
        self.reply(Answer::Spawned { status, stdout, stderr });
    }

    fn write(&mut self, stream: Stream, bytes: &[u8]) using alloc: Alloc<'_> {
        if self.grants.is_macro() {
            // A macro's prints go nowhere, as on the wasm path (sandbox.rs `fd_write`).
            return self.reply(Answer::Done);
        }
        match stream {
            Stream::Out => {
                let most = self.grants.output.most_out.min(len32(usize::MAX >> 1));
                if self.buffers.0.output.len().checked_add(bytes.len()).is_none_or(|n| n > wide(most)) {
                    return self.crashed(Crash::Output { most });
                }
                self.buffers.0.output.extend_from_slice(bytes);
            }
            Stream::Err => {
                let log = &mut self.buffers.0.log;
                let most = wide(self.grants.output.most_log).min(usize::MAX >> 1);
                if most == 0 {
                    log.clear();
                } else if bytes.len() >= most {
                    log.clear();
                    log.extend_from_slice(&bytes[bytes.len() - most..]);
                } else {
                    let keep = most - bytes.len();
                    if log.len() > keep {
                        let discard = log.len() - keep;
                        log.copy_within(discard.., 0);
                        log.truncate(keep);
                    }
                    log.extend_from_slice(bytes);
                }
            }
        }
        self.reply(Answer::Done);
    }

    /// The output root's entry at `path`, binary-searched in the sorted `files` table.
    fn find(&self, path: &[u8]) -> Option<usize> {
        self.buffers.0.files.binary_search_by(|file| file.path.as_slice().cmp(path)).ok()
    }

    fn parent_is_dir(&self, path: &[u8]) -> bool {
        match path.iter().rposition(|b| *b == b'/') {
            None => true,
            Some(cut) => self.find(&path[..cut]).is_some_and(|at| self.buffers.0.files[at].dir),
        }
    }

    fn look_output(&mut self, want: Want) using alloc: Alloc<'_> {
        let path = self.work.0.scratch.as_slice();
        let entry = if path.is_empty() { Some(None) } else { self.find(path).map(Some) };
        let work = &mut self.work.0;
        let path = work.scratch.as_slice();
        let answer = match (entry, want) {
            (None, _) => Answer::Error(SysError::NotFound),
            (Some(Some(at)), Want::Read) if !self.buffers.0.files[at].dir => Answer::File { bytes: &self.buffers.0.files[at].data },
            (Some(Some(at)), Want::Stat) if !self.buffers.0.files[at].dir => {
                Answer::Stat { kind: FileKind::File, len: len64(self.buffers.0.files[at].data.len()) }
            }
            (Some(Some(at)), Want::List) if !self.buffers.0.files[at].dir => Answer::Error(SysError::NotADir),
            (Some(_), Want::Read) => Answer::Error(SysError::IsADir),
            (Some(_), Want::Stat) => Answer::Stat { kind: FileKind::Dir, len: 0 },
            (Some(_), Want::List) => {
                // `self.buffers.0.files` is kept sorted bytewise by `path`, so direct children arrive in
                // sorted order already without allocating or sorting a scratch list.
                work.spare.clear();
                if path.is_empty() {
                    for file in self.buffers.0.files.iter() {
                        let name = file.path.as_slice();
                        if !name.is_empty() && !name.contains(&b'/') && !append_word(&mut work.spare, self.wire, &[name]) {
                            return self.reply(Answer::Error(SysError::TooLarge));
                        }
                    }
                } else {
                    let start = self.buffers.0.files.partition_point(|file| cmp_with_slash(file.path.as_slice(), path).is_lt());
                    for file in &self.buffers.0.files[start..] {
                        let Some(rest) = file.path.strip_prefix(path).and_then(|rest| rest.strip_prefix(b"/")) else {
                            break;
                        };
                        if !rest.is_empty() && !rest.contains(&b'/') && !append_word(&mut work.spare, self.wire, &[rest]) {
                            return self.reply(Answer::Error(SysError::TooLarge));
                        }
                    }
                }
                Answer::Listing { names: Words(&work.spare) }
            }
        };
        let result = put(&mut work.send, self.wire, &answer);
        self.sent(result);
    }

    fn out_op(&mut self, call: CallKind, path: &[u8], op: OutOp<'_>) using alloc: Alloc<'_> {
        let output = self.grants.roots.output();
        match resolve(self.grants.mounts, path, self.grants.limits.most_path, &mut self.work.0.scratch) {
            Ok(root) if Some(root) == output => {}
            Ok(_) | Err(blaze_roots::Unmounted::Outside | blaze_roots::Unmounted::NoCwd) => {
                return self.refuse(call, path, Grant::Write, SysError::ReadOnly);
            }
            Err(blaze_roots::Unmounted::Path(_)) => return self.refuse(call, path, Grant::Unaddressable, SysError::NotFound),
        }
        let caps = self.grants.output;
        let at = self.find(&self.work.0.scratch);
        let result = match op {
            OutOp::Write { at: offset, bytes } => {
                let Some(end) = offset.checked_add(len64(bytes.len())) else {
                    return self.reply(Answer::Error(SysError::NoSpace));
                };
                let Ok(end_usize) = usize::try_from(end) else {
                    return self.reply(Answer::Error(SysError::NoSpace));
                };
                self.prepare_write(at, end, true, caps).map(|at| {
                    let data = &mut self.buffers.0.files[at].data;
                    if data.len() < end_usize {
                        let growth = len64(end_usize - data.len());
                        data.resize(end_usize, 0);
                        self.out_bytes += growth;
                    }
                    data[end_usize - bytes.len()..end_usize].copy_from_slice(bytes);
                })
            }
            OutOp::SetLen { len } => {
                let Ok(len_usize) = usize::try_from(len) else {
                    return self.reply(Answer::Error(SysError::NoSpace));
                };
                self.prepare_write(at, len, false, caps).map(|at| {
                    let data = &mut self.buffers.0.files[at].data;
                    let cur = len64(data.len());
                    data.resize(len_usize, 0);
                    if len >= cur {
                        self.out_bytes += len - cur;
                    } else {
                        self.out_bytes -= cur - len;
                    }
                })
            }
            OutOp::CreateDir => match at {
                Some(_) => Err(SysError::Exists),
                None if self.work.0.scratch.is_empty() => Err(SysError::Exists),
                None => self.create(true, caps).map(|_| ()),
            },
            OutOp::Remove => match at {
                None => Err(SysError::NotFound),
                Some(at) if self.buffers.0.files[at].dir && self.has_children(at) => Err(SysError::NotEmpty),
                Some(at) => {
                    let removed = self.buffers.0.files.remove_shift(at);
                    self.out_bytes -= len64(removed.data.len());
                    removed.drop_with(alloc);
                    Ok(())
                }
            },
            OutOp::Rename { to } => self.rename(at, to),
        };
        match result {
            Ok(()) => self.reply(Answer::Done),
            Err(error) => self.reply(Answer::Error(error)),
        }
    }

    fn has_children(&self, at: usize) -> bool {
        let dir = self.buffers.0.files[at].path.as_slice();
        let start = self.buffers.0.files.partition_point(|file| cmp_with_slash(file.path.as_slice(), dir).is_lt());
        self.buffers.0.files.get(start).is_some_and(|file| file.path.strip_prefix(dir).is_some_and(|rest| rest.first() == Some(&b'/')))
    }

    /// Checks caps and returns the file at `at` (creating it only once every cap passes, so
    /// `NoSpace` never leaks a ghost 0-byte file).
    fn prepare_write(&mut self, at: Option<usize>, target_len: u64, grow_only: bool, caps: crate::grant::OutputCaps) -> Result<usize, SysError> using alloc: Alloc<'_> {
        let Ok(target) = usize::try_from(target_len) else {
            return Err(SysError::NoSpace);
        };
        if target > usize::MAX >> 1 {
            return Err(SysError::NoSpace);
        }
        match at {
            Some(at) if self.buffers.0.files[at].dir => Err(SysError::IsADir),
            Some(at) => {
                let cur = len64(self.buffers.0.files[at].data.len());
                let next = if grow_only { target_len.max(cur) } else { target_len };
                let growth = next.saturating_sub(cur);
                if self.out_bytes.checked_add(growth).is_none_or(|total| total > caps.most_file_bytes) {
                    return Err(SysError::NoSpace);
                }
                let data = &mut self.buffers.0.files[at].data;
                let more = target.saturating_sub(data.len());
                data.try_reserve(more).map_err(output_allocation_error)?;
                Ok(at)
            }
            None if self.work.0.scratch.is_empty() => Err(SysError::IsADir),
            None => {
                if !self.parent_is_dir(&self.work.0.scratch) {
                    return Err(SysError::NotFound);
                }
                if len64(self.buffers.0.files.len()) >= u64::from(caps.most_files) {
                    return Err(SysError::NoSpace);
                }
                if self.out_bytes.checked_add(target_len).is_none_or(|total| total > caps.most_file_bytes) {
                    return Err(SysError::NoSpace);
                }
                self.insert_sorted(false, target)
            }
        }
    }

    fn create(&mut self, dir: bool, caps: crate::grant::OutputCaps) -> Result<usize, SysError> using alloc: Alloc<'_> {
        if !self.parent_is_dir(&self.work.0.scratch) {
            return Err(SysError::NotFound);
        }
        if len64(self.buffers.0.files.len()) >= u64::from(caps.most_files) {
            return Err(SysError::NoSpace);
        }
        self.insert_sorted(dir, 0)
    }

    fn insert_sorted(&mut self, dir: bool, capacity: usize) -> Result<usize, SysError> using alloc: Alloc<'_> {
        let pos = match self.buffers.0.files.binary_search_by(|file| file.path.as_slice().cmp(&self.work.0.scratch)) {
            Ok(_) => return Err(SysError::Exists),
            Err(pos) => pos,
        };
        // Reserve before transferring a linear path into the table. A failed
        // insert cannot release the nested buffer on its own.
        self.buffers.0.files.try_reserve(1).map_err(output_allocation_error)?;
        // The path allocation may fail or unwind before the table owns the data.
        let data = guard(Vec::try_with_capacity(capacity).map_err(output_allocation_error)?, alloc);
        let path = Vec::try_from_slice(&self.work.0.scratch).map_err(output_allocation_error)?;
        let (data, _) = LinearGuard::dismiss(data);
        self.buffers.0.files.insert_shift(pos, OutFile { path, data, dir });
        Ok(pos)
    }

    fn rename(&mut self, at: Option<usize>, to: &[u8]) -> Result<(), SysError> using alloc: Alloc<'_> {
        let output = self.grants.roots.output();
        match resolve(self.grants.mounts, to, self.grants.limits.most_path, &mut self.work.0.spare) {
            Ok(root) if Some(root) == output => {}
            Ok(_) | Err(blaze_roots::Unmounted::Outside | blaze_roots::Unmounted::NoCwd) => {
                self.findings.push(CallKind::Rename, to, Grant::Write, self.grants.limits);
                return Err(SysError::ReadOnly);
            }
            Err(blaze_roots::Unmounted::Path(_)) => {
                self.findings.push(CallKind::Rename, to, Grant::Unaddressable, self.grants.limits);
                return Err(SysError::NotFound);
            }
        }
        let Some(at) = at else { return Err(SysError::NotFound) };
        let from = self.work.0.scratch.as_slice();
        // Into itself (a directory moved beneath itself) or onto the root: refused, as `rename(2)`.
        if self.work.0.spare.is_empty() || (self.work.0.spare.starts_with(from) && self.work.0.spare.get(from.len()) == Some(&b'/')) {
            return Err(SysError::Invalid);
        }
        let target = self.work.0.spare.as_slice();
        if !self.parent_is_dir(target) {
            return Err(SysError::NotFound);
        }
        let replacement = self.find(target);
        if let Some(existing) = replacement {
            if existing == at {
                return Ok(());
            }
            if self.buffers.0.files[existing].dir != self.buffers.0.files[at].dir || (self.buffers.0.files[existing].dir && self.has_children(existing)) {
                return Err(SysError::Exists);
            }
        }
        // Reserve the whole subtree before removing a replacement or changing any path.
        if target.len() > from.len() {
            let growth = target.len() - from.len();
            let room = wide(self.grants.limits.most_path) - target.len();
            for file in self.buffers.0.files.iter_mut() {
                if let Some(rest) = file.path.strip_prefix(from) {
                    if rest.is_empty() || rest.first() == Some(&b'/') {
                        if rest.len() > room {
                            return Err(SysError::TooLarge);
                        }
                        file.path.try_reserve(growth).map_err(output_allocation_error)?;
                    }
                }
            }
        }
        if let Some(existing) = replacement {
            let removed = self.buffers.0.files.remove_shift(existing);
            self.out_bytes -= len64(removed.data.len());
            removed.drop_with(alloc);
        }
        // The entry and, for a directory, everything beneath it, moved to the new prefix.
        for file in self.buffers.0.files.iter_mut() {
            let rest = match file.path.strip_prefix(from) {
                Some(rest) if rest.is_empty() || rest.first() == Some(&b'/') => rest,
                Some(_) | None => continue,
            };
            let old = file.path.len();
            let new = target.len() + rest.len();
            if new > old {
                file.path.resize(new, 0);
            }
            file.path.copy_within(from.len()..old, target.len());
            file.path.truncate(new);
            file.path[..target.len()].copy_from_slice(target);
        }
        self.buffers.0.files.sort_unstable_by(|a, b| a.path.as_slice().cmp(b.path.as_slice()));
        Ok(())
    }
}

// Protocol v3 reports output storage exhaustion as ENOSPC for either cause.
fn output_allocation_error(error: AllocFailure) -> SysError {
    match error {
        AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => SysError::NoSpace,
    }
}

// Mounts::resolve still requires its own allocator-backed workspace. Keep it local
// to that call so no allocator-bearing vector escapes into the machine.
fn resolve(
    mounts: blaze_roots::Mounts<'_>,
    path: &[u8],
    most: u32,
    out: &mut Vec<u8>,
) -> Result<RootId, blaze_roots::Unmounted> using alloc: Alloc<'_> {
    let mut relative = blaze_own::Vec::new_in(alloc);
    let root = mounts.resolve(path, most, &mut relative)?;
    out.clear();
    out.extend_from_slice(&relative);
    Ok(root)
}

fn admitted_names<'n>(
    names: Words<'n>,
    root: &blaze_roots::Root<'_>,
    rel: RelPath<'_>,
    ignore_globs: bool,
    kept: &mut Vec<&'n str>,
) using alloc: Alloc<'_> {
    let mut child = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
    for name in names.iter() {
        let Ok(name) = core::str::from_utf8(name) else { continue };
        if name.is_empty() || name == "." || name == ".." || name.contains('/') {
            continue;
        }
        child.clear();
        child.extend_from_slice(rel.as_str().as_bytes());
        if !rel.is_root() {
            child.push(b'/');
        }
        child.extend_from_slice(name.as_bytes());
        let admitted = match RelPath::from_bytes(child.as_slice(), u32::MAX) {
            Ok(path) => ignore_globs || root.admits_file(path) || root.admits_dir(path),
            Err(_) => false,
        };
        if admitted {
            kept.push(name);
        }
    }
}

/// Compares `entry` against the virtual prefix `dir + "/"` without allocating.
fn cmp_with_slash(entry: &[u8], dir: &[u8]) -> core::cmp::Ordering {
    let n = entry.len().min(dir.len());
    match entry[..n].cmp(&dir[..n]) {
        core::cmp::Ordering::Equal => {
            if entry.len() <= dir.len() {
                core::cmp::Ordering::Less
            } else {
                entry[dir.len()].cmp(&b'/')
            }
        }
        ord => ord,
    }
}

#[derive(Clone, Copy)]
enum OutOp<'f> {
    Write { at: u64, bytes: &'f [u8] },
    SetLen { len: u64 },
    CreateDir,
    Remove,
    Rename { to: &'f [u8] },
}

/// Reserve room for one whole word and its NUL before copying any of its parts.
fn append_word(out: &mut Vec<u8>, wire: WireLimits, parts: &[&[u8]]) -> bool using alloc: Alloc<'_> {
    let most = wide(wire.most_words.min(wire.most_frame)).min(usize::MAX >> 1);
    let Some(mut room) = most.checked_sub(out.len()).and_then(|n| n.checked_sub(1)) else { return false };
    for part in parts {
        let Some(left) = room.checked_sub(part.len()) else { return false };
        room = left;
    }
    if !crate::wire::byte_reply_fits(len32(most - room), wire) {
        return false;
    }
    for part in parts {
        out.extend_from_slice(part);
    }
    out.push(0);
    true
}

/// `answer` into `send` as the one frame there; an answer past the frame cap is the real
/// system's "file too large".
fn put(send: &mut Vec<u8>, wire: WireLimits, answer: &Answer<'_>) -> Result<(), WireError> using alloc: Alloc<'_> {
    send.clear();
    match write_answer(answer, send, wire) {
        Ok(()) => Ok(()),
        Err(WireError::Frame { .. } | WireError::Cbor(_)) if !matches!(answer, Answer::Clock { .. } | Answer::Hello { .. }) => {
            send.clear();
            write_answer(&Answer::Error(SysError::TooLarge), send, wire)
        }
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn word_bound_includes_terminator_and_refuses_before_copying() {
        let heap = blaze_own::testing::heap().alloc();
        for wire in [
            WireLimits { most_words: 4, ..WireLimits::SHIPPED },
            WireLimits { most_frame: 7, ..WireLimits::SHIPPED },
        ] {
            let mut out = guard(Vec::new(), heap);
            with alloc = heap {
                assert!(!append_word(&mut out.0, wire, &[b"A", b"=", b"12"]));
                assert!(out.0.is_empty());
                assert!(append_word(&mut out.0, wire, &[b"A", b"=", b"1"]));
                assert!(!append_word(&mut out.0, wire, &[b""]));
                assert_eq!(out.0.as_slice(), b"A=1\0");
            }
        }
    }

    #[test]
    fn maximum_call_budget_still_stops_the_next_frame() {
        let grants = Grants::proc_macro(crate::ProcMacroOpts {
            key: crate::CallKey([0; 32]), name: b"m", input: b"", attr: None,
            roots: blaze_roots::Roots::new(&[]).unwrap(), mounts: blaze_roots::Mounts::NONE, env: &[],
            fuel: crate::Fuel { calls: u32::MAX, ..crate::Fuel::MACRO }, ..
        }).unwrap();
        let mut host = Host::new(HostOpts { grants, alloc: blaze_own::testing::heap().alloc(), .. });
        host.calls = u32::MAX;
        host.step(Nanos(0), Event::Frame(&[])).unwrap();
        assert_eq!(host.state(), HostState::StoppedByFuel);
        assert_eq!(host.next_effect(), Some(Effect::Kill));
    }
}
