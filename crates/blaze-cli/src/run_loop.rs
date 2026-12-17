//! `blaze run`'s parent loop (docs/plan/design/run.md, "Pieces" item 6; bottom.md section
//! 11): the program started in a process of its own under the launcher's run mode
//! ([`run_program`]), each first call answered through the [`Resolve`] seam
//! ([`crate::run_parent::Lazy`]: one step of the record walk, the record filed before it is
//! published) ([`drive`]), until it ends; its status is `blaze run`'s ([`status_of`]).
//!
//! For an ordinary run the parent forwards only the answers. Standard input, output and
//! error are the command's own ([`Streams::INHERIT`]: `blaze run | consumer` sees the
//! program's output with nothing between); signals from the terminal reach the program as
//! under any shell (it stays in the command's process group: `own_group: false`).
//! A confined Windows ARM64 guest instead has null input and separate output pipes.
//! Each turn relays a bounded amount from each pipe before serving the channel.
//!
//! The loop, each turn: read the channel up to [`TICK`] for a whole message; serve every whole
//! message there ([`Needs::serve`]) and write the answers by [`WRITE_BOUND`]; then look at the
//! child (at once while the channel is open, up to [`TICK`] once it closed). The run's own
//! deadline (`Bounds::until`) passing kills the child and is [`LoopError::Deadline`]; `blaze
//! run`'s has none (D103: [`Bounds::run`], the one wait rule 18 exempts, named by its span in
//! own_process.rs), and `blaze test` will give each test one.
//!
//! Signals (D103): from just after the start until [`run_program`] returns, the parent ignores
//! SIGINT and SIGQUIT (they reach the program from the terminal: it is in the command's group)
//! and catches SIGTERM ([`Held`]; its drop puts the dispositions back on every path). Each
//! turn first asks the [`ParentSignals`] for a SIGTERM; the first is forwarded to the program
//! once ([`RunChild::terminate`]), its end is then waited for [`Bounds::grace`] (every wait
//! capped by [`Relay::bound`], so the kill is on time), and a program still running then is
//! killed: its status is the kill's (137). A child
//! that closes its channel inside a message (died mid-message) is read to its end and its
//! status returned, with the tear in [`Ran::torn`], never dropped. A write that finds the
//! child's end closed stops the serving and waits for its end.
//!
//! A child never outlives this process: [`ParentDeath::STRONGEST`] (Linux: the kernel's
//! `SIGKILL` when the starting thread ends; macOS: the launcher ends when its descriptor 3
//! hangs up, at its next first call (`ASK_BOUND`): a program that never calls again lives on,
//! the launcher's to close), and the native child's drop kills and reaps it on every return
//! and unwind.

use core::alloc::Allocator;
use core::fmt;
use core::time::Duration;

use blaze_launch::wire::LONGEST_FRAME;
use blaze_own::Alloc;
use bstd::Cx;
use bstd::Deadline;
use blaze_screen::Step;
use bstd::procs::{ChannelError, Exit, ForegroundGuard, GRACE, Message, ParentDeath, ParentSignals, Relay, RelayAct, RunChild, RunError, RunFault, RunSpec, RunStep, SignalError, Spawner, Started, Streams, Waited, Write, whole_messages};

use crate::run_parent::{Needs, ParentError, Resolve, TICK, WRITE_BOUND, status_of};

/// The loop's bounds: how long one read waits before the child is looked at, how long a write
/// of answers may take, the run's own deadline, and how long a program asked to end by a
/// forwarded SIGTERM has before it is killed.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Bounds {
    pub tick: Duration,
    pub write: Duration,
    pub until: Deadline,
    pub grace: Duration,
}

impl Bounds {
    /// `blaze run`'s: [`TICK`], [`WRITE_BOUND`], NO deadline on the program (D103: its
    /// lifetime is the user's; every step of the parent's own keeps its bound), and [`GRACE`].
    pub(crate) fn run() -> Bounds {
        Bounds { tick: TICK, write: WRITE_BOUND, until: Deadline::NEVER, grace: GRACE }
    }
}

/// How a served run ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Ran {
    /// `blaze run`'s status: the program's exit status, or 128 + the signal that ended it.
    pub status: u8,
    /// Whole messages served.
    pub served: u64,
    /// Where the child closed its channel inside a message: (bytes that came, bytes the
    /// message has).
    pub torn: Option<(usize, usize)>,
    /// A SIGTERM sent to the parent was forwarded to the program (D103): its end, by the
    /// signal, its own handling, or the kill after the grace, is `status`.
    pub terminated: bool,
}

/// What the launcher is started as: the launcher's path, the program's `argv[0]` (the binary
/// target's name), its arguments, its environment ([`crate::run_parent::launch_env`]) and its
/// directory.
pub(crate) struct Launch<'a> {
    pub launcher: &'a str,
    pub arg0: &'a str,
    pub args: &'a [&'a str],
    pub env: &'a [(&'a str, &'a str)],
    pub dir: &'a str,
}

impl Launch<'_> {
    fn spec(&self, streams: Streams, own_group: bool) -> RunSpec<'_> {
        RunSpec {
            program: self.launcher, arg0: Some(self.arg0), args: self.args, env: self.env,
            dir: self.dir, streams, own_group, parent_death: ParentDeath::STRONGEST,
        }
    }
}

/// Why the loop stopped without the program's status.
#[derive(Debug)]
pub enum LoopError {
    /// The child could not be started (the launcher's spawn): own_process.rs names the launcher
    /// it tried and whether the file is there.
    Start(RunError),
    /// A step on the started child failed.
    Child(RunError),
    /// A need could not be answered (a bad message, a slot never declared, the table full).
    Parent(ParentError),
    /// The run's deadline passed at `at`; the child was killed and ended as `killed` (a kill
    /// reaps: always an exit or a signal).
    Deadline { at: Duration, killed: Exit },
    /// The parent's own signal dispositions could not be set (D103); the child was killed.
    Signals(SignalError),
    /// The split-pane PTY or terminal control syscall failed (Rule 3: no fallback).
    SplitPane(blaze_sys::tty::TtyError),
    #[cfg(all(windows, target_arch = "aarch64"))]
    MissingPipe(&'static str),
    #[cfg(all(windows, target_arch = "aarch64"))]
    ReadPipe(&'static str, RunError),
    #[cfg(all(windows, target_arch = "aarch64"))]
    RelayOutput(bstd::out::OutError),
    #[cfg(all(windows, target_arch = "aarch64"))]
    PipeStillOpen(&'static str),
}

impl fmt::Display for LoopError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoopError::Start(error) => write!(f, "blaze run: the program's process did not start: {error}"),
            LoopError::Child(error) => write!(f, "blaze run: the program's process: {error}"),
            LoopError::Parent(error) => write!(f, "blaze run: answering the program: {error}"),
            LoopError::Deadline { at, killed } => {
                write!(f, "blaze run: the run's deadline passed at {at:?}; the program was killed ({killed:?})")
            }
            LoopError::Signals(error) => write!(f, "blaze run: {error}; the program was killed"),
            LoopError::SplitPane(error) => write!(f, "blaze run: split-pane terminal setup failed: {error}"),
            #[cfg(all(windows, target_arch = "aarch64"))]
            LoopError::MissingPipe(stream) => write!(f, "blaze run: confined launcher supplied no {stream} pipe"),
            #[cfg(all(windows, target_arch = "aarch64"))]
            LoopError::ReadPipe(stream, why) => write!(f, "blaze run: reading confined {stream} failed: {why}"),
            #[cfg(all(windows, target_arch = "aarch64"))]
            LoopError::RelayOutput(why) => write!(f, "blaze run: forwarding confined output failed: {why}"),
            #[cfg(all(windows, target_arch = "aarch64"))]
            LoopError::PipeStillOpen(stream) => write!(f, "blaze run: confined {stream} pipe still open after exit"),
        }
    }
}

impl core::error::Error for LoopError {}

/// A bug a test plants in [`drive_with`]: [`Plant::None`] but in the test's control.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Plant {
    None,
    /// After serving, the whole inbox is cleared: the start of a next message that came in the
    /// same read is lost.
    DropPartial,
    /// A SIGTERM kills the program at once instead of forwarding it: a program that would
    /// shut down cleanly is never let.
    KillAtOnce,
    /// The waits after a forward are not capped by the grace's end: the kill comes up to a
    /// tick late.
    GraceUncapped,
}

/// The program started under the launcher as `launch` says, and served until it ends, with no
/// deadline on it (D103: [`Bounds::run`]) and the parent's signals held from just after the
/// start to the return ([`Held`]). Held after the start, not before: an ignored disposition
/// survives `execve` and the start keeps it (blaze-core spawn.rs), so the program would never
/// see its Ctrl-C (blaze-core run_signals.rs, the module's doc, names the window this leaves).
/// `ahead` is written to the program right after the start, before any of its messages is
/// read: today's start list placed (`Needs::place_ahead`), or nothing. Each need's symbol not
/// resolved yet is asked of `resolve`.
pub(crate) fn run_program<'a, R: Resolve + ?Sized>(
    cx: &Cx,
    spawner: &Spawner,
    launch: &Launch<'_>,
    needs: &mut Needs<'a>,
    resolve: &mut R,
    ahead: &[u8],
    alloc: Alloc<'a>,
) -> Result<Ran, LoopError> {
    let spec = launch.spec(Streams::INHERIT, false);
    // The live line erased before the program can write (blaze-screen run_line.rs).
    resolve.watch().see(Step::Started);
    // Inherited streams: no pipes are given.
    let Started { child, pipes: _ } = spawner.start_served(cx, &spec).map_err(LoopError::Start)?;
    // Enter foreground-child mode on the unified `CommandInterrupt` (or standalone `Held` in
    // isolated tests): interactive child owns Ctrl-C / Ctrl-\ while SIGTERM wakes `poll()` via
    // `wake_fd` and relays with bounded `GRACE` (D103).
    let mut held = ForegroundGuard::enter().map_err(LoopError::Signals)?;
    let mut inbox = blaze_own::Vec::new_in(alloc);
    let mut out = std::vec::Vec::new_in(alloc);
    let ran = drive(child, needs, resolve, ahead, &Bounds::run(), &mut held, &mut inbox, &mut out);
    // The dispositions back (on an unwind, the drop does the same), then the program's end.
    drop(held);
    ran
}

/// Serve a single LPAC guest. The caller supplies the minimal environment and
/// private working directory, and the command's stdout and stderr in that order.
#[cfg(all(windows, target_arch = "aarch64"))]
#[expect(clippy::too_many_arguments, reason = "run_program plus the two explicit output capabilities")]
pub(crate) fn run_confined<'a, R: Resolve + ?Sized>(
    cx: &Cx,
    spawner: &Spawner,
    launch: &Launch<'_>,
    needs: &mut Needs<'a>,
    resolve: &mut R,
    ahead: &[u8],
    alloc: Alloc<'a>,
    streams: [&bstd::out::Out; 2],
) -> Result<Ran, LoopError> {
    let spec = launch.spec(Streams::PIPED, true);
    resolve.watch().see(Step::Started);
    let Started { child, pipes } = spawner.start_served_test(cx, &spec).map_err(LoopError::Start)?;
    let mut held = ForegroundGuard::enter().map_err(LoopError::Signals)?;
    let mut pipes = [pipes.stdout, pipes.stderr];
    let names = ["stdout", "stderr"];
    for (i, pipe) in pipes.iter().enumerate() {
        if pipe.is_none() {
            return Err(LoopError::MissingPipe(names[i]));
        }
    }
    let mut pump = || relay_pipes(
        &mut pipes,
        |i, pipe, buf| pipe.read(buf, Deadline::PASSED).map_err(|why| LoopError::ReadPipe(names[i], why)),
        |i, bytes| {
            streams[i].write_all(cx, bytes).map_err(LoopError::RelayOutput)?;
            streams[i].flush(cx).map_err(LoopError::RelayOutput)
        },
    );
    // The channel cannot wait on anonymous output pipes. Bound idle latency
    // even when a guest writes just after the previous peek.
    let bounds = Bounds { tick: Duration::from_millis(5), ..Bounds::run() };
    let mut inbox = blaze_own::Vec::new_in(alloc);
    let mut out = std::vec::Vec::new_in(alloc);
    let ran = drive_with(child, needs, resolve, ahead, &bounds, &mut held, &mut inbox, &mut out, Plant::None, &mut pump)?;
    // The job permits only one process. It has been reaped, so after all
    // buffered bytes both pipes must report EOF without any further wait.
    while pump()? {}
    for (i, pipe) in pipes.iter().enumerate() {
        if pipe.is_some() {
            return Err(LoopError::PipeStillOpen(names[i]));
        }
    }
    Ok(ran)
}

/// One pipeful per stream per turn, even if a writer continually refills it.
/// A productive turn should poll the protocol without sleeping.
#[cfg(any(test, all(windows, target_arch = "aarch64")))]
fn relay_pipes<P>(
    pipes: &mut [Option<P>; 2],
    mut read: impl FnMut(usize, &P, &mut [u8]) -> Result<bstd::procs::Read, LoopError>,
    mut write: impl FnMut(usize, &[u8]) -> Result<(), LoopError>,
) -> Result<bool, LoopError> {
    use bstd::procs::Read;
    let mut bytes = [0u8; 16 * 1024];
    let mut active = false;
    for (i, slot) in pipes.iter_mut().enumerate() {
        for _ in 0..4 {
            let Some(pipe) = slot.as_ref() else { break };
            match read(i, pipe, &mut bytes)? {
                Read::Bytes(0) | Read::Deadline => break,
                Read::Bytes(n) => {
                    write(i, &bytes[..n])?;
                    active = true;
                }
                Read::Closed => {
                    *slot = None;
                    break;
                }
            }
        }
    }
    Ok(active)
}

/// `child` served from `needs` (asking `resolve`) until it ends, `ahead` written first, the
/// parent's SIGTERM read from `signals`: see the module's doc. The child is taken: its wait
/// and its kill take it in turn, so nothing steps it after its end.
#[expect(clippy::too_many_arguments, reason = "the loop's edge: each argument one handle or buffer of it")]
pub(crate) fn drive<C: RunChild, S: ParentSignals, R: Resolve + ?Sized, A: Allocator>(
    child: C,
    needs: &mut Needs<'_>,
    resolve: &mut R,
    ahead: &[u8],
    bounds: &Bounds,
    signals: &mut S,
    inbox: &mut blaze_own::Vec<u8, A>,
    out: &mut std::vec::Vec<u8, A>,
) -> Result<Ran, LoopError> {
    drive_with(child, needs, resolve, ahead, bounds, signals, inbox, out, Plant::None, || Ok(false))
}

/// Outcome of one non-blocking [`OutFlush::flush`] attempt.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FlushAct {
    /// Proceed with the loop turn (`out` drained, partial write still within bound, or child hung up).
    Continue,
    /// `bounds.until` passed during backpressure; caller must kill `child` and return `LoopError::Deadline`.
    Deadline(Duration),
}

/// Incremental non-blocking wire outbox cursor shared by [`drive_with`] and
/// `own_process::drive_tiered` (Rule 30).
pub(crate) struct OutFlush {
    out_at: usize,
    write_since: Option<Duration>,
}

impl OutFlush {
    pub(crate) const fn new() -> OutFlush {
        OutFlush { out_at: 0, write_since: None }
    }

    /// Validates that `ahead` holds only whole frames and stages it into `out`.
    pub(crate) fn queue_ahead<A: Allocator>(
        &mut self,
        ahead: &[u8],
        out: &mut std::vec::Vec<u8, A>,
    ) -> Result<(), LoopError> {
        out.clear();
        self.out_at = 0;
        self.write_since = None;
        if !ahead.is_empty() {
            let whole = whole_messages(ahead);
            if whole != ahead.len() {
                return Err(LoopError::Child(RunError {
                    step: RunStep::Send,
                    proc: None,
                    fault: RunFault::Channel(ChannelError::NotWhole { at: whole, of: ahead.len() }),
                }));
            }
            out.extend_from_slice(ahead);
        }
        Ok(())
    }

    /// Compacts already-sent prefix bytes out of `out` before appending new frames.
    pub(crate) fn compact<A: Allocator>(&mut self, out: &mut std::vec::Vec<u8, A>) {
        if self.out_at > 0 {
            let rem = out.len().saturating_sub(self.out_at);
            out.copy_within(self.out_at.., 0);
            out.truncate(rem);
            self.out_at = 0;
        }
    }

    /// Returns `true` when unsent bytes remain in `out`.
    pub(crate) fn has_pending(&self, out: &[u8]) -> bool {
        self.out_at < out.len()
    }

    /// Next write-progress deadline if a partial write is currently in progress.
    pub(crate) fn write_bound(&self, write_limit: Duration) -> Deadline {
        self.write_since.map_or(Deadline::NEVER, |since| Deadline::after(since, write_limit))
    }

    /// Attempts one non-blocking `send_some` of pending bytes in `out` to `child`.
    /// When `check_deadline` is `true`, enforces `bounds.until` and `bounds.write` on backpressure.
    pub(crate) fn flush<C: RunChild, A: Allocator>(
        &mut self,
        child: &mut C,
        out: &mut std::vec::Vec<u8, A>,
        bounds: &Bounds,
        open: &mut bool,
        check_deadline: bool,
    ) -> Result<FlushAct, LoopError> {
        if !*open {
            return Ok(FlushAct::Continue);
        }
        let Some(pending) = out.get(self.out_at..) else {
            return Ok(FlushAct::Continue);
        };
        if pending.is_empty() {
            return Ok(FlushAct::Continue);
        }
        match child.send_some(pending, Deadline::PASSED) {
            Ok(Write::Bytes(n)) if n > 0 => {
                self.out_at += n;
                if self.out_at >= out.len() {
                    out.clear();
                    self.out_at = 0;
                    self.write_since = None;
                } else {
                    self.write_since = Some(child.now());
                }
                Ok(FlushAct::Continue)
            }
            Ok(Write::Bytes(_) | Write::Deadline) => {
                let cur = child.now();
                if check_deadline {
                    if bounds.until.passed(cur) {
                        return Ok(FlushAct::Deadline(cur));
                    }
                    let since = *self.write_since.get_or_insert(cur);
                    if cur.saturating_sub(since) >= bounds.write {
                        return Err(LoopError::Child(RunError {
                            step: RunStep::Send,
                            proc: None,
                            fault: RunFault::Channel(ChannelError::WriteDeadline {
                                sent: self.out_at,
                                of: out.len(),
                            }),
                        }));
                    }
                } else {
                    self.write_since.get_or_insert(cur);
                }
                Ok(FlushAct::Continue)
            }
            Err(RunError { fault: RunFault::Channel(ChannelError::Hangup), .. }) => {
                *open = false;
                out.clear();
                self.out_at = 0;
                self.write_since = None;
                Ok(FlushAct::Continue)
            }
            Err(error) => Err(LoopError::Child(error)),
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "`drive` plus the test's plant and optional output relay")]
fn drive_with<C: RunChild, S: ParentSignals, R: Resolve + ?Sized, A: Allocator>(
    mut child: C,
    needs: &mut Needs<'_>,
    resolve: &mut R,
    ahead: &[u8],
    bounds: &Bounds,
    signals: &mut S,
    inbox: &mut blaze_own::Vec<u8, A>,
    out: &mut std::vec::Vec<u8, A>,
    plant: Plant,
    mut pump: impl FnMut() -> Result<bool, LoopError>,
) -> Result<Ran, LoopError> {
    let mut open = true;
    let mut served = 0u64;
    let mut torn = None;
    let mut relay = Relay::new(bounds.grace);
    let mut out_flush = OutFlush::new();
    // Today's start list, queued before any of the program's messages is read (run.md D124),
    // and flushed incrementally alongside reads so arbitrary payload sizes never deadlock.
    out_flush.queue_ahead(ahead, out)?;
    loop {
        let now = child.now();
        if bounds.until.passed(now) {
            let killed = child.kill().map_err(LoopError::Child)?;
            return Err(LoopError::Deadline { at: now, killed: killed.exit });
        }
        // D103: a SIGTERM to the parent ends the program first. Forwarded once; then the
        // program's end is waited for the grace (the parent's own bounded step); then a kill,
        // whose end is the run's status. SIGINT and SIGQUIT never show here: ignored while held.
        let terminate = signals.take_terminate(now);
        match (relay.turn(now, terminate), plant) {
            (RelayAct::Nothing, _) => {}
            (RelayAct::Kill, _) | (RelayAct::Forward, Plant::KillAtOnce) => {
                // A kill reaps: its end is always known.
                let killed = child.kill().map_err(LoopError::Child)?;
                return Ok(Ran { status: status_of(killed.exit), served, torn, terminated: true });
            }
            (RelayAct::Forward, _) => child.terminate().map_err(LoopError::Child)?,
        }
        let grace_end = match plant {
            Plant::GraceUncapped => Deadline::NEVER,
            Plant::None | Plant::DropPartial | Plant::KillAtOnce => relay.bound(),
        };
        let tick_span = if pump()? { Duration::ZERO } else { bounds.tick };
        if let FlushAct::Deadline(at) = out_flush.flush(&mut child, out, bounds, &mut open, true)? {
            let killed = child.kill().map_err(LoopError::Child)?;
            return Err(LoopError::Deadline { at, killed: killed.exit });
        }
        let write_bound = out_flush.write_bound(bounds.write);
        let tick = Deadline::after(now, tick_span).min(bounds.until).min(grace_end).min(write_bound);
        if open {
            let mut try_recv = true;
            let mut recv_deadline = tick;
            if out_flush.has_pending(out) {
                let ready = child.wait_ready(true, true, tick).map_err(LoopError::Child)?;
                if ready.writable && !ready.readable {
                    continue;
                }
                try_recv = ready.readable;
                recv_deadline = Deadline::PASSED;
            }
            if try_recv {
                match child.recv_message(inbox, LONGEST_FRAME, recv_deadline) {
                    Ok(Message::Whole { .. }) => {
                        out_flush.compact(out);
                        // The program is blocked on its need while it is served: the live line may
                        // show, and is erased before the answer frees it.
                        resolve.watch().see(Step::Waits);
                        let taken = needs.serve(resolve, &inbox[..], out).map_err(LoopError::Parent)?;
                        resolve.watch().see(Step::Answers);
                        let prefix = inbox.get(..taken).ok_or_else(|| LoopError::Parent(ParentError::Wire(
                            blaze_launch::wire::WireError::Short { at: inbox.len() },
                        )))?;
                        served += count(prefix).map_err(LoopError::Parent)?;
                        match plant {
                            // The served prefix out, the rest kept in order (`drain` wants the
                            // nightly-only allocator trait of `A`).
                            Plant::None | Plant::KillAtOnce | Plant::GraceUncapped => {
                                let left = inbox.len() - taken;
                                inbox.copy_within(taken.., 0);
                                inbox.truncate(left);
                            }
                            Plant::DropPartial => inbox.clear(),
                        }
                        let _ = out_flush.flush(&mut child, out, bounds, &mut open, false)?;
                        continue;
                    }
                    Ok(Message::Deadline) => {}
                    Ok(Message::Closed) => open = false,
                    Err(RunError { fault: RunFault::Channel(ChannelError::Torn { have, want }), .. }) => {
                        torn = Some((have, want));
                        inbox.clear();
                        open = false;
                    }
                    Err(error) => return Err(LoopError::Child(error)),
                }
            }
            if out_flush.has_pending(out) {
                continue;
            }
        }
        // While the channel is open the read was the wait: one look. Once it closed, the
        // child's end is all that is left: wait for it a tick at a time, by the run's deadline.
        let look = match open {
            true => Deadline::PASSED,
            false => Deadline::after(child.now(), tick_span).min(bounds.until).min(grace_end),
        };
        child = match child.wait(look).map_err(LoopError::Child)? {
            Waited::Ended(ended) => return Ok(Ran { status: status_of(ended.exit), served, torn, terminated: relay.forwarded() }),
            Waited::Running(running) => running,
        };
    }
}

/// How many messages `bytes` holds: what `serve` took, whole ones only, each a four-byte
/// big-endian length and that many bytes (`blaze_launch::wire::split`).
fn count(mut bytes: &[u8]) -> Result<u64, ParentError> {
    let mut n = 0;
    while !bytes.is_empty() {
        let (_, len) = blaze_launch::wire::split(bytes)?
            .ok_or(blaze_launch::wire::WireError::Short { at: bytes.len() })?;
        bytes = bytes.get(len..).ok_or(blaze_launch::wire::WireError::Short { at: bytes.len() })?;
        n += 1;
    }
    Ok(n)
}

#[cfg(test)]
mod tests {
    //! The rules: a Rust program's status is what `std::process::exit` passes "through to the
    //! underlying OS" (library/std/src/process.rs, `exit`), of which the parent sees the low 8
    //! bits (waitpid(2): "WEXITSTATUS(wstatus) returns the exit status of the child. This
    //! consists of the least significant 8 bits of the status argument"); a program ended by a
    //! signal is reported as the shell does (POSIX.1-2017, Shell Command Language 2.8.2: "The
    //! exit status of a command that terminated because it received a signal shall be reported
    //! as greater than 128"; bash and zsh: 128 + its number). Every wait has a deadline (rule
    //! 18): a program that neither asks nor ends is killed at the run's deadline, never waited
    //! for forever.
    //!
    //! The child is the simulation's ([`bstd::procs::SimChild`]): its messages arrive in seeded
    //! pieces at seeded times, so each seed is another interleaving of the loop's reads and
    //! the child's writes.

    #[cfg(unix)]
    use blaze_core::linked::channel::{self, Channel, DeadlineFd};
    #[cfg(unix)]
    use blaze_core::wait::Clock;
    use blaze_ladder::code_records::CodeKey;
    use blaze_launch::Thread;
    use blaze_launch::wire::RecordId;
    use blaze_launch::wire::run::{Needed, Symbol, Up};
    use bstd::procs::{Act, Arrived, OnTerminate, ProcId, Scripted, SimChild, TermChild};

    use super::{
        Alloc, Bounds, Deadline, Duration, Exit, GRACE, LoopError, Needs, ParentError, Plant, Ran,
        Resolve, TICK, WRITE_BOUND, drive_with, relay_pipes,
    };
    #[cfg(unix)]
    use super::{Allocator, Message, RunChild, RunError, RunFault, RunStep, Waited, Write, drive};
    #[cfg(unix)]
    use crate::guarded::Scratch;
    use crate::run_parent::Resolved;

    /// Why these tests drop an error on purpose ([`bstd::error::ignored`]).
    #[derive(Clone, Copy)]
    enum TestIgnore {
        /// A planted-bug run whose failure is the point: it is counted (`planted_failed`), and
        /// the test asserts some seed failed.
        PlantedFailure,
    }

    impl bstd::error::Why for TestIgnore {
        fn id(self) -> &'static str {
            match self {
                TestIgnore::PlantedFailure => "planted-failure: a planted-bug run's error is counted as the plant caught; the test asserts some seed caught it",
            }
        }
    }

    const SEEDS: u64 = 64;

    fn need(symbol: u8, id: u64) -> std::vec::Vec<u8> {
        let mut out = std::vec::Vec::new();
        Up::Need { need: Needed::Symbol(Symbol([symbol; 32])), thread: Thread(1) }.encode(id, &mut out).expect("a need encodes");
        out
    }

    /// The program's three functions: symbol `n` (every byte `n`, 1 to 3) has record `10 n`
    /// and declares nothing; any other symbol is unknown. The loop's tests are about the loop,
    /// so the resolver is a table (run_parent.rs's tests cover the lazy one).
    struct Table;

    impl Resolve for Table {
        fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
            let n = symbol.0[0];
            Ok(match (1..=3).contains(&n) && symbol.0 == [n; 32] {
                true => Resolved::Record { key: CodeKey(blaze_ids::ContentId([n; 32])), record: RecordId([n * 10; 32]), declares: &[], data: &[], named: &[], sent: crate::run_bytes::Sent::NONE },
                false => Resolved::Unknown,
            })
        }
    }

    fn index(_alloc: Alloc<'_>) -> Table {
        Table
    }

    fn bounds(until: Duration) -> Bounds {
        Bounds { tick: TICK, write: WRITE_BOUND, until: Deadline::at(until), grace: GRACE }
    }

    fn run(acts: &[Act<'_>], seed: u64, until: Duration, plant: Plant) -> (Result<Ran, LoopError>, u32, bool, u64, Duration) {
        // One frame a case, made here (its memory the OS's), handed down as a handle.
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the case's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut needs = Needs::new(alloc);
        let mut index = index(alloc);
        let mut child = SimChild::new(acts, seed, ProcId(42));
        let mut inbox = blaze_own::Vec::new_in(alloc);
        let mut out = std::vec::Vec::new_in(alloc);
        let mut signals = Scripted::new(&[]);
        let ran = drive_with(&mut child, &mut needs, &mut index, &[], &bounds(until), &mut signals, &mut inbox, &mut out, plant, || Ok(false));
        (ran, child.answers(), child.killed(), child.trace(), child.now())
    }

    /// What one run with signals left to look at.
    struct Seen {
        ran: Result<Ran, LoopError>,
        killed: bool,
        terminations: u32,
        terminated_at: Option<Duration>,
        killed_at: Option<Duration>,
        taken: Option<Duration>,
        ignored: u32,
    }

    /// `acts` under the loop with `bounds`, the parent's signals arriving as `arrivals` say, the
    /// program answering a SIGTERM as `on` says.
    fn run_signalled(acts: &[Act<'_>], seed: u64, bounds: &Bounds, arrivals: &[(Duration, Arrived)], on: OnTerminate, plant: Plant) -> Seen {
        // One frame a case, made here (its memory the OS's), handed down as a handle.
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the case's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut needs = Needs::new(alloc);
        let mut index = index(alloc);
        let mut child = TermChild::new(SimChild::new(acts, seed, ProcId(42)), on, ProcId(42));
        let mut signals = Scripted::new(arrivals);
        let mut inbox = blaze_own::Vec::new_in(alloc);
        let mut out = std::vec::Vec::new_in(alloc);
        let ran = drive_with(&mut child, &mut needs, &mut index, &[], bounds, &mut signals, &mut inbox, &mut out, plant, || Ok(false));
        Seen {
            ran,
            killed: child.inner().killed(),
            terminations: child.terminations(),
            terminated_at: child.terminated_at(),
            killed_at: child.killed_at(),
            taken: signals.terminate_taken(),
            ignored: signals.ignored(),
        }
    }

    /// Prints "run loop: three functions served, exit 7, in N interleavings". Two threads ask
    /// at once (their needs may share a read), then a third; each first call is answered with
    /// its slot's Declare and its Publish (six messages); the status is the exit's. A loop that
    /// dropped the start of a second message read with the first (the planted bug) leaves a
    /// thread unanswered in some interleaving: the planted run must fail at least once.
    #[test]
    fn three_functions_then_exit_7() {
        let (a, b, c) = (need(1, 0), need(2, 1), need(3, 2));
        let ms = Duration::from_millis;
        let acts = [
            Act::Send { after: ms(1), message: &a },
            Act::Send { after: ms(0), message: &b },
            Act::Await { answers: 4 },
            Act::Send { after: ms(2), message: &c },
            Act::Await { answers: 6 },
            Act::Exit { after: ms(1), status: 7 },
        ];
        let mut traces = std::vec::Vec::new();
        let mut planted_failed = 0;
        for seed in 0..SEEDS {
            let (ran, answers, killed, trace, _) = run(&acts, seed, Duration::from_secs(60), Plant::None);
            assert_eq!(bstd::test::expect_ok(ran), Ran { status: 7, served: 3, torn: None, terminated: false }, "seed {seed}");
            assert_eq!(answers, 6, "seed {seed}: three Declares and three Publishes");
            assert!(!killed, "seed {seed}: a child that ends is never killed");
            traces.push(trace);
            let (planted, ..) = run(&acts, seed, Duration::from_secs(60), Plant::DropPartial);
            match planted {
                Ok(Ran { status: 7, .. }) => {}
                Ok(_) => planted_failed += 1,
                Err(why) => {
                    planted_failed += 1;
                    bstd::error::ignored(why, TestIgnore::PlantedFailure);
                }
            }
        }
        traces.sort_unstable();
        traces.dedup();
        assert!(traces.len() > 1, "the seeds explored more than one interleaving ({} distinct)", traces.len());
        assert!(planted_failed > 0, "the planted bug (a partial message dropped) is caught by some seed");
        println!("run loop: three functions served, exit 7, in {} interleavings", traces.len());
    }

    /// Prints "run loop: a silent child is killed at the run's deadline". A loop that waited
    /// for the child without a deadline would never return; one that returned without killing
    /// it would leave it running.
    #[test]
    fn a_child_that_never_asks_nor_ends_meets_the_deadline() {
        let acts = [Act::Hang];
        for seed in 0..SEEDS {
            let (ran, answers, killed, _, now) = run(&acts, seed, Duration::from_secs(2), Plant::None);
            match ran {
                Err(LoopError::Deadline { at, killed: Exit::Signaled(9) }) => assert!(at >= Duration::from_secs(2)),
                other => panic!("seed {seed}: the run's deadline, not {other:?}"),
            }
            assert!(killed, "seed {seed}: the child is killed at the deadline");
            assert_eq!(answers, 0);
            assert!(now < Duration::from_secs(2) + TICK, "seed {seed}: no wait past the deadline by more than a tick");
        }
        println!("run loop: a silent child is killed at the run's deadline");
    }

    /// Prints "run loop: killed by signal 9 is 137, torn mid-message is 137 with the tear named".
    /// A loop that took the signal's number as an exit status, or that dropped a tear silently
    /// (or failed the run on it instead of reporting the program's own end), fails it.
    #[test]
    fn a_child_killed_by_a_signal() {
        let (a, b) = (need(1, 0), need(2, 1));
        let ms = Duration::from_millis;
        let signalled = [Act::Send { after: ms(1), message: &a }, Act::Await { answers: 2 }, Act::Signal { after: ms(5), signal: 9 }];
        let mid = [
            Act::Send { after: ms(1), message: &a },
            Act::Await { answers: 2 },
            Act::DieMidMessage { after: ms(1), message: &b, keep: 5 },
        ];
        for seed in 0..SEEDS {
            let (ran, answers, killed, ..) = run(&signalled, seed, Duration::from_secs(60), Plant::None);
            assert_eq!(ran.expect("its end"), Ran { status: 137, served: 1, torn: None, terminated: false }, "seed {seed}");
            assert_eq!(answers, 2);
            assert!(!killed);
            let (ran, ..) = run(&mid, seed, Duration::from_secs(60), Plant::None);
            assert_eq!(ran.expect("its end"), Ran { status: 137, served: 1, torn: Some((5, b.len())), terminated: false }, "seed {seed}");
        }
        println!("run loop: killed by signal 9 is 137, torn mid-message is 137 with the tear named");
    }

    /// Prints "run loop: no deadline on the program: an hour's run ends with its own status".
    /// D103: `blaze run`'s bounds put no deadline on the program; a loop that kept one (the
    /// command's, or any) would kill it and return `LoopError::Deadline` instead of status 0.
    #[test]
    fn blaze_runs_bounds_put_no_deadline_on_the_program() {
        let a = need(1, 0);
        let ms = Duration::from_millis;
        let acts = [Act::Send { after: ms(1), message: &a }, Act::Await { answers: 2 }, Act::Exit { after: Duration::from_secs(3600), status: 0 }];
        for seed in 0..4 {
            let seen = run_signalled(&acts, seed, &Bounds::run(), &[], OnTerminate::Ignore, Plant::None);
            assert_eq!(seen.ran.expect("its end"), Ran { status: 0, served: 1, torn: None, terminated: false }, "seed {seed}");
            assert!(!seen.killed, "seed {seed}: never killed");
        }
        println!("run loop: no deadline on the program: an hour's run ends with its own status");
    }

    /// Prints "run loop: SIGTERM forwarded once, heeded, 143, taken within a tick of its
    /// arrival mid-wait". D103: "SIGTERM to the parent ends the program first": the program is
    /// sent SIGTERM (once, though two came) and its own end by it is the status, 128 + 15
    /// (POSIX.1-2017 2.8.2; SIGTERM is 15). The SIGTERM arrives while the loop waits (300 ms,
    /// inside a tick): it is taken at the next look, within [`TICK`]. A loop that killed at
    /// once (the planted bug) reports 137 and must fail for every seed.
    #[test]
    fn a_sigterm_is_forwarded_and_the_programs_end_is_the_status() {
        let a = need(1, 0);
        let ms = Duration::from_millis;
        let acts = [Act::Send { after: ms(1), message: &a }, Act::Await { answers: 2 }, Act::Hang];
        let arrivals = [(ms(300), Arrived::Terminate), (ms(320), Arrived::Terminate)];
        let heed = OnTerminate::Heed { after: ms(5) };
        let bounds = bounds(Duration::from_secs(60));
        let mut planted_failed = 0;
        for seed in 0..SEEDS {
            let seen = run_signalled(&acts, seed, &bounds, &arrivals, heed, Plant::None);
            assert_eq!(seen.ran.expect("its end"), Ran { status: 143, served: 1, torn: None, terminated: true }, "seed {seed}");
            assert!(!seen.killed, "seed {seed}: a program that heeds SIGTERM is not killed");
            assert_eq!(seen.terminations, 1, "seed {seed}: forwarded once");
            let taken = seen.taken.expect("the SIGTERM was taken");
            assert!(taken >= ms(300) && taken <= ms(300) + TICK, "seed {seed}: taken at {taken:?}, within a tick of 300 ms");
            let planted = run_signalled(&acts, seed, &bounds, &arrivals, heed, Plant::KillAtOnce);
            if !matches!(planted.ran, Ok(Ran { status: 143, .. })) {
                planted_failed += 1;
            }
        }
        assert_eq!(planted_failed, SEEDS, "the planted kill-at-once is caught by every seed");
        println!("run loop: SIGTERM forwarded once, heeded, 143, taken within a tick of its arrival mid-wait");
    }

    /// Prints "run loop: a program that ignores SIGTERM is killed exactly at the grace's end".
    /// D103: the parent's own step after the forward is bounded; the grace (1.1 s here, not a
    /// whole number of ticks) passes, the program is killed (137) at its end exactly: every wait
    /// after the forward is capped by it. A loop that did not cap them (the planted bug) kills
    /// on the next tick boundary, 1.25 s after the forward, and must fail for every seed.
    #[test]
    fn a_program_that_ignores_sigterm_is_killed_at_the_grace() {
        let a = need(1, 0);
        let ms = Duration::from_millis;
        let acts = [Act::Send { after: ms(1), message: &a }, Act::Await { answers: 2 }, Act::Hang];
        let arrivals = [(ms(300), Arrived::Terminate)];
        let bounds = Bounds { grace: ms(1100), ..bounds(Duration::from_secs(60)) };
        let mut planted_failed = 0;
        for seed in 0..SEEDS {
            let seen = run_signalled(&acts, seed, &bounds, &arrivals, OnTerminate::Ignore, Plant::None);
            assert_eq!(seen.ran.expect("its end"), Ran { status: 137, served: 1, torn: None, terminated: true }, "seed {seed}");
            assert!(seen.killed, "seed {seed}: killed after the grace");
            let (sent, killed) = (seen.terminated_at.expect("forwarded"), seen.killed_at.expect("killed"));
            assert_eq!(killed - sent, ms(1100), "seed {seed}: the kill comes at the grace's end");
            let planted = run_signalled(&acts, seed, &bounds, &arrivals, OnTerminate::Ignore, Plant::GraceUncapped);
            if planted.killed_at.zip(planted.terminated_at).map(|(k, s)| k - s) != Some(ms(1100)) {
                planted_failed += 1;
            }
        }
        assert_eq!(planted_failed, SEEDS, "the planted uncapped wait is caught by every seed");
        println!("run loop: a program that ignores SIGTERM is killed exactly at the grace's end");
    }

    /// Prints "run loop: SIGINT and SIGQUIT during the waits leave the program its own end".
    /// D103: while the program runs the parent ignores SIGINT and SIGQUIT (the terminal sends
    /// them to the program, which is in the foreground group); here three arrive during the
    /// loop's waits and the program ends by itself with 3: the status is 3, nothing was
    /// forwarded, nothing killed. (The native disposition that makes the parent survive them
    /// is proven by blaze-core run_signals's `held_ignores_catches_and_restores_on_every_path`,
    /// which raises them in its own process; the planted bugs of the two tests above are what
    /// this loop could get wrong with a SIGTERM in the same script.)
    #[test]
    fn interrupts_during_the_wait_leave_the_program_alone() {
        let a = need(1, 0);
        let ms = Duration::from_millis;
        let acts = [Act::Send { after: ms(1), message: &a }, Act::Await { answers: 2 }, Act::Exit { after: ms(600), status: 3 }];
        let arrivals = [(ms(100), Arrived::Interrupt), (ms(120), Arrived::Quit), (ms(400), Arrived::Interrupt)];
        for seed in 0..SEEDS {
            let seen = run_signalled(&acts, seed, &bounds(Duration::from_secs(60)), &arrivals, OnTerminate::Heed { after: ms(1) }, Plant::None);
            assert_eq!(seen.ran.expect("its end"), Ran { status: 3, served: 1, torn: None, terminated: false }, "seed {seed}");
            assert_eq!(seen.terminations, 0, "seed {seed}: nothing forwarded");
            assert!(!seen.killed, "seed {seed}: nothing killed");
            assert_eq!(seen.ignored, 3, "seed {seed}: all three came during the run and were ignored");
        }
        println!("run loop: SIGINT and SIGQUIT during the waits leave the program its own end");
    }

    #[test]
    fn confined_relay_yields_to_the_channel_and_drains_both_binary_tails() {
        use bstd::procs::Read;
        let mut pipes = [Some(()), Some(())];
        let mut reads = [0usize; 2];
        let mut read = |i: usize, _: &(), bytes: &mut [u8]| {
            reads[i] += 1;
            match (i, reads[i]) {
                (0, 1..=7) => {
                    bytes[..2].copy_from_slice(&[0, 0xff]);
                    Ok(Read::Bytes(2))
                }
                (1, 1 | 3) => {
                    bytes[0] = 0xfe;
                    Ok(Read::Bytes(1))
                }
                (1, 2) => Ok(Read::Deadline),
                _ => Ok(Read::Closed),
            }
        };
        let mut sizes = [0usize; 2];
        for (expected, busy) in [([8, 1], true), ([14, 2], true), ([14, 2], false)] {
            let active = bstd::test::expect_ok(relay_pipes(&mut pipes, &mut read, |i, bytes| {
                if i == 0 { assert_eq!(bytes, &[0, 0xff]); } else { assert_eq!(bytes, &[0xfe]); }
                sizes[i] += bytes.len();
                Ok(())
            }));
            assert_eq!(sizes, expected);
            assert_eq!(active, busy);
        }
        assert_eq!(pipes, [None, None]);
    }

    #[cfg(all(windows, target_arch = "aarch64"))]
    #[test]
    fn confined_relay_propagates_a_closed_stderr_sink() {
        use bstd::out::{OutError, OutWhy, Stream};
        let result = relay_pipes(
            &mut [None, Some(())],
            |_, _, _| Ok(bstd::procs::Read::Bytes(1)),
            |i, _| {
                assert_eq!(i, 1);
                Err(LoopError::RelayOutput(OutError { stream: Stream::Err, why: OutWhy::Sink("closed") }))
            },
        );
        assert!(matches!(result, Err(LoopError::RelayOutput(OutError { stream: Stream::Err, .. }))));
    }

    #[cfg(unix)]
    struct StepClock(core::cell::Cell<u64>);

    #[cfg(unix)]
    impl Clock for StepClock {
        fn now(&self) -> Duration {
            let n = self.0.get();
            self.0.set(n + 1);
            Duration::from_millis(n)
        }
    }

    #[cfg(unix)]
    struct SocketChild<'a> {
        parent: Channel,
        peer: Option<Channel>,
        clock: StepClock,
        ahead_len: usize,
        alloc: Alloc<'a>,
        peer_got: Scratch<'a, u8>,
        done: bool,
    }

    #[cfg(unix)]
    impl SocketChild<'_> {
        fn pump_peer(&mut self, drain_all: bool) {
            let Some(peer) = self.peer.as_ref() else {
                return;
            };
            // Drain 16 KiB per step during backpressure (so the parent experiences repeated
            // partial writes), or drain everything currently buffered once waiting for EOF.
            let mut buf = [0u8; 16384];
            loop {
                match peer.end().read_some(&mut buf, Deadline::PASSED, &self.clock) {
                    Ok(channel::Read::Bytes(n)) if n > 0 => {
                        let alloc = self.alloc;
                        with alloc = alloc {
                            self.peer_got.extend_from_slice(&buf[..n]);
                        }
                        if !drain_all {
                            break;
                        }
                    }
                    Ok(channel::Read::Bytes(_) | channel::Read::Closed | channel::Read::Deadline) | Err(_) => break,
                }
            }
            if self.peer_got.len() >= self.ahead_len {
                let mut at = self.ahead_len;
                let mut frames_after_ahead = 0usize;
                while let Some(&[a, b, c, d, ..]) = self.peer_got.get(at..) {
                    let len = bstd::int::idx(u32::from_be_bytes([a, b, c, d]));
                    if len > self.peer_got.len() - at - 4 {
                        break;
                    }
                    at += 4 + len;
                    frames_after_ahead += 1;
                }
                if frames_after_ahead >= 6 {
                    self.peer = None;
                    self.done = true;
                }
            }
        }
    }

    #[cfg(unix)]
    impl RunChild for &mut SocketChild<'_> {
        type Left = ();

        fn now(&self) -> Duration {
            self.clock.now()
        }

        fn recv_message<A: Allocator>(
            &mut self,
            into: &mut blaze_own::Vec<u8, A>,
            most: u32,
            _deadline: Deadline,
        ) -> Result<Message, RunError> {
            self.pump_peer(true);
            self.parent
                .recv_message(into, most, Deadline::PASSED, &self.clock)
                .map_err(|e| RunError { step: RunStep::Recv, proc: None, fault: RunFault::Channel(e) })
        }

        fn send(&mut self, bytes: &[u8], deadline: Deadline) -> Result<(), RunError> {
            self.parent
                .send(bytes, deadline, &self.clock)
                .map_err(|e| RunError { step: RunStep::Send, proc: None, fault: RunFault::Channel(e) })
        }

        fn send_some(&mut self, bytes: &[u8], deadline: Deadline) -> Result<Write, RunError> {
            self.parent
                .send_some(bytes, deadline, &self.clock)
                .map_err(|e| RunError { step: RunStep::Send, proc: None, fault: RunFault::Channel(e) })
        }

        fn wait_ready(
            &mut self,
            want_read: bool,
            want_write: bool,
            _deadline: Deadline,
        ) -> Result<bstd::procs::ChannelReady, RunError> {
            self.pump_peer(false);
            let soon = Deadline::after(self.clock.now(), Duration::from_millis(5));
            self.parent
                .wait_ready(want_read, want_write, soon, &self.clock)
                .map_err(|e| RunError { step: RunStep::Recv, proc: None, fault: RunFault::Channel(e) })
        }

        fn wait(self, _deadline: Deadline) -> Result<bstd::procs::RunWaited<Self>, RunError> {
            self.pump_peer(true);
            if self.done {
                Ok(Waited::Ended(bstd::procs::Reaped { exit: Exit::Exited(0), left: () }))
            } else {
                Ok(Waited::Running(self))
            }
        }

        fn kill(self) -> Result<bstd::procs::Reaped<()>, RunError> {
            Ok(bstd::procs::Reaped { exit: Exit::Signaled(9), left: () })
        }

        fn terminate(&mut self) -> Result<(), RunError> {
            Ok(())
        }
    }

    /// Sends a >1 MiB `ahead` batch across a REAL OS Unix stream socketpair (exceeding even a
    /// tuned 256 KiB kernel buffer by >4x) while the peer end has already written `Up::Need`
    /// requests before draining, proving `drive` interleaves `send_some`, `wait_ready`, and
    /// `recv_message` without deadlock.
    #[cfg(unix)]
    #[test]
    fn large_ahead_across_real_channel_never_deadlocks() {
        use blaze_launch::Slot;
        use blaze_launch::wire::List;
        use blaze_launch::wire::run::{Declared, Down};

        let frame = bstd::mem::Frame::with_reserve(1 << 23, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let (parent, child_end) = channel::pair().expect("socket pair");
        let mut peer_chan = Channel::from_end(DeadlineFd::new(child_end.into_fd(), "peer").expect("peer fd"));
        let clock = StepClock(core::cell::Cell::new(0));
        // Peer writes three Up::Need messages into the real OS socket before draining any `ahead`.
        for msg in [need(1, 1000), need(2, 1001), need(3, 1002)] {
            peer_chan.send(&msg, Deadline::after(clock.now(), Duration::from_secs(5)), &clock).expect("peer send");
        }

        // Build >1 MiB of valid `Down::Declare` frames in `ahead` (exceeds even a 256 KiB buffer).
        let mut ahead = crate::run_parent::wire_out(alloc);
        let mut pairs = with alloc = alloc { Scratch::with_capacity(64) };
        for batch in 0u32..500 {
            pairs.clear();
            for j in 0u32..64 {
                let id = batch * 64 + j + 100;
                let mut sym = [0u8; 32];
                sym[..4].copy_from_slice(&id.to_le_bytes());
                with alloc = alloc {
                    pairs.push(Declared { symbol: Symbol(sym), slot: Slot(id) });
                }
            }
            Down::Declare { pairs: List::of(&pairs) }.encode(u64::from(batch) + 1, &mut ahead).expect("encode ahead");
        }
        assert!(ahead.len() > 1024 * 1024, "ahead must exceed 1 MiB (got {})", ahead.len());

        let mut needs = Needs::new(alloc);
        let mut resolver = Table;
        let mut child = SocketChild {
            parent,
            peer: Some(peer_chan),
            clock,
            ahead_len: ahead.len(),
            alloc,
            peer_got: with alloc = alloc { Scratch::with_capacity(ahead.len() + 1024) },
            done: false,
        };
        let mut signals = Scripted::new(&[]);
        let mut inbox = blaze_own::Vec::new_in(alloc);
        let mut out = crate::run_parent::wire_out(alloc);
        let b = Bounds { tick: Duration::from_millis(50), write: Duration::from_secs(5), until: Deadline::after(child.clock.now(), Duration::from_secs(10)), grace: GRACE };
        let ran = drive(&mut child, &mut needs, &mut resolver, &ahead, &b, &mut signals, &mut inbox, &mut out)
            .expect("large >1 MiB ahead across real channel must never deadlock");
        assert_eq!(ran, Ran { status: 0, served: 3, torn: None, terminated: false });
        assert_eq!(&child.peer_got[..ahead.len()], &ahead[..], "all >1 MiB of ahead arrived byte-for-byte");
    }

    /// Proves `ForegroundGuard::enter()` coexists cleanly with an already-installed
    /// `CommandInterrupt` (never returning `SignalError::AlreadyHeld`): while the foreground
    /// interactive child runs, `SIGINT` is forwarded/ignored by the parent and `SIGTERM` is taken
    /// by `ParentSignals::take_terminate`; once dropped, `CommandInterrupt` resumes cancelling on
    /// 1st `SIGINT`.
    #[cfg(unix)]
    #[test]
    fn foreground_guard_coexists_with_command_interrupt_and_relays_sigterm() {
        use blaze_sys::posix::signal as sig;
        use bstd::procs::{By, CommandInterrupt, CommandInterruptOpts, ForegroundGuard, ParentSignals};

        // Ensure SIGINT and SIGTERM start as SIG_DFL (e.g. if an older test runner spawned us
        // with SIG_IGN inherited across execve).
        let _ = sig::reset_default(sig::SIGINT);
        let _ = sig::reset_default(sig::SIGTERM);

        let Ok(cmd) = CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(false) }) else {
            panic!("install CommandInterrupt");
        };
        let token = cmd.token();
        {
            let Ok(mut fg) = ForegroundGuard::enter() else {
                panic!("ForegroundGuard must coexist with CommandInterrupt");
            };
            let _ = sig::raise_signal(sig::SIGINT);
            assert!(!token.is_cancelled(), "SIGINT while foreground child runs must not cancel parent");
            assert!(!fg.take_terminate(Duration::ZERO));

            let _ = sig::raise_signal(sig::SIGTERM);
            assert!(fg.take_terminate(Duration::ZERO), "SIGTERM must be delivered to run_loop Relay");
            assert!(!fg.take_terminate(Duration::ZERO), "SIGTERM taken once");
        }
        // Back in Command mode after ForegroundGuard drops: 1st SIGINT cancels immediately.
        let _ = sig::raise_signal(sig::SIGINT);
        assert!(token.is_cancelled());
        assert_eq!(token.reason(), Some(By::Interrupt));
        assert_eq!(token.exit_code(), Some(130));
    }
}
