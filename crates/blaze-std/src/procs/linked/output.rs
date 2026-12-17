//! A program run to its end with what it wrote kept ([`Spawner::output`]): the one call that
//! replaces Rust std's `Command::new(..).output()` (and `.status()`, with both streams
//! [`Collect::Null`] or [`Collect::Inherit`]).
//!
//! It is not a second way to start a process: it is [`Spawner::start`] (blaze-core's one
//! linked start) and a read of the pipes that start gives, so the child is what every linked
//! child is. It leads its own process group unless asked not to, the kernel (Linux) or the
//! channel's hang-up (macOS) ends it at this process's death ([`ParentDeath::STRONGEST`]), and on
//! every return or unwind before its end it is killed and reaped. Every read and wait is capped by
//! the task's deadline (`cx`), and one passing first is [`OutputFault::Run`] carrying
//! [`crate::Stopped::Deadline`] (the child killed).
//!
//! **Spelling.** The program, its arguments, its environment and its directory are the host's
//! spellings ([`HostPath`], [`OsStr`], [`RootedPath`]), checked once by [`OutputSpec::new`]: no
//! NUL anywhere, an environment name non-empty and without `=`. Until blaze-core's `Command`
//! holds bytes (it holds Rust std's `OsString`, made here from text), a part that is not UTF-8
//! is refused at the run, naming the part ([`PartFault::NotText`]): never a lossy copy.
//!
//! **How it reads.** The decisions (which pipe next, when to look for the end, when the group
//! is killed, when it is done, a stream past its most) are a sans-IO core, [`Collector`],
//! tested on a scripted child with a planted bug ([`CollectPlant`]); [`Spawner::output`] is its
//! thin driver. The two pipes are read in turns of [`SLICE`] each, as the hermetic run's port
//! reads them (procs/hermetic/native.rs): blaze-core has no wait on two descriptors of a child
//! at once yet (the report of this piece names it).

use core::time::Duration;

use blaze_core::wait::Deadline;
use blaze_own::{
    Alloc, DropWith, HostPath, LinearGuard, OsStr, RootedPath,
    cap::Vec,
    planted::{NoPlant, Planted, Plants},
};
use blaze_text::{PutDisplay as _, Put, Show, Shown, Writes as _};

use super::{
    Exit, Spawner, Waited,
    run::{Input, Output, ParentDeath, Pipes, Read, Run, RunError, RunSpec, Started, Streams},
};
use crate::{Stopped, cx::Cx};

#[cfg(test)]
mod tests;

/// How long one pipe is read before the other is looked at (the hermetic port's slice).
pub const SLICE: Duration = Duration::from_millis(2);

/// The span a wait of [`Spawner::output`] is named by in a [`Stopped`].
const OUTPUT_SPAN: &str = "bstd::procs output";

/// `SIGKILL`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
const SIGKILL: i32 = 9;

/// What becomes of one of the child's standard output and error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Collect {
    /// Piped and kept, at most `most` bytes: one more is [`OutputFault::TooMuch`] (the child
    /// killed), never a cut.
    Keep { most: usize },
    /// `/dev/null`: dropped.
    Null,
    /// This process's own descriptor (1 or 2): the command's terminal, kept by nobody.
    Inherit,
}

impl Collect {
    /// The stream a linked start is asked for.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn output(self) -> Output {
        match self {
            Collect::Keep { .. } => Output::Pipe,
            Collect::Null => Output::Null,
            Collect::Inherit => Output::Inherit,
        }
    }

    /// The most kept bytes: none for a stream that is not kept.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn most(self) -> Option<usize> {
        match self {
            Collect::Keep { most } => Some(most),
            Collect::Null | Collect::Inherit => None,
        }
    }
}

/// The fields of an [`OutputSpec`] (rule 83: choices required, tunables defaulted).
pub struct OutputOpts<'a> {
    /// The program: a path, or a name found on `env`'s `PATH` (blaze-core's start).
    pub program: &'a HostPath,
    /// Its `argv[0]` where it is not `program`'s spelling.
    pub arg0: Option<&'a OsStr> = None,
    /// `argv[1..]`.
    pub args: &'a [&'a OsStr],
    /// Its whole environment: exactly these pairs, nothing of this process's inherited.
    pub env: &'a [(&'a OsStr, &'a OsStr)],
    /// Its directory: rooted, so it names one place whatever this process's directory is.
    pub dir: &'a RootedPath,
    /// Its standard input: `/dev/null` or this process's own. Bytes handed to it are not
    /// offered yet: blaze-core's linked start has no piped input (the report names it).
    pub stdin: Input,
    pub stdout: Collect,
    pub stderr: Collect,
    /// Whether it leads a process group of its own: then what it starts is killed with it,
    /// and, once it has ended, what it left holding a kept pipe is killed too.
    pub own_group: bool = true,
    /// What ends it at this process's death without its drop.
    pub parent_death: ParentDeath = ParentDeath::STRONGEST,
}

/// What to run with [`Spawner::output`], checked: made only by [`OutputSpec::new`], so holding
/// one is the proof its spellings were checked (rule 74).
#[derive(Clone, Copy)]
pub struct OutputSpec<'a> {
    program: &'a HostPath,
    arg0: Option<&'a OsStr>,
    args: &'a [&'a OsStr],
    env: &'a [(&'a OsStr, &'a OsStr)],
    dir: &'a RootedPath,
    stdin: Input,
    stdout: Collect,
    stderr: Collect,
    own_group: bool,
    parent_death: ParentDeath,
}

/// Which part of a spec a refusal names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    Program,
    Arg0,
    /// `args[at]`.
    Arg(u32),
    /// The name of `env[at]`.
    EnvName(u32),
    /// The value of `env[at]`.
    EnvValue(u32),
    Dir,
}

/// What is wrong with a part.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PartFault {
    /// It is empty (a program, an environment name).
    Empty,
    /// It holds a NUL byte, which no exec can pass.
    Nul,
    /// An environment name holds `=`.
    Equals,
    /// Not UTF-8 from byte `valid_up_to`: refused until blaze-core's `Command` holds bytes.
    NotText { valid_up_to: usize },
}

/// One of the child's two output streams.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutStream {
    Stdout,
    Stderr,
}

impl OutStream {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn at(self) -> usize {
        match self {
            OutStream::Stdout => 0,
            OutStream::Stderr => 1,
        }
    }

    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn name(self) -> &'static str {
        match self {
            OutStream::Stdout => "standard output",
            OutStream::Stderr => "standard error",
        }
    }
}

/// How [`OutputSpec::new`] or [`Spawner::output`] failed.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum OutputFault {
    /// A part of the spec is refused.
    Part { part: Part, why: PartFault },
    /// The child's start, a read of a pipe or its wait failed, or the task's deadline passed
    /// first ([`crate::procs::RunFault::Stopped`]).
    Run(RunError),
    /// `stream` wrote more than its `most` bytes: the child was killed.
    TooMuch { stream: OutStream, most: usize },
    /// No memory for the scratch lists or the kept bytes (the arena named, the bytes asked).
    Stopped(Stopped),
    /// The collector asked to wait for a child that was already reaped: a bug of this module,
    /// named, never a wait for nothing.
    Reaped,
}

/// A failed [`OutputSpec::new`] or [`Spawner::output`]: the program and how.
#[derive(Clone, PartialEq, Eq)] // clone: an error
pub struct OutputError<'a> {
    pub program: &'a HostPath,
    pub fault: OutputFault,
}

/// `HostPath` has no `Debug`: the form `unwrap` and `assert_eq!` print is the `Show` text.
impl core::fmt::Debug for OutputError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl Show for OutputError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bstd::procs output of ").show(self.program).str(": ");
        match &self.fault {
            OutputFault::Part { part, why } => {
                match part {
                    Part::Program => out.str("the program"),
                    Part::Arg0 => out.str("argv[0]"),
                    Part::Arg(at) => out.str("argument ").int(*at),
                    Part::EnvName(at) => out.str("the name of environment pair ").int(*at),
                    Part::EnvValue(at) => out.str("the value of environment pair ").int(*at),
                    Part::Dir => out.str("the directory"),
                };
                match why {
                    PartFault::Empty => out.str(" is empty"),
                    PartFault::Nul => out.str(" holds a NUL byte, which no exec passes"),
                    PartFault::Equals => out.str(" holds `=`"),
                    PartFault::NotText { valid_up_to } => out
                        .str(" is not UTF-8 from byte ")
                        .int(*valid_up_to)
                        .str(" (blaze-core's Command holds text until it holds bytes)"),
                };
            }
            OutputFault::Run(error) => {
                out.put_display(error);
            }
            OutputFault::TooMuch { stream, most } => {
                out.str("its ").str(stream.name()).str(" passed its most of ").int(*most).str(" bytes; it was killed");
            }
            OutputFault::Stopped(stopped) => {
                out.put_display(stopped);
            }
            OutputFault::Reaped => {
                out.str("the collector asked to wait for a child already reaped (a bug of bstd::procs output)");
            }
        }
    }
}

/// The bridge `core::error::Error` needs: the text is `Show`'s.
impl core::fmt::Display for OutputError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for OutputError<'_> {}

/// What [`Spawner::output`] gives: how the program ended and what it wrote to the streams kept
/// ([`Collect::Keep`]; empty for the others). Release both streams with the run's allocator.
#[blaze::linear]
pub struct Collected {
    pub exit: Exit,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl<'a> DropWith<Alloc<'a>> for Collected {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.stdout, self.stderr).drop_with(alloc);
    }
}

/// `part` refused for `why`.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
const fn part(part: Part, why: PartFault) -> OutputFault {
    OutputFault::Part { part, why }
}

#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn has_byte(bytes: &[u8], needle: u8) -> bool {
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b == needle {
            return true;
        }
        i = i.wrapping_add(1);
    }
    false
}

/// `bytes` holds no NUL.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn no_nul(bytes: &[u8], at: Part) -> Result<(), OutputFault> {
    if has_byte(bytes, 0) {
        Err(part(at, PartFault::Nul))
    } else {
        Ok(())
    }
}

impl<'a> OutputSpec<'a> {
    /// The spec, checked once: the program non-empty, no NUL in any part, each environment
    /// name non-empty and without `=`. One pass over the spec's bytes; allocates nothing. A
    /// refusal names the part ([`OutputFault::Part`]).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new(opts: OutputOpts<'a>) -> Result<OutputSpec<'a>, OutputError<'a>> {
        let refuse = |fault| OutputError { program: opts.program, fault };
        let program = opts.program.as_bytes();
        if program.is_empty() {
            return Err(refuse(part(Part::Program, PartFault::Empty)));
        }
        no_nul(program, Part::Program).map_err(refuse)?;
        if let Some(arg0) = opts.arg0 {
            no_nul(arg0.as_bytes(), Part::Arg0).map_err(refuse)?;
        }
        let mut at = 0usize;
        while let Some(arg) = opts.args.get(at) {
            no_nul(arg.as_bytes(), Part::Arg(u32::try_from(at).unwrap_or(u32::MAX))).map_err(refuse)?;
            at = at.wrapping_add(1);
        }
        let mut at = 0usize;
        while let Some((name, value)) = opts.env.get(at) {
            let idx = u32::try_from(at).unwrap_or(u32::MAX);
            let name = name.as_bytes();
            if name.is_empty() {
                return Err(refuse(part(Part::EnvName(idx), PartFault::Empty)));
            }
            no_nul(name, Part::EnvName(idx)).map_err(refuse)?;
            if has_byte(name, b'=') {
                return Err(refuse(part(Part::EnvName(idx), PartFault::Equals)));
            }
            no_nul(value.as_bytes(), Part::EnvValue(idx)).map_err(refuse)?;
            at = at.wrapping_add(1);
        }
        no_nul(opts.dir.as_host_path().as_bytes(), Part::Dir).map_err(refuse)?;
        Ok(OutputSpec {
            program: opts.program,
            arg0: opts.arg0,
            args: opts.args,
            env: opts.env,
            dir: opts.dir,
            stdin: opts.stdin,
            stdout: opts.stdout,
            stderr: opts.stderr,
            own_group: opts.own_group,
            parent_death: opts.parent_death,
        })
    }

    /// The program it runs.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn program(&self) -> &'a HostPath {
        self.program
    }

    /// The streams a linked start is asked for.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn streams(&self) -> Streams {
        Streams { stdin: self.stdin, stdout: self.stdout.output(), stderr: self.stderr.output() }
    }
}

/// `text` as UTF-8, or the part refused.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn text(text: &OsStr, at: Part) -> Result<&str, OutputFault> {
    text.to_str().map_err(|why| part(at, PartFault::NotText { valid_up_to: why.valid_up_to }))
}

/// The bugs a control plants in the [`Collector`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CollectPlant {
    /// The code as it is.
    None,
    /// Done at the child's end, with a kept pipe still open: what it wrote just before it ended
    /// (still in the pipe) is lost.
    DoneAtExit,
    /// A stream's most checked one byte late: `most + 1` bytes kept.
    MostOffByOne,
}

impl Plants for CollectPlant {}

/// What a [`Collector`] asks its driver to do next.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// Read `stream`'s pipe for one [`SLICE`] (or until the task's deadline).
    Read(OutStream),
    /// Look whether the child has ended, without waiting.
    Look,
    /// `SIGKILL` to the ended child's group: what it left holding a kept pipe.
    KillGroup,
    /// Wait for the child's end, until the task's deadline: no kept pipe is open.
    Wait,
    /// Done: it ended so, and every kept pipe is closed.
    Done(Exit),
}

/// What a read of a pipe gave.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Got {
    Bytes(usize),
    /// The pipe closed: the child and all it started let go of it.
    Closed,
    /// Nothing within the slice.
    Nothing,
}

/// The sans-IO core of [`Spawner::output`]: which pipe is read next, when the child's end is
/// looked for, when its group is killed, when it is done, and a stream past its most. It does
/// no IO and allocates nothing; each step is a few compares. The driver answers each [`Step`]
/// with [`Collector::read`], [`Collector::ended`] or [`Collector::killed`].
pub struct Collector<P = NoPlant> {
    /// Whether each stream's pipe is still open (a stream not kept never is).
    open: [bool; 2],
    kept: [usize; 2],
    most: [usize; 2],
    exit: Option<Exit>,
    own_group: bool,
    killed: bool,
    /// The turn: 0 and 1 read a stream, 2 looks for the end.
    turn: u8,
    plant: P,
}

impl<P: Planted<CollectPlant>> Collector<P> {
    /// A collector of a child whose streams are `stdout` and `stderr`, leading its own group
    /// where `own_group`. No cost beyond its few words.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new(stdout: Collect, stderr: Collect, own_group: bool, plant: P) -> Collector<P> {
        Collector {
            open: [stdout.most().is_some(), stderr.most().is_some()],
            kept: [0, 0],
            most: [stdout.most().unwrap_or(0), stderr.most().unwrap_or(0)],
            exit: None,
            own_group,
            killed: false,
            turn: 0,
            plant,
        }
    }

    /// The next step. Pure: asking twice gives the same answer.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn next(&self) -> Step {
        let [out_open, err_open] = self.open;
        let any_open = out_open || err_open;
        if let Some(exit) = self.exit {
            if !any_open || self.plant.has(CollectPlant::DoneAtExit) {
                return Step::Done(exit);
            }
            if self.own_group && !self.killed {
                return Step::KillGroup;
            }
            return Step::Read(self.open_from(self.turn));
        }
        if !any_open {
            return Step::Wait;
        }
        match self.turn {
            2 => Step::Look,
            turn => Step::Read(self.open_from(turn)),
        }
    }

    /// The first open stream from turn `turn` (0 or 1) on; stdout when both are closed (never
    /// asked so: `next` reads only while one is open).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn open_from(&self, turn: u8) -> OutStream {
        match (turn, self.open) {
            (1, [_, true]) | (0, [false, true]) | (2, [false, true]) => OutStream::Stderr,
            _ => OutStream::Stdout,
        }
    }

    /// The turn after a read of `stream`.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn after_read(&mut self, stream: OutStream) {
        let [_, err_open] = self.open;
        self.turn = match (stream, err_open) {
            (OutStream::Stdout, true) => 1,
            (OutStream::Stdout, false) | (OutStream::Stderr, _) => 2,
        };
    }

    /// What the read of `stream` asked for gave. More than its most is
    /// [`OutputFault::TooMuch`]: the driver drops the child (killed) and returns it.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn read(&mut self, stream: OutStream, got: Got) -> Result<(), OutputFault> {
        let at = stream.at();
        match got {
            Got::Bytes(len) => {
                let prev = self.kept.get(at).copied().unwrap_or(0);
                let limit = self.most.get(at).copied().unwrap_or(0);
                let kept = prev.saturating_add(len);
                let most = match self.plant.has(CollectPlant::MostOffByOne) {
                    true => limit.saturating_add(1),
                    false => limit,
                };
                if kept > most {
                    return Err(OutputFault::TooMuch { stream, most: limit });
                }
                if let Some(slot) = self.kept.get_mut(at) {
                    *slot = kept;
                }
            }
            Got::Closed => {
                if let Some(slot) = self.open.get_mut(at) {
                    *slot = false;
                }
            }
            Got::Nothing => {}
        }
        self.after_read(stream);
        Ok(())
    }

    /// What a [`Step::Look`] or [`Step::Wait`] found: the child ended so (`None`: still
    /// running, after a look).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn ended(&mut self, exit: Option<Exit>) {
        if exit.is_some() {
            self.exit = exit;
        }
        self.turn = 0;
    }

    /// The [`Step::KillGroup`] was done.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn killed(&mut self) {
        self.killed = true;
    }

    /// The bytes kept of `stream` so far.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn kept(&self, stream: OutStream) -> usize {
        let [out, err] = self.kept;
        match stream {
            OutStream::Stdout => out,
            OutStream::Stderr => err,
        }
    }
}

/// `SIGKILL` to the group `group` of a child already reaped. A group already gone (`ESRCH`; on
/// macOS also `EPERM` for a group whose members all ended) is the end the kill asks for; any
/// other answer is named, with its errno.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn kill_reaped_group(id: crate::procs::ProcId) -> Result<(), RunError> {
    let group = match i32::try_from(id.0) {
        Ok(pid) if pid > 0 => pid,
        Ok(_) | Err(_) => return Err(RunError {
            step: super::run::RunStep::Kill,
            proc: Some(id),
            fault: super::run::RunFault::Host { what: "invalid child process group", os: 0 },
        }),
    };
    #[cfg(target_os = "macos")]
    let killed = blaze_sys::seatbelt::kill_group(group, SIGKILL);
    #[cfg(target_os = "linux")]
    let killed = blaze_sys::linux::kill_group(group, SIGKILL as u32);
    match killed {
        Ok(()) | Err(blaze_sys::Errno::Srch) => Ok(()),
        #[cfg(target_os = "macos")]
        Err(blaze_sys::Errno::Perm) => Ok(()),
        Err(errno) => Err(RunError {
            step: super::run::RunStep::Kill,
            proc: Some(id),
            fault: super::run::RunFault::Host { what: "killpg (what the ended child left in its group)", os: i32::from(errno.raw()) },
        }),
    }
}

impl Spawner {
    /// `spec` run to its end: started linked ([`Spawner::start`]), its kept streams read until
    /// closed into `alloc`, its end waited for, all by `cx`'s deadline. How it ended and what it
    /// wrote.
    ///
    /// Cost: one linked start (a `posix_spawn`, blaze-core's), the program's argument and
    /// environment lists as text in `cx`'s frame (one pointer pair each), and the kept bytes in
    /// `alloc` (grown by doubling, at most each stream's `most`); the pipes are read in turns of
    /// [`SLICE`], so a child that writes nothing for a while is looked at every few ms.
    ///
    /// On failure the child, if started, is killed and reaped before this returns: a part not
    /// UTF-8 ([`PartFault::NotText`]), a start blaze-core refuses, a read or wait that fails, the
    /// task's deadline passing first ([`OutputFault::Run`]), a stream past its most
    /// ([`OutputFault::TooMuch`]), or no memory ([`OutputFault::Stopped`]).
    pub fn output<'s>(&self, cx: &Cx, spec: &OutputSpec<'s>) -> Result<Collected, OutputError<'s>>
    using alloc: Alloc<'_>
    {
        let refuse = |fault| OutputError { program: spec.program, fault };
        let scratch = Alloc::of(cx.frame());
        let program = text(spec.program.as_os_str(), Part::Program).map_err(refuse)?;
        let arg0 = match spec.arg0 {
            Some(arg0) => Some(text(arg0, Part::Arg0).map_err(refuse)?),
            None => None,
        };
        let mut args = LinearGuard::new(Vec::new(), |v| v.drop_with(scratch));
        let mut env = LinearGuard::new(Vec::new(), |v| v.drop_with(scratch));
        with alloc = scratch {
            texts(&mut args, spec.args).map_err(refuse)?;
            env_texts(&mut env, spec.env).map_err(refuse)?;
        }
        let dir = text(spec.dir.as_host_path().as_os_str(), Part::Dir).map_err(refuse)?;
        let run = RunSpec {
            program,
            arg0,
            args: &args,
            env: &env,
            dir,
            streams: spec.streams(),
            own_group: spec.own_group,
            parent_death: spec.parent_death,
        };
        let started = self.start(cx, &run).map_err(|error| refuse(OutputFault::Run(error)))?;
        self.collect(cx, started, spec, NoPlant).map_err(refuse)
    }

    /// The driver of [`Collector`] over a started child: each step done, its answer fed back.
    fn collect<P: Planted<CollectPlant>>(
        &self,
        cx: &Cx,
        started: Started<Run>,
        spec: &OutputSpec<'_>,
        plant: P,
    ) -> Result<Collected, OutputFault> using alloc: Alloc<'_> {
        let Started { child, pipes: Pipes { stdout, stderr } } = started;
        let group = child.id();
        let task = cx.deadline();
        let mut core = Collector::new(spec.stdout, spec.stderr, spec.own_group, plant);
        let mut kept = LinearGuard::new((Vec::new(), Vec::new()), |streams| streams.drop_with(alloc));
        let mut buf = [0u8; 4096];
        // The child while it runs; dropped (killed and reaped) on every early return.
        let mut running = Some(child);
        loop {
            match core.next() {
                Step::Read(stream) => {
                    let pipe = match stream {
                        OutStream::Stdout => stdout.as_ref(),
                        OutStream::Stderr => stderr.as_ref(),
                    };
                    let Some(pipe) = pipe else {
                        core.read(stream, Got::Closed)?;
                        continue;
                    };
                    let slice = Deadline::at(self.io.now().saturating_add(SLICE));
                    let got = match pipe.read(&mut buf, slice).map_err(OutputFault::Run)? {
                        Read::Bytes(len) => Got::Bytes(len),
                        Read::Closed => Got::Closed,
                        Read::Deadline => Got::Nothing,
                    };
                    core.read(stream, got)?;
                    if let Got::Bytes(len) = got {
                        let into = match stream {
                            OutStream::Stdout => &mut kept.0,
                            OutStream::Stderr => &mut kept.1,
                        };
                        into.try_extend_from_slice(&buf[..len])
                            .map_err(|_| OutputFault::Stopped(Stopped::OutOfMemory { arena: OUTPUT_SPAN, asked: len }))?;
                    }
                }
                Step::Look => {
                    let child = running.take().ok_or(OutputFault::Reaped)?;
                    match child.wait(Deadline::at(self.io.now())).map_err(OutputFault::Run)? {
                        Waited::Ended(exit) => core.ended(Some(exit)),
                        Waited::Running(child) => {
                            running = Some(child);
                            core.ended(None);
                        }
                    }
                }
                Step::Wait => {
                    let child = running.take().ok_or(OutputFault::Reaped)?;
                    match child.wait(task).map_err(OutputFault::Run)? {
                        Waited::Ended(exit) => core.ended(Some(exit)),
                        // Still running at the task's deadline: dropped here, killed and reaped.
                        Waited::Running(_) => {
                            return Err(OutputFault::Stopped(Stopped::Deadline { span: OUTPUT_SPAN, at: task.get() }));
                        }
                    }
                }
                Step::KillGroup => {
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    kill_reaped_group(group).map_err(OutputFault::Run)?;
                    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                    let _ = group;
                    core.killed();
                }
                Step::Done(exit) => {
                    let (stdout, stderr) = LinearGuard::dismiss(kept);
                    return Ok(Collected { exit, stdout, stderr });
                }
            }
        }
    }
}

/// `parts` as text for [`RunSpec::args`].
fn texts<'p>(out: &mut Vec<&'p str>, parts: &[&'p OsStr]) -> Result<(), OutputFault> using alloc: Alloc<'_> {
    out.try_reserve(parts.len())
        .map_err(|_| OutputFault::Stopped(Stopped::OutOfMemory { arena: OUTPUT_SPAN, asked: parts.len() * size_of::<&str>() }))?;
    for (at, arg) in parts.iter().enumerate() {
        out.push(text(arg, Part::Arg(u32::try_from(at).unwrap_or(u32::MAX)))?);
    }
    Ok(())
}

/// `pairs` as text for [`RunSpec::env`].
fn env_texts<'p>(out: &mut Vec<(&'p str, &'p str)>, pairs: &[(&'p OsStr, &'p OsStr)]) -> Result<(), OutputFault>
using alloc: Alloc<'_>
{
    out.try_reserve(pairs.len())
        .map_err(|_| OutputFault::Stopped(Stopped::OutOfMemory { arena: OUTPUT_SPAN, asked: pairs.len() * size_of::<(&str, &str)>() }))?;
    for (at, (name, value)) in pairs.iter().enumerate() {
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        out.push((text(name, Part::EnvName(at))?, text(value, Part::EnvValue(at))?));
    }
    Ok(())
}
