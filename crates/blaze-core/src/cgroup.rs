//! The memory backstop of a spawned process on Linux (docs/plan.md section 4, "Hard
//! backstop"): a cgroup v2 of its own, with `memory.max` at its limit and no swap, which the
//! child joins before its program runs, so the kernel holds it (and whatever it starts) to the
//! limit whatever admission estimated.
//!
//! The cgroups are made under the daemon's own cgroup, which must be delegated to it (systemd's
//! `Delegate=yes`, or a container's cgroup namespace). A cgroup with processes in it cannot
//! enable controllers for its children (the "no internal processes" rule), so the daemon first
//! moves itself into a leaf `daemon` of its cgroup, once, and makes each process's cgroup a
//! sibling of that leaf.

use std::{
    ffi::{CStr, CString, OsStr},
    fs::OpenOptions,
    io::{self, Read as _, Write as _},
    os::{
        fd::AsRawFd as _,
        unix::{ffi::OsStrExt as _, fs::FileExt as _},
    },
    path::{Path, PathBuf},
    sync::{
        LazyLock, OnceLock,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
    time::Duration,
};

use blaze_mem::scratch;
use blaze_queue::ArrayQueue;
use crate::lock::Lock;

use crate::wait::{Clock as _, Deadline};

static MADE: AtomicU64 = AtomicU64::new(0);

/// Whether a cgroup made here was seen to have `memory.max` and `memory.peak`.
static KERNEL_CHECKED: AtomicBool = AtomicBool::new(false);

/// The cgroup each process's cgroup is made in, once readied.
static PARENT: OnceLock<PathBuf> = OnceLock::new();

/// Held while [`PARENT`] is readied, so that one thread readies it.
static READYING: Lock<()> = Lock::new("core.cgroup.readying", ());

/// The paths of cgroups that ended, each taken by one made after: a spawn's cgroup allocates
/// nothing once as many have ended as run at once.
// alloc: the queue's `SPARES` slots, once a process
static SPARE: LazyLock<ArrayQueue<Vec<u8>, std::alloc::Global>> =LazyLock::new(|| ArrayQueue::new(SPARES));

/// The most paths kept in [`SPARE`].
const SPARES: usize = 64;

/// What follows a cgroup's directory in its path.
const PROCS: &[u8] = b"/cgroup.procs\0";

/// How long a cgroup's end waits for what it killed to be gone.
const EMPTYING: Duration = Duration::from_secs(10);

pub(crate) struct Cgroup {
    /// Its directory, then [`PROCS`]: its cgroup.procs, NUL-terminated.
    path: CString,
}

impl Cgroup {
    /// A cgroup v2 of its own, under the daemon's own cgroup (read from /proc/self/cgroup,
    /// under the cgroup2 mount found in /proc/self/mountinfo), with memory.max = limit and
    /// memory.swap.max = 0. An error naming why where none can be made (no cgroup2, the
    /// daemon's cgroup not delegated, the memory controller not enabled for children): the
    /// spawn then fails, never runs without its limit.
    pub(crate) fn new(limit: u64) -> io::Result<Cgroup> {
        let parent = parent()?;
        let n = MADE.fetch_add(1, Ordering::Relaxed);
        let spare = SPARE.pop();
        // alloc: once per cgroup run at once; each one's path is kept for the next after.
        let mut path = spare.unwrap_or_default();
        path.clear();
        path.extend_from_slice(parent.as_os_str().as_bytes());
        write!(path, "/blaze-{}-{n}", blaze_sys::posix::thread::getpid())?;
        path.extend_from_slice(PROCS);
        let path = CString::from_vec_with_nul(path)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        let at = Path::new(OsStr::from_bytes(path.as_bytes_with_nul().strip_suffix(PROCS)
            .ok_or(io::ErrorKind::InvalidInput)?));
        if let Err(error) = std::fs::create_dir(at) {
            if error.kind() != io::ErrorKind::AlreadyExists {
                return Err(named(
                    &error,
                    // alloc: an error's message, made as it fails.
                    &format!(
                        "making {} (is {} delegated to this process?)",
                        at.display(),
                        parent.display()
                    ),
                ));
            }
            // Left by a process of this pid that is gone; it holds nothing once it is empty.
            std::fs::remove_dir(at)
                .and_then(|()| std::fs::create_dir(at))
                // alloc: an error's message, made as it fails.
                .map_err(|error| named(&error, &format!("making {} again", at.display())))?;
        }
        let cgroup = Cgroup { path };
        cgroup.hold(limit)?;
        Ok(cgroup)
    }

    /// Its cgroup.procs, which the child writes "0" to before it execs.
    pub(crate) fn procs(&self) -> &CStr {
        self.path.as_c_str()
    }

    /// Its directory.
    fn dir(&self) -> &Path {
        let bytes = self.path.as_bytes_with_nul();
        Path::new(OsStr::from_bytes(bytes.strip_suffix(PROCS).unwrap_or(bytes)))
    }

    /// `f` of its file `name`, joined in the thread's scratch path.
    fn file<R>(&self, name: &str, f: impl FnOnce(&Path) -> R) -> R {
        scratch::with_path(|path| {
            path.push(self.dir());
            path.push(name);
            f(path)
        })
    }

    /// The most it held: memory.peak (Linux 5.19+); an error naming the kernel if missing.
    pub(crate) fn peak(&self) -> io::Result<u64> {
        self.file("memory.peak", |path| {
            let mut bytes = [0u8; 32];
            match read_into(path, &mut bytes) {
                Ok(text) => core::str::from_utf8(text)
                    .ok()
                    .and_then(|it| it.trim().parse().ok())
                    .ok_or_else(|| {
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            // alloc: an error's message, made as it fails.
                            format!(
                                "{}: {:?} is not a number of bytes",
                                path.display(),
                                // alloc: an error's message, made as it fails.
                                String::from_utf8_lossy(text)
                            ),
                        )
                    }),
                Err(error) if error.kind() == io::ErrorKind::NotFound => Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    // alloc: an error's message, made as it fails.
                    format!(
                        "{} is missing: Linux 5.19 or later keeps it, and this is Linux {}",
                        path.display(),
                        kernel()
                    ),
                )),
                // alloc: an error's message, made as it fails.
                Err(error) => Err(named(&error, &format!("reading {}", path.display()))),
            }
        })
    }

    fn hold(&self, limit: u64) -> io::Result<()> {
        let not_enabled = || {
            io::Error::new(
                io::ErrorKind::Unsupported,
                // alloc: an error's message, made as it fails.
                format!(
                    "{} has no memory.max: the memory controller is not enabled for it",
                    self.dir().display()
                ),
            )
        };
        // The kernel and the parent's controllers are the same for every cgroup made, so the
        // first one's files answer for the rest, which spares each spawn two `stat`s.
        if !KERNEL_CHECKED.load(Ordering::Relaxed) {
            if !self.file("memory.max", Path::exists) {
                return Err(not_enabled());
            }
            // Asked of it once the process has exited; refused now rather than after the run.
            // A kernel that keeps it (5.19) also has `cgroup.kill` (5.14), which its end needs.
            if !self.file("memory.peak", Path::exists) {
                return Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    // alloc: an error's message, made as it fails.
                    format!(
                        "{} has no memory.peak: Linux 5.19 or later keeps it, and this is Linux {}",
                        self.dir().display(),
                        kernel()
                    ),
                ));
            }
            KERNEL_CHECKED.store(true, Ordering::Relaxed);
        }
        // Room for u64::MAX's 20 digits.
        let mut digits = [0u8; 20];
        let value = decimal(limit, &mut digits)?;
        self.file("memory.max", |it| write(it, value)).map_err(|error| {
            if error.kind() == io::ErrorKind::NotFound { not_enabled() } else { error }
        })?;
        match self.file("memory.swap.max", |it| write(it, b"0")) {
            Ok(()) => Ok(()),
            Err(error) if error.kind() == io::ErrorKind::NotFound => match swap_in_use()? {
                false => Ok(()),
                true => Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    // alloc: an error's message, made as it fails.
                    format!(
                        "{}/memory.swap.max is missing (swap accounting is off) while swap is \
                         on: the process could pass its limit by swapping",
                        self.dir().display()
                    ),
                )),
            },
            Err(error) => Err(error),
        }
    }
}

/// A cgroup its end could not remove ([`Cgroup::end`]): its directory, what was being done,
/// and the kernel's answer. It stays in the cgroup file system, holding its processes' memory
/// accounting, until something removes it.
#[derive(Debug)]
pub(crate) struct CgroupLeft {
    pub(crate) dir: PathBuf,
    pub(crate) doing: &'static str,
    pub(crate) error: io::Error,
}

impl core::fmt::Display for CgroupLeft {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the cgroup {} is left behind, {}: {}", self.dir.display(), self.doing, self.error)
    }
}

/// How many cgroups this process's ends left behind ([`CgroupLeft`]), each also said under a
/// span naming it.
static LEFT: AtomicU64 = AtomicU64::new(0);

/// How many cgroups this process could not remove at their end: a report's row, and a test's
/// check that a run left none.
pub fn left_behind() -> u64 {
    LEFT.load(Ordering::Relaxed)
}

impl Cgroup {
    /// Kills what is left in it, waits (to [`EMPTYING`]) until it is empty, and removes it;
    /// what was refused is the error, naming the cgroup.
    fn end(&self) -> Result<(), CgroupLeft> {
        // alloc: an error's path, made as it fails.
        let left = |doing, error| CgroupLeft { dir: self.dir().to_path_buf(), doing, error };
        let killed = self.file("cgroup.kill", |it| write(it, b"1"));
        let clock = crate::wait::Monotonic::new();
        let deadline = Deadline::after(clock.now(), EMPTYING);
        self.file("cgroup.events", |it| wait_empty(it, deadline, &clock));
        loop {
            match std::fs::remove_dir(self.dir()) {
                Ok(()) => return Ok(()),
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
                // Empty, but the kernel has not let go of it yet: a ring timeout, as nothing
                // says when it does.
                Err(_) if !deadline.passed(clock.now()) => {
                    let next = Deadline::after(clock.now(), Duration::from_millis(1)).min(deadline);
                    let what = "the kernel to let go of an emptied cgroup";
                    if let Err(error) = crate::wait::sleep_until(what, next, &clock) {
                        return Err(left(
                            "waiting for the kernel to let go of it",
                            io::Error::other(format!("{error:?}")),
                        ));
                    }
                }
                Err(error) => {
                    return Err(match killed {
                        Err(kill) => left("killing what was in it (cgroup.kill)", kill),
                        Ok(()) => left("removing it, still refused 10 s (EMPTYING) after its kill", error),
                    });
                }
            }
        }
    }
}

impl Drop for Cgroup {
    /// Ends it ([`Cgroup::end`]), saying a cgroup left behind under a span and in
    /// [`left_behind`], and keeps its path for the next one made.
    fn drop(&mut self) {
        if let Err(left) = self.end() {
            LEFT.fetch_add(1, Ordering::Relaxed);
            // alloc: a cgroup left behind, said once.
            let said = left.to_string();
            crate::lock::io_wait("a cgroup its end could not remove", &said, || ());
        }
        let mut path = core::mem::take(&mut self.path).into_bytes_with_nul();
        path.clear();
        // A full queue gives the path back, dropped here: `SPARES` are kept already.
        _ = SPARE.push(path);
    }
}

/// How the daemon's own cgroup holds it to its ceiling ([`hold_own`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OwnHeld {
    /// Its cgroup's `memory.max` is the ceiling and `memory.high` what [`hold_own`] was given
    /// (with `memory.swap.max` 0 where swap is accounted): the cgroup's directory.
    Held { dir: PathBuf },
    /// No cgroup v2 is delegated to it, or its own is the root's, which has no `memory.max`:
    /// why. Nothing of the kernel's holds it; the daemon's own watch does.
    NotDelegated(String),
}

/// Holds this process (the daemon) to `ceiling` bytes with its own cgroup v2, where one is
/// delegated to it: the cgroup each process's cgroup is made beside ([`parent`], which moves
/// the daemon into its leaf `daemon`, as the first spawn with a limit does) is readied, and the
/// cgroup the daemon is then in gets `memory.max` = `ceiling`, `memory.high` = `throttle` and
/// `memory.swap.max` = 0, so it can't pass the ceiling by swapping. Its spawns' cgroups are that
/// leaf's siblings, each held to its own limit, so they are not counted against this one.
///
/// `throttle` is where the kernel slows every thread of the cgroup that allocates; `None`
/// writes `max`, no throttle, and is written every time, so a cgroup that an earlier daemon
/// left a `memory.high` in loses it. This module is the mechanism: which line the kernel is
/// told, and why it is under no typed failure of the daemon's, is `blaze_graph::lines`, the
/// one caller's source for both numbers.
///
/// Delegation is what [`parent`] decides: where it can't ready a cgroup (no cgroup v2, the
/// memory controller not delegated, others' processes in it), or the daemon's cgroup is the
/// root (no `memory.max`), [`OwnHeld::NotDelegated`] says why. Once one is readied a write that
/// fails is an error naming the file: a cgroup the daemon may write that does not take its
/// limit is no limit. Call it again with a new ceiling to move the limit.
pub fn hold_own(ceiling: u64, throttle: Option<u64>) -> io::Result<OwnHeld> {
    if let Err(why) = parent() {
        // alloc: once a ceiling is set
        return Ok(OwnHeld::NotDelegated(why.to_string()));
    }
    let cgroups = read(Path::new("/proc/self/cgroup"))?;
    let mountinfo = read(Path::new("/proc/self/mountinfo"))?;
    let own = own_dir(&cgroups, &mountinfo)
        .map_err(|why| io::Error::new(io::ErrorKind::Unsupported, why))?;
    // alloc: once a ceiling is set
    let max = own.join("memory.max");
    if !max.exists() {
        return Ok(OwnHeld::NotDelegated(
            // alloc: once a ceiling is set
            format!(
                "{} has no memory.max: it is the root cgroup, or the memory controller is not \
                 enabled for it",
                own.display()
            ),
        ));
    }
    let mut digits = [0u8; 20];
    // High first: a lowered ceiling never has a `memory.high` above `memory.max`, even for a
    // moment.
    let high = match throttle {
        Some(high) => decimal(high, &mut digits)?,
        None => b"max".as_slice(),
    };
    // alloc: once a ceiling is set
    write(&own.join("memory.high"), high)?;
    write(&max, decimal(ceiling, &mut digits)?)?;
    // alloc: once a ceiling is set
    match write(&own.join("memory.swap.max"), b"0") {
        Ok(()) => {}
        // Swap accounting is off: with no swap on there is nothing to pass the ceiling by.
        Err(error) if error.kind() == io::ErrorKind::NotFound && !swap_in_use()? => {}
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                // alloc: an error's message, made as it fails.
                format!(
                    "{}/memory.swap.max is missing (swap accounting is off) while swap is on: \
                     the daemon could pass its ceiling by swapping",
                    own.display()
                ),
            ));
        }
        Err(error) => return Err(error),
    }
    Ok(OwnHeld::Held { dir: own })
}

/// `value` in decimal, written into `digits` (room for `u64::MAX`'s 20).
fn decimal(value: u64, digits: &mut [u8; 20]) -> io::Result<&[u8]> {
    let mut rest = digits.as_mut_slice();
    write!(rest, "{value}")?;
    let len = 20 - rest.len();
    digits.get(..len).ok_or_else(|| io::ErrorKind::InvalidData.into())
}

/// Waits until `events` says `populated 0`, or until `deadline`.
fn wait_empty(events: &Path, deadline: Deadline, clock: &crate::wait::Monotonic) {
    let Ok(file) = std::fs::File::open(events) else { return };
    let mut bytes = [0u8; 256];
    loop {
        // A read also arms the poll below: kernfs wakes a poller of a file changed since it read.
        let Ok(n) = crate::raw::retry_io(|| file.read_at(&mut bytes, 0)) else { return };
        // alloc: none: the kernel writes ASCII, which is borrowed.
        let Some(contents) = bytes.get(..n) else { return };
        if !populated(&String::from_utf8_lossy(contents)) {
            return;
        }
        if deadline.passed(clock.now()) {
            return;
        }
        // A ring poll for the change, at most 100 ms before the events are read again; a
        // failed wait reads them again, as a timeout does.
        let next = Deadline::after(clock.now(), Duration::from_millis(100)).min(deadline);
        let what = "a cgroup to be empty (cgroup.events)";
        if crate::wait::pollable(what, file.as_raw_fd(), blaze_sys::linux::PollEvents::PRI.bits(), Some(next), clock).is_err()
            && deadline.passed(clock.now())
        {
            return;
        }
    }
}

fn populated(events: &str) -> bool {
    events.lines().any(|line| line.trim() == "populated 1")
}

/// The cgroup to make each process's cgroup in: this process's own, readied the first time.
fn parent() -> io::Result<&'static Path> {
    if let Some(it) = PARENT.get() {
        return Ok(it.as_path());
    }
    let _readying = READYING.lock();
    if let Some(it) = PARENT.get() {
        return Ok(it.as_path());
    }
    let cgroups = read(Path::new("/proc/self/cgroup"))?;
    let mountinfo = read(Path::new("/proc/self/mountinfo"))?;
    let own = own_dir(&cgroups, &mountinfo)
        .map_err(|why| io::Error::new(io::ErrorKind::Unsupported, why))?;
    ready(&own)?;
    Ok(PARENT.get_or_init(|| own).as_path())
}

/// Where this process's memory pressure is read from: decided once ([`pressure_file`]), from
/// stated facts, and said once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PressureSource {
    /// The process's own cgroup's `memory.pressure`: the memory controller is delegated to it,
    /// so the pressure counted is the daemon's and its builds' (in cgroups below it).
    Cgroup(PathBuf),
    /// The whole system's, `/proc/pressure/memory`: why no cgroup's is (no cgroup v2, or the
    /// memory controller not delegated to the process's own).
    System { why: String },
}

impl PressureSource {
    /// The file a PSI trigger is armed on.
    pub(crate) fn path(&self) -> &Path {
        match self {
            PressureSource::Cgroup(path) => path,
            PressureSource::System { .. } => Path::new("/proc/pressure/memory"),
        }
    }
}

/// The source of the process's memory pressure, decided once and kept.
static PRESSURE: OnceLock<PressureSource> = OnceLock::new();

/// The file whose memory pressure an [`crate::Effect::Pressure`] arms its PSI trigger on, as
/// [`PressureSource`] says: decided the first time, from the stated facts (a cgroup v2 this
/// process is in, the memory controller listed in its `cgroup.controllers`), and said once
/// under a span naming the source and why. Reading a file those facts are read from failing
/// is the error, never the system's file in its place. Read without readying the cgroup:
/// watching pressure moves no process.
pub(crate) fn pressure_file() -> io::Result<PathBuf> {
    if let Some(source) = PRESSURE.get() {
        // alloc: the path, once per watch of memory pressure (one per daemon).
        return Ok(source.path().to_path_buf());
    }
    let source = match PARENT.get() {
        // alloc: the path, once per watch of memory pressure (one per daemon).
        Some(own) => PressureSource::Cgroup(own.join("memory.pressure")),
        None => {
            let cgroups = read(Path::new("/proc/self/cgroup"))?;
            let mountinfo = read(Path::new("/proc/self/mountinfo"))?;
            pressure_source(&cgroups, &mountinfo, read)?
        }
    };
    let source = PRESSURE.get_or_init(|| source);
    if crate::lock::installed().is_some() {
        let said = match source {
            PressureSource::Cgroup(path) => format!("{}", path.display()),
            PressureSource::System { why } => format!("/proc/pressure/memory, the whole system's: {why}"),
        };
        crate::lock::io_wait("memory pressure read from", &said, || ());
    }
    // alloc: the path, once per watch of memory pressure (one per daemon).
    Ok(source.path().to_path_buf())
}

/// The [`PressureSource`] of a process whose /proc/self/cgroup is `cgroups` and mountinfo
/// `mountinfo`, reading its cgroup's controllers with `read`: the system's only where no cgroup
/// v2 holds it or its own has no memory controller; a refused read of the controllers is the
/// error.
fn pressure_source(
    cgroups: &str,
    mountinfo: &str,
    read: impl FnOnce(&Path) -> io::Result<String>,
) -> io::Result<PressureSource> {
    let own = match own_dir(cgroups, mountinfo) {
        Ok(own) => own,
        Err(why) => return Ok(PressureSource::System { why }),
    };
    // alloc: the paths, once per process.
    let controllers = read(&own.join("cgroup.controllers"))?;
    if listed(&controllers, "memory") {
        return Ok(PressureSource::Cgroup(own.join("memory.pressure")));
    }
    Ok(PressureSource::System {
        // alloc: the reason, once per process.
        why: format!(
            "the memory controller is not delegated to {} (its cgroup.controllers has {:?})",
            own.display(),
            controllers.trim()
        ),
    })
}

/// Readies `own`, this process's cgroup, to hold a cgroup per process with the memory
/// controller: the controller must be delegated to it, and once it is enabled for its
/// children no process may be in it, so this one moves into the leaf `daemon` first.
fn ready(own: &Path) -> io::Result<()> {
    let controllers = read(&own.join("cgroup.controllers"))?;
    if !listed(&controllers, "memory") {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            // alloc: an error's message, made as it fails.
            format!(
                "the memory controller is not delegated to {} (its parent's \
                 cgroup.subtree_control has no +memory; it has {:?})",
                own.display(),
                controllers.trim()
            ),
        ));
    }
    let subtree = own.join("cgroup.subtree_control");
    if listed(&read(&subtree)?, "memory") {
        return Ok(());
    }
    if !read(&own.join("cgroup.procs"))?.trim().is_empty() {
        let leaf = own.join("daemon");
        match std::fs::create_dir(&leaf) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => {
                return Err(named(
                    &error,
                    // alloc: an error's message, made as it fails.
                    &format!(
                        "making {} to move this process into (is {} delegated to it?)",
                        leaf.display(),
                        own.display()
                    ),
                ));
            }
        }
        // alloc: once per process, finding and readying the parent cgroup.
        write(&leaf.join("cgroup.procs"), blaze_sys::posix::thread::getpid().to_string().as_bytes())?;
    }
    write(&subtree, b"+memory").map_err(|error| match error.raw_os_error() {
        Some(code) if code == i32::from(blaze_sys::Errno::Busy.raw()) => {
            let others = read(&own.join("cgroup.procs")).unwrap_or_default();
            io::Error::new(
                io::ErrorKind::ResourceBusy,
                // alloc: an error's message, made as it fails.
                format!(
                    "{} still has processes of others in it ({}), so it cannot enable memory \
                     for its children: {error}",
                    own.display(),
                    // alloc: an error's message, made as it fails.
                    others.split_whitespace().collect::<Vec<_>>().join(", ")
                ),
            )
        }
        Some(_) | None => error,
    })
}

/// The directory of this process's cgroup v2, from /proc/self/cgroup and /proc/self/mountinfo.
fn own_dir(cgroups: &str, mountinfo: &str) -> Result<PathBuf, String> {
    let path = unified_path(cgroups).ok_or(
        "this process is in no cgroup v2 (/proc/self/cgroup has no `0::` line): only cgroup v1 \
         is mounted here",
    )?;
    let mounts = cgroup2_mounts(mountinfo);
    if mounts.is_empty() {
        return Err("no cgroup2 file system is mounted (none in /proc/self/mountinfo)".into());
    }
    for (root, at) in mounts {
        if let Some(rel) = relative(path, &root) {
            return Ok(if rel.is_empty() { at } else { at.join(rel) });
        }
    }
    // alloc: an error's message, made as it fails.
    Err(format!("no cgroup2 mount in /proc/self/mountinfo shows this process's cgroup {path}"))
}

/// The cgroup of the unified hierarchy in /proc/self/cgroup.
fn unified_path(cgroups: &str) -> Option<&str> {
    let path = cgroups.lines().find_map(|line| line.strip_prefix("0::"))?;
    Some(path.strip_suffix(" (deleted)").unwrap_or(path))
}

/// Each cgroup2 mount in mountinfo: the cgroup it shows (its root) and where it is.
fn cgroup2_mounts(mountinfo: &str) -> Vec<(String, PathBuf)> {
    mountinfo
        .lines()
        .filter_map(|line| {
            // alloc: once per process, finding and readying the parent cgroup.
            let fields: Vec<&str> = line.split(' ').collect();
            // The optional fields end with a lone "-", then the file system's type.
            let dash = 6 + fields.get(6..)?.iter().position(|it| *it == "-")?;
            if *fields.get(dash + 1)? != "cgroup2" {
                return None;
            }
            // alloc: once per process, finding and readying the parent cgroup.
            let root = String::from_utf8_lossy(&unescape(fields.get(3)?)).into_owned();
            let at = PathBuf::from(OsStr::from_bytes(&unescape(fields.get(4)?)));
            Some((root, at))
        })
        // alloc: once per process, finding and readying the parent cgroup.
        .collect()
}

/// `path`, a cgroup, relative to `root`, the cgroup a mount shows; `None` when it is not under
/// it.
fn relative<'a>(path: &'a str, root: &str) -> Option<&'a str> {
    let root = root.trim_end_matches('/');
    let rest = path.strip_prefix(root)?;
    (rest.is_empty() || rest.starts_with('/')).then(|| rest.trim_start_matches('/'))
}

/// A field of mountinfo with its octal escapes (`\040` for a space) undone.
fn unescape(field: &str) -> Vec<u8> {
    let bytes = field.as_bytes();
    let mut out = Vec::with_capacity(bytes.len().min(4096));
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        let octal =
            bytes.get(at + 1..at + 4).filter(|it| it.iter().all(|b| (b'0'..=b'7').contains(b)));
        match (byte, octal) {
            (b'\\', Some(digits)) => {
                out.push(digits.iter().fold(0u8, |n, d| n.wrapping_mul(8).wrapping_add(d - b'0')));
                at += 4;
            }
            (byte, _) => {
                out.push(byte);
                at += 1;
            }
        }
    }
    out
}

fn listed(list: &str, name: &str) -> bool {
    list.split_whitespace().any(|it| it == name)
}

/// Whether any swap is on (more than the header line of /proc/swaps).
fn swap_in_use() -> io::Result<bool> {
    Ok(read(Path::new("/proc/swaps"))?.lines().skip(1).any(|line| !line.trim().is_empty()))
}

/// The kernel's release, as `uname -r` says it.
pub(crate) fn kernel() -> String {
    let Ok(name) = crate::raw::uname() else {
        return "of an unknown release".into();
    };
    let release: Vec<u8> =
        // alloc: only for an error's message.
        name.release.iter().take_while(|&&it| it != 0).copied().collect();
    // alloc: only for an error's message.
    String::from_utf8_lossy(&release).into_owned()
}

fn read(path: &Path) -> io::Result<String> {
    // alloc: once per process, finding and readying the parent cgroup.
    std::fs::read_to_string(path)
        .map_err(|error| named(&error, &format!("reading {}", path.display())))
}

/// `value` written to a file of the cgroup file system, which is never made: a file that is
/// not there is `NotFound`.
fn write(path: &Path, value: &[u8]) -> io::Result<()> {
    OpenOptions::new().write(true).open(path).and_then(|mut file| file.write_all(value)).map_err(
        |error| {
            // alloc: an error's message, made as it fails.
            named(
                &error,
                &format!("writing {:?} to {}", String::from_utf8_lossy(value), path.display()),
            )
        },
    )
}

/// What the file at `path` holds, read into `bytes`; an error where it holds more.
fn read_into<'a>(path: &Path, bytes: &'a mut [u8]) -> io::Result<&'a [u8]> {
    let mut file = std::fs::File::open(path)?;
    let mut n = 0;
    while n < bytes.len() {
        let tail = bytes.get_mut(n..).ok_or(io::ErrorKind::InvalidData)?;
        match crate::raw::retry_io(|| file.read(tail))? {
            0 => return bytes.get(..n).ok_or_else(|| io::ErrorKind::InvalidData.into()),
            read => n += read,
        }
    }
    // alloc: an error's message, made as it fails.
    Err(io::Error::new(io::ErrorKind::InvalidData, format!("more than {n} bytes")))
}

fn named(error: &io::Error, what: &str) -> io::Error {
    // alloc: an error's message, made as it fails.
    io::Error::new(error.kind(), format!("{what}: {error}"))
}

#[cfg(test)]
mod tests {
    use std::io::Read as _;

    use super::{
        Cgroup, Path, PathBuf, PressureSource, cgroup2_mounts, io, own_dir, populated,
        pressure_source, unified_path,
    };
    use crate::{Command, Sandbox};

    const MOUNTINFO: &str = "\
22 28 0:21 / /proc rw,nosuid,nodev,noexec,relatime shared:12 - proc proc rw
23 28 0:22 / /sys rw,nosuid,nodev,noexec,relatime shared:2 - sysfs sysfs rw
26 23 0:25 / /sys/fs/cgroup rw,nosuid,nodev,noexec,relatime shared:4 - cgroup2 cgroup2 rw,nsdelegate,memory_recursiveprot
28 1 259:2 / / rw,relatime shared:1 - ext4 /dev/nvme0n1p2 rw
";

    #[test]
    fn the_unified_cgroup_is_the_zero_line() {
        let systemd = "0::/user.slice/user-1000.slice/user@1000.service/app.slice/blaze.service\n";
        assert_eq!(
            unified_path(systemd),
            Some("/user.slice/user-1000.slice/user@1000.service/app.slice/blaze.service")
        );
        let hybrid =
            "12:memory:/user.slice\n1:name=systemd:/user.slice/s.scope\n0::/user.slice/s.scope\n";
        assert_eq!(unified_path(hybrid), Some("/user.slice/s.scope"));
        assert_eq!(unified_path("0::/gone (deleted)\n"), Some("/gone"));
        assert_eq!(unified_path("12:memory:/user.slice\n1:name=systemd:/x\n"), None);
        assert_eq!(unified_path("0::/\n"), Some("/"));
    }

    #[test]
    fn the_cgroup2_mount_is_found_past_optional_fields() {
        assert_eq!(
            cgroup2_mounts(MOUNTINFO),
            vec![("/".to_owned(), PathBuf::from("/sys/fs/cgroup"))]
        );
        let none = "28 1 259:2 / / rw,relatime shared:1 master:3 - ext4 /dev/root rw\n";
        assert!(cgroup2_mounts(none).is_empty());
        let escaped = "40 23 0:40 /a\\040b /mnt/my\\040cgroups rw - cgroup2 none rw\n";
        assert_eq!(
            cgroup2_mounts(escaped),
            vec![("/a b".to_owned(), PathBuf::from("/mnt/my cgroups"))]
        );
    }

    #[test]
    fn the_own_cgroup_is_under_its_mount() {
        assert_eq!(
            own_dir("0::/system.slice/blaze.service\n", MOUNTINFO),
            Ok(PathBuf::from("/sys/fs/cgroup/system.slice/blaze.service"))
        );
        assert_eq!(own_dir("0::/\n", MOUNTINFO), Ok(PathBuf::from("/sys/fs/cgroup")));
        // A mount that shows only part of the tree.
        let partial = "40 23 0:40 /system.slice /mnt/cg rw - cgroup2 none rw\n";
        assert_eq!(
            own_dir("0::/system.slice/blaze.service\n", partial),
            Ok(PathBuf::from("/mnt/cg/blaze.service"))
        );
        assert!(own_dir("0::/user.slice/x\n", partial).unwrap_err().contains("/user.slice/x"));
        assert!(own_dir("0::/system.slicex/y\n", partial).is_err());
        assert!(own_dir("1:name=systemd:/x\n", MOUNTINFO).unwrap_err().contains("cgroup v1"));
        let no_cgroup2 = "28 1 259:2 / / rw - ext4 /dev/root rw\n";
        assert!(own_dir("0::/x\n", no_cgroup2).unwrap_err().contains("no cgroup2"));
    }

    /// The pressure source is decided from stated facts: the system's only with a reason (no
    /// cgroup v2, no memory controller); a controllers file that cannot be read is the error,
    /// never the system's file in its place. Fails with `pressure_source`'s `?` on the read
    /// turned back into "the system's".
    #[test]
    fn the_pressure_source_is_decided_or_the_error() {
        let cgroups = "0::/system.slice/blaze.service\n";
        let own = PathBuf::from("/sys/fs/cgroup/system.slice/blaze.service");
        let memory = |path: &Path| {
            assert_eq!(path, own.join("cgroup.controllers"));
            Ok("cpu io memory pids\n".to_owned())
        };
        assert_eq!(
            crate::ok(pressure_source(cgroups, MOUNTINFO, memory)),
            PressureSource::Cgroup(own.join("memory.pressure"))
        );
        let no_memory = |_: &Path| Ok("cpu pids\n".to_owned());
        match crate::ok(pressure_source(cgroups, MOUNTINFO, no_memory)) {
            PressureSource::System { why } => assert!(why.contains("not delegated"), "{why}"),
            other => panic!("{other:?}"),
        }
        let v1 = crate::ok(pressure_source("1:name=systemd:/x\n", MOUNTINFO, |_: &Path| unreachable!()));
        assert!(matches!(&v1, PressureSource::System { why } if why.contains("cgroup v1")), "{v1:?}");
        assert_eq!(v1.path(), Path::new("/proc/pressure/memory"));
        let refused =
            |_: &Path| Err(io::Error::from(io::ErrorKind::PermissionDenied));
        let error = pressure_source(cgroups, MOUNTINFO, refused).expect_err("a refused read");
        assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    }

    #[test]
    fn events_say_when_it_is_empty() {
        assert!(populated("populated 1\nfrozen 0\n"));
        assert!(!populated("populated 0\nfrozen 0\n"));
    }

    fn sh(script: &str, memory: u64) -> Box<Command> {
        Box::new(Command {
            program: "/bin/sh".into(),
            args: vec!["-c".into(), script.into()],
            env: vec![("PATH".into(), "/usr/bin:/bin".into())],
            dir: "/".into(),
            stdin: Vec::new(),
            sandbox: Sandbox::Off,
            memory: Some(memory),
        })
    }

    fn run(command: Box<Command>) -> crate::Exit {
        let started = crate::ok(crate::process::start(Path::new("/"), command, None));
        let mut stdout = Vec::new();
        crate::ok(std::fs::File::from(started.stdout).read_to_end(&mut stdout));
        let mut stderr = Vec::new();
        crate::ok(std::fs::File::from(started.stderr).read_to_end(&mut stderr));
        crate::ok(started.finish.exited(started.pid, stdout, stderr))
    }

    /// Where a delegated cgroup is writable: a cgroup is made with its limit, measured and
    /// removed, and a process in one is held to its limit.
    #[test]
    fn a_process_is_held_to_its_limit() {
        let cgroup = match Cgroup::new(64 << 20) {
            Ok(it) => it,
            Err(why) => {
                eprintln!("skipped: no cgroup can be made here: {why}");
                return;
            }
        };
        let dir = cgroup.dir().to_path_buf();
        assert_eq!(crate::ok(std::fs::read_to_string(dir.join("memory.max"))).trim(), "67108864");
        assert!(cgroup.procs().to_bytes().ends_with(b"/cgroup.procs"));
        match cgroup.peak() {
            Ok(peak) => assert!(peak < 64 << 20, "{peak}"),
            Err(why) => {
                eprintln!("skipped: {why}");
                return;
            }
        }
        drop(cgroup);
        assert!(!dir.exists(), "{} is left", dir.display());
        // A warm cgroup's making, limit, peak and end allocate nothing: its path is the last one's.
        blaze_alloc_count::assert_at_most(0, "a warm cgroup", || {
            let cgroup = crate::ok(Cgroup::new(64 << 20));
            assert!(crate::ok(cgroup.peak()) < 64 << 20);
        });

        let within = run(sh("head -c 1000000 /dev/zero | wc -c", 64 << 20));
        assert_eq!((within.code, within.signal), (Some(0), None), "{within:?}");
        assert_eq!(String::from_utf8_lossy(&within.stdout).trim(), "1000000");
        assert!(within.peak_memory > 0);

        let past = run(sh("x=$(head -c 200000000 /dev/zero | tr '\\0' a); echo ${#x}", 32 << 20));
        assert_eq!(past.signal, Some(blaze_sys::posix::signal::SIGKILL), "{past:?}");
        assert!(past.stdout.is_empty(), "{past:?}");
    }
}
