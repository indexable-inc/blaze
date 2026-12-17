//! The memory backstop of a spawned process on macOS (docs/plan.md section 4, "Hard
//! backstop"): one thread for every watched process that reads its physical footprint, the
//! number Activity Monitor and the kernel's memory pressure go by, and kills it once it passes
//! the limit. No resource limit is set: macOS refuses RLIMIT_AS and RLIMIT_DATA below the
//! address space every process reserves, and setting one would need a `fork` where the
//! process is started with `posix_spawn`.
//!
//! The watched processes sit in a [`Slab`] tagged [`MemTag::Io`], each [`Watch`] naming its
//! entry by handle: starting and stopping a watch allocates nothing once the slab has grown to
//! the most watched at once, and a handle to an entry taken out names nothing, even once its
//! slot is another process's.

use std::{io, time::Duration};

use blaze_mem::{Slab, Tag as MemTag};
use blaze_sys::{Errno, posix::types::pid_t};
use crate::lock::{Lock, LockGuard, Signal};

/// How often the footprint is read: a process faulting pages in as fast as it can gets tens of
/// megabytes past its limit at most before it is killed.
const INTERVAL: Duration = Duration::from_millis(2);
/// The most processes watched at once: the slab's reservation, committed only as used.
const MOST: u32 = 1 << 16;

/// One watched process.
struct Entry {
    pid: pid_t,
    limit: u64,
    /// The most footprint read so far.
    seen: u64,
    /// Killed or gone: read no more.
    done: bool,
}

/// The one thread that reads every watched process's footprint, and what it reads. A kill is
/// made with the lock held and the entry in the list, so once [`Watch::stop`] has taken the entry
/// out, nothing signals its pid.
struct Sampler {
    /// Made with the first watch.
    entries: Lock<Option<Slab<Entry>>>,
    wake: Signal,
}

static SAMPLER: Sampler = Sampler { entries: Lock::new("core.footprint.entries", None), wake: Signal::new("core.footprint.wake") };

fn entries() -> LockGuard<'static, Option<Slab<Entry>>> {
    SAMPLER.entries.lock()
}

pub(crate) struct Watch {
    id: blaze_mem::Handle<Entry>,
    pid: pid_t,
}

impl Watch {
    /// Watches `pid`'s physical footprint (proc_pid_rusage RUSAGE_INFO_V4 ri_phys_footprint)
    /// on the one footprint thread, every few milliseconds, and SIGKILLs it once it passes
    /// `limit`.
    /// Fails if the thread or its slab cannot be started or the slab is full.
    #[track_caller]
    pub(crate) fn start(pid: pid_t, limit: u64) -> io::Result<Watch> {
        let mut entries = entries();
        // Publish the slab only with a live sampler. A failed start leaves it
        // absent so the next watch can retry under the same lock.
        let slab = match &mut *entries {
            Some(slab) => slab,
            absent @ None => {
                let slab = Slab::new(MOST, MemTag::Io).map_err(io::Error::other)?;
                std::thread::Builder::new()
                    .name("blaze-footprint".into()) // alloc: setup, once per process.
                    .spawn(sample)?;
                absent.insert(slab)
            }
        };
        let id = slab.try_insert(Entry { pid, limit, seen: 0, done: false })
            .map_err(io::Error::other)?;
        drop(entries);
        SAMPLER.wake.notify_one();
        Ok(Watch { id, pid })
    }

    /// Called once the process exited and before it is reaped (a zombie, so its pid is still
    /// its own): stops the thread and says the most it held, ri_lifetime_max_phys_footprint.
    /// Where that cannot be read the error names the pid: the last sample, up to [`INTERVAL`]
    /// old, is not the peak and is never given as one.
    pub(crate) fn stop(self) -> Result<u64, PeakUnread> {
        let seen = self.remove();
        match footprint(self.pid) {
            Ok(usage) => Ok(seen.max(usage.now).max(usage.most)),
            Err(error) => Err(PeakUnread {
                pid: self.pid,
                seen,
                code: error.raw_os_error().map(crate::OsCode),
            }),
        }
    }

    /// Out of the sampler's slab: nothing signals the pid once this returns. The most seen; 0
    /// once taken out already (its handle stale, the slot maybe another's since).
    fn remove(&self) -> u64 {
        entries().as_mut().and_then(|slab| slab.remove(self.id)).map_or(0, |it| it.seen)
    }
}

/// [`Watch::stop`] could not read a process's lifetime peak footprint at its exit
/// (`proc_pid_rusage` `RUSAGE_INFO_V4`): the most sampled, `seen`, is not its peak and is
/// never given as one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PeakUnread {
    pub(crate) pid: pid_t,
    /// The most bytes a sample saw.
    pub(crate) seen: u64,
    /// The system's error, where it gave one.
    pub(crate) code: Option<crate::OsCode>,
}

impl core::fmt::Display for PeakUnread {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "reading the lifetime peak footprint of process {} at its exit (proc_pid_rusage RUSAGE_INFO_V4)",
            self.pid
        )?;
        if let Some(crate::OsCode(code)) = self.code {
            write!(f, ": the system's error {code}")?;
        }
        write!(f, "; the most sampled was {} bytes", self.seen)
    }
}

impl core::error::Error for PeakUnread {}

impl From<PeakUnread> for io::Error {
    /// For the exit path, whose other limit (a cgroup's peak) is still an `io::Error`.
    fn from(unread: PeakUnread) -> io::Error {
        let kind = match unread.code {
            Some(crate::OsCode(code)) => io::Error::from_raw_os_error(code).kind(),
            None => io::ErrorKind::Other,
        };
        io::Error::new(kind, unread)
    }
}

impl Drop for Watch {
    fn drop(&mut self) {
        self.remove();
    }
}

fn sample() {
    let mut entries = entries();
    loop {
        let Some(slab) = entries.as_mut().filter(|slab| slab.iter().any(|(_, it)| !it.done)) else {
            // wakes: a new `Watch` notifies `SAMPLER.wake`; with none to sample the sampler has nothing to do
            SAMPLER.wake.wait(&mut entries);
            continue;
        };
        for (_, entry) in slab.iter_mut().filter(|(_, it)| !it.done) {
            check(entry);
        }
        SAMPLER.wake.wait_for(&mut entries, INTERVAL);
    }
}

fn check(entry: &mut Entry) {
    match footprint(entry.pid) {
        Ok(usage) => {
            entry.seen = entry.seen.max(usage.now).max(usage.most);
            if usage.now > entry.limit {
                // The pid is in the list, so not yet reaped.
                crate::raw::kill(entry.pid);
                entry.done = true;
            }
        }
        // Gone: there is nothing left to hold.
        Err(error) if error.raw_os_error() == Some(i32::from(Errno::Srch.raw())) => entry.done = true,
        // Its footprint cannot be read, so its limit cannot be held: it does not run on.
        Err(_) => {
            crate::raw::kill(entry.pid);
            entry.done = true;
        }
    }
}

struct Usage {
    now: u64,
    most: u64,
}

fn footprint(pid: pid_t) -> io::Result<Usage> {
    let (now, most) = crate::raw::footprint(pid)?;
    Ok(Usage { now, most })
}

#[cfg(test)]
mod tests {
    use blaze_sys::posix::{proc, signal::SIGKILL};
    use super::{Watch, entries, pid_t};

    /// A shell running `script`, by its pid: a driver holds a process by its pid and reaps it
    /// ([`end`]), so no `Child` is kept.
    #[expect(
        blaze::untied_child,
        reason = "reaped by pid through `crate::process::reap`, as a driver reaps; a guard's kill on drop would signal a pid already reaped"
    )]
    fn spawn(script: &str) -> pid_t {
        let mut command = std::process::Command::new("/bin/sh");
        command.args(["-c", script]).env_clear().stdout(std::process::Stdio::piped());
        let child = crate::ok(command.spawn());
        crate::ok(pid_t::try_from(child.id()))
    }

    /// Waits for it to exit, stops the watch, then reaps it, as a driver does.
    fn end(pid: pid_t, watch: Watch) -> (core::ffi::c_int, u64) {
        crate::ok(crate::process::wait_exited(pid));
        let peak = crate::ok(watch.stop());
        let (status, _) = crate::ok(crate::process::reap(pid));
        (status, peak)
    }

    /// A peak that cannot be read (here: the process reaped before its watch stops, so its pid
    /// names nothing) is an error naming the pid, never the last sample given as the peak.
    /// Fails with `stop`'s `Err` arm turned back into `Ok(seen)`.
    #[test]
    fn a_peak_that_cannot_be_read_is_an_error() {
        let child = spawn("exit 0");
        let watch = crate::ok(Watch::start(child, 1 << 30));
        crate::ok(crate::process::wait_exited(child));
        crate::ok(crate::process::reap(child));
        let error = watch.stop().expect_err("a reaped process has no footprint to read");
        assert!(error.to_string().contains(&format!("process {child}")), "{error}");
    }

    #[test]
    fn a_process_past_its_limit_is_killed() {
        let limit = 32 << 20;
        // Doubles a string until it is a gigabyte, unless it is stopped first.
        let child =
            spawn(r#"x=a; i=0; while [ $i -lt 30 ]; do x="$x$x"; i=$((i+1)); done; exit 0"#);
        let watch = crate::ok(Watch::start(child, limit));
        let (status, peak) = end(child, watch);
        assert!(proc::WIFSIGNALED(status), "it ran to its end: {status:#x}");
        assert_eq!(proc::WTERMSIG(status), SIGKILL);
        assert!(peak > limit, "{peak}");
    }

    #[test]
    fn a_process_within_its_limit_runs_to_its_end() {
        let child = spawn("exit 3");
        let watch = crate::ok(Watch::start(child, 1 << 30));
        let (status, peak) = end(child, watch);
        assert!(!proc::WIFSIGNALED(status));
        assert_eq!(proc::WEXITSTATUS(status), 3);
        assert!(peak > 0 && peak < 1 << 30, "{peak}");
    }

    /// A watch's handle once its entry is taken out (a late drop of a copy) takes nothing out:
    /// not the watch of a process started since, which may hold its slot.
    #[test]
    fn a_watch_taken_out_names_nothing_once_its_slot_is_another_s() {
        let first = spawn("sleep 0.2; exit 0");
        let watch = crate::ok(Watch::start(first, 1 << 30));
        let late = Watch { id: watch.id, pid: watch.pid };
        let (status, _) = end(first, watch);
        assert!(!proc::WIFSIGNALED(status));
        let second = spawn("sleep 0.2; exit 0");
        let live = crate::ok(Watch::start(second, 1 << 30));
        assert_eq!(late.remove(), 0, "a stale handle");
        drop(late);
        assert!(crate::some(entries().as_ref()).contains(live.id), "the live watch is left as it is");
        let (status, peak) = end(second, live);
        assert!(!proc::WIFSIGNALED(status) && peak > 0);
    }

    /// The one thread holds each process to its own limit.
    #[test]
    fn watches_at_once_keep_their_own_limits() {
        let grows =
            spawn(r#"x=a; i=0; while [ $i -lt 30 ]; do x="$x$x"; i=$((i+1)); done; exit 0"#);
        let small = spawn("sleep 0.3; exit 0");
        let small_watch = crate::ok(Watch::start(small, 1 << 30));
        let grows_watch = crate::ok(Watch::start(grows, 32 << 20));
        let (grew, _) = end(grows, grows_watch);
        let (stayed, _) = end(small, small_watch);
        assert!(proc::WIFSIGNALED(grew) && proc::WTERMSIG(grew) == SIGKILL, "{grew:#x}");
        assert!(!proc::WIFSIGNALED(stayed) && proc::WEXITSTATUS(stayed) == 0, "{stayed:#x}");
    }
}
