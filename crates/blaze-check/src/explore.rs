//! The explorer: runs a model's executions one after another on the calling OS thread, each
//! along the path the last one left, until every branch is taken (or the random runs are done),
//! and stops at the first finding with the seed and the schedule that replay it.

use core::{any::Any, str::FromStr};
use std::{env, rc::Rc};


use crate::{
    clock::MAX_THREADS,
    coro::{self, Coroutine, Ran},
    path::{Mode, Path},
    rng::Rng,
    rt::{self, Runtime},
};

pub(crate) mod search;

/// How a model is explored. [`Builder::new`] reads the bounds from the environment:
/// `CHECK_MAX_PREEMPTIONS` (default 3; `none` for no bound), `CHECK_MAX_BRANCHES` (default
/// 10 000), `CHECK_RANDOM=<runs>` with `CHECK_SEED` and `CHECK_PCT_DEPTH` (default 3) for
/// shuttle's PCT in place of the exhaustive search, `CHECK_REPLAY=<schedule>` to run one
/// execution a finding printed, and `CHECK_STACK_SIZE` (bytes per model thread, default 1 MiB).
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Builder {
    /// Preemptions per execution: switches away from a thread that could go on. `None`
    /// explores every interleaving.
    pub max_preemptions: Option<u8>,
    /// Branches (schedule points, load choices) per execution; past it the execution is a
    /// finding: a loop that waits without yielding.
    pub max_branches: usize,
    /// Threads per execution, the closure's own included, up to [`MAX_THREADS`].
    pub max_threads: usize,
    /// Bytes of stack per model thread.
    pub stack_size: usize,
    /// Random runs (PCT) in place of the exhaustive search.
    pub random: Option<u64>,
    /// The seed of the random runs, printed with a finding.
    pub seed: u64,
    /// Priority drops per random run, PCT's depth.
    pub pct_depth: usize,
    /// A schedule a finding printed, to run that execution alone.
    pub replay: Option<String>,
}

/// One model at a time in a process: a shim names its object in the running execution by
/// storing that execution's epoch in itself, so two models on two OS threads (libtest's default)
/// touching one `static` would keep renaming it under each other.
static MODELS: crate::held::Mutex<()> = crate::held::Mutex::new(());

impl Default for Builder {
    fn default() -> Builder {
        Builder::new()
    }
}

impl Builder {
    pub fn new() -> Builder {
        Self::from_env().unwrap_or_else(|why| crate::fail(why))
    }

    fn from_env() -> Result<Self, String> {
        let max_preemptions = match var::<String>("CHECK_MAX_PREEMPTIONS")?.as_deref() {
            Some("none") => None,
            Some(value) => Some(value.parse().map_err(|error| {
                format!("blaze-check: invalid CHECK_MAX_PREEMPTIONS={value}: {error}")
            })?),
            None => Some(3),
        };
        Ok(Builder {
            max_preemptions,
            max_branches: var("CHECK_MAX_BRANCHES")?.unwrap_or(10_000),
            max_threads: MAX_THREADS,
            stack_size: var("CHECK_STACK_SIZE")?.unwrap_or(1 << 20),
            random: var("CHECK_RANDOM")?,
            seed: var("CHECK_SEED")?.unwrap_or(0),
            pct_depth: var("CHECK_PCT_DEPTH")?.unwrap_or(3),
            replay: var("CHECK_REPLAY")?,
        })
    }

    /// Runs `f` under every execution the bounds allow; panics with a report at the first
    /// finding.
    #[track_caller]
    pub fn check<F: Fn() + 'static>(&self, f: F) {
        if let Err(report) = self.try_check(f) {
            crate::fail(report);
        }
    }

    fn try_check<F: Fn() + 'static>(&self, f: F) -> Result<(), String> {
        if coro::inside() || rt::explorer(|rt| rt.is_some()) {
            return Err(String::from("blaze-check: `model` called inside a model"));
        }
        if self.replay.is_none() && self.random == Some(0) {
            return Err(String::from("blaze-check: zero random runs"));
        }
        if self.replay.is_none() && self.random.is_some() && self.pct_depth == 0 {
            return Err(String::from("blaze-check: zero PCT depth"));
        }
        let _one = MODELS.lock();
        // dyn: the test's closure, once per model (`coro::Job::Main`).
        let main: Rc<dyn Fn()> = Rc::new(move || {
            f();
            rt::thread_end();
        });
        let _host = coro::Host::new()?;
        let mut threads: Vec<Coroutine> = Vec::with_capacity(self.max_threads.min(MAX_THREADS));
        let (mode, mut seeds) = match (&self.replay, self.random) {
            (Some(_), Some(_) | None) => ("replay", None),
            (None, Some(_)) => ("random", Some(Rng::new(self.seed))),
            (None, None) => ("exhaustive", None),
        };
        let path = match &self.replay {
            Some(schedule) => Path::replay(schedule, self.max_branches)
                .map_err(|why| format!("blaze-check: CHECK_REPLAY: {why}"))?,
            None => Path::new(Mode::Explore, self.max_preemptions, self.max_branches),
        };
        // alloc: the runtime, once per model
        rt::explorer(|rt| *rt = Some(Box::new(Runtime::new(path, self.max_threads))));
        let _uninstall = Uninstall;
        let mut executions = 0u64;
        let mut steps = 1_000u32;
        loop {
            let mut run_seed = self.seed;
            if let Some(seeds) = &mut seeds {
                if executions == self.random.unwrap_or(0) {
                    break;
                }
                run_seed = seeds.next_u64();
                let depth = self.pct_depth;
                rt::explorer(|rt| installed(rt).path.random(run_seed, depth, steps));
            }
            executions = executions.checked_add(1)
                .ok_or("blaze-check: execution counter exhausted")?;
            let found = execute(&mut threads, coro::Job::Main(Rc::clone(&main)), self.stack_size);
            if self.replay.is_some() {
                rt::explorer(|rt| {
                    let path = &installed(rt).path;
                    if !path.replay_complete() {
                        return Err(format!(
                            "blaze-check: CHECK_REPLAY diverged at branch {} of {}: {:?}",
                            path.pos(), path.len(), found
                        ));
                    }
                    Ok(())
                })?;
            }
            if let Some(found) = found {
                let report =
                    rt::explorer(|rt| report(installed(rt), &found, executions, mode, run_seed));
                return Err(report);
            }
            let more = rt::explorer(|rt| {
                let rt = installed(rt);
                if matches!(rt.path.mode, Mode::Explore) && rt.path.pos() < rt.path.len() {
                    let (pos, len) = (rt.path.pos(), rt.path.len());
                    // alloc: a finding's or an error's text, made once, when the model stops
                    return Err(format!(
                        "the model is not deterministic: execution {executions} ended after \
                         {pos} branches where the one before it had {len} (does it read a \
                         clock, a random number, or a static an earlier execution changed?)"
                    ));
                }
                steps = steps.max(u32::try_from(rt.path.pos()).unwrap_or(u32::MAX));
                rt.end();
                Ok(rt.path.step())
            });
            match more {
                Ok(true) => {}
                Ok(false) if seeds.is_some() => {}
                Ok(false) => break,
                Err(found) => {
                    let report = rt::explorer(|rt| {
                        report(installed(rt), &found, executions, mode, run_seed)
                    });
                    return Err(report);
                }
            }
        }
        Ok(())
    }
}

/// Runs `f` under every interleaving to `CHECK_MAX_PREEMPTIONS` and every value its loads may
/// read, with the bounds of [`Builder::new`]; panics with a report at the first finding.
#[track_caller]
pub fn model<F: Fn() + 'static>(f: F) {
    Builder::new().check(f);
}

fn var<T: FromStr>(name: &str) -> Result<Option<T>, String>
where
    T::Err: core::fmt::Display,
{
    match env::var(name) {
        Ok(value) => value.trim().parse::<T>().map(Some).map_err(|error| {
            format!("blaze-check: `{name}={value}` is not a value {name} takes: {error}")
        }),
        Err(env::VarError::NotPresent) => Ok(None),
        Err(env::VarError::NotUnicode(_)) => Err(format!("blaze-check: `{name}` is not UTF-8")),
    }
}

fn installed(rt: &mut Option<Box<Runtime>>) -> &mut Runtime {
    rt.as_deref_mut().unwrap_or_else(|| crate::fail("blaze-check: missing explorer runtime"))
}

/// Removes the runtime when the model ends, at a finding too.
struct Uninstall;

impl Drop for Uninstall {
    fn drop(&mut self) {
        let rt = rt::explorer(Option::take);
        drop(rt);
    }
}

fn start(threads: &mut Vec<Coroutine>, stack: usize, index: usize, job: coro::Job) -> Result<(), String> {
    if index >= MAX_THREADS {
        return Err(format!("blaze-check: invalid coroutine index {index}"));
    }
    while threads.len() <= index {
        threads.push(Coroutine::new(stack, threads.len())?);
    }
    threads.get_mut(index)
        .ok_or_else(|| format!("blaze-check: missing coroutine {index}"))?
        .start(job)
}

/// One execution: the closure on thread 0, and every thread it spawns, each run while the
/// schedule names it. `Some`: what it found.
fn execute(threads: &mut Vec<Coroutine>, main: coro::Job, stack: usize) -> Option<String> {
    rt::explorer(|rt| installed(rt).begin());
    if let Err(why) = start(threads, stack, 0, main) {
        return Some(why);
    }
    loop {
        let next = rt::explorer(|rt| {
            let rt = installed(rt);
            if let Some(found) = rt.finding.take() {
                return Err(found);
            }
            for (thread, job) in rt.spawned.drain(..) {
                start(threads, stack, thread, job)?;
            }
            Ok(rt.active)
        });
        let active = match next {
            Ok(Some(active)) => active,
            Ok(None) => return None,
            Err(found) => return Some(found),
        };
        // The coroutine that comes back may be another than `active`: model threads switch
        // to each other (`rt::go_on`).
        let Some(running) = threads.get_mut(active) else {
            return Some(format!("blaze-check: no coroutine for active thread {active}"));
        };
        match running.resume() {
            (_, Ran::Suspended | Ran::Finished(Ok(()))) => {}
            (last, Ran::Finished(Err(panic))) => {
                let (thread, deferred) = rt::explorer(|rt| {
                    let rt = installed(rt);
                    (rt.describe(last), rt.finding.take())
                });
                if let Some(found) = deferred {
                    return Some(format!("{found} (original panic: {})", message(&*panic)));
                }
                // alloc: a finding's or an error's text, made once, when the model stops
                return Some(format!("{thread} panicked: {}", message(&*panic)));
            }
        }
    }
}

// dyn: a panic's payload, as `catch_unwind` gives it.
fn message(panic: &(dyn Any + Send)) -> &str {
    match panic.downcast_ref::<&'static str>() {
        Some(message) => message,
        None => {
            panic.downcast_ref::<String>().map_or("(a panic payload not a string)", String::as_str)
        }
    }
}

fn report(rt: &Runtime, found: &str, execution: u64, mode: &str, seed: u64) -> String {
    let schedule = rt.path.trail();
    // alloc: a finding's or an error's text, made once, when the model stops
    let mut out = format!("blaze-check found: {found}\n  in execution {execution} ({mode} search)");
    for thread in 0..rt.threads.len() {
        out.push_str("\n  ");
        out.push_str(&rt.describe(thread));
    }
    // alloc: a finding's or an error's text, made once, when the model stops
    out.push_str(&format!(
        "\n  seed {seed}, schedule {schedule}\n  replay it with CHECK_REPLAY={schedule} \
         (a digit per thread switch, a letter per read or waiter choice, +/- per spurious wake choice, ! at a branch limit)"
    ));
    out
}
