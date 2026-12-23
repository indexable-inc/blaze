//! Starship-class Git prompt and floor benchmark written 100% in `bstd` (`bstd::git`).
//!
//! Run the `git_prompt` example with the `git` feature from a Git repository root.

#![feature(macro_attr)]
#![forbid(unsafe_code)]

use core::fmt::Write as _;
use core::time::Duration;

use bstd::{
    Cx,
    clock::Clock,
    entry::Error,
    fs::Fs,
    git::{PromptStyle, Repo, StatusOpts, UntrackedMode, format_status},
    mem::{Erased, Mem, String},
    out::Out,
};

#[bstd::main]
fn main(cx: &Cx, fs: Fs, clock: Clock, mem: Mem, out: Out) -> Result<(), Error> {
    let root = fs.root().read_only();
    let repo = match Repo::open(cx, &root) {
        Ok(r) => r,
        Err(e) => {
            let mut msg = String::new_in(cx.frame());
            write!(msg, "Repo::open failed: {e}")?;
            out.line(cx, msg.as_str())?;
            return Err(Error::new("Repo::open failed"));
        }
    };

    let mut line = String::new_in(cx.frame());
    let mut prompt = String::new_in(cx.frame());
    let mut summary = String::new_in(cx.frame());

    // Warm-up run + capture output & per-phase profile in its own bounded arena.
    let mut prof_line = String::new_in(cx.frame());
    {
        let arena = mem.arena("git-warmup", 128 << 20)?;
        let erased = Erased::new(arena.alloc());
        let (status, t) = match repo.status_profiled(cx, &clock, StatusOpts::STARSHIP, erased.handle()) {
            Ok(s) => s,
            Err(e) => {
                let mut msg = String::new_in(cx.frame());
                write!(msg, "Repo::status failed: {e}")?;
                out.line(cx, msg.as_str())?;
                return Err(Error::new("Repo::status failed"));
            }
        };
        write!(
            prof_line,
            "profile(starship): rounds={} machine={}us read_files={}us(n={}) read_stat={}us(n={}) list_dirs={}us(n={}) stat_paths={}us(n={}) links={}us ranges={}us",
            t.rounds,
            t.machine_us,
            t.read_files_us,
            t.read_files_count,
            t.read_with_stat_us,
            t.read_with_stat_count,
            t.list_dirs_us,
            t.list_dirs_count,
            t.stat_paths_us,
            t.stat_paths_count,
            t.read_links_us,
            t.read_ranges_us,
        )?;
        format_status(&status, &PromptStyle::STARSHIP, &mut prompt)?;
        write!(
            summary,
            "branch={:?} state={:?} upstream={:?} conflicted={} staged={}(+{} ~{} -{} T{}) mod={} del={} tc={} untracked={} stashed={}",
            status.head.branch_name(),
            status.state,
            status.upstream.as_ref().map(|u| (u.remote.as_str(), u.branch.as_str(), u.divergence)),
            status.counts.conflicted,
            status.counts.staged(),
            status.counts.staged_added,
            status.counts.staged_modified,
            status.counts.staged_deleted,
            status.counts.staged_typechanged,
            status.counts.modified,
            status.counts.deleted,
            status.counts.typechanged,
            status.counts.untracked,
            status.counts.stashed,
        )?;
    }

    // 1. Full Starship status (`UntrackedMode::Normal`, exact counts, ahead/behind).
    const ROUNDS: usize = 5;
    let mut full = [Duration::ZERO; ROUNDS];
    let mut warm_starship_t = bstd::git::StatusTiming::default();
    for slot in &mut full {
        let arena = mem.arena("git-starship", 128 << 20)?;
        let start = clock.now();
        {
            let erased = Erased::new(arena.alloc());
            match repo.status_profiled(cx, &clock, StatusOpts::STARSHIP, erased.handle()) {
                Ok((_, t)) => warm_starship_t = t,
                Err(e) => {
                    let mut msg = String::new_in(cx.frame());
                    write!(msg, "starship round failed: {e}")?;
                    out.line(cx, msg.as_str())?;
                    return Err(Error::new("starship round failed"));
                }
            }
        }
        let end = clock.now();
        *slot = end.since(start).ok_or_else(|| Error::new("clock reversed during starship round"))?;
    }
    full.sort_unstable();

    // 2. Fast `-uno` mode (`UntrackedMode::Off`).
    let mut uno = [Duration::ZERO; ROUNDS];
    let mut warm_uno_t = bstd::git::StatusTiming::default();
    for slot in &mut uno {
        let arena = mem.arena("git-uno", 128 << 20)?;
        let start = clock.now();
        {
            let erased = Erased::new(arena.alloc());
            let opts = StatusOpts { untracked: UntrackedMode::Off, ..StatusOpts::STARSHIP };
            match repo.status_profiled(cx, &clock, opts, erased.handle()) {
                Ok((_, t)) => warm_uno_t = t,
                Err(e) => {
                    let mut msg = String::new_in(cx.frame());
                    write!(msg, "uno round failed: {e}")?;
                    out.line(cx, msg.as_str())?;
                    return Err(Error::new("uno round failed"));
                }
            }
        }
        let end = clock.now();
        *slot = end.since(start).ok_or_else(|| Error::new("clock reversed during uno round"))?;
    }
    uno.sort_unstable();

    // 3. Fast presence-only mode (`StatusOpts::FAST_PRESENCE`).
    let mut presence = [Duration::ZERO; ROUNDS];
    for slot in &mut presence {
        let arena = mem.arena("git-presence", 128 << 20)?;
        let start = clock.now();
        {
            let erased = Erased::new(arena.alloc());
            if let Err(e) = repo.status(cx, StatusOpts::FAST_PRESENCE, erased.handle()) {
                let mut msg = String::new_in(cx.frame());
                write!(msg, "presence round failed: {e}")?;
                out.line(cx, msg.as_str())?;
                return Err(Error::new("presence round failed"));
            }
        }
        let end = clock.now();
        *slot = end.since(start).ok_or_else(|| Error::new("clock reversed during presence round"))?;
    }
    presence.sort_unstable();

    write!(line, "prompt: {prompt}")?;
    out.line(cx, line.as_str())?;
    out.line(cx, summary.as_str())?;
    out.line(cx, prof_line.as_str())?;
    prof_line.clear();
    write!(
        prof_line,
        "warm(starship): rounds={} machine={}us read_files={}us(n={}) read_stat={}us(n={}) list_dirs={}us(n={}) stat_paths={}us(n={})",
        warm_starship_t.rounds,
        warm_starship_t.machine_us,
        warm_starship_t.read_files_us,
        warm_starship_t.read_files_count,
        warm_starship_t.read_with_stat_us,
        warm_starship_t.read_with_stat_count,
        warm_starship_t.list_dirs_us,
        warm_starship_t.list_dirs_count,
        warm_starship_t.stat_paths_us,
        warm_starship_t.stat_paths_count,
    )?;
    out.line(cx, prof_line.as_str())?;
    prof_line.clear();
    write!(
        prof_line,
        "warm(uno):      rounds={} machine={}us read_files={}us(n={}) read_stat={}us(n={}) list_dirs={}us(n={}) stat_paths={}us(n={})",
        warm_uno_t.rounds,
        warm_uno_t.machine_us,
        warm_uno_t.read_files_us,
        warm_uno_t.read_files_count,
        warm_uno_t.read_with_stat_us,
        warm_uno_t.read_with_stat_count,
        warm_uno_t.list_dirs_us,
        warm_uno_t.list_dirs_count,
        warm_uno_t.stat_paths_us,
        warm_uno_t.stat_paths_count,
    )?;
    out.line(cx, prof_line.as_str())?;

    line.clear();
    write!(
        line,
        "median ({ROUNDS} rounds): starship={}us ({:.2}ms) | uno={}us ({:.2}ms) | presence={}us ({:.2}ms)",
        full[ROUNDS / 2].as_micros(),
        full[ROUNDS / 2].as_secs_f64() * 1000.0,
        uno[ROUNDS / 2].as_micros(),
        uno[ROUNDS / 2].as_secs_f64() * 1000.0,
        presence[ROUNDS / 2].as_micros(),
        presence[ROUNDS / 2].as_secs_f64() * 1000.0,
    )?;
    out.line(cx, line.as_str())?;
    Ok(())
}
