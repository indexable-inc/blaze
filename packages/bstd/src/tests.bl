//! Facade and higher-level simulation tests. Runtime controls live in blaze-runtime.

mod cell;
mod effects;
mod eval;
mod explicit;
mod forms;
mod hosted;
mod iter;
mod kv;
mod local;
mod par;
mod time_req;
mod unfinished;
mod upgrades;
mod watch_req;

use std::{fmt, time::Duration};

use blaze_sim::{Broke, Config, Tape};

use crate::{
    cx::Cx,
    fs::{Content, Dir, FsError, ReadWrite},
    io::Io,
    mem::TASK_FRAME,
    path::Path,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    None,
    KvPutUnsynced,
    LocalDropsChunk,
    MemoSharesPoints,
    KeyIgnoresLast,
    MemoNeverEvicts,
    NestedUnderGrandparent,
    ParJoinsInRunOrder,
}

/// Seeded plans a control runs looking for one its plant breaks.
const CONTROL_SEEDS: u32 = 256;

/// The root context's budget: longer than any plan's waits, so only the deadlines a plan draws
/// end them.
const BUDGET: Duration = Duration::from_secs(3600);

type Outcome<T = ()> = Result<T, String>;

/// One case of a `blaze_sim::check`: `plan`, drawn from the case's tape, run with no plant; a
/// broken invariant fails it with the plan (the tape that replays it is in the report).
fn check<P: fmt::Debug>(plan: P, run: impl Fn(&P, Plant) -> Outcome) {
    if let Err(why) = run(&plan, Plant::None) {
        panic!("{why}\nreplay: plan {plan:?}");
    }
}

/// A plant the oracle must catch in one of [`CONTROL_SEEDS`] seeded plans, and the code as it is
/// passes all of them (test-the-cause on the test itself). Any error of `run` is the oracle's,
/// as it was when this looped seeds by hand, so the words it must say are none in particular.
#[track_caller]
fn control<P: fmt::Debug>(
    plant: Plant,
    plan: impl Fn(&Tape) -> P,
    run: impl Fn(&P, Plant) -> Outcome,
) {
    blaze_sim::control(Config::cases(CONTROL_SEEDS), Plant::None, plant, "", |tape, plant| {
        let plan = plan(tape);
        run(&plan, plant).map_err(|why| Broke::Oracle(format!("{why}\nplan {plan:?}")))
    });
}

fn world(seed: u64) -> Io {
    Io::sim(seed)
}

/// The root context of `io`.
fn root(io: &Io) -> Cx {
    io.cx(BUDGET, TASK_FRAME).expect("a test's root frame is made")
}

/// `bytes` published at `at` beneath `dir`, synced: a test's file, there through a crash.
fn write_synced(cx: &Cx, dir: &Dir<ReadWrite>, at: &Path, bytes: &[u8]) -> Result<(), FsError> {
    dir.publish_synced(cx, at, Content::bytes(bytes)).map(|_| ())
}

/// `raw`, which a test knows is a path.
fn path(raw: &str) -> Path {
    Path::new(raw).expect("a test's path is relative and plain")
}
