//! Each test draws a plan from a `blaze_sim` tape, runs bstd's real capabilities on
//! [`Io`]'s simulation, and checks one invariant
//! after every step. Each has a planted bug ([`Plant`]) its oracle must catch in one of
//! [`CONTROL_SEEDS`] seeded plans, so a green run is not a blind oracle's.
//! Use small capacities to force rollover. Replay failures with `BLAZE_SIM_TAPE` and keep
//! the smallest failing case. Check these properties where the operation promises them.
//!
//! - Short writes, failed syncs and full disks never expose a partial atomic batch.
//! - After a crash around rename or directory sync, every file in the recovered manifest is intact.
//! - A crash between commit and cursor advance counts each input once.
//! - Deletion preserves files that readers still pin.
//! - Switching at each atomic operation loses no updates. Check persistence separately.
//!
//! Test modules
//!
//! - [`narrowing`]: what a narrowed directory reaches is beneath it, and a read-only one
//!   changes nothing.
//! - [`paths`]: a `Path` never names anything outside its `Dir`.
//! - [`deadlines`]: a wait never runs past its deadline and one that cannot finish ends in
//!   `Stopped::Deadline`.
//! - [`contexts`]: a child `Cx` never has a later deadline than its parent.
//! - [`cancel`]: cancelling a scope ends its tasks' waits with `Stopped::Cancelled`.
//! - [`arena`]: an arena never hands out more than its limit.
//! - [`crash`]: write then read round-trips through crashes: what a read gives after one is
//!   what was durable plus a prefix of what was not.
//! - [`durable`]: the file-durability invariant: a synced publish or remove survives a
//!   crash exactly, an unsynced one is lost or torn and never anything else, a clone of a
//!   flushed file forces no writeback, and no `_unsynced` call waits for the device.
//! - [`explicit`]: each cost or guarantee an API used to pick is now its caller's: one
//!   example test a change.
//! - [`entry`]: a program's `main` run on the simulation: its line on standard output, its
//!   status, its error said, a withheld `Out` absent.
//! - [`env`]: `Env::only` never widens.
//! - [`world`]: `Args`, `Host` and the trace, each once.
//! - [`overlap`]: under one worker, `must_overlap` refuses a producer and consumer pair with a
//!   typed `NoParallelism` before anything waits, where `may_overlap` runs it inline into its
//!   deadline; and `may_overlap` gives one result under one worker and many.
//! - [`flat`]: what the `AnyAddress` walk clears and refuses, decided as the crate compiles.
//! - [`forms`]: each cost-explicit form (D120) built by the bstd path its module's table names,
//!   in a task's frame, with one operation: not a simulation test, a check of the exports.
//! - `unfinished` (rustc debug builds only): a must-finish value dropped unfinished stops,
//!   naming its type and where it was made; one finished, or dropped by an unwind, does not.
//! - [`cell`]: one token reads and writes every cell of its kind, behind one lock across
//!   threads too.
//! - [`names`]: the compile-time checks of `path!` and `var!` are the run-time ones.
//! - [`scopes`]: when a scope joins, its tasks have all ended, and each join gives its own
//!   outcome.
//! - [`inflight`]: a `Pending` op waited for or cancelled never lands after it returned.
//! - [`missing`]: a withheld capability is `None` at the root and its `need_` names it.
//! - [`close`]: `close_synced` flushes a writable file and syncs its name, or returns the
//!   sync's failure.
//! - [`eval`]: an evaluator gives a memo point's own value, a memo stays within its limit, and
//!   provenance records exactly the calls made.
//! - [`narrows`]: narrowing never widens, for every capability of "The rest of the set" that
//!   has a narrowing: one harness over a trait of cases, one control a case.
//! - [`kv`]: `Kv`, put and deleted synced, agrees with a model map through crashes.
//! - [`own`]: the derived ownership properties hold of plain types, the last release of a
//!   handle gives its value back, and shares split and join to the whole.
//! - [`local`]: a local pair delivers bytes in order, exactly once.
//! - [`budget`]: a `Net`'s byte limit and a `Dir`'s quota are never exceeded, and spent
//!   exactly.
//! - [`requests`]: `Http::handler` and `Http::over` give the same answer to the same request,
//!   and refuse the same ones once narrowed.
//! - [`hosted`]: each simulated provider once, a scripted value in and a recorded one out.
//! - [`par`]: `reduce`, `map_into` and `for_each` give the sequential result in every order
//!   their halves ran, and ragged columns are refused.
//! - [`placement`]: a started task resumes from every wait on the worker it started on.
//! - [`freeze`]: a frozen value is read the same through every handle and dropped once.
//! - [`swap`]: a `Swap`'s reader sees the last publish, and a replaced value outlives every task
//!   that was in when it was replaced.
//! - [`flight`]: a key is computed at most once at a time, failures are retried, the table
//!   stays in its bound; and the driver once.
//! - [`chan`]: a channel is bounded, in order, each value once, drained before closed; its
//!   waits end at their deadline; flat messages from many producers come out once each, in
//!   order, through the ring (plant: the ring's back index forgets its front).
//! - [`atomics`]: the named atomics mean what their docs say (their orderings are untested).
//! - [`ranks`]: one lock-order token a task, back when dropped.
//! - [`writers`]: processes publishing into one folder at once never fail one another, and a
//!   reader sees each file absent or whole (plants: a temporary shared across processes, a
//!   publish that replaces).
//! - [`ancestors`]: the folders above the start are exactly the granted ones and only read;
//!   a step past the top and a name back into the start are typed refusals.
//!
//! The compile-time half, that dropping a `Scope`, `Task`, `Pending` or `File<ReadWrite>`
//! unfinished is an error, is in crates/hir-ty-linear's fixtures (`bstd_*`): that harness
//! builds small crates over minicore and cannot reach this one, so they mirror its types.
//! - [`image`]: PNG decode of encode is the image for every colour type and depth, and decode
//!   of any bytes never panics nor asks its allocator past its limit; fixed vectors.
//! - [`mp4`]: the muxer's boxes parse back to the packets, in both layouts, the same packets
//!   give the same bytes, and out-of-order packets are refused by name.
//! - [`simtest`]: `#[bstd::test]` itself, on a counter kept in two files: its planted bugs
//!   are caught within the default seeds, the printed seed replays to the same trace, and the
//!   correct counter passes them all.
//!
//! Replay: a failure prints its plan, the simulation's seed in it; a control prints the seed of
//! the plan that caught its plant.

mod ancestors;
mod arena;
mod atomics;
mod budget;
mod cancel;
mod cell;
mod chan;
mod close;
mod contexts;
mod crash;
mod datagrams;
mod deadlines;
mod dirs;
mod durable;
mod effects;
mod entry;
mod grants;
mod guest;
mod hold;
mod home;
mod iter;
mod layers;
mod env;
mod eval;
mod explicit;
mod flat;
mod flight;
mod forms;
mod freeze;
mod fast_tests;
mod gpu_tests;
mod hosted;
mod inflight;
mod input;
mod kv;
mod journal;
mod local;
mod looks;
mod read_sized;
mod missing;
#[cfg(feature = "image")]
mod image;
#[cfg(feature = "video")]
mod mp4;
mod names;
mod narrowing;
mod narrows;
mod native_root;
mod out_buffer;
mod overlap;
mod own;
mod par;
mod paths;
mod placement;
mod ranks;
mod reach;
#[cfg(feature = "requests")]
mod requests;
#[cfg(feature = "requests")]
mod requests_servers;
mod scopes;
mod simtest;
mod test_grants;
mod sip_key;
mod swap;
mod syncs;
#[cfg(all(blaze_stage0_rustc, debug_assertions))]
mod unfinished;
mod time_req;
mod upgrades;
mod walk;
mod watch_req;
mod world;
mod writers;

use std::{fmt, time::Duration};

use blaze_sim::{Broke, Config, Tape};

use crate::{
    Plant,
    cx::Cx,
    fs::{Content, Dir, FsError, ReadWrite},
    io::{Io, Limits, SimWorld},
    mem::TASK_FRAME,
    path::Path,
};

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

/// A simulated world of `seed` with `plant`.
fn world(seed: u64, plant: Plant) -> Io {
    Io::planted(SimWorld::new(seed, Limits::USUAL), plant)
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

#[test]
fn atomic_write_rejects_non_leaves_and_preserves_nested_state() {
    use crate::fs::write_atomic;

    for raw in ["", "/", ".", "..", "dir/", "dir/.", "dir/..", "dir//file"] {
        assert!(Path::new(raw).is_err(), "{raw:?}");
    }
    let io = world(334, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").root();
    let nested = dir.subdir(&path("new/parent"));
    let leaf = path("state");
    write_atomic(&cx, &nested, &leaf, b"keep").expect("create missing parents");
    assert!(write_atomic(&cx, &dir, &path("new/parent"), b"replace directory").is_err());
    assert!(io.crash());
    let mut read = cx.bytes();
    nested.read_all(&cx, &leaf, &mut read).expect("child survives crash");
    assert_eq!(read.as_slice(), b"keep");
}

#[test]
fn atomic_write_survives_crash_after_create_replace_and_truncate() {
    let io = world(333, Plant::None);
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").root();
    let target = path("state");
    let large = [0xa5u8; 8193];
    let limited = dir.quota(1);
    let error = crate::fs::write_atomic(&cx, &limited, &target, &large).expect_err("exceeds quota");
    assert!(matches!(error.kind, crate::fs::FsKind::OverQuota(_)));
    assert!(dir.stat(&cx, &target).expect("look for refused file").is_none());
    for bytes in [b"first".as_slice(), large.as_slice(), b"".as_slice()] {
        crate::fs::write_atomic(&cx, &dir, &target, bytes).expect("publish state");
        assert!(io.crash());
        let mut read = cx.bytes();
        dir.read_all(&cx, &target, &mut read).expect("state survives crash");
        assert_eq!(read.as_slice(), bytes);
    }
    let child = path("state/child");
    assert!(crate::fs::write_atomic(&cx, &dir, &child, b"blocked").is_err());
    assert!(crate::fs::write_atomic(&cx, &dir.subdir(&target), &path("child"), b"blocked").is_err());
    assert!(dir.stat(&cx, &child).expect("look for refused child").is_none());
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn atomic_write_replaces_the_name_and_cleans_up_failed_rename() {
    use crate::fs::write_atomic;

    let disk = blaze_core::temp::TempDir::for_test("bstd-write-atomic-");
    let io = crate::test::native(disk.path()).expect("native world");
    let cx = root(&io);
    let dir = io.need_fs().expect("fs").root();
    let target = path("state");
    let limited = dir.quota(3);
    let cancel = cx.cancel_token().child();
    let stopped = cx.with_cancel_token(&cancel.token());
    cancel.cancel();
    let err = write_atomic(&stopped, &limited, &target, b"new").expect_err("already cancelled");
    assert!(matches!(err.kind, crate::fs::FsKind::Stopped(_)));
    assert_eq!(limited.quota_left(), Some(3));
    assert!(!disk.join("state").exists());
    write_atomic(&cx, &dir, &target, b"old").expect("create");
    // A truncate in place would also change this second name for the old inode.
    std::fs::hard_link(disk.join("state"), disk.join("before")).expect("link old state");
    let large = [0x5au8; 8193];
    write_atomic(&cx, &dir, &target, &large).expect("replace");
    assert_eq!(std::fs::read(disk.join("before")).expect("old state").as_slice(), b"old");
    assert_eq!(std::fs::read(disk.join("state")).expect("new state").as_slice(), large.as_slice());

    std::fs::create_dir(disk.join("nested")).expect("make parent");
    write_atomic(&cx, &dir, &path("nested/empty"), b"").expect("empty nested file");
    assert!(std::fs::read(disk.join("nested/empty")).expect("empty file").is_empty());
    assert!(write_atomic(&cx, &dir, &path("nested"), b"blocked").is_err());
    assert!(disk.join("nested/empty").is_file());
    assert_eq!(dir.own_entries(&cx).expect("list root").len(), 3);
    let nested = dir.entries(&cx, &path("nested")).expect("list nested").expect("nested still exists");
    assert_eq!(nested.len(), 1);
    std::os::unix::fs::symlink("nested", disk.join("alias")).expect("plant directory link");
    assert!(write_atomic(&cx, &dir, &path("alias/empty"), b"redirected").is_err());
    assert!(write_atomic(&cx, &dir.subdir(&path("alias")), &path("empty"), b"redirected").is_err());
    write_atomic(&cx, &dir, &path("alias"), b"leaf").expect("replace the link itself");
    let mut read = cx.bytes();
    dir.read_all(&cx, &path("alias"), &mut read).expect("read replacement");
    assert_eq!(read.as_slice(), b"leaf");
    assert!(std::fs::read(disk.join("nested/empty")).expect("unchanged target").is_empty());
}
