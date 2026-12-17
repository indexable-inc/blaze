//! A stopped or asked `blaze engine-check` says where it stands (engine_status.rs): a planted
//! stop after N bodies stops at exactly N with the typed stop and the profile written whole; a
//! status asked mid-run changes nothing of the answer; a worker that never reaches a
//! scheduling point still gets the stopped status from the watcher within its bound, named.
//! Every line here allocates in a frame or on the stack (no global heap).

use bstd::int::Int as _;
use core::fmt::Write as _;

use super::{
    BUDGET, CliError, Io, Limits, Path, Phases, SimWorld, TASK_FRAME, View, engine_check, engine_check_tests,
    print, write,
};


use crate::engine_status::{Act, Asking, Board, Claim, Heading, Label, Plant, STOP_BOUND, Watch, write_status};
use blaze_engine::Stage;
use blaze_own::FixedString;
use bstd::procs::{By, Requests};

const SEC: u64 = 1_000_000_000;

/// One crate of six bodies: enough that a stop after two leaves four not begun.
pub(super) fn six_bodies(io: &Io) {
    write(io, "Cargo.toml", "[package]\nname = \"six\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write(io, "src/lib.rs", "pub fn a() -> u8 {\n    1\n}\n\npub fn b() -> u8 {\n    a() + 1\n}\n\npub fn c() -> u8 {\n    b() + 1\n}\n\npub fn d() -> u8 {\n    c() + 1\n}\n\npub fn e() -> u8 {\n    d() + 1\n}\n\npub fn f() -> u8 {\n    e() + 1\n}\n");
}

/// The check of `ws` on one worker with `asking`, its result as the command's edge gets it.
pub(super) fn checked(io: &Io, asking: Asking<'static>) -> Result<engine_check::Checked, CliError> {
    let mut opts = engine_check_tests::opts(io, 1, true);
    opts.status = asking;
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = cx.frame();
    let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("a path")).expect("open");
    let out = io.need_out().expect("out");
    let err = io.need_err().expect("err");
    let mut phases = Phases::new(io.need_clock().expect("a clock"));
    let mut shown = print::Shown::new(blaze_report::frame::Caps::LINES, View::Person, "/ws", frame);
    let fs = io.need_fs().expect("files");
    let host = io.need_host().expect("host");
    let mut rng = io.need_rng().expect("rng");
    let args = io.args();
    let net = io.net();
    engine_check::check(&cx, &fs, &host, &mut rng, args.as_ref(), net.as_ref(), &root, opts, &mut shown, &mut phases, &out, &err)
}

/// `f` of the profile the check wrote, read into a frame.
pub(super) fn with_profile<R>(io: &Io, f: impl FnOnce(&str) -> R) -> R {
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("a path")).expect("open");
    let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "the profile");
    root.read_all(&cx, &Path::new(print::PROFILE).expect("a path"), &mut bytes).expect("the profile is there");
    f(core::str::from_utf8(bytes.as_slice()).expect("the profile is UTF-8"))
}

/// How often `needle` is on the simulated host's stderr.
pub(super) fn on_stderr(io: &Io, needle: &str) -> usize {
    io.script(|host| core::str::from_utf8(&host.err).map_or(0, |text| text.matches(needle).count())).expect("a simulated host")
}

/// A stage's row's counts (done, started, known), from `stage X: tasks D done / S started / K known`.
pub(super) fn counts(text: &str, stage: Stage) -> (u64, u64, u64) {
    let mut head = FixedString::<32>::new();
    write!(head, "stage {stage:?}").expect("a short name");
    let row = text.lines().find(|line| line.strip_prefix(head.as_str()).is_some_and(|rest| rest.starts_with(':') || rest.starts_with(" (running):"))).unwrap_or_else(|| panic!("no row of {stage:?} in\n{text}"));
    let mut numbers = row.split_once("tasks ").expect("its tasks").1.split(' ').filter_map(|word| word.parse::<u64>().ok());
    let mut next = || numbers.next().unwrap_or_else(|| panic!("three counts in `{row}`"));
    (next(), next(), next())
}

/// (a) A stop planted after the second body: the typed stop in `Bodies`; exactly two bodies
/// started and done; every stage's row, each earlier stage whole; the profile written whole
/// (replaced by a rename, `Dir::publish`) holding the stop's text, which stderr holds too.
/// CONTROL: the same check unplanted answers.
#[test]
fn a_planted_stop_stops_after_exactly_that_many_bodies() {
    let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
    six_bodies(&io);
    let plant = Plant::StopAfter { stage: Stage::Bodies, done: 2, by: By::Terminate };
    match checked(&io, Asking { requests: None, every: None, plant }) {
        Err(CliError::EngineCheck(engine_check::EngineCheckError::Stopped { by: By::Terminate, stage: Some(Stage::Bodies), .. })) => {}
        Err(other) => panic!("the planted stop is the typed stop in Bodies: {other:?}"),
        Ok(_) => panic!("the planted stop answered"),
    }
    with_profile(&io, |text| {
        assert!(text.starts_with("stopped at ") && text.lines().next().is_some_and(|first| first.ends_with("by SIGTERM in stage Bodies")), "its first line:\n{text}");
        let (done, started, known) = counts(text, Stage::Bodies);
        assert_eq!((done, started), (2, 2), "two bodies begun and done, none past the stop:\n{text}");
        assert!(known >= 6, "the six bodies known: {known}\n{text}");
        // Every stage's row; each other stage's phases ran whole (a stage's phases may come
        // between another's, so no order of stages is asserted), Lints none.
        for stage in Stage::ALL {
            let (done, started, known) = counts(text, stage);
            if stage != Stage::Bodies {
                assert!(done == started && done <= known, "{stage:?}: no task of it left part-run:\n{text}");
            }
        }
        assert_eq!(counts(text, Stage::Lints), (0, 0, 0), "no lint task after the stop:\n{text}");
        assert!(text.contains("memory now (bytes):") && text.contains("running: 0 task(s)"), "the memory and running rows:\n{text}");
        // Whole: the stop's last part, the phases, is there.
        assert!(text.contains("phases"), "the phases so far close it:\n{text}");
        assert!(!text.contains("did not stop"), "every worker reached a scheduling point:\n{text}");
    });
    assert_eq!(on_stderr(&io, "stopped at "), 1, "the stop's text on stderr once");
    // CONTROL: unplanted, the same check answers.
    let control = Io::simulated(SimWorld::new(11, Limits::USUAL));
    six_bodies(&control);
    let _answered = bstd::test::expect_ok(checked(&control, Asking::NONE));
    assert_eq!(on_stderr(&control, "stopped at "), 0);
}

/// (b) A status asked after the first body changes nothing: the status, the entries, the puts,
/// the records' digest and the body notes equal a run never asked; the asked run wrote the
/// status (`status at … (asked by SIGUSR1)`) and the end profile carries the stages' rows.
#[test]
fn a_status_asked_mid_run_changes_nothing() {
    let run = |asking: Asking<'static>| {
        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        six_bodies(&io);
        let checked = bstd::test::expect_ok(checked(&io, asking));
        (io, checked)
    };
    let (never, quiet) = run(Asking::NONE);
    let (asked_io, asked) = run(Asking { requests: None, every: None, plant: Plant::StatusAfter { stage: Stage::Bodies, done: 1, by: By::User1 } });
    assert_eq!(on_stderr(&asked_io, "(asked by SIGUSR1)"), 1, "the asked run wrote its status once");
    assert_eq!(on_stderr(&never, "status at "), 0, "CONTROL: the run never asked wrote none");
    assert_eq!(asked.status.0, quiet.status.0, "the exit status");
    assert_eq!((asked.tasks, asked.entered, asked.puts), (quiet.tasks, quiet.entered, quiet.puts), "the tasks planned, entered and put");
    assert_eq!(asked.records.digest(), quiet.records.digest(), "every record put, by digest");
    assert_eq!(asked.bodies, quiet.bodies, "the body notes");
    with_profile(&asked_io, |text| {
        assert!(text.contains("stages at the end, "), "the end profile has the status printer's rows:\n{text}");
        let (done, started, known) = counts(text, Stage::Bodies);
        assert_eq!((done, started), (known, known), "every body done at the end:\n{text}");
    });
}

/// (c) A worker that never reaches a scheduling point: the stop asked at 1 s, nothing before
/// the bound, the watcher's stop at 3.0 s (1 s + [`STOP_BOUND`]), its text naming the task,
/// "did not stop: `x::y` (running 3.0 s)". CONTROL: a driver that claims the stop first leaves
/// the watcher nothing to do; the task ended, nothing is named.
#[test]
fn a_stuck_worker_is_named_by_the_watcher_within_the_bound() {
    assert_eq!(STOP_BOUND.as_secs(), 2);
    let requests = Requests::new();
    let asking = Asking { requests: Some(&requests), every: None, plant: Plant::None };
    let board = Board::new(&asking, core::time::Duration::ZERO);
    let mark = board.phase_began(Stage::Bodies, 3, 0);
    let stuck = board.show(Stage::Bodies, Label::of("x::y"), 4096, 0);
    let mut watch = Watch::new(None);
    assert_eq!(watch.look(SEC / 2, board.stopping(), board.take_status(), false), Act::Nothing, "nothing asked");
    requests.ask_stop(By::Terminate);
    requests.ask_stop(By::Interrupt);
    assert_eq!(watch.look(SEC, board.stopping(), board.take_status(), false), Act::Nothing, "the stop asked: the workers' turn");
    assert_eq!(watch.look(3 * SEC - 1, board.stopping(), board.take_status(), false), Act::Nothing, "within the bound");
    assert_eq!(watch.look(3 * SEC, board.stopping(), board.take_status(), false), Act::Stopped(By::Terminate), "the bound passed; the first stop kept");
    assert_eq!(watch.look(4 * SEC, board.stopping(), board.take_status(), false), Act::Nothing, "the stop is written once");
    assert!(board.claim(Claim::Watcher), "the watcher writes it");
    assert!(!board.claim(Claim::Driver), "a late driver writes nothing");
    let mut text = FixedString::<{ 32 << 10 }>::new();
    write_status(&board, Heading::Stopped { by: By::Terminate, stuck: true }, 3 * SEC, &mut text).expect("it fits");
    let text = text.as_str();
    assert!(text.starts_with("stopped at 3.0 s by SIGTERM in stage Bodies\n"), "{text}");
    assert!(text.contains("did not stop: `x::y` (running 3.0 s)\n"), "the stuck task named:\n{text}");
    assert!(text.contains("stage Bodies (running): tasks 0 done / 1 started / 3 known"), "{text}");
    // CONTROL: the driver claimed the stop before the bound.
    let mut early = Watch::new(None);
    assert_eq!(early.look(SEC, Some(By::Terminate), None, false), Act::Nothing);
    assert_eq!(early.look(3 * SEC, Some(By::Terminate), None, true), Act::Nothing, "claimed by the driver");
    stuck.end(3 * SEC);
    board.phase_ended(mark, 3, 3 * SEC);
    let mut after = FixedString::<{ 32 << 10 }>::new();
    write_status(&board, Heading::Stopped { by: By::Terminate, stuck: true }, 3 * SEC, &mut after).expect("it fits");
    assert!(!after.as_str().contains("did not stop: `"), "CONTROL: the task ended, none named:\n{}", after.as_str());
}

/// The periodic line is due once an interval, and a status asked is written before a line.
#[test]
fn the_line_is_due_once_an_interval() {
    let mut watch = Watch::new(Some(core::time::Duration::from_secs(30)));
    assert_eq!(watch.look(29 * SEC, None, None, false), Act::Nothing);
    assert_eq!(watch.look(30 * SEC, None, None, false), Act::Line);
    assert_eq!(watch.look(31 * SEC, None, None, false), Act::Nothing);
    assert_eq!(watch.look(61 * SEC, None, Some(By::Info), false), Act::Status(By::Info));
    assert_eq!(watch.look(61 * SEC, None, None, false), Act::Line);
    let board = Board::new(&Asking::NONE, core::time::Duration::ZERO);
    let _mark = board.phase_began(Stage::Bodies, 9120, 0);
    let _long = board.show(Stage::Bodies, Label::of("tempo_node::run"), 0, 79 * SEC);
    let mut line = FixedString::<512>::new();
    crate::engine_status::line(&board, 120 * SEC, &mut line).expect("it fits");
    let line = line.as_str();
    assert!(line.starts_with("t 120 s · Bodies 0/9120 tasks · footprint "), "{line}");
    assert!(line.ends_with(" · longest: tempo_node::run 41 s\n"), "{line}");
}

/// Simultaneous `build.rs`, `fetch`, `proc-macro`, and Blaze `Names`/`Bodies` work on the
/// status board feeds `report_live` into `blaze_screen::RunStatus` with slowest-first ordering,
/// explicit `[external]` attribution for `build.rs`, and clean multi-line erase — AND enhances
/// `--status-every` plain log lines with the same separation without altering stage task counts
/// for `show_activity`.
#[test]
fn board_separates_build_rs_fetch_proc_macro_and_blaze_in_live_and_periodic_output() {
    let board = Board::new(&Asking::NONE, core::time::Duration::ZERO);
    let _scripts_mark = board.phase_began(Stage::Scripts, 10, 0);
    let _names_mark = board.phase_began(Stage::Names, 100, 0);
    let _bodies_mark = board.phase_began(Stage::Bodies, 400, 0);

    // Start slower build.rs script AFTER a faster one to verify slowest-first sorting.
    let _fast_script = board.show_kind(
        Stage::Scripts,
        blaze_screen::WorkKind::BuildScript,
        Label::of("openssl-sys"),
        0,
        116_800_000_000,
    );
    let _slow_script = board.show_kind(
        Stage::Scripts,
        blaze_screen::WorkKind::BuildScript,
        Label::of("librocksdb-sys · cc/c++"),
        0,
        77_900_000_000,
    );
    let _fetch = board.show_kind(
        Stage::Units,
        blaze_screen::WorkKind::Fetch,
        Label::of("tokio"),
        0,
        118_200_000_000,
    );
    // Live proc-macro expansion via `show_activity` must appear without changing stage counts.
    let _proc = board.show_activity(
        blaze_screen::WorkKind::ProcMacro,
        Label::of("serde_derive"),
        117_600_000_000,
    );
    let _name_task = board.show(Stage::Names, Label::of("reth-db"), 0, 119_500_000_000);
    let _body_task = board.show(Stage::Bodies, Label::of("tempo-node"), 0, 119_200_000_000);

    let now_ns = 120 * SEC;

    // 1. Verify `--status-every` plain log line explicitly separates external work.
    let mut periodic = FixedString::<1024>::new();
    crate::engine_status::line(&board, now_ns, &mut periodic).expect("periodic fits");
    let periodic = periodic.as_str();
    assert!(
        periodic.contains(" · build.rs [external]: librocksdb-sys · cc/c++ 42 s, openssl-sys 3 s"),
        "expected build.rs external attribution sorted slowest-first:\n{periodic}"
    );
    assert!(periodic.contains(" · fetch: tokio 1 s"), "expected fetch attribution:\n{periodic}");
    assert!(periodic.contains(" · proc-macro: serde_derive 2 s"), "expected proc-macro attribution:\n{periodic}");
    assert!(periodic.ends_with(" · longest: librocksdb-sys · cc/c++ 42 s\n"), "{periodic}");

    // 2a. Verify `report_live` -> `RunStatus` -> `encode_status` compact inline fallback (`rows < 14`).
    struct Sink(blaze_core::lock::Lock<blaze_screen::RunStatus>, u64);
    impl blaze_screen::Watch for Sink {
        fn see(&self, step: blaze_screen::Step<'_>) {
            self.0.lock().see(self.1, step);
        }
        fn paths(&self) -> bool {
            true
        }
    }
    let compact_sink = Sink(
        blaze_core::lock::Lock::new(
            "test.sink.compact",
            blaze_screen::RunStatus::new(blaze_screen::RunStatusOpts {
                caps: blaze_screen::Caps { live: true, cols: 110, rows: 13, unicode: true },
                command: blaze_screen::Command::Check,
            }),
        ),
        120_000,
    );
    crate::engine_status::report_live(&board, now_ns, &compact_sink);
    let mut compact_status = compact_sink.0.lock();
    let Some(compact_frame) = compact_status.frame() else { panic!("expected inline TUI block frame") };
    assert!(matches!(compact_frame, blaze_screen::StatusFrame::DrawBlock(_)), "rows < 14 must use compact StatusBlock");
    let mut encoded = blaze_screen::LineBuf::<4096>::new();
    blaze_screen::encode_status(&compact_frame, &blaze_report::terminal::Terminal::PIPE, &mut encoded).expect("fits");
    let rendered = encoded.as_str();
    assert!(rendered.contains("blaze check"), "summary header:\n{rendered}");
    assert!(rendered.contains("(6 active)"), "active task count:\n{rendered}");
    assert!(
        rendered.contains("  build.rs    librocksdb-sys · cc/c++ (42.1s), openssl-sys (3.2s)  [external]"),
        "build.rs row:\n{rendered}"
    );
    assert!(rendered.contains("  fetch       tokio (1.8s)"), "fetch row:\n{rendered}");
    assert!(rendered.contains("  proc-macro  serde_derive (2.4s)"), "proc-macro row:\n{rendered}");
    assert!(
        rendered.contains("  checking    tempo-node (0.8s), reth-db (0.5s)  · names / bodies"),
        "blaze checking row:\n{rendered}"
    );
    assert_eq!(compact_status.finish(), Some(blaze_screen::StatusFrame::EraseLines(5)), "must erase all 5 lines on finish");

    // 2b. Verify `report_live` -> `RunStatus` -> `encode_status` wide full-screen alt-screen TUI.
    let wide_sink = Sink(
        blaze_core::lock::Lock::new(
            "test.sink.wide",
            blaze_screen::RunStatus::new(blaze_screen::RunStatusOpts {
                caps: blaze_screen::Caps { live: true, cols: 120, rows: 24, unicode: true },
                command: blaze_screen::Command::Check,
            }),
        ),
        120_000,
    );
    crate::engine_status::report_live(&board, now_ns, &wide_sink);
    let mut wide_status = wide_sink.0.lock();
    let Some(wide_frame) = wide_status.frame() else { panic!("expected EnterAltScreen dashboard frame") };
    assert!(matches!(wide_frame, blaze_screen::StatusFrame::EnterAltScreen(_)), "120x24 must enter alt-screen dashboard");
    let mut wide_encoded = blaze_screen::LineBuf::<32768>::new();
    blaze_screen::encode_status(&wide_frame, &blaze_report::terminal::Terminal::PIPE, &mut wide_encoded).expect("wide fits");
    let wide_rendered = wide_encoded.as_str();
    assert!(wide_rendered.contains("\x1b[?1049h"), "expected EnterAltScreen sequence");
    assert!(wide_rendered.contains("blaze check"), "dashboard header:\n{wide_rendered}");
    assert!(wide_rendered.contains("WORKERS (6/6)"), "workers header:\n{wide_rendered}");
    assert!(wide_rendered.contains("[build.rs]"), "build.rs tag:\n{wide_rendered}");
    assert!(wide_rendered.contains("librocksdb-sys · cc/c++"), "slow build.rs lane:\n{wide_rendered}");
    assert!(wide_rendered.contains("openssl-sys"), "fast build.rs lane:\n{wide_rendered}");
    assert!(wide_rendered.contains("[fetch]"), "fetch tag:\n{wide_rendered}");
    assert!(wide_rendered.contains("[proc-mac]"), "proc-macro tag:\n{wide_rendered}");
    assert!(wide_rendered.contains("tempo-node"), "tempo-node lane:\n{wide_rendered}");
    assert!(wide_rendered.contains("reth-db"), "reth-db lane:\n{wide_rendered}");
    assert_eq!(wide_status.finish(), Some(blaze_screen::StatusFrame::LeaveAltScreen), "must leave alt-screen on finish");

    // 3. Verify `show_activity` did not alter stage task counters.
    let mut dump = FixedString::<{ 32 << 10 }>::new();
    write_status(&board, Heading::End, now_ns, &mut dump).expect("dump fits");
    assert_eq!(counts(dump.as_str(), Stage::Names), (0, 1, 100), "show_activity must not alter Names started count");
    assert_eq!(counts(dump.as_str(), Stage::Bodies), (0, 1, 400), "show_activity must not alter Bodies started count");
}

/// `DashboardSnapshot` emitted by `report_live` captures all 20 (18+) active workers without
/// truncating to `MAX_GROUP_ITEMS = 3`, all 7 engine phases (`Stage::ALL`) with exact counts and
/// states, cache hits, diagnostic error/warning counts, and the top-8 completed slowest items
/// (`>= 200 ms`, cold path only).
#[test]
fn dashboard_snapshot_captures_all_workers_seven_phases_and_slowest_items() {
    let board = Board::new(&Asking::NONE, core::time::Duration::ZERO);
    board.set_workers(24);
    board.record_errors(2);
    board.record_warnings(5);

    // 1. Units (Done, 12/12, 10 cached)
    let units_mark = board.phase_began(Stage::Units, 12, 0);
    board.record_cached(Stage::Units, 10);
    board.phase_ended(units_mark, 12, 100_000_000);

    // 2. Scripts (Active, 2/4 done, 1 cached, 2 active BuildScript workers)
    let _scripts_mark = board.phase_began(Stage::Scripts, 4, 100_000_000);
    board.record_cached(Stage::Scripts, 1);
    for i in 0..2u64 {
        let fast_script = board.show_kind(
            Stage::Scripts,
            blaze_screen::WorkKind::BuildScript,
            Label::of("fast-script"),
            0,
            100_000_000 + i * 20_000_000,
        );
        fast_script.end(150_000_000 + i * 20_000_000);
    }

    // 3. Outlines (Done, 80/80, 75 cached)
    let outlines_mark = board.phase_began(Stage::Outlines, 80, 200_000_000);
    board.record_cached(Stage::Outlines, 75);
    board.phase_ended(outlines_mark, 80, 350_000_000);

    // 4. Names (Done, 30/30)
    let names_mark = board.phase_began(Stage::Names, 30, 350_000_000);
    board.phase_ended(names_mark, 30, 600_000_000);

    // 5. Heads (Done, 200/200)
    let heads_mark = board.phase_began(Stage::Heads, 200, 600_000_000);
    board.phase_ended(heads_mark, 200, 800_000_000);

    // 6. Bodies (Active, 11/500 done + 16 active Blaze workers)
    let _bodies_mark = board.phase_began(Stage::Bodies, 500, 800_000_000);

    // Fast completed task (150 ms < SLOW_ITEM_MIN_NS = 200 ms): must NOT enter slowest ring.
    let fast_body = board.show(Stage::Bodies, Label::of("fast_crate::tiny_fn"), 0, 1_000_000_000);
    fast_body.end(1_150_000_000);

    // 10 slow completed tasks (>= 200 ms) out of order: top 8 must be retained descending.
    let slow_ms: [u64; 10] = [400, 2_500, 250, 900, 600, 1_500, 300, 800, 500, 700];
    for (idx, dur_ms) in slow_ms.into_iter().enumerate() {
        let mut label = Label::EMPTY;
        _ = write!(label, "slow_crate::fn_{idx:02}");
        let start_ns = 2_000_000_000 + idx.widen_to::<u64>() * 10_000_000;
        let run = board.show(Stage::Bodies, label, 0, start_ns);
        run.end(start_ns + dur_ms * 1_000_000);
    }

    // 7. Lints remains Pending (0/0).

    // Launch 20 simultaneous active workers (2 BuildScript + 1 Fetch + 1 ProcMacro + 16 Blaze).
    let now_ns = 20 * SEC;
    let _active_scripts = [
        board.show_kind(Stage::Scripts, blaze_screen::WorkKind::BuildScript, Label::of("openssl-sys"), 0, 16 * SEC),
        board.show_kind(Stage::Scripts, blaze_screen::WorkKind::BuildScript, Label::of("librocksdb-sys"), 0, 12 * SEC),
    ];
    let _active_fetch = board.show_activity(blaze_screen::WorkKind::Fetch, Label::of("tokio"), 17 * SEC);
    let _active_pm = board.show_activity(blaze_screen::WorkKind::ProcMacro, Label::of("serde_derive"), 18 * SEC);
    let _active_blaze: [crate::engine_status::Running<'_>; 16] = core::array::from_fn(|i| {
        let mut label = Label::EMPTY;
        _ = write!(label, "worker_crate_{i:02}::body_{i:02}");
        let start_ms = 19_000u64.saturating_sub(u64::try_from(i + 1).unwrap_or(0) * 100);
        board.show(Stage::Bodies, label, 0, start_ms * 1_000_000)
    });

    // Capture the emitted `Step::Workers` and `Step::Dashboard` via `report_live`.
    struct Capture {
        workers_step: blaze_core::lock::Lock<Option<u16>>,
        snapshot: blaze_core::lock::Lock<Option<blaze_screen::DashboardSnapshot>>,
    }
    impl blaze_screen::Watch for Capture {
        fn see(&self, step: blaze_screen::Step<'_>) {
            match step {
                blaze_screen::Step::Workers(w) => *self.workers_step.lock() = Some(w),
                blaze_screen::Step::Dashboard(snap) => *self.snapshot.lock() = Some(*snap),
                blaze_screen::Step::Began(_)
                | blaze_screen::Step::Placed { .. }
                | blaze_screen::Step::Resolving { .. }
                | blaze_screen::Step::Answered(_)
                | blaze_screen::Step::Started
                | blaze_screen::Step::Waits
                | blaze_screen::Step::Answers
                | blaze_screen::Step::Progress { .. }
                | blaze_screen::Step::Activity(_)
                | blaze_screen::Step::Target(_)
                | blaze_screen::Step::ProgressCap(_)
                | blaze_screen::Step::Says
                | blaze_screen::Step::TestTui(_) => {}
            }
        }
        fn paths(&self) -> bool {
            true
        }
    }
    let capture = Capture {
        workers_step: blaze_core::lock::Lock::new("test.capture.workers", None),
        snapshot: blaze_core::lock::Lock::new("test.capture.snap", None),
    };
    crate::engine_status::report_live(&board, now_ns, &capture);

    assert_eq!(*capture.workers_step.lock(), Some(24));
    let snap = capture.snapshot.lock().expect("report_live must emit Step::Dashboard");

    // Verify all 20 active workers captured (never truncated at 3) in external-first, slowest-first order.
    assert_eq!(snap.total_workers, 24);
    assert_eq!(snap.active_workers, 20);
    assert_eq!(snap.workers().len(), 20, "must capture all 20 active workers");
    assert_eq!(snap.workers()[0].kind, blaze_screen::WorkKind::BuildScript);
    assert_eq!(snap.workers()[0].label.as_str(), "librocksdb-sys");
    assert_eq!(snap.workers()[0].elapsed_ms, 8_000);
    assert_eq!(snap.workers()[1].kind, blaze_screen::WorkKind::BuildScript);
    assert_eq!(snap.workers()[1].label.as_str(), "openssl-sys");
    assert_eq!(snap.workers()[1].elapsed_ms, 4_000);
    assert_eq!(snap.workers()[2].kind, blaze_screen::WorkKind::Fetch);
    assert_eq!(snap.workers()[2].label.as_str(), "tokio");
    assert_eq!(snap.workers()[3].kind, blaze_screen::WorkKind::ProcMacro);
    assert_eq!(snap.workers()[3].label.as_str(), "serde_derive");
    assert_eq!(snap.workers()[4].kind, blaze_screen::WorkKind::Blaze);
    assert_eq!(snap.workers()[4].label.as_str(), "worker_crate_15::body_15");
    assert_eq!(snap.workers()[4].elapsed_ms, 2_600);
    assert_eq!(snap.workers()[19].kind, blaze_screen::WorkKind::Blaze);
    assert_eq!(snap.workers()[19].label.as_str(), "worker_crate_00::body_00");
    assert_eq!(snap.workers()[19].elapsed_ms, 1_100);

    // Verify all 7 engine phases and their exact counts/states.
    let phases = snap.phases();
    assert_eq!(phases.len(), blaze_engine::STAGES);
    let expected_phases = [
        ("units", blaze_screen::PhaseState::Done, 12u32, 12u32),
        ("scripts", blaze_screen::PhaseState::Active, 2, 4),
        ("outlines", blaze_screen::PhaseState::Done, 80, 80),
        ("names", blaze_screen::PhaseState::Done, 30, 30),
        ("heads", blaze_screen::PhaseState::Done, 200, 200),
        ("bodies", blaze_screen::PhaseState::Active, 11, 500),
        ("lints", blaze_screen::PhaseState::Pending, 0, 0),
    ];
    for (got, (name, state, done, total)) in phases.iter().zip(expected_phases) {
        assert_eq!(got.name.as_str(), name);
        assert_eq!(got.state, state, "phase {name} state");
        assert_eq!((got.done, got.total), (done, total), "phase {name} counts");
    }

    // Verify aggregate progress, cache hits, progress cap, errors & warnings.
    assert_eq!((snap.done, snap.total), (335, 826));
    assert_eq!(snap.cached_count, 86);
    assert_eq!(snap.progress_cap, 90);
    assert_eq!(snap.errors, 2);
    assert_eq!(snap.warnings, 5);

    // Verify TOP_SLOWEST = 8 completed slow items (>= 200 ms) sorted descending, fast item excluded.
    let slowest = snap.slowest();
    assert_eq!(slowest.len(), blaze_screen::MAX_SLOWEST);
    let got_ms: [u64; 8] = core::array::from_fn(|i| slowest[i].elapsed_ms);
    assert_eq!(got_ms, [2_500, 1_500, 900, 800, 700, 600, 500, 400]);
    assert!(
        slowest.iter().all(|item| item.label.as_str() != "fast_crate::tiny_fn"),
        "fast < 200 ms item must not enter slowest ring"
    );

    // Verify per-worker-slot sliding-window busy tracking on `core_util` (20/24 active).
    assert_eq!(snap.core_util.worker_slot_count, 24);
    assert_eq!(snap.core_util.active_count(), 20);
    assert_eq!(snap.core_util.aggregate_pct(), 83);

    // Verify the snapshot renders cleanly into a wide 160x40 dashboard frame showing all 20 workers
    // and the shared live worker/core utilization meter strip.
    let mut status = blaze_screen::RunStatus::new(blaze_screen::RunStatusOpts {
        caps: blaze_screen::Caps { live: true, cols: 160, rows: 40, unicode: true },
        command: blaze_screen::Command::Check,
    });
    status.see(20_000, blaze_screen::Step::Dashboard(&snap));
    let Some(frame) = status.frame() else { panic!("expected EnterAltScreen dashboard frame") };
    assert!(matches!(frame, blaze_screen::StatusFrame::EnterAltScreen(_)));
    let mut out = blaze_screen::LineBuf::<32768>::new();
    blaze_screen::encode_status(&frame, &blaze_report::terminal::Terminal::PIPE, &mut out).expect("160x40 fits");
    let rendered = out.as_str();
    assert!(rendered.contains("workers ["), "core/worker meter strip rendered:\n{rendered}");
    assert!(rendered.contains("83%"), "worker saturation pct rendered:\n{rendered}");
    assert!(rendered.contains("WORKERS (20/24)"), "workers header:\n{rendered}");
    assert!(rendered.contains("worker_crate_00::body_00"), "all 16 blaze workers rendered:\n{rendered}");
    assert!(rendered.contains("worker_crate_15::body_15"), "slowest blaze worker rendered:\n{rendered}");
    assert!(rendered.contains("2 errors"), "error count rendered:\n{rendered}");
    assert!(rendered.contains("5 warnings"), "warning count rendered:\n{rendered}");
    assert!(rendered.contains("Slowest:"), "slowest strip rendered:\n{rendered}");
}
