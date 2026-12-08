use std::{
    io::{self, BufRead as _, BufReader, Read as _, Write as _},
    net::{SocketAddr, TcpStream},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::Duration,
};

use blaze_script::json::{self, Value};

use super::{
    EXAMPLE, EXAMPLE_FILE,
    exec::RuntimeHandle,
    lang::{self, ErrorKind, PlanNotice, Resource, SwarmPlan},
    sched::{CheckpointStatus, Directive, Event, NodeStatus, Plant, SwarmEngine},
    ui,
};

const MINUTE: u64 = 60_000;

const SCENARIO: &str = r#"
swarm simulation [budget: wall 50m, cpu 4]:
run a [cmd: "true", lease: lir/**, uses: cpu]:
    done when: "true"
    at 49m => abort
run b [cmd: "true", writes: lir/target, uses: cpu]:
    done when: "true"
    at 49m => abort
race lower(a, b)
run serial_a [cmd: "true", lease: shared/**, uses: cpu]:
    at 49m => sample_profile
run serial_b [cmd: "true", writes: shared/file, uses: cpu]:
    at 49m => sample_profile
agent ladder [engine: codex, model: small -> large @ 40m, lease: src/**, uses: cpu]:
    prompt: "Improve the planner # including edge cases"
    at 45m => abort
    at 10m if rate < 2 => escalate
    at 2m => sample_profile
run legacy_active [cmd: "echo legacy aot", writes: aot/current, uses: store]:
    at 49m => abort
run legacy_future [cmd: "echo legacy aot", writes: aot/future, after: a | b, uses: store]:
    at 49m => abort
run report [cmd: "true", after: a | b, uses: store]:
    at 49m => sample_profile
run standby [cmd: "true", on_demand: true, uses: cpu]:
    at 49m => sample_profile
on fact(forbid(key, mode)) => cancel_matching(key, mode)
on fact(need_diag(node)) => spawn standby
"#;

fn plan(source: &str) -> SwarmPlan {
    lang::parse_and_validate(source).expect("fixture must pass .orc preflight")
}

#[test]
fn preflight_accepts_shipping_plan_and_classifies_leases() {
    let disk_example = std::fs::read_to_string(blaze_script::repo_root().join(EXAMPLE_FILE))
        .expect("examples/ship_2ir.orc must exist");
    assert_eq!(disk_example, EXAMPLE, "embedded fallback EXAMPLE must match examples/ship_2ir.orc");

    let shipping = plan(EXAMPLE);
    assert_eq!(shipping.name, "ship_2ir");
    assert_eq!(shipping.budget_wall_ms, 90 * MINUTE);
    assert_eq!(shipping.budget_cpu, 6);
    assert!(
        shipping
            .nodes
            .iter()
            .find(|node| node.id == "fix_lir_a")
            .expect("LIR race member")
            .auto_worktree
    );
    assert!(shipping.notices.iter().any(|notice| matches!(notice, PlanNotice::AutoWorktree(..))));

    let fixture = plan(SCENARIO);
    assert!(fixture.notices.iter().any(|notice| {
        matches!(notice, PlanNotice::SerializedLease(left, right) if left == "serial_a" && right == "serial_b")
    }));
    let ladder = fixture.nodes.iter().find(|node| node.id == "ladder").expect("ladder node");
    assert_eq!(
        ladder.checkpoints.iter().map(|point| point.at_ms).collect::<Vec<_>>(),
        [2 * MINUTE, 10 * MINUTE, 45 * MINUTE]
    );
}

#[test]
fn preflight_rejects_missing_ladders_cycles_and_unknown_references() {
    let cases = [
        ("run a [cmd: \"true\"]:\n", ErrorKind::MissingTimeLadder),
        (
            "run a [cmd: \"true\", after: b]:\n    at 1s => abort\nrun b [cmd: \"true\", after: a]:\n    at 1s => abort\n",
            ErrorKind::DependencyCycle,
        ),
        ("run a [cmd: \"true\", after: missing]:\n    at 1s => abort\n", ErrorKind::UnknownNodeRef),
        ("run a [cmd: \"true\"]:\n    at 1s => pivot(missing)\n", ErrorKind::UnknownNodeRef),
        ("run a [cmd: \"true\"]:\n    at 1s => spawn missing\n", ErrorKind::UnknownNodeRef),
        (
            "run a [cmd: \"true\"]:\n    at 1s => abort\nrace(a, missing)\n",
            ErrorKind::UnknownNodeRef,
        ),
        (
            "run a [cmd: \"true\"]:\n    at 1s => abort\non fact(change(name)) => steer(missing, \"review\")\n",
            ErrorKind::UnknownNodeRef,
        ),
        (
            "run a [cmd: \"true\"]:\n    at 1s => abort\nrun a [cmd: \"true\"]:\n    at 1s => abort\n",
            ErrorKind::DuplicateNodeId,
        ),
    ];
    for (body, expected) in cases {
        let source = format!("swarm test [budget: wall 1h30m, cpu 2]:\n{body}");
        let errors = lang::parse_and_validate(&source).expect_err("invalid plan accepted");
        let diagnostic = errors.iter().find(|error| error.kind == expected).expect(body);
        assert!(diagnostic.line > 0);
        if expected == ErrorKind::DependencyCycle {
            assert!(diagnostic.message.contains('a') && diagnostic.message.contains('b'));
        }
    }
}

#[test]
fn glob_overlap_covers_segment_and_recursive_wildcards() {
    for (left, right, expected) in [
        ("src/**", "src/a/b.rs", true),
        ("src/**", "src", true),
        ("src/*", "src/a/b.rs", false),
        ("src/*.rs", "src/lib.*", true),
        ("src/a*.rs", "src/b*.rs", false),
        ("src/**/mod.rs", "src/mod.rs", true),
        ("src/**/mod.rs", "src/foo/lib.rs", false),
        ("src", "src-other", false),
    ] {
        assert_eq!(lang::globs_overlap(left, right), expected, "{left}, {right}");
        assert_eq!(lang::globs_overlap(right, left), expected, "{right}, {left}");
    }
}

struct ChoiceTape(u64);

impl ChoiceTape {
    fn draw(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = self.0;
        let x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (x ^ (x >> 31)) % bound
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Violation {
    CpuBudget,
    LeaseCoverage,
    LeaseConflict,
    TerminalLease,
    Dependency,
    Forbid,
    Race,
    Checkpoint,
    WallBudget,
    Reach(&'static str),
}

fn oracle(engine: &SwarmEngine, ticked: bool) -> Result<(), Violation> {
    use NodeStatus::{Running, Succeeded};

    let claimants = engine.plan.nodes.iter().filter(|spec| {
        engine.nodes[&spec.id].status == Running && spec.uses == Some(Resource::Cpu)
    });
    if claimants.count() > engine.plan.budget_cpu {
        return Err(Violation::CpuBudget);
    }

    for (index, lease) in engine.board.leases.iter().enumerate() {
        if engine.nodes[&lease.holder].status != Running {
            return Err(Violation::TerminalLease);
        }
        if engine.board.leases[..index].iter().any(|other| {
            other.holder != lease.holder
                && other.worktree == lease.worktree
                && lang::globs_overlap(&other.pattern, &lease.pattern)
        }) {
            return Err(Violation::LeaseConflict);
        }
    }

    for spec in &engine.plan.nodes {
        let state = &engine.nodes[&spec.id];
        if state.status == Running {
            if spec.write_patterns().any(|pattern| {
                !engine
                    .board
                    .leases
                    .iter()
                    .any(|lease| lease.holder == spec.id && lease.pattern == pattern)
            }) {
                return Err(Violation::LeaseCoverage);
            }
            if spec
                .after
                .as_ref()
                .is_some_and(|deps| !deps.satisfied(&|id| engine.nodes[id].status == Succeeded))
            {
                return Err(Violation::Dependency);
            }
            if spec.id.starts_with("legacy_") && !engine.board.forbids.is_empty() {
                return Err(Violation::Forbid);
            }
            if ticked && let Some(started) = state.started_ms {
                let elapsed = engine.now_ms - started;
                if spec.checkpoints.iter().zip(&state.checkpoints).any(|(point, status)| {
                    point.at_ms <= elapsed && *status == CheckpointStatus::Pending
                }) {
                    return Err(Violation::Checkpoint);
                }
            }
            if engine.now_ms >= 50 * MINUTE {
                return Err(Violation::WallBudget);
            }
        }
    }
    for (race, winner) in engine.plan.races.iter().zip(&engine.race_winners) {
        if let Some(winner) = winner {
            if engine.nodes[winner].status != Succeeded
                || race.members.iter().any(|member| {
                    member != winner && matches!(engine.nodes[member].status, Running | Succeeded)
                })
            {
                return Err(Violation::Race);
            }
        }
    }
    Ok(())
}

fn reach(condition: bool, label: &'static str) -> Result<(), Violation> {
    if condition { Ok(()) } else { Err(Violation::Reach(label)) }
}

fn progress(node_id: &str, rate: f64, progress_pct: u8) -> Event {
    Event::NodeProgress {
        node_id: node_id.to_owned(),
        progress_pct,
        rate,
        stage: "editing".to_owned(),
        output_line: Some("reviewing compiler diagnostics".to_owned()),
    }
}

enum ReachPoint {
    Fuzz,
    Parallel,
    Sample,
    Forbid,
    Escalate,
    Race,
    Spawn,
    Handoff,
    Abort,
    Deadline,
}

fn scenario(seed: u64, engine: &mut SwarmEngine) -> Result<(), (usize, Violation)> {
    use NodeStatus::{Aborted, Cancelled, Forbidden, Running, Standby, Succeeded};

    let mut tape = ChoiceTape(seed);
    let (winner, loser) = if tape.draw(2) == 0 { ("a", "b") } else { ("b", "a") };
    let mut events = vec![
        (0, ReachPoint::Parallel, Event::Start),
        (MINUTE, ReachPoint::Fuzz, progress("ladder", 1.0, 7)),
        (2 * MINUTE, ReachPoint::Sample, Event::Tick),
        (
            5 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Forbid,
            Event::FactPosted {
                author: winner.to_owned(),
                kind: "forbid".to_owned(),
                args: vec!["LEGACY".to_owned(), "AOT".to_owned()],
                summary: "Retire legacy AOT".to_owned(),
            },
        ),
        (10 * MINUTE, ReachPoint::Escalate, Event::Tick),
        (
            14 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Race,
            Event::NodeDoneCheck { node_id: winner.to_owned(), passed: true },
        ),
        (
            16 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Handoff,
            Event::NodeExited {
                node_id: "serial_a".to_owned(),
                exit_code: 0,
                summary: "Completed shared edit".to_owned(),
            },
        ),
        (
            18 * MINUTE + tape.draw(MINUTE),
            ReachPoint::Spawn,
            Event::FactPosted {
                author: winner.to_owned(),
                kind: "need_diag".to_owned(),
                args: vec!["report".to_owned()],
                summary: "Capture diagnostics".to_owned(),
            },
        ),
        (45 * MINUTE, ReachPoint::Abort, Event::Tick),
        (50 * MINUTE, ReachPoint::Deadline, Event::Tick),
    ];
    for _ in 0..24 {
        let now = 1 + tape.draw(50 * MINUTE - 1);
        let step = match tape.draw(5) {
            0 => Event::Tick,
            1 => Event::NodeDoneCheck { node_id: loser.to_owned(), passed: false },
            2 => Event::HumanSteer {
                node_id: winner.to_owned(),
                message: "Trim extra work".to_owned(),
            },
            3 => progress(loser, 1.0, 25),
            _ => progress("ladder", 1.0, 31),
        };
        events.push((now, ReachPoint::Fuzz, step));
    }
    events.sort_by_key(|(now, _, _)| *now);

    let mut max_concurrent = 0;
    for (index, (now, mark, event)) in events.into_iter().enumerate() {
        let ticked = matches!(event, Event::Tick);
        let directives = engine.step(now, event);
        oracle(engine, ticked).map_err(|why| (index, why))?;
        let active = engine.nodes.values().filter(|state| state.status == Running).count();
        max_concurrent = max_concurrent.max(active);
        let a = &engine.nodes["a"];
        let b = &engine.nodes["b"];
        let ladder = &engine.nodes["ladder"];
        let reached = match mark {
            ReachPoint::Parallel => reach(
                a.status == Running
                    && b.status == Running
                    && ladder.status == Running
                    && engine.nodes["serial_a"].status == Running
                    && engine.nodes["serial_b"].status != Running
                    && engine.nodes["standby"].status == Standby
                    && engine.nodes["legacy_active"].status == Running,
                "parallel isolated race, disjoint work, and queued conflicting lease",
            ),
            ReachPoint::Sample => reach(
                ladder.status == Running
                    && ladder.checkpoints[0] == CheckpointStatus::FiredTriggered
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::SampleProfile { node_id } if node_id == "ladder"
                        )
                    }),
                "sample profile at 2m",
            ),
            ReachPoint::Forbid => reach(
                engine.nodes["legacy_active"].status == Forbidden
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::CancelNode { node_id, .. } if node_id == "legacy_active"
                        )
                    }),
                "forbid cancelled running work",
            ),
            ReachPoint::Escalate => reach(
                ladder.status == Running
                    && ladder.checkpoints[1] == CheckpointStatus::FiredTriggered
                    && ladder.model == "large"
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::EscalateNode { node_id, new_model }
                            if node_id == "ladder" && new_model == "large"
                        )
                    }),
                "conditional escalation at 10m",
            ),
            ReachPoint::Race => reach(
                engine.nodes[winner].status == Succeeded
                    && engine.nodes[loser].status == Cancelled
                    && engine.nodes["report"].status == Running
                    && engine.nodes["legacy_future"].status == Forbidden
                    && engine.nodes["legacy_future"].started_ms.is_none(),
                "race resolution, forward dispatch, and forbid blocking future work",
            ),
            ReachPoint::Handoff => reach(
                engine.nodes["serial_b"].status == Running
                    && engine.board.leases.iter().any(|lease| lease.holder == "serial_b")
                    && !engine.board.leases.iter().any(|lease| lease.holder == "serial_a"),
                "conflicting lease passed to next node on completion",
            ),
            ReachPoint::Spawn => {
                reach(engine.nodes["standby"].status == Running, "fact activates standby")
            }
            ReachPoint::Abort => reach(
                ladder.status == Aborted
                    && ladder.checkpoints == vec![CheckpointStatus::FiredTriggered; 3]
                    && directives.iter().any(|directive| {
                        matches!(directive,
                            Directive::CancelNode { node_id, .. } if node_id == "ladder"
                        )
                    }),
                "abort at 45m after sampling and escalation",
            ),
            ReachPoint::Deadline => reach(engine.is_finished(), "wall budget terminates work"),
            ReachPoint::Fuzz => Ok(()),
        };
        reached.map_err(|why| (index, why))?;
    }
    reach(max_concurrent > 1, "disjoint work ran in parallel").map_err(|why| (0, why))
}

/// The invariant: no active node violates a forbid, dependency, lease, or budget, and each
/// scheduled checkpoint and race resolution is observed on the choice tape.
#[test]
fn choice_tape_simulates_two_hundred_seeds_with_reach_points() {
    let fixture = plan(SCENARIO);
    for seed in 0..200 {
        let result = scenario(seed, &mut SwarmEngine::new(fixture.clone()));
        assert_eq!(result, Ok(()), "seed {seed}");
    }
}

fn catches(plant: Plant, expected: Violation) {
    let mut engine = SwarmEngine::with_plant(plan(SCENARIO), plant);
    let (_, failure) = scenario(3, &mut engine).expect_err("oracle missed a planted bug");
    assert_eq!(failure, expected);
}

#[test]
fn the_oracle_catches_ignore_forbid_constraint() {
    catches(Plant::IgnoreForbidConstraint, Violation::Forbid);
}

#[test]
fn the_oracle_catches_drop_time_ladder_checkpoint() {
    catches(Plant::DropTimeLadderCheckpoint, Violation::Checkpoint);
}

#[test]
fn the_oracle_catches_skip_race_loser_cancel() {
    catches(Plant::SkipRaceLoserCancel, Violation::Race);
}

#[test]
fn the_oracle_catches_leak_lease_on_abort() {
    catches(Plant::LeakLeaseOnAbort, Violation::TerminalLease);
}

#[test]
fn human_overrides_steer_escalate_pivot_and_kill() {
    let mut engine = SwarmEngine::new(plan(SCENARIO));
    assert!(!engine.step(0, Event::Start).is_empty());
    let replies = engine.step(
        1,
        Event::HumanSteer {
            node_id: "ladder".to_owned(),
            message: "Review the failing diagnostic".to_owned(),
        },
    );
    assert!(replies.iter().any(|reply| matches!(reply, Directive::SteerNode { node_id, message }
        if node_id == "ladder" && message == "Review the failing diagnostic"
    )));
    assert!(engine.board.messages.iter().any(|message| message.to == "ladder"));

    let replies = engine.step(2, Event::HumanEscalate { node_id: "ladder".to_owned() });
    assert!(replies.iter().any(
        |reply| matches!(reply, Directive::EscalateNode { node_id, new_model }
            if node_id == "ladder" && new_model == "large"
        )
    ));
    assert_eq!(engine.nodes["ladder"].model, "large");

    let replies = engine.step(
        3,
        Event::HumanPivot { from_node: "ladder".to_owned(), to_node: "standby".to_owned() },
    );
    let cancellation = replies.iter().position(
        |reply| matches!(reply, Directive::CancelNode { node_id, .. } if node_id == "ladder"),
    );
    let replacement = replies.iter().position(
        |reply| matches!(reply, Directive::LaunchNode { node_id, .. } if node_id == "standby"),
    );
    assert!(matches!((cancellation, replacement), (Some(cancel), Some(launch)) if cancel < launch));
    assert_eq!(engine.nodes["standby"].status, NodeStatus::Running);

    let replies = engine.step(
        4,
        Event::HumanKill { node_id: "standby".to_owned(), reason: "Stop diagnostics".to_owned() },
    );
    assert!(replies.iter().any(
        |reply| matches!(reply, Directive::CancelNode { node_id, .. } if node_id == "standby")
    ));
    assert_ne!(engine.nodes["standby"].status, NodeStatus::Running);
    assert_eq!(oracle(&engine, false), Ok(()));
}

const HTTP_TIMEOUT: Duration = Duration::from_secs(20);

fn request(address: SocketAddr, method: &str, route: &str, body: &str) -> io::Result<TcpStream> {
    let mut stream = TcpStream::connect_timeout(&address, HTTP_TIMEOUT)?;
    stream.set_read_timeout(Some(HTTP_TIMEOUT))?;
    stream.set_write_timeout(Some(HTTP_TIMEOUT))?;
    write!(
        stream,
        "{method} {route} HTTP/1.1\r\nHost: {address}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )?;
    Ok(stream)
}

fn response(address: SocketAddr, method: &str, route: &str, body: &str) -> String {
    let mut stream = request(address, method, route, body).expect("send HTTP request");
    let mut result = String::new();
    stream.read_to_string(&mut result).expect("read complete HTTP response");
    result
}

fn json_response(response: &str) -> Value {
    let (headers, body) = response.split_once("\r\n\r\n").expect("HTTP framing");
    assert!(headers.starts_with("HTTP/1.1 200"), "{response}");
    json::parse(body).expect("JSON response body")
}

fn json_node<'a>(snapshot: &'a Value, node_id: &str) -> &'a Value {
    snapshot
        .get("nodes")
        .and_then(Value::as_list)
        .expect("nodes in snapshot")
        .iter()
        .find(|node| node.get("id").and_then(Value::as_str) == Some(node_id))
        .expect(node_id)
}

#[test]
fn demo_drives_the_shipping_plan_on_virtual_time() {
    let runtime = RuntimeHandle::new(EXAMPLE, plan(EXAMPLE), true, true);
    let started = runtime.state();
    for id in ["fix_frontend", "fix_lir_a", "fix_lir_b", "neon_bench", "legacy_aot_probe"] {
        assert_eq!(json_node(&started, id).get("status").and_then(Value::as_str), Some("running"));
    }

    let mut time = 0;
    for (minutes, node_id, expected) in [
        (5, "legacy_aot_probe", "forbidden"),
        (14, "fix_lir_b", "cancelled"),
        (17, "build_check", "running"),
        (22, "build_check", "succeeded"),
    ] {
        let tick = minutes * 4;
        for _ in time..tick {
            assert!(!runtime.tick(), "demo stopped before {minutes}m");
        }
        time = tick;
        let snapshot = runtime.state();
        let node = json_node(&snapshot, node_id);
        assert_eq!(
            node.get("status").and_then(Value::as_str),
            Some(expected),
            "{node_id} at {minutes}m"
        );
    }
    let snapshot = runtime.state();
    assert_eq!(
        json_node(&snapshot, "fix_frontend").get("model").and_then(Value::as_str),
        Some("gpt-6.2-sol:med")
    );
}

fn next_state(stream: &mut BufReader<TcpStream>) -> Value {
    let mut line = String::new();
    for _ in 0..16 {
        line.clear();
        assert!(stream.read_line(&mut line).expect("read SSE snapshot") > 0);
        if let Some(data) = line.strip_prefix("data:") {
            return json::parse(data.trim()).expect("SSE snapshot JSON");
        }
    }
    panic!("expected state snapshot in SSE stream");
}

fn exercise_http(address: SocketAddr) {
    let html = response(address, "GET", "/", "");
    assert!(html.starts_with("HTTP/1.1 200"));
    assert!(html.contains("Swarm Control Plane"));
    assert!(html.contains("EventSource"));
    let state = json_response(&response(address, "GET", "/api/state", ""));
    assert_eq!(state.get("demo").and_then(Value::as_bool), Some(true));

    let validate = |source| {
        let body = json::to_string(&json::object([("source", json::text(source))]));
        json_response(&response(address, "POST", "/api/validate", &body))
    };
    assert_eq!(validate(EXAMPLE).get("ok").and_then(Value::as_bool), Some(true));
    let invalid = validate("swarm test [budget: wall 2m, cpu 1]:\nrun a [cmd: \"true\"]:");
    assert_eq!(invalid.get("ok").and_then(Value::as_bool), Some(false));
    assert!(
        invalid.get("errors").and_then(Value::as_list).is_some_and(|errors| !errors.is_empty()),
        "invalid .orc must include structured diagnostics"
    );

    let mut events = BufReader::new(request(address, "GET", "/events", "").expect("open SSE"));
    assert_eq!(next_state(&mut events).get("demo").and_then(Value::as_bool), Some(true));
    let steer = response(
        address,
        "POST",
        "/api/steer",
        r#"{"node_id":"ladder","message":"review only typeck"}"#,
    );
    assert!(steer.starts_with("HTTP/1.1 200"), "{steer}");
    assert!(json::to_string(&next_state(&mut events)).contains("review only typeck"));

    let forbid = response(
        address,
        "POST",
        "/api/forbid",
        r#"{"key":"legacy","mode":"aot","reason":"disable the probe"}"#,
    );
    assert!(forbid.starts_with("HTTP/1.1 200"), "{forbid}");
    assert!(json::to_string(&next_state(&mut events)).contains("disable the probe"));
    let state = json_response(&response(address, "GET", "/api/state", ""));
    assert_eq!(
        json_node(&state, "legacy_active").get("status").and_then(Value::as_str),
        Some("forbidden")
    );
    assert_eq!(
        json_node(&state, "legacy_future").get("status").and_then(Value::as_str),
        Some("forbidden")
    );
}

#[test]
fn http_control_plane_serves_and_streams_live_mutations() {
    let handle = RuntimeHandle::new(SCENARIO, plan(SCENARIO), true, true);
    let shutdown = Arc::new(AtomicBool::new(false));
    let (address, thread) =
        ui::serve(handle, 0, Arc::clone(&shutdown)).expect("bind control plane");
    let result = std::panic::catch_unwind(|| exercise_http(address));
    shutdown.store(true, Ordering::Release);
    thread.join().expect("join the control plane");
    if let Err(failure) = result {
        std::panic::resume_unwind(failure);
    }
}
