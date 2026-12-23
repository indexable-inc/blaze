//! Golden fixtures shared with the kernel: each typed value's deterministic CBOR (`fixtures/<name>.cbor`) and the same
//! value as JSON (`fixtures/<name>.json`). This crate's test checks its encoder writes exactly the checked-in bytes, in
//! the wire shape serde's derive gave them before (the files are unchanged by the move to blaze-data);
//! `mcp/src/wire.test.ts` checks the kernel decodes each `.cbor` to its `.json` and encodes that back to the same bytes.
//!
//! The files are compiled in (`include_bytes!`), so the test reads no file system and no environment. After a
//! deliberate schema change the failing test prints each stale fixture's new JSON; write the new files from the
//! encoder's output by hand (there is no bless switch: rewriting the repository is not the test's to do).
use blaze_data::{Map, Value};
use blaze_own::testing::TestHeap;
use blaze_own::{BTreeMap, DefaultIn, String};
use crate::OwnedVec;
use blaze_text::{PutDisplay, Writes, text_in};

use crate::event::{Body, ContextCall, ContextPart, ContextUse, Detail, Effect, Event, Kind, ModelChoice, PlanWindow};
use crate::msg::{Down, Reply, Request, RunReq, SessionInfo, Up};

const H: TestHeap = TestHeap;

fn s(text: &str) -> String<TestHeap> {
    String::from_str_in(text, H)
}

fn list<T, const N: usize>(items: [T; N]) -> OwnedVec<T, TestHeap> {
    let mut list = OwnedVec::with_capacity_in(N, H);
    list.extend(items);
    list
}

fn map(v: Value<TestHeap>) -> Result<Map<TestHeap>, String<TestHeap>> {
    // `Value` has a `Drop` (a drop without recursion), so the map is taken out with `into_map`.
    v.into_map().ok_or_else(|| s("expected a map for an open record"))
}

/// One fixture: its name, its bytes, its value (what the JSON file holds).
struct Fixture {
    name: &'static str,
    cbor: crate::frame::Bytes<TestHeap>,
    value: Value<TestHeap>,
}

fn one<T: blaze_data::ToValue<TestHeap>>(name: &'static str, v: &T) -> Fixture {
    Fixture { name, cbor: crate::cbor::encode(v, H), value: v.to_value(H) }
}

/// Every fixture's checked-in files, by name.
const FILES: &[(&str, &[u8], &str)] = &[
    ("up-hello", include_bytes!("../fixtures/up-hello.cbor"), include_str!("../fixtures/up-hello.json")),
    ("up-list", include_bytes!("../fixtures/up-list.cbor"), include_str!("../fixtures/up-list.json")),
    ("up-attach", include_bytes!("../fixtures/up-attach.cbor"), include_str!("../fixtures/up-attach.json")),
    ("up-run-read", include_bytes!("../fixtures/up-run-read.cbor"), include_str!("../fixtures/up-run-read.json")),
    ("up-repl-task", include_bytes!("../fixtures/up-repl-task.cbor"), include_str!("../fixtures/up-repl-task.json")),
    ("up-resize", include_bytes!("../fixtures/up-resize.cbor"), include_str!("../fixtures/up-resize.json")),
    ("up-detach", include_bytes!("../fixtures/up-detach.cbor"), include_str!("../fixtures/up-detach.json")),
    ("up-rename", include_bytes!("../fixtures/up-rename.cbor"), include_str!("../fixtures/up-rename.json")),
    ("up-set-model", include_bytes!("../fixtures/up-set-model.cbor"), include_str!("../fixtures/up-set-model.json")),
    ("up-aside", include_bytes!("../fixtures/up-aside.cbor"), include_str!("../fixtures/up-aside.json")),
    ("down-hello", include_bytes!("../fixtures/down-hello.cbor"), include_str!("../fixtures/down-hello.json")),
    ("down-sessions", include_bytes!("../fixtures/down-sessions.cbor"), include_str!("../fixtures/down-sessions.json")),
    ("down-attached", include_bytes!("../fixtures/down-attached.cbor"), include_str!("../fixtures/down-attached.json")),
    ("down-ok", include_bytes!("../fixtures/down-ok.cbor"), include_str!("../fixtures/down-ok.json")),
    ("down-aside", include_bytes!("../fixtures/down-aside.cbor"), include_str!("../fixtures/down-aside.json")),
    ("down-record", include_bytes!("../fixtures/down-record.cbor"), include_str!("../fixtures/down-record.json")),
    ("down-error", include_bytes!("../fixtures/down-error.cbor"), include_str!("../fixtures/down-error.json")),
    ("down-changed", include_bytes!("../fixtures/down-changed.cbor"), include_str!("../fixtures/down-changed.json")),
    ("down-exit", include_bytes!("../fixtures/down-exit.cbor"), include_str!("../fixtures/down-exit.json")),
    ("event-session", include_bytes!("../fixtures/event-session.cbor"), include_str!("../fixtures/event-session.json")),
    ("event-models", include_bytes!("../fixtures/event-models.cbor"), include_str!("../fixtures/event-models.json")),
    ("event-choice", include_bytes!("../fixtures/event-choice.cbor"), include_str!("../fixtures/event-choice.json")),
    ("event-plan", include_bytes!("../fixtures/event-plan.cbor"), include_str!("../fixtures/event-plan.json")),
    ("event-context", include_bytes!("../fixtures/event-context.cbor"), include_str!("../fixtures/event-context.json")),
    ("event-context-parts", include_bytes!("../fixtures/event-context-parts.cbor"), include_str!("../fixtures/event-context-parts.json")),
    ("event-block", include_bytes!("../fixtures/event-block.cbor"), include_str!("../fixtures/event-block.json")),
    ("event-tool-call", include_bytes!("../fixtures/event-tool-call.cbor"), include_str!("../fixtures/event-tool-call.json")),
    ("event-tool-detail", include_bytes!("../fixtures/event-tool-detail.cbor"), include_str!("../fixtures/event-tool-detail.json")),
    ("event-turn-end", include_bytes!("../fixtures/event-turn-end.cbor"), include_str!("../fixtures/event-turn-end.json")),
];

fn info() -> SessionInfo<TestHeap> {
    SessionInfo {
        id: 7,
        object: s("s7"),
        kind: s("claude"),
        name: None,
        label: None,
        parent: Some(3),
        title: s("count the files"),
        cwd: Some(s("/tmp")),
        argv: list([s("claude"), s("-p")]),
        created_ms: Some(1_762_300_000_000),
        ended_ms: None,
        exit: None,
        status: Some(s("running")),
        attached: 1,
        cols: Some(120),
        rows: Some(40),
        busy: true,
        mode: s("chat"),
        model: Some(s("opus")),
        effort: None,
        context: None,
        past: false,
    }
}

/// Every fixture, in [`FILES`]' order.
fn all() -> Result<[Fixture; FILES.len()], String<TestHeap>> {
    let mut models = BTreeMap::new_in(H);
    models.insert(
        s("claude"),
        list([ModelChoice {
            id: s("sonnet"),
            model: s("claude-sonnet-5"),
            name: s("Sonnet 5"),
            about: s(""),
            efforts: list([s("low"), s("high")]),
            effort: None,
        }]),
    );
    Ok([
        one("up-hello", &Up::<TestHeap>::Hello { schema: crate::SCHEMA }),
        one("up-list", &Up::<TestHeap>::Req(Request::List { all: false, chats: true })),
        one("up-attach", &Up::<TestHeap>::Req(Request::Attach { id: 7, cols: Some(80), rows: Some(24), events: true })),
        one(
            "up-run-read",
            &Up::Req(Request::Runs(RunReq::RunRead {
                id: s("r12"),
                stage: Some(0),
                stream: s("ordered"),
                offset: 4096,
                max_bytes: None,
                wait_ms: 1000,
            })),
        ),
        one(
            "up-repl-task",
            &Up::Req(Request::ReplTask {
                task: map(blaze_data::value!(in H; {"id": "t3", "repl": "r", "status": "done", "started_ms": 1_762_300_000_000u64,
                    "ended_ms": 1_762_300_000_125u64, "value": {"t": "scalar", "type": "number", "v": 0.5},
                    "effects": [], "neg": -40000i64, "big": 4_294_967_296u64}))?,
            }),
        ),
        one("up-resize", &Up::<TestHeap>::Resize { cols: 300, rows: 70 }),
        one("up-detach", &Up::<TestHeap>::Detach),
        one("up-rename", &Up::Req(Request::Rename { id: 7, title: s("tidy the build") })),
        one("up-set-model", &Up::Req(Request::SetModel { id: 7, model: Some(s("haiku")), effort: Some(s("xhigh")) })),
        one("up-aside", &Up::Req(Request::Aside { id: 7, text: s("what does flecs#2389 say?") })),
        one("down-hello", &Down::<TestHeap>::Hello { schema: crate::SCHEMA, pid: 4242 }),
        one("down-sessions", &Down::Reply(Reply::Sessions { sessions: list([info()]), models })),
        one("down-attached", &Down::Reply(Reply::Attached { info: info() })),
        one("down-ok", &Down::<TestHeap>::Reply(Reply::Ok)),
        one("down-aside", &Down::Reply(Reply::Aside { text: s("A token named like its entity **does not resolve**.") })),
        one(
            "down-record",
            &Down::Reply(Reply::Record(map(blaze_data::value!(in H; {"id": "r12", "exit_code": 0u64, "signal": null}))?)),
        ),
        one("down-error", &Down::Error { error: s("no session 99") }),
        one("down-changed", &Down::<TestHeap>::Changed { generation: 70_000 }),
        one("down-exit", &Down::<TestHeap>::Exit { code: -1 }),
        one(
            "event-session",
            &Event {
                ts: 1,
                body: Body::Session {
                    agent: s("claude"),
                    model: s("opus"),
                    session_id: Some(s("9f2c")),
                    effort: Some(s("high")),
                },
            },
        ),
        one(
            "event-models",
            &Event {
                ts: 1,
                body: Body::Models {
                    models: list([
                        ModelChoice {
                            id: s("opus"),
                            model: s("claude-opus-5-5"),
                            name: s("Opus 5.5"),
                            about: s("For complex work"),
                            efforts: list([s("low"), s("high"), s("max")]),
                            effort: None,
                        },
                        ModelChoice { id: s("gpt-5.6"), effort: Some(s("medium")), ..ModelChoice::default_in(H) },
                    ]),
                },
            },
        ),
        one("event-choice", &Event { ts: 2, body: Body::Choice { model: None, effort: Some(s("xhigh")) } }),
        one(
            "event-plan",
            &Event {
                ts: 5,
                body: Body::Plan {
                    windows: list([
                        PlanWindow { name: s("5h"), used: 0.08, resets_at: Some(1_794_253_800), warn: false, limited: false },
                        PlanWindow { name: s("week"), used: 0.79, resets_at: Some(1_794_470_400), warn: true, limited: false },
                    ]),
                },
            },
        ),
        one("event-context", &Event { ts: 3, body: Body::Context(ContextUse::new_in(46_200, 200_000, H)) }),
        one(
            "event-context-parts",
            &Event {
                ts: 4,
                body: Body::Context(ContextUse {
                    used: 31_289,
                    window: 1_000_000,
                    last: Some(ContextCall { input: 2, cache_read: 30_000, cache_write: 1_277, output: 10, thinking: Some(0) }),
                    parts: list([
                        ContextPart { id: s("system_prompt"), name: s("System prompt"), tokens: 3_796, of: s(""), estimate: s("") },
                        ContextPart {
                            id: s("note.tools"),
                            name: s("tools"),
                            tokens: 240,
                            of: s("system_prompt"),
                            estimate: s("o200k_base"),
                        },
                    ]),
                }),
            },
        ),
        one(
            "event-block",
            &Event { ts: 5, body: Body::Block { block: s("m:0"), kind: Kind::Thinking, text: s("list them\n\u{2026}") } },
        ),
        one(
            "event-tool-call",
            &Event {
                ts: 6,
                body: Body::ToolCall {
                    block: s("t1"),
                    name: s("ts"),
                    input: blaze_data::value!(in H; {"code": "1+1", "timeout_ms": 2.0}),
                },
            },
        ),
        one(
            "event-tool-detail",
            &Event {
                ts: 7,
                body: Body::ToolDetail(Detail {
                    block: s("t1"),
                    cell: s("r.t1"),
                    status: s("done"),
                    ms: Some(4),
                    code: s("await glob('src/*')"),
                    effects: list([Effect {
                        kind: s("search"),
                        done: s("Found 3"),
                        status: s("ok"),
                        ..Effect::default_in(H)
                    }]),
                    effects_dropped: 0,
                    value: blaze_data::value!(in H; {"t": "table", "cols": [{"name": "path", "type": "string"}],
                        "rows": [["a"], ["b"]], "total": 2u64}),
                    ui: Value::Null,
                    logs: s(""),
                }),
            },
        ),
        one(
            "event-turn-end",
            &Event {
                ts: 9,
                body: Body::TurnEnd {
                    ok: true,
                    stop: s("end_turn"),
                    duration_ms: Some(900),
                    cost_usd: Some(0.02),
                    usage: blaze_data::value!(in H; {"input_tokens": 1200u64, "output_tokens": 30u64}),
                    text: s("3 files."),
                },
            },
        ),
    ])
}

/// `v` as the JSON file holds it: two-space indent, keys sorted, a newline at the end.
fn json(v: &Value<TestHeap>) -> Result<String<TestHeap>, blaze_json::WriteError<TestHeap>> {
    let mut text = blaze_json::to_string_in(v, blaze_json::WriteOptions::PRETTY, H)?;
    text.push_str("\n");
    Ok(text)
}

fn decode<T: blaze_data::FromValue<TestHeap>>(name: &str, bytes: &[u8]) -> Result<T, String<TestHeap>> {
    crate::cbor::decode(bytes, H).map_err(|e| text_in(H, |o| o.str(name).str(": ").show(&e)))
}

/// The checked-in fixtures are exactly what this crate writes (and decode back to the value).
#[test]
fn fixtures_are_current() -> Result<(), String<TestHeap>> {
    let all = all()?;
    // Each stale fixture's JSON now, printed in the failure (the test writes nothing itself).
    let mut now = String::new_in(H);
    for (f, &(name, cbor, text)) in all.iter().zip(FILES) {
        assert_eq!(f.name, name, "fixtures and files in the same order");
        let want = json(&f.value).map_err(|e| text_in(H, |o| o.str(name).str(": ").put_display(&e)))?;
        let bytes = f.cbor.as_slice();
        if bytes != cbor || want.as_str() != text {
            now.push_str("stale fixture ");
            now.push_str(name);
            now.push_str("; its JSON now:\n");
            now.push_str(want.as_str());
        }
        let back = crate::cbor::read(bytes, H).map_err(|e| text_in(H, |o| o.str(name).str(": ").show(&e)))?;
        assert!(crate::cbor::encode(&back, H).as_slice() == bytes, "{name}: decoded and encoded again, the same bytes");
    }
    assert!(now.is_empty(), "stale fixtures: write the printed files and commit them\n{}", now.as_str());
    Ok(())
}

/// Older list rows omit context; a new row round-trips its bounded summary without transcript details.
#[test]
fn session_context_summary_is_optional_and_round_trips() -> Result<(), crate::cbor::Error<TestHeap>> {
    let old = SessionInfo::default_in(H);
    let encoded = crate::cbor::encode(&old, H);
    assert!(crate::cbor::decode::<SessionInfo<_>, _>(encoded.as_slice(), H)?.context.is_none());
    let value: Value<TestHeap> = blaze_data::ToValue::to_value(&old, H);
    assert!(value.get("context").is_none());
    let summary = crate::msg::ContextSummary { used: 12000, window: 200000, updated_ms: 42 };
    let row = SessionInfo { context: Some(summary), ..old };
    let encoded = crate::cbor::encode(&row, H);
    assert!(crate::cbor::decode::<SessionInfo<_>, _>(encoded.as_slice(), H)? == row);
    let value: Value<TestHeap> = blaze_data::ToValue::to_value(&row, H);
    assert!(value.get("context") == Some(&blaze_data::value!(in H; {"used": 12000u64, "window": 200000u64, "updated_ms": 42u64})));
    Ok(())
}

/// Each typed message decodes back to itself, and an `op` no request has reads as a run request (serde's untagged
/// variant), refused naming both lists when it is neither.
#[test]
fn typed_round_trip() -> Result<(), String<TestHeap>> {
    let up = Up::Req(Request::Runs(RunReq::Runs { session: None, limit: Some(100), before: None, q: Some(s("x")) }));
    assert!(decode::<Up<_>>("up", crate::cbor::encode(&up, H).as_slice())? == up);
    let task = Up::Req(Request::ReplTask { task: map(blaze_data::value!(in H; {"id": "t1", "status": "running"}))? });
    assert!(decode::<Up<_>>("task", crate::cbor::encode(&task, H).as_slice())? == task);
    let nothing = blaze_data::value!(in H; {"t": "req", "op": "no_such_op"});
    assert!(crate::cbor::decode::<Up<_>, _>(crate::cbor::encode(&nothing, H).as_slice(), H).is_err());
    for f in all()?.iter() {
        let name = f.name;
        let bytes = f.cbor.as_slice();
        if name.starts_with("event-") {
            let e: Event<TestHeap> = decode(name, bytes)?;
            assert!(crate::cbor::encode(&e, H).as_slice() == bytes, "{name}");
        } else if name.starts_with("down-") {
            let d: Down<TestHeap> = decode(name, bytes)?;
            assert!(crate::cbor::encode(&d, H).as_slice() == bytes, "{name}");
        } else {
            let u: Up<TestHeap> = decode(name, bytes)?;
            assert!(crate::cbor::encode(&u, H).as_slice() == bytes, "{name}");
        }
    }
    Ok(())
}
