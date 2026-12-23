//! Wire examples for the compiler. Each line stands alone, including the alternative cell endings.

fn page() -> Ask {
    Ask { path: [Step::Field("parts"), Step::Item(4)], skip: 1, items: 2, text: 3, depth: 1 }
}

fn asks() -> Vec<Ask> {
    [
        Ask { path: [], skip: 0, items: 10, text: 64, depth: 3 },
        page(),
        Ask { path: [], skip: u64::MAX, items: 0, text: 0, depth: 0 },
    ]
}

fn requests() -> Vec<Request> {
    [
        Request::Cell { by: "alice", source: "read(\"log\")\n" },
        Request::Sample { cell: 7, ask: page() },
        Request::Undo { cell: 7 },
        Request::Stop { cell: 8 },
    ]
}

fn log_sample() -> Sample {
    let parts = Sample::List {
        items: [
            Sample::Unit,
            Sample::Bool(true),
            Sample::Number("18446744073709551616"),
            Sample::Text { start: "é", len: 8 },
            Sample::Bytes { start: [128, 255], len: 5 },
            Sample::Opaque { ty: "fn()" },
            Sample::Deeper { ty: "Tree" },
            Sample::List { items: [], len: None },
        ],
        len: Some(10),
    };
    Sample::Record {
        name: "Log",
        variant: Some("Open"),
        fields: [Field { name: "parts", value: parts }],
        private: 1,
    }
}

fn place() -> Place {
    Place { source: Source::Cell(7), start: 0, end: 4, line: 1 }
}

fn fix() -> Fix {
    Fix { says: "read the log", edits: [Edit { at: place(), new: "read_log" }], leaves: 0, adds: 0 }
}

fn ended(seq: u64, cell: u32, move how: Ending) -> Event {
    Event { seq, cell, what: What::Ended { how, micros: 42 } }
}

fn events() -> Vec<Event> {
    let edit = Edit { at: Place { source: Source::Cell(7), start: 11, end: 11, line: 1 }, new: "?" };
    let at = Place { source: Source::File("src/lib.rs"), start: 4, end: 12, line: 2 };
    let problem = Problem {
        level: Level::Error,
        code: Some("E0425"),
        message: "unknown name",
        at: place(),
        also: [Note { at, text: "defined here" }],
        fixes: [fix()],
        because: None,
    };
    let touch = Touch { act: Act::Write, target: "log" };
    [
        Event { seq: 1, cell: 7, what: What::Started { by: "alice", source: "read(\"log\")\n" } },
        Event { seq: 2, cell: 7, what: What::Edited { behavior: "propagate", edit } },
        Event { seq: 3, cell: 7, what: What::Choice { behavior: "name", options: [fix()] } },
        Event { seq: 4, cell: 7, what: What::Problem(problem) },
        Event { seq: 5, cell: 7, what: What::Output { stream: Stream::Out, at: 0, bytes: [0, 255, 10] } },
        Event { seq: 6, cell: 7, what: What::Touched(Touch { act: Act::Read, target: "log" }) },
        Event { seq: 7, cell: 7, what: What::Refused { touch, grant: "fs=rw:log" } },
        Event { seq: 8, cell: 7, what: What::Value { name: "r7", ty: "Log", sample: log_sample() } },
        ended(9, 7, Ending::Done),
        ended(10, 8, Ending::Refused),
        ended(11, 9, Ending::Failed { ty: "Io", message: "missing" }),
        ended(12, 10, Ending::Panicked { message: "oops", at: Some(place()) }),
        ended(13, 11, Ending::Stopped { limit: Limit::Asked }),
        ended(14, 12, Ending::Crashed { signal: Some(9) }),
    ]
}

fn lines<T: crate::Wire + PartialEq + core::fmt::Debug>(move values: Vec<T>) -> String {
    let alloc = blaze_own::testing::heap().alloc();
    let mut text = String::new();
    for value in values {
        let line = crate::encode(value, alloc).unwrap();
        assert!(!line.contains('\n'));
        assert_eq!(crate::decode::<T>(line.as_bytes(), alloc).unwrap(), value);
        text.push_str(line.as_str());
        text.push('\n');
    }
    text
}

#[test]
fn compiler_samples() {
    assert_eq!(lines(events()), include_str!("../samples/events.jsonl"));
    assert_eq!(lines(asks()), include_str!("../samples/asks.jsonl"));
    assert_eq!(lines(requests()), include_str!("../samples/requests.jsonl"));
}

/// Run from packages/session with write access to samples after a wire change.
#[test]
#[ignore]
fn write_compiler_samples() {
    blaze_rows::storage::write("samples/events.jsonl", lines(events()).as_str()).unwrap();
    blaze_rows::storage::write("samples/asks.jsonl", lines(asks()).as_str()).unwrap();
    blaze_rows::storage::write("samples/requests.jsonl", lines(requests()).as_str()).unwrap();
}
