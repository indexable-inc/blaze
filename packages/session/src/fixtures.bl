//! Wire examples for the compiler. Each line stands alone, including the alternative cell endings.

use crate::*;

fn page() -> Ask {
    Ask { path: vec![Step::Field("parts".to_string()), Step::Item(4)], skip: 1, items: 2, text: 3, depth: 1 }
}

fn asks() -> Vec<Ask> {
    vec![
        Ask { path: vec![], skip: 0, items: 10, text: 64, depth: 3 },
        page(),
        Ask { path: vec![], skip: u64::MAX, items: 0, text: 0, depth: 0 },
    ]
}

fn requests() -> Vec<Request> {
    vec![
        Request::Cell { by: "alice".to_string(), source: "read(\"log\")\n".to_string() },
        Request::Sample { cell: 7, ask: page() },
        Request::Undo { cell: 7 },
        Request::Stop { cell: 8 },
    ]
}

fn log_sample() -> Sample {
    let parts = Sample::List {
        items: vec![
            Sample::Unit,
            Sample::Bool(true),
            Sample::Number("18446744073709551616".to_string()),
            Sample::Text { start: "é".to_string(), len: 8 },
            Sample::Bytes { start: vec![128, 255], len: 5 },
            Sample::Opaque { ty: "fn()".to_string() },
            Sample::Deeper { ty: "Tree".to_string() },
            Sample::List { items: vec![], len: None },
        ],
        len: Some(10),
    };
    Sample::Record {
        name: "Log".to_string(),
        variant: Some("Open".to_string()),
        fields: vec![Field { name: "parts".to_string(), value: parts }],
        private: 1,
    }
}

fn place() -> Place {
    Place { source: Source::Cell(7), start: 0, end: 4, line: 1 }
}

fn fix() -> Fix {
    Fix { says: "read the log".to_string(), edits: vec![Edit { at: place(), new: "read_log".to_string() }], leaves: 0, adds: 0 }
}

fn ended(seq: u64, cell: u32, move how: Ending) -> Event {
    Event { seq, cell, what: What::Ended { how, micros: 42 } }
}

fn events() -> Vec<Event> {
    let edit = Edit { at: Place { source: Source::Cell(7), start: 11, end: 11, line: 1 }, new: "?".to_string() };
    let at = Place { source: Source::File("src/lib.rs".to_string()), start: 4, end: 12, line: 2 };
    let problem = Problem {
        level: Level::Error,
        code: Some("E0425".to_string()),
        message: "unknown name".to_string(),
        at: place(),
        also: vec![Note { at, text: "defined here".to_string() }],
        fixes: vec![fix()],
        because: None,
    };
    let touch = Touch { act: Act::Write, target: "log".to_string() };
    vec![
        Event { seq: 1, cell: 7, what: What::Started { by: "alice".to_string(), source: "read(\"log\")\n".to_string() } },
        Event { seq: 2, cell: 7, what: What::Edited { behavior: "propagate".to_string(), edit } },
        Event { seq: 3, cell: 7, what: What::Choice { behavior: "name".to_string(), options: vec![fix()] } },
        Event { seq: 4, cell: 7, what: What::Problem(problem) },
        Event { seq: 5, cell: 7, what: What::Output { stream: Stream::Out, at: 0, bytes: vec![0, 255, 10] } },
        Event { seq: 6, cell: 7, what: What::Touched(Touch { act: Act::Read, target: "log".to_string() }) },
        Event { seq: 7, cell: 7, what: What::Refused { touch, grant: "fs=rw:log".to_string() } },
        Event { seq: 8, cell: 7, what: What::Value { name: "r7".to_string(), ty: "Log".to_string(), sample: log_sample() } },
        ended(9, 7, Ending::Done),
        ended(10, 8, Ending::Refused),
        ended(11, 9, Ending::Failed { ty: "Io".to_string(), message: "missing".to_string() }),
        ended(12, 10, Ending::Panicked { message: "oops".to_string(), at: Some(place()) }),
        ended(13, 11, Ending::Stopped { limit: Limit::Asked }),
        ended(14, 12, Ending::Crashed { signal: Some(9) }),
        Event { seq: 15, cell: 7, what: What::Value { name: "r7".to_string(), ty: "Log".to_string(), sample: Sample::InvalidStep } },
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
