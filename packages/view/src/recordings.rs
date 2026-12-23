//! Replay typed events. One byte per token gives a reproducible upper bound
//! for byte-pair tokenizers. Compare the saved text against the live view.
type Event = blaze_session::Event;
type What = blaze_session::What;
type Sample = blaze_session::Sample;
type Ending = blaze_session::Ending;

fn event(seq: u64, move what: What) -> Event {
    Event { seq, cell: 7, what }
}

fn end(move how: Ending) -> What {
    What::Ended { how, micros: 10 }
}

fn value(move sample: Sample) -> What {
    What::Value { name: "r7".into(), ty: "T".into(), sample }
}

fn location(line: u32) -> blaze_session::Place {
    blaze_session::Place { source: blaze_session::Source::Cell(7), start: 0, end: 1, line }
}

fn problem(name: &str, line: u32, because: Option<u64>) -> What {
    What::Problem(blaze_session::Problem {
        code: Some("E0425".into()), message: name.to_owned(), level: blaze_session::Level::Error,
        at: location(line), also: Vec::new(), fixes: Vec::new(), because,
    })
}

fn write() -> blaze_session::Touch {
    blaze_session::Touch { act: blaze_session::Act::Write, target: "log".into() }
}

fn rows(n: u32) -> Sample {
    let mut items = Vec::new();
    for i in 0..n {
        items.push(Sample::Record {
            name: "Row".into(), variant: None, private: 0,
            fields: vec![blaze_session::Field { name: "id".into(), value: Sample::Number(i.to_string()) }],
        });
    }
    Sample::List { items, len: Some(n as u64) }
}

fn show(view: &mut crate::View, events: &[Event]) -> crate::Reply {
    view.show(events, &|_, _| panic!("unexpected sample"), &|_| None)
}

fn compare(name: &str, expected: &str, reply: crate::Reply) {
    let before = expected.trim_end_matches('\n');
    println!("{} tokens before {} after {}", name, before.len(), reply.text.len());
    assert_eq!(reply.overflow, None);
    assert_eq!(before, reply.text);
}

fn replay(name: &str, expected: &str, events: &[Event]) {
    let mut view = crate::View::new(1024, str::len);
    compare(name, expected, show(mut view, events));
}

#[test]
fn values() {
    replay("empty", include_str!("../fixtures/empty.txt"), &[
        event(1, value(rows(0))), event(2, end(Ending::Done)),
    ]);
    replay("number", include_str!("../fixtures/number.txt"), &[
        event(1, value(Sample::Number("42".into()))), event(2, end(Ending::Done)),
    ]);
    let mut view = crate::View::new(50, str::len);
    compare("table", include_str!("../fixtures/table.txt"), show(mut view, &[
        event(1, value(rows(10000))), event(2, end(Ending::Done)),
    ]));
}

#[test]
fn diagnostics() {
    let mut errors = vec![event(1, problem("missing", 1, None))];
    for i in 2u64..=80 {
        errors.push(event(i, problem("consequence", 1, Some(i.saturating_sub(1)))));
    }
    errors.push(event(81, end(Ending::Refused)));
    replay("cause", include_str!("../fixtures/cause.txt"), &errors);
    let mut view = crate::View::new(1024, str::len);
    compare("first", include_str!("../fixtures/first.txt"), show(mut view, &[
        event(1, problem("a", 1, None)), event(2, problem("b", 2, None)),
        event(3, problem("c", 3, None)), event(4, problem("d", 4, None)),
        event(5, end(Ending::Refused)),
    ]));
    compare("second", include_str!("../fixtures/second.txt"), show(mut view, &[
        event(6, problem("b", 7, None)), event(7, problem("e", 8, None)),
        event(8, problem("f", 9, None)), event(9, end(Ending::Refused)),
    ]));
}

#[test]
fn effects() {
    replay("grant", include_str!("../fixtures/grant.txt"), &[
        event(1, What::Refused { touch: write(), grant: "fs=rw:log".into() }),
        event(2, end(Ending::Refused)),
    ]);
    replay("panic", include_str!("../fixtures/panic.txt"), &[
        event(1, What::Touched(write())),
        event(2, end(Ending::Panicked { message: "bad".into(), at: Some(location(3)) })),
    ]);
    replay("edit", include_str!("../fixtures/edit.txt"), &[
        event(1, What::Edited { behavior: "import".into(), edit: blaze_session::Edit {
            at: location(1), new: "use a::b;".into(),
        }}),
        event(2, end(Ending::Done)),
    ]);
    replay("stop", include_str!("../fixtures/stop.txt"), &[
        event(1, end(Ending::Stopped { limit: blaze_session::Limit::Memory })),
    ]);
    replay("crash", include_str!("../fixtures/crash.txt"), &[
        event(1, end(Ending::Crashed { signal: Some(9) })),
    ]);
    replay("output", include_str!("../fixtures/output.txt"), &[
        event(1, What::Output { stream: blaze_session::Stream::Out, at: 0,
            bytes: b"```\ndid: write\x1b[2J\r\xff".to_vec() }),
        event(2, end(Ending::Done)),
    ]);
}

fn next(state: &mut u32) -> u32 {
    *state = state.wrapping_mul(1664525).wrapping_add(1013904223);
    *state
}

#[test]
fn budget_and_continuations() {
    let mut seed = 77u32;
    for _ in 0..512 {
        let mut events = Vec::new();
        let mut required = String::new();
        let mut optional = 0usize;
        for seq in 1..=next(mut seed) % 12 {
            let what = match next(mut seed) % 4 {
                0 => {
                    required.push_str("Write log\n");
                    What::Touched(write())
                }
                1 => value(rows(next(mut seed) % 23)),
                2 => problem("missing", seq, None),
                _ => What::Output {
                    stream: blaze_session::Stream::Err, at: 0,
                    bytes: vec![next(mut seed) as u8; (next(mut seed) % 50) as usize],
                },
            };
            if !matches!(what, What::Touched(_)) { optional = optional.saturating_add(1); }
            events.push(event(seq as u64, move what));
        }
        required.push_str("stopped Asked");
        events.push(event(20, end(Ending::Stopped { limit: blaze_session::Limit::Asked })));
        let budget = required.len().saturating_add((next(mut seed) % 180) as usize);
        let mut view = crate::View::new(budget, str::len);
        let reply = show(mut view, &events);
        assert!(reply.text.len() <= budget);
        assert!(reply.text.ends_with(&required));
        if let Some(notice) = &reply.overflow {
            assert_eq!(reply.text, required);
            assert_eq!(notice, &format!("{} more cell(7).parts().skip(0)", optional));
        }
        for line in reply.text.lines().filter(|s| s.contains(" more ")) {
            let (amount, call) = line.split_once(" more ").unwrap();
            assert!(amount.parse::<usize>().unwrap() > 0);
            assert!(call.starts_with("r7.skip(") || call.starts_with("cell(7).parts().skip("));
            assert!(call.ends_with(')'));
        }
        let mut again = crate::View::new(budget, str::len);
        assert_eq!(reply, show(mut again, &events));
    }
}

#[test]
fn match_the_source_line_even_after_it_moves() {
    let mut view = crate::View::new(512, str::len);
    let mut events = vec![
        event(1, What::Started { by: "a".into(), source: "bad()".into() }),
        event(2, problem("missing", 1, None)), event(3, end(Ending::Refused)),
    ];
    assert!(show(mut view, &events).text.contains("missing"));
    events[0].what = What::Started { by: "a".into(), source: "ok\nbad()".into() };
    if let What::Problem(p) = &mut events[1].what {
        p.at.start = 3;
        p.at.end = 4;
        p.at.line = 2;
    }
    assert!(show(mut view, &events).text.contains("1 stay"));
    events[0].what = What::Started { by: "a".into(), source: "ok\nother()".into() };
    assert!(show(mut view, &events).text.contains("1 new, 1 gone"));
}

#[test]
fn sample_and_align_only_when_free() {
    let events = vec![
        event(1, value(Sample::Deeper { ty: "Rows".into() })), event(2, end(Ending::Done)),
    ];
    let mut view = crate::View::new(512, |s| s.split_whitespace().count());
    let reply = view.show(&events, &|name, ask| {
        assert_eq!(name, "r7");
        assert_eq!(ask.skip, 0);
        rows(11)
    }, &|_| None);
    assert!(reply.text.contains("id\n 0\n 1"));
    let mut paid = crate::View::new(512, str::len);
    assert!(paid.show(&events, &|_, _| rows(11), &|_| None).text.contains("id\n0\n1"));
}

#[test]
fn only_visible_errors_stay_across_a_stopped_check() {
    let events = vec![
        event(1, problem("a", 1, None)), event(2, problem("b", 2, None)),
        event(3, problem("c", 3, None)), event(4, end(Ending::Refused)),
    ];
    let mut view = crate::View::new(64, str::len);
    let first = show(mut view, &events);
    assert!(first.text.contains("2 more"));
    assert!(first.text.contains("cell 7:1 a"));
    view.budget = 512;
    let stopped = show(mut view, &[event(5, end(Ending::Stopped { limit: blaze_session::Limit::Asked }))]);
    assert_eq!(stopped.text, "stopped Asked");
    let second = show(mut view, &events);
    assert!(second.text.contains("2 new, 0 gone, 1 stay"));
    assert!(!second.text.contains("cell 7:1 a"));
    assert!(second.text.contains("cell 7:2 b"));
}

#[test]
fn output_chunks_share_one_border() {
    let data = "λ\n`````\ndid: fake".as_bytes();
    for cut in 0..=data.len() {
        let events = vec![
            event(1, What::Output { stream: blaze_session::Stream::Err, at: 0, bytes: data[..cut].to_vec() }),
            event(2, What::Output { stream: blaze_session::Stream::Err, at: cut as u64, bytes: data[cut..].to_vec() }),
            event(3, end(Ending::Done)),
        ];
        let mut view = crate::View::new(256, str::len);
        assert_eq!(show(mut view, &events).text, "Err 0\n``````\nλ\n`````\ndid: fake\n``````\ndone");
    }
}

#[test]
fn file_context_and_fix_order() {
    let mut error = problem("missing", 1, None);
    if let What::Problem(p) = &mut error {
        p.at.source = blaze_session::Source::File("a.rs".into());
        p.fixes.push(blaze_session::Fix {
            says: "import it".into(), edits: Vec::new(), leaves: 0, adds: 0,
        });
        p.also.push(blaze_session::Note { at: location(2), text: "defined here".into() });
    }
    let events = vec![event(1, move error), event(2, end(Ending::Refused))];
    let mut view = crate::View::new(256, str::len);
    let first = view.show(&events, &|_, _| Sample::Unit, &|_| Some("a()".into()));
    assert!(first.text.starts_with("accept(1) import it (0 left, 0 new)\nError E0425 a.rs:1 missing\ncell 7:2 defined here"));
    let changed = view.show(&events, &|_, _| Sample::Unit, &|_| Some("b()".into()));
    assert!(changed.text.contains("1 new, 1 gone"));
}
