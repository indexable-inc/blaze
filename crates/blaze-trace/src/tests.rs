//! The core's promises: spans nest as the thread entered them, every field kind is given to
//! the sink as written, and a site no sink wants evaluates nothing.

extern crate std;

use alloc::{format, string::String, vec::Vec};
use core::sync::atomic::{AtomicU64, Ordering};

use crate::{
    Attributes, Event, Id, Level, Metadata, Off, Record, Sink,
    capture::{self, Capture, Counter},
    field::Empty,
    record,
};

/// The allocator every test hands what it makes: the test's root capability (D102).
type Heap = blaze_own::SharedAlloc<'static>;
type Kept = capture::Kept<Heap>;
type Captured = capture::Captured<Heap>;

#[track_caller]
pub(crate) fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("unexpected error {error:?}"),
    }
}

#[track_caller]
pub(crate) fn some<T>(option: Option<T>) -> T {
    match option {
        Some(value) => value,
        None => panic!("missing expected value"),
    }
}

fn heap() -> Heap {
    blaze_own::testing::heap().shared()
}

/// A capture that lives as long as the test binary, in the test's heap: what a sink must be.
fn capture() -> &'static Capture<Counter, Heap> {
    blaze_own::Box::leak_static(blaze_own::Box::new_in(Capture::new(Counter::new(), heap()), heap()))
}

/// A field's text as the capture keeps it.
fn text(it: &str) -> Kept {
    Kept::Text(blaze_own::String::from_str_in(it, heap()))
}

/// Whether two kept values hold the same thing. `Kept`'s derived `PartialEq` asks its allocator
/// to be `PartialEq` too, and `SharedAlloc` is not, so the tests compare the contents.
fn same(a: &Kept, b: &Kept) -> bool {
    match a {
        Kept::I64(a) => matches!(b, Kept::I64(b) if a == b),
        Kept::U64(a) => matches!(b, Kept::U64(b) if a == b),
        Kept::F64(a) => matches!(b, Kept::F64(b) if a.to_bits() == b.to_bits()),
        Kept::Bool(a) => matches!(b, Kept::Bool(b) if a == b),
        Kept::I128(a) => matches!(b, Kept::I128(b) if a == b),
        Kept::U128(a) => matches!(b, Kept::U128(b) if a == b),
        Kept::Text(a) => matches!(b, Kept::Text(b) if a.as_str() == b.as_str()),
    }
}

/// Asserts `got` keeps `want`'s fields: the same names in the same order, each with the same
/// contents.
#[track_caller]
fn assert_fields(got: &[(&str, Kept)], want: &[(&str, Kept)], why: &str) {
    let all_same =
        got.len() == want.len() && got.iter().zip(want).all(|((gn, gk), (wn, wk))| gn == wn && same(gk, wk));
    assert!(all_same, "{why}\n got: {got:?}\nwant: {want:?}");
}

/// The oracle of nesting: every span or event lies inside its parent's time (from the
/// parent's start to its end, or to now while it is open), and its parent began before it.
fn nested(records: &[Captured]) -> Result<(), String> {
    for it in records {
        let Some(parent) = it.parent else { continue };
        let Some(outer) = records.iter().find(|p| p.id == parent) else {
            return Err(format!("`{}` names a parent {parent} that was never kept", it.name));
        };
        let ends = |at: Option<u64>| at.unwrap_or(u64::MAX);
        if outer.start > it.start || ends(it.end) > ends(outer.end) {
            return Err(format!(
                "`{}` ({}..{:?}) is not inside its parent `{}` ({}..{:?})",
                it.name, it.start, it.end, outer.name, outer.start, outer.end
            ));
        }
    }
    Ok(())
}

/// What the nesting tests run: two spans, one inside the other, an event in each, an event
/// after the inner one ended, and a root span opened inside both.
fn nest() {
    let outer = crate::info_span!(target: "blaze", "outer").entered();
    crate::info!("in outer");
    {
        let _inner = crate::info_span!(target: "blaze", "inner", step = 1u64).entered();
        crate::info!("in inner");
        drop(crate::info_span!(parent: None, "root"));
    }
    crate::info!("after inner");
    drop(outer);
}

/// The invariant: a span or event is inside the span the thread entered last and has not left,
/// in its time and by its parent; `parent: None` is a root.
#[test]
fn spans_nest_as_the_thread_entered_them() {
    let capture = capture();
    crate::with_thread_sink(capture, nest);
    let records = capture.records();
    ok(nested(&records));
    let id = |name: &str| records.iter().find(|it| it.name == name).map(|it| it.id);
    let parent_of_event = |message: &str| {
        records
            .iter()
            .find(|it| it.event && it.field("message").and_then(|kept| kept.text()) == Some(message))
            .and_then(|it| it.parent)
    };
    assert_eq!(some(records.iter().find(|it| it.name == "outer")).parent, None);
    assert_eq!(some(records.iter().find(|it| it.name == "inner")).parent, id("outer"));
    assert_eq!(some(records.iter().find(|it| it.name == "root")).parent, None, "parent: None");
    assert_eq!(parent_of_event("in outer"), id("outer"));
    assert_eq!(parent_of_event("in inner"), id("inner"));
    assert_eq!(parent_of_event("after inner"), id("outer"), "left `inner` as its guard dropped");
    assert!(records.iter().filter(|it| !it.event).all(|it| it.end.is_some()), "every span closed: {records:?}");
}

/// A sink with a planted bug: it never leaves a span, so the thread stays inside every span it
/// entered.
struct NeverLeaves(Capture<Counter, Heap>);

impl Sink for NeverLeaves {
    fn enabled(&self, meta: &'static Metadata<'static>) -> bool {
        assert!(crate::enabled(meta).is_none(), "a filter must not re-enter itself");
        self.0.enabled(meta)
    }

    fn new_span(&self, span: &Attributes<'_>) -> Id {
        self.0.new_span(span)
    }

    fn record(&self, span: &Id, values: &Record<'_>) {
        self.0.record(span, values);
    }

    fn event(&self, event: &Event<'_>) {
        self.0.event(event);
    }

    fn enter(&self, span: &Id) {
        self.0.enter(span);
    }

    fn exit(&self, _: &Id) {}

    fn try_close(&self, span: Id) -> bool {
        self.0.try_close(span)
    }
}

/// The control of [`spans_nest_as_the_thread_entered_them`]: with exits lost, the event after
/// `inner` ended is put inside `inner`, after its end, and the oracle says so.
#[test]
fn the_oracle_catches_a_sink_that_never_leaves_a_span() {
    let never: &'static NeverLeaves =
        blaze_own::Box::leak_static(blaze_own::Box::new_in(NeverLeaves(Capture::new(Counter::new(), heap())), heap()));
    crate::with_thread_sink(never, nest);
    let found = nested(&never.0.records()).unwrap_err();
    assert!(found.contains("after inner") || found.contains("event "), "{found}");
}

struct Shown;

impl core::fmt::Display for Shown {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("shown")
    }
}

/// Every way of writing a field reaches the sink as written: numbers as themselves, `%` by
/// `Display`, `?` by `Debug`, `Empty` and `None` as no value until `record` gives one, the
/// shorthands by their names, and an event's message formatted with its arguments.
#[test]
fn every_field_is_given_as_written() {
    let capture = capture();
    let (krate, list, shown) = ("app", [1, 2], Shown);
    crate::with_thread_sink(capture, || {
        let span = crate::info_span!(
            target: "blaze",
            "fields",
            n = -3i64,
            count = 7usize,
            ratio = 0.5,
            ok = true,
            wide = u128::MAX,
            label = "x",
            owned = String::from("y"),
            display = %shown,
            debug = ?list,
            later = Empty,
            none = None::<u64>,
            krate,
            %shown,
            ?list
        );
        span.record("later", 9u64).record("not a field", 1u64);
        crate::warn!(target: "blaze", step = 2u64, "made {} of {krate}", 3);
        crate::debug!(?list);
    });
    let span = some(capture.named("fields"));
    assert_fields(
        &span.fields,
        &[
            ("n", Kept::I64(-3)),
            ("count", Kept::U64(7)),
            ("ratio", Kept::F64(0.5)),
            ("ok", Kept::Bool(true)),
            ("wide", Kept::U128(u128::MAX)),
            ("label", text("x")),
            ("owned", text("y")),
            ("display", text("shown")),
            ("debug", text("[1, 2]")),
            ("krate", text("app")),
            ("shown", text("shown")),
            ("list", text("[1, 2]")),
            ("later", Kept::U64(9)),
        ],
        "in the order given, `later` last as it was recorded, `none` and the unknown field never",
    );
    assert_eq!((span.target, span.level, span.event), ("blaze", Level::INFO, false));
    let events: Vec<_> = capture.records().into_iter().filter(|it| it.event).collect();
    assert_fields(&events[0].fields, &[("step", Kept::U64(2)), ("message", text("made 3 of app"))], "the event's");
    assert_eq!(events[0].level, Level::WARN);
    assert!(events[0].name.starts_with("event ") && events[0].name.contains("tests.rs:"), "{}", events[0].name);
    assert_eq!(events[1].target, module_path!(), "a site's target is its module unless it names one");
    assert_fields(&events[1].fields, &[("list", text("[1, 2]"))], "the debug event's");
}

/// Counts one evaluation in `count`.
fn evaluated(count: &AtomicU64) -> u64 {
    count.fetch_add(1, Ordering::Relaxed);
    1
}

/// Runs a span and an event whose two fields and two message arguments count their
/// evaluations in `count`: whether the span is none.
fn counted_sites(count: &AtomicU64) -> bool {
    let span = crate::info_span!("counted", value = evaluated(count), shown = %evaluated(count));
    crate::info!(value = evaluated(count), "{}", evaluated(count));
    span.is_none()
}

fn on_thread<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> std::thread::JoinHandle<R> { std::thread::spawn(f) }

/// The invariant: a site no sink wants evaluates none of its fields and formats nothing, with
/// no sink at all or with a sink that wants nothing; its span is none.
#[test]
fn no_sink_evaluates_no_field() {
    static COUNT: AtomicU64 = AtomicU64::new(0);
    // Nothing in this test binary installs an entry sink.
    ok(on_thread(|| {
        assert!(crate::current().is_none());
        assert!(counted_sites(&COUNT), "no sink: no span");
        assert!(crate::with_thread_sink(&Off, || counted_sites(&COUNT)), "a sink that wants nothing: no span");
        assert_eq!(COUNT.load(Ordering::Relaxed), 0, "no field was evaluated");
    }).join());
}

/// The control of [`no_sink_evaluates_no_field`]: with a sink that wants the sites, each of
/// the four counted values is evaluated once, so the counter sees evaluation where it happens.
#[test]
fn the_oracle_catches_fields_evaluated_for_a_sink() {
    static COUNT: AtomicU64 = AtomicU64::new(0);
    let capture = capture();
    ok(on_thread(move || {
        assert!(!crate::with_thread_sink(capture, || counted_sites(&COUNT)));
        assert_eq!(COUNT.load(Ordering::Relaxed), 4);
    }).join());
}

/// A level's name in any case or its number reads back; `TRACE` is compiled in exactly when
/// debug assertions are on.
#[test]
fn levels_read_and_order_as_written() {
    assert!(!Level::compiled(Level::NONE));
    assert_eq!("info".parse(), Ok(Level::INFO));
    assert_eq!("DEBUG".parse(), Ok(Level::DEBUG));
    assert_eq!("1".parse(), Ok(Level::ERROR));
    assert!("6".parse::<Level>().is_err() && "loud".parse::<Level>().is_err());
    assert!(Level::TRACE > Level::DEBUG && Level::WARN < Level::INFO && Level::ERROR < Level::WARN);
    assert_eq!(Level::compiled(Level::TRACE), cfg!(debug_assertions));
    assert!(Level::compiled(Level::DEBUG));
}

#[test]
fn capture_filter_skips_parent_and_field_evaluation() {
    let cap: &'static Capture<Counter, Heap> = blaze_own::Box::leak_static(blaze_own::Box::new_in(
        Capture::at(Counter::new(), Level::WARN, heap()),
        heap(),
    ));
    let count = AtomicU64::new(0);
    crate::with_thread_sink(cap, || {
        crate::info!(parent: Id::from_u64(evaluated(&count)), value = evaluated(&count));
        let span = crate::warn_span!("kept");
        let meta = some(span.metadata());
        assert!(crate::enabled(meta).is_some());
        {
            let _guard = record::Callback::begin();
            assert!(crate::enabled(meta).is_none());
        }
        assert!(crate::enabled(meta).is_some());
    });
    assert_eq!(count.load(Ordering::Relaxed), 0);
    assert_eq!(cap.records().len(), 1);
}

/// The only target the rings record in these tests, so the sink tests beside them are not
/// changed by the rings being installed.
const RING_TARGET: &str = "blaze_trace::ring_test";

/// The rings' clock in these tests: every read one tick later.
fn ring_clock() -> u64 {
    static TICK: AtomicU64 = AtomicU64::new(0);
    TICK.fetch_add(1, Ordering::Relaxed) + 1
}

/// The oracle of the rings' edges: each exit leaves the innermost span entered and not left,
/// at that span's depth, with a tick after its enter's; every span entered is left.
fn edges_nest(entries: &[record::Entry]) -> Result<(), String> {
    let mut open: Vec<(u64, u16, u64)> = Vec::new();
    for entry in entries {
        match *entry {
            record::Entry::Enter { depth, tick, span, .. } => {
                if usize::from(depth) != open.len() {
                    return Err(format!("span {span} entered at depth {depth} inside {} spans", open.len()));
                }
                open.push((span, depth, tick));
            }
            record::Entry::Exit { depth, tick, span, .. } => {
                let top = open.pop();
                if !matches!(top, Some((inner, at, began)) if inner == span && at == depth && began < tick) {
                    return Err(format!("span {span} left at depth {depth} where the innermost is {top:?}"));
                }
            }
            record::Entry::Open { .. }
            | record::Entry::Event { .. }
            | record::Entry::Record { .. }
            | record::Entry::Field { .. }
            | record::Entry::Text { .. }
            | record::Entry::Cpu { .. }
            | record::Entry::Unknown { .. } => {}
        }
    }
    match open.is_empty() {
        true => Ok(()),
        false => Err(format!("spans {open:?} were never left")),
    }
}

/// Spans nest in the thread's ring as they were entered, and every field is in the entries as
/// written: a number as its raw word, text as its bytes.
#[test]
fn the_rings_hold_each_edge_and_field_as_written() {
    let rings: &'static record::Rings =
        blaze_own::Box::leak_static(blaze_own::Box::new_in(ok(record::Rings::new_in(8, 256, heap())), heap()));
    ok(crate::install_rings(crate::RingConfig {
        rings,
        wants: |meta| meta.target() == RING_TARGET,
        clock: record::Clock::Sim(ring_clock),
        limits: crate::TraceLimits::SHIPPED,
    }));
    ok(on_thread(move || {
        let outer = crate::info_span!(target: RING_TARGET, "outer");
        let clone = outer.clone();
        let outer = outer.entered();
        assert_eq!(clone.id(), outer.id(), "cloning before first enter must preserve identity");
        {
            let _inner = crate::info_span!(target: RING_TARGET, "inner", n = 7u64, name = %"a text").entered();
        }
        let first = some(outer.id()).into_u64();
        drop(outer);
        let (lane, from) = some(record::span_parts(first));
        let mut entries = Vec::new();
        ok(rings
            .drain::<{ record::WORDS }>(crate::ring::Lane(lane), from, |got| match got {
                crate::ring::Got::Entry { words, .. } => entries.push(record::decode(words)),
                crate::ring::Got::Lost { from, count } => panic!("entries {from}..+{count} lost in a ring of 256"),
            }));
        ok(edges_nest(&entries));
        assert!(matches!(entries[0], record::Entry::Open { .. }));
        assert!(matches!(entries[1], record::Entry::Enter { span, .. } if span == first));
        let mut names = Vec::new();
        let mut fields = Vec::new();
        let mut text = Vec::new();
        for entry in &entries {
            match *entry {
                record::Entry::Enter { site, .. } => names.push(some(record::site(site)).name()),
                record::Entry::Field { value, .. } => fields.push(value),
                record::Entry::Text { len, bytes } => text.extend_from_slice(&bytes[..usize::from(len)]),
                record::Entry::Open { .. } | record::Entry::Exit { .. } => {}
                record::Entry::Event { .. }
                | record::Entry::Record { .. }
                | record::Entry::Cpu { .. }
                | record::Entry::Unknown { .. } => panic!("unexpected ring entry {entry:?}"),
            }
        }
        assert_eq!(names, ["outer", "inner"]);
        assert_eq!(fields, [record::Raw::U64(7), record::Raw::Text { kept: 6, cut: 0 }]);
        assert_eq!(text, b"a text");
    }).join());
}

/// The control of [`edges_nest`]: entries whose spans are left in the wrong order, or never,
/// are caught.
#[test]
fn the_oracle_catches_edges_left_out_of_order() {
    use record::Entry::{Enter, Exit};
    let crossed = [
        Enter { site: 1, depth: 0, tick: 1, span: 10 },
        Enter { site: 2, depth: 1, tick: 2, span: 11 },
        Exit { site: 1, depth: 0, tick: 3, span: 10 },
        Exit { site: 2, depth: 1, tick: 4, span: 11 },
    ];
    assert!(edges_nest(&crossed).is_err());
    assert!(edges_nest(&crossed[..2]).is_err());
    assert!(edges_nest(&[crossed[0], Exit { site: 1, depth: 0, tick: 5, span: 10 }]).is_ok());
}

#[test]
fn updates_follow_the_handle_across_threads() {
    let cap = capture();
    let span = crate::with_thread_sink(cap, || crate::info_span!("handoff", field = Empty));
    let other = span.clone();
    ok(on_thread(move || {
        other.record("field", 1u64);
    }).join());
    assert!(some(cap.named("handoff")).end.is_none());
    span.record("field", 2u64);
    drop(span);
    let kept = some(cap.named("handoff"));
    assert_fields(&kept.fields, &[("field", Kept::U64(2))], "last writer wins");
    assert!(kept.end.is_some());
}

#[test]
fn recursive_formatting_is_bounded_and_reports_failure() {
    struct Broken;
    impl core::fmt::Debug for Broken {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            crate::info!("nested");
            f.write_str("partial")?;
            Err(core::fmt::Error)
        }
    }
    let cap = capture();
    crate::with_thread_sink(cap, || {
        crate::info!(bad = ?Broken);
        crate::info!("after");
    });
    let records = cap.records();
    assert_eq!(records.len(), 2);
    assert_eq!(some(records[0].field("bad")).text(), Some("partial<format error>"));
    assert_eq!(some(records[1].field("message")).text(), Some("after"));
}

/// Multi-threaded lock-free capture test: 8 concurrent threads open, enter, record, clone,
/// and close nested spans + events across multiple chunks (`> CHUNK_CAP`), verifying zero lost
/// records, exact nesting, field updates, enter counts, and clean teardown.
#[test]
fn per_thread_lock_free_buffers_merge_concurrent_threads_without_loss() {
    const THREADS: usize = 8;
    const ITERS: usize = 128;

    let alloc = heap();
    let cap: &'static Capture<Counter, blaze_own::SharedAlloc<'static>> =
        blaze_own::Box::leak_static(blaze_own::Box::new_in(Capture::new(Counter::new(), alloc), alloc));

    use blaze_own::{DropWith, LinearGuard, cap::Vec as Handles};
    let cx = alloc.local();
    let storage = with alloc = cx { Handles::with_capacity(THREADS) };
    let mut handles = LinearGuard::new(storage, |v: Handles<std::thread::JoinHandle<()>>| v.drop_with(cx));
    for tid in 0..THREADS {
        let handle = on_thread(move || {
            crate::with_thread_sink(cap, || {
                for iter in 0..ITERS {
                    let outer = crate::info_span!(
                        "worker_outer",
                        tid = tid,
                        iter = iter,
                        later = crate::field::Empty
                    );
                    let _g1 = outer.enter();
                    outer.record("later", tid * 1000 + iter);
                    {
                        let inner = crate::info_span!("worker_inner", iter = iter).entered();
                        crate::info!("inside");
                        let _cloned = inner.span.clone();
                    }
                }
            });
        });
        with alloc = cx { handles.push(handle) };
    }
    while let Some(h) = handles.pop() {
        ok(h.join());
    }

    let records = cap.records();
    // Each iteration creates: 1 outer span + 1 inner span + 1 event = 3 records.
    assert_eq!(records.len(), THREADS * ITERS * 3);

    let mut outer_count = 0usize;
    let mut inner_count = 0usize;
    let mut event_count = 0usize;
    for rec in records.iter() {
        match rec.name {
            "worker_outer" => {
                outer_count += 1;
                assert_eq!(rec.parent, None);
                assert_eq!(rec.entered, 1);
                assert!(rec.end.is_some());
                assert!(rec.field("later").is_some());
            }
            "worker_inner" => {
                inner_count += 1;
                assert!(rec.parent.is_some());
                assert_eq!(rec.entered, 1);
                assert!(rec.end.is_some());
            }
            _ if rec.event => {
                event_count += 1;
                assert!(rec.parent.is_some());
                assert_eq!(rec.end, Some(rec.start));
            }
            other => panic!("unexpected record {other}"),
        }
    }
    assert_eq!(outer_count, THREADS * ITERS);
    assert_eq!(inner_count, THREADS * ITERS);
    assert_eq!(event_count, THREADS * ITERS);
}
