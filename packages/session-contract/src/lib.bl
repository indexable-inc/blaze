//! Exercise the public contract from a reader's crate.
#![feature(specialization)]
extern crate alloc;
use blaze_session::{Ask, Describe, Sample, Step};
fn page() -> blaze_session::Ask {
    blaze_session::Ask { path: Vec::new(), skip: 0, items: 3, text: 8, depth: 2 }
}

#[test]
fn read_events() {
    let alloc = blaze_own::testing::heap().alloc();
    for line in include_str!("../../session/samples/events.jsonl").lines() {
        let event = blaze_session::decode::<blaze_session::Event>(line.as_bytes(), alloc).unwrap();
        assert_eq!(blaze_session::encode(event, alloc).unwrap(), line);
    }
}

#[test]
fn future_messages() {
    let alloc = blaze_own::testing::heap().alloc();
    let bytes = br#"{"cell":7,"seq":1,"future":[],"what":{"Started":{"by":"a","source":"","new":true}}}"#;
    assert!(blaze_session::decode::<blaze_session::Event>(bytes, alloc).is_ok());
    let result = blaze_session::decode::<blaze_session::What>(br#"{"Paused":{}}"#, alloc);
    assert!(matches!(result, Err(blaze_session::WireError::UnknownVariant(name)) if name == "Paused"));
}

struct Counted<'a> {
    calls: &'a core::cell::Cell<u32>,
}

impl Describe for Counted<'_> {
    fn describe(self, ask: Ask) -> Sample {
        self.calls.set(self.calls.get().saturating_add(1));
        Sample::Bool(ask.skip == 0)
    }
}

#[test]
fn late_page_only_calls_the_requested_items() {
    let calls = core::cell::Cell::new(0);
    let list: Vec<Counted> = (0..1_000_000).map(|_| Counted { calls: &calls }).collect();
    let mut ask = page();
    ask.skip = 999_996;
    assert_eq!(list.describe(ask), Sample::List {
        items: vec![Sample::Bool(true), Sample::Bool(true), Sample::Bool(true)], len: Some(1_000_000),
    });
    assert_eq!(calls.get(), 3);
    ask.depth = 0;
    assert!(matches!(list.describe(ask), Sample::Deeper { .. }));
    assert_eq!(calls.get(), 3);
}

#[test]
fn count_is_optional_and_zero_means_no_probe() {
    let mut ask = page();
    ask.items = 0;
    let value = blaze_session::sample_list(ask, "Query", None, |_, _| panic!("ran query"));
    assert_eq!(value, Sample::List { items: vec![], len: None });
}

pub enum Row {
    Empty,
    Data { values: Vec<String> },
}

#[test]
fn path_precedes_depth_and_skip() {
    let rows = [Row::Empty, Row::Data { values: vec!["first".to_string(), "aé日".to_string()] }];
    let mut ask = page();
    ask.path = vec![Step::Item(1), Step::Field("values".to_string()), Step::Item(1)];
    ask.depth = 0;
    ask.skip = 1;
    ask.text = 4;
    assert_eq!(rows.describe(ask), Sample::Text { start: "é".to_string(), len: 6 });
    ask.skip = 2;
    assert_eq!(rows.describe(ask), Sample::Text { start: "日".to_string(), len: 6 });
    ask.path = vec![Step::Item(u64::MAX)];
    assert_eq!(rows.describe(ask), Sample::InvalidStep);
    ask.path = vec![Step::Item(1), Step::Field("missing".to_string())];
    assert_eq!(rows.describe(ask), Sample::InvalidStep);
    ask.path = vec![Step::Field("values".to_string())];
    assert_eq!(rows.describe(ask), Sample::InvalidStep);
}

#[test]
fn bytes_and_tuple_fields() {
    let mut ask = page();
    ask.path = vec![Step::Field("1".to_string())];
    ask.skip = 1;
    ask.text = 2;
    let data = (false, [0u8, 255, 128, 0]);
    assert_eq!(data.describe(ask), Sample::Bytes { start: vec![255, 128], len: 4 });
}

pub struct Link {
    pub next: core::cell::RefCell<Option<alloc::rc::Rc<Link>>>,
}

#[test]
fn cycle_stops_at_the_requested_depth() {
    let node = alloc::rc::Rc::new(Link { next: core::cell::RefCell::new(None) });
    node.next.replace(Some(node.clone()));
    let value = node.describe(page());
    node.next.take();
    let Sample::Record { fields, .. } = value else { panic!() };
    let Sample::Record { fields: inner, .. } = &fields[0].value else { panic!() };
    assert!(matches!(inner[0].value, Sample::Deeper { .. }));
}

#[test]
fn map_entries_are_records() {
    let mut map = alloc::collections::BTreeMap::new();
    map.insert(4u32, true);
    let mut ask = page();
    ask.path = vec![Step::Item(0), Step::Field("value".to_string())];
    assert_eq!(map.describe(ask), Sample::Bool(true));
}

#[test]
fn busy_cell_is_opaque() {
    let cell = core::cell::RefCell::new(1u32);
    let guard = cell.borrow_mut();
    assert!(matches!(cell.describe(page()), Sample::Opaque { .. }));
    drop(move guard);
}

#[cfg(test)]
mod sealed;
