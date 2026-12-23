//! Exercise the public contract from a reader's crate.
fn page() -> blaze_session::Ask {
    blaze_session::Ask { path: Vec::new(), skip: 0, items: 3, text: 8, depth: 2 }
}

#[test]
fn read_events() {
    let alloc = blaze_own::testing::heap().alloc();
    for line in include_str!("../../samples/events.jsonl").lines() {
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
