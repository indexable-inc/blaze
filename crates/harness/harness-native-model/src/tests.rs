//! The daemon's records as the model reads them: fixtures in the wire shape the daemon writes today (a session of
//! `list`, harness-native's app tests; a run of `runs`, harness/src/runs.rs's record).
use blaze_json::Limits;

use crate::{Record, RUN_KEYS, STAGE_KEYS, bridge, fingerprint, session_name};

#[derive(harness_native_flecs::Layout)]
#[repr(i8)]
enum SignedTag {
    Low = i8::MIN,
    Next,
}

#[derive(harness_native_flecs::Layout)]
#[repr(u64)]
enum WideTag {
    High = u64::MAX,
}

#[test]
fn enum_recipes_and_goldens_share_discriminant_bits() {
    use harness_native_flecs::__private::{Layout, Recipe};
    use harness_native_flecs::migrate::golden_of;

    fn check<T: Layout>(name: &str, expected: &[(&str, i64)]) {
        let Recipe::Enum { consts, .. } = T::RECIPE else { panic!("expected an enum recipe") };
        assert_eq!(*consts, expected);
        let golden = golden_of(env!("CARGO_PKG_NAME"), name).expect("registered layout");
        assert!(golden.fields.iter().map(|field| (field.name, field.at)).eq(expected.iter().copied()));
    }

    check::<SignedTag>("SignedTag", &[("Low", -128), ("Next", -127)]);
    check::<WideTag>("WideTag", &[("High", -1)]);
}

const CHAT: &str = r#"{"id": 1, "kind": "claude", "mode": "chat", "status": "running"}"#;
const NAMED: &str = r#"{"id": 7, "kind": "shell", "label": "  build   the\tsite ", "status": "exited", "exit": 0, "created_ms": 1764000000000}"#;
const SUB: &str = r#"{"id": 9, "kind": "codex", "parent": 7, "name": "reviewer", "title": "codex — ~/x"}"#;
const RUN: &str = r#"{"id": "r12", "cmd": "cargo test", "cwd": "/tmp/x", "session": 7, "start_ms": 1764000000000, "status": "running", "stages": [{"status": "running", "text": "cargo test", "start_ms": 1764000000000}, {"status": "pending", "text": "wc -l"}]}"#;

fn read(text: &str) -> Record {
    blaze_json::read_in(text.as_bytes(), Limits::SHIPPED, blaze_own::testing::heap().alloc()).expect("a fixture is JSON")
}

#[test]
fn run_cursor_requires_a_canonical_positive_id() {
    assert!(crate::run_number(&read(RUN)) == Some(12));
    for row in [r#"{}"#, r#"{"id":12}"#, r#"{"id":"r0"}"#, r#"{"id":"r01"}"#,
                r#"{"id":"r+1"}"#, r#"{"id":"r18446744073709551616"}"#] {
        assert!(crate::run_number(&read(row)).is_none(), "{row}");
    }
}

#[test]
fn session_names_from_the_wire_shape() {
    let alloc = blaze_own::testing::heap().alloc();
    use blaze_own::{DropWith, LinearGuard};
    for (source, expected) in [(CHAT, crate::UNTITLED_CHAT), (NAMED, "build the site"), (SUB, "reviewer")] {
        let result = with alloc = alloc { session_name(&read(source)) };
        let name = LinearGuard::new(result.expect("session name"), |s| s.drop_with(alloc));
        assert_eq!(name.as_str(), expected);
    }
}

/// [`Msg::rows`] copies a list answer into the inbox's heap and refuses records that are not a list, naming the answer.
#[test]
fn rows_copy_into_mail_and_refuse_non_list() {
    let shared = blaze_own::testing::heap().shared();
    let alloc = shared.local();
    let list = blaze_json::read_in(format!("[{CHAT}, {NAMED}, {SUB}]").as_bytes(), Limits::SHIPPED, shared).expect("JSON");
    let want = [read(CHAT), read(NAMED), read(SUB)];
    // `expect_ok` prints a refusal by reflection: `RowsError` derives no `Debug`.
    let crate::Mail::List(got) = bridge::mail_of(bstd::test::expect_ok(crate::Msg::rows(crate::Answer::List, list)), alloc) else {
        panic!("a list answer yields Mail::List");
    };
    assert!(got.as_slice() == want.as_slice(), "rows copy into the same records");
    let one = blaze_json::read_in(CHAT.as_bytes(), Limits::SHIPPED, shared).expect("JSON");
    assert!(crate::Msg::rows(crate::Answer::Runs, one).err() == Some(crate::RowsError::NotAList { answer: crate::Answer::Runs }));
}

#[test]
fn a_fingerprint_moves_with_a_field_read_and_not_with_key_order() {
    let run = [read(RUN)];
    let same = [read(r#"{"status": "running", "id": "r12", "cwd": "/tmp/x", "cmd": "cargo test", "session": 7, "start_ms": 1764000000000, "stages": [{"text": "cargo test", "status": "running", "start_ms": 1764000000000}, {"status": "pending", "text": "wc -l"}]}"#)];
    let stage_moved = [read(r#"{"id": "r12", "cmd": "cargo test", "cwd": "/tmp/x", "session": 7, "start_ms": 1764000000000, "status": "running", "stages": [{"status": "exited", "exit_code": 0, "text": "cargo test", "start_ms": 1764000000000}, {"status": "running", "text": "wc -l"}]}"#)];
    let f = |items: &[Record]| fingerprint(items, RUN_KEYS, STAGE_KEYS);
    assert!(f(&run) == f(&same), "the same run with its keys in another order");
    assert!(f(&run) != f(&stage_moved), "a stage's status is read");
}
