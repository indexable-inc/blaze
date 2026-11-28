//! The daemon's records as the model reads them: fixtures in the wire shape the daemon writes today (a session of
//! `list`, harness-native's app tests; a run of `runs`, harness/src/runs.rs's record).
use blaze_json::Limits;

use crate::{Record, RUN_KEYS, STAGE_KEYS, bridge, fingerprint, session_name};

const CHAT: &str = r#"{"id": 1, "kind": "claude", "mode": "chat", "status": "running"}"#;
const NAMED: &str = r#"{"id": 7, "kind": "shell", "label": "  build   the\tsite ", "status": "exited", "exit": 0, "created_ms": 1764000000000}"#;
const SUB: &str = r#"{"id": 9, "kind": "codex", "parent": 7, "name": "reviewer", "title": "codex — ~/x"}"#;
const RUN: &str = r#"{"id": "r12", "cmd": "cargo test", "cwd": "/tmp/x", "session": 7, "start_ms": 1764000000000, "status": "running", "stages": [{"status": "running", "text": "cargo test", "start_ms": 1764000000000}, {"status": "pending", "text": "wc -l"}]}"#;

fn read(text: &str) -> Record {
    blaze_json::read_in(text.as_bytes(), Limits::SHIPPED, blaze_own::testing::heap().alloc()).expect("a fixture is JSON")
}

#[test]
fn session_names_from_the_wire_shape() {
    let alloc = blaze_own::testing::heap().alloc();
    assert!(session_name(&read(CHAT), alloc).as_str() == crate::UNTITLED_CHAT, "a chat with nothing asked is untitled");
    assert!(session_name(&read(NAMED), alloc).as_str() == "build the site", "a rename, its white space collapsed");
    assert!(session_name(&read(SUB), alloc).as_str() == "reviewer", "a sub-agent by its spawn name, before its title");
}

#[test]
fn the_bridge_reads_what_blaze_json_reads() {
    let alloc = blaze_own::testing::heap().alloc();
    for text in [CHAT, NAMED, SUB, RUN] {
        let old: serde_json::Value = serde_json::from_str(text).expect("a fixture is JSON");
        assert!(bridge::record_of(&old, alloc) == read(text), "{text}");
    }
}

/// The new form (`Msg::rows`) reads into the same records the old `serde_json` variants did, and refuses records that
/// are not a list, naming the answer.
#[test]
fn rows_read_what_the_serde_json_variants_read() {
    let shared = blaze_own::testing::heap().shared();
    let alloc = shared.local();
    let list = || blaze_json::read_in(format!("[{CHAT}, {NAMED}, {SUB}]").as_bytes(), Limits::SHIPPED, shared).expect("JSON");
    let old: std::vec::Vec<serde_json::Value> = [CHAT, NAMED, SUB].iter().map(|t| serde_json::from_str(t).expect("JSON")).collect();
    let (crate::Mail::List(want), crate::Mail::List(got)) = (
        bridge::mail_of(crate::Msg::List(old), alloc),
        // `expect_ok` prints a refusal by reflection: `NotAList` derives no `Debug`.
        bridge::mail_of(bstd::test::expect_ok(crate::Msg::rows(crate::Answer::List, list())), alloc),
    ) else {
        panic!("both forms are a list answer");
    };
    assert!(want.as_slice() == got.as_slice(), "the two forms give the same records");
    let one = blaze_json::read_in(CHAT.as_bytes(), Limits::SHIPPED, shared).expect("JSON");
    assert!(crate::Msg::rows(crate::Answer::Runs, one).err() == Some(crate::NotAList { answer: crate::Answer::Runs }));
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
