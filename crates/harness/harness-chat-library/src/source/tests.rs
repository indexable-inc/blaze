use super::*;
use bstd::test::{expect_err, expect_ok};
use blaze_own::testing::{TestHeap, heap};
use blaze_text::text_in;
use harness_proto::event::Body;

const H: TestHeap = TestHeap;

fn s(text: &str) -> String<TestHeap> {
    String::from_str_in(text, H)
}

fn source(provider: Provider) -> Source<TestHeap> {
    let path = text_in(H, |o| o.byte(b'/').str(provider.name()).str("/11111111-2222-3333-4444-555555555555.jsonl"));
    Source { path, provider, modified_ms: 123, len: 0, harness_id: None }
}

/// Rows as JSONL: each row, then a newline.
fn jsonl(rows: &[&str]) -> Scratch<'static, u8> {
    let mut bytes = Scratch::new(heap().alloc());
    for row in rows {
        bytes.extend_from_slice(row.as_bytes());
        bytes.push(b'\n');
    }
    bytes
}

fn bytes(of: &[u8]) -> Scratch<'static, u8> {
    let mut out = Scratch::new(heap().alloc());
    out.extend_from_slice(of);
    out
}

/// Real Claude record shapes produce one canonical conversation, not copies of its API snapshots.
#[test]
fn claude_records_normalize_without_api_snapshot_duplicates() {
    let rows = [
        r#"{"type":"user","uuid":"u1","sessionId":"claude-1","cwd":"/project","timestamp":"2026-11-13T10:00:00.123Z","message":{"role":"user","content":"Find the allocator bug"}}"#,
        r#"{"type":"api-request-blob","sessionId":"claude-1","message":{"role":"user","content":"Find the allocator bug"}}"#,
        r#"{"type":"assistant","uuid":"a1","sessionId":"claude-1","perTurnEffort":"high","message":{"model":"claude-opus-5-5","role":"assistant","content":[{"type":"thinking","thinking":"Inspect allocation ownership"},{"type":"tool_use","id":"tool-1","name":"Read","input":{"file":"alloc.rs"}}]}}"#,
        r#"{"type":"user","sessionId":"claude-1","message":{"role":"user","content":[{"type":"tool_result","tool_use_id":"tool-1","content":[{"type":"text","text":"owner drops here"}]}]}}"#,
        r#"{"type":"summary","sessionId":"claude-1","summary":"Allocator ownership"}"#,
        r#"{"type":"custom-title","sessionId":"claude-1","customTitle":"Fix task allocator"}"#,
    ];
    let parsed = expect_ok(parse(&source(Provider::Claude), jsonl(&rows).as_slice(), H));
    let got = (parsed.session.key.as_str(), parsed.session.title.as_str(), parsed.session.cwd.as_str(), parsed.session.effort.as_str());
    assert!(got == ("claude:claude-1", "Fix task allocator", "/project", "high"));
    assert!(parsed.events.iter().filter(|e| matches!(e.body, Body::User { .. })).count() == 1);
    assert!(parsed.events.iter().any(|e| matches!(&e.body, Body::ToolCall { block, name, .. } if block.as_str() == "tool-1" && name.as_str() == "Read")));
    assert!(parsed.events.iter().any(|e| matches!(&e.body, Body::ToolResult { block, text, .. } if block.as_str() == "tool-1" && text.as_str() == "owner drops here")));
    assert!(parsed.text.contains("Inspect allocation ownership") && parsed.text.contains("alloc.rs"));
    // The RFC 3339 time is the user record's: 2026-11-13T10:00:00.123Z in milliseconds since 1970.
    assert!(parsed.events.iter().any(|e| matches!(e.body, Body::User { .. }) && e.ts == 1_794_564_000_123));
}

/// A timestamp that is text but no time is refused by line, not replaced by the file's time.
#[test]
fn a_malformed_timestamp_is_refused_by_line() {
    let rows = [r#"{"type":"user","sessionId":"c","timestamp":"yesterday","message":{"content":"hi"}}"#];
    let error = expect_err(parse(&source(Provider::Claude), jsonl(&rows).as_slice(), H));
    assert!(matches!((error.at, &error.why), (Place::Line(1), ParseWhy::Timestamp(_))));
}

#[test]
fn a_timestamp_before_epoch_keeps_the_signed_milliseconds() {
    let rows = [r#"{"type":"user","sessionId":"c","timestamp":"1969-12-31T23:59:59.999Z","message":{"content":"hi"}}"#];
    let error = expect_err(parse(&source(Provider::Claude), jsonl(&rows).as_slice(), H));
    assert!(matches!((error.at, &error.why), (Place::Line(1), ParseWhy::TimestampRange { millis: -1, .. })));
}

/// A Claude subagent shares its parent's sessionId but must remain a separate selectable conversation.
#[test]
fn claude_subagents_do_not_collapse_into_the_parent() {
    let rows = jsonl(&[r#"{"type":"user","sessionId":"parent","agentId":"worker-a","isSidechain":true,"message":{"content":"Review this file"}}"#]);
    let parsed = expect_ok(parse(&source(Provider::Claude), rows.as_slice(), H));
    assert!(parsed.session.key.as_str() == "claude:parent/agent:worker-a");
}

/// Each prefix of an active append preserves the complete earlier messages; a complete malformed record is refused.
#[test]
fn active_jsonl_appends_keep_only_complete_records() {
    let first = jsonl(&[r#"{"type":"session_meta","payload":{"id":"codex-1","cwd":"/project"}}"#]);
    let next = r#"{"type":"response_item","payload":{"type":"message","id":"m1","role":"assistant","content":[{"type":"output_text","text":"Found it"}]}}"#.as_bytes();
    for cut in 1..next.len() {
        let mut bytes = bytes(first.as_slice());
        bytes.extend_from_slice(&next[..cut]);
        let parsed = expect_ok(parse(&source(Provider::Codex), bytes.as_slice(), H));
        assert!(!parsed.events.iter().any(|e| matches!(e.body, Body::Block { .. })), "partial append at {cut}");
        assert!(parsed.session.chat_id.as_str() == "codex-1");
    }
    let mut bytes = bytes(first.as_slice());
    bytes.extend_from_slice(next);
    assert!(expect_ok(parse(&source(Provider::Codex), bytes.as_slice(), H)).events.iter().any(|e| matches!(e.body, Body::Block { .. })));
    bytes.extend_from_slice(b"\n{bad}\n");
    let error = expect_err(parse(&source(Provider::Codex), bytes.as_slice(), H));
    assert!(matches!((error.at, &error.why), (Place::Line(3), ParseWhy::Json(_))));
    assert!(error.path.contains("codex"));
}

/// Codex's rollout metadata, reasoning and calls are searchable without indexing injected developer instructions.
#[test]
fn codex_rollouts_keep_conversation_and_tool_identity() {
    let rows = jsonl(&[
        r#"{"type":"session_meta","payload":{"id":"thread-1","cwd":"/project","base_instructions":"Never index this injected prompt"}}"#,
        r#"{"type":"turn_context","payload":{"model":"gpt-6.1-sol","effort":"high"}}"#,
        r#"{"type":"response_item","payload":{"type":"message","role":"developer","content":[{"type":"input_text","text":"Hidden instructions"}]}}"#,
        r#"{"type":"response_item","payload":{"type":"message","role":"user","content":[{"type":"input_text","text":"Debug page admission"}]}}"#,
        r#"{"type":"event_msg","payload":{"type":"task_started"}}"#,
        r#"{"type":"response_item","payload":{"type":"function_call","call_id":"call-1","name":"exec","arguments":"{\"cmd\":\"ls\"}"}}"#,
        r#"{"type":"response_item","payload":{"type":"function_call_output","call_id":"call-1","output":"page.rs"}}"#,
        r#"{"type":"event_msg","payload":{"type":"task_complete","last_agent_message":"Admission fixed","duration_ms":120}}"#,
        r#"{"type":"event_msg","payload":{"type":"task_started"}}"#,
        r#"{"type":"event_msg","payload":{"type":"turn_aborted"}}"#,
    ]);
    let parsed = expect_ok(parse(&source(Provider::Codex), rows.as_slice(), H));
    let got = (parsed.session.key.as_str(), parsed.session.title.as_str(), parsed.session.model.as_str(), parsed.session.effort.as_str());
    assert!(got == ("codex:thread-1", "Debug page admission", "gpt-6.1-sol", "high"));
    assert!(parsed.text.contains("page.rs") && parsed.text.contains("Admission fixed"));
    let busy = parsed.events.iter().filter_map(|e| if let Body::Busy { busy } = &e.body { Some(*busy) } else { None });
    assert!(busy.eq([true, false, true, false]));
    assert!(!parsed.text.contains("Hidden instructions") && !parsed.text.contains("Never index"));
    assert!(parsed.events.iter().any(|e| matches!(&e.body, Body::ToolCall { block, input, .. }
        if block.as_str() == "call-1" && input.get("cmd").is_some_and(|v| *v == "ls"))));
}

/// The provider's conversation id survives Harness's own session number, allowing the index to deduplicate it.
#[test]
fn harness_cbor_keeps_provider_identity_and_tolerates_a_torn_tail() {
    let first = Event { ts: 10, body: Body::Session { agent: s("claude"), model: s("claude-fable-5-2"), session_id: Some(s("provider-1")), effort: Some(s("medium")) } };
    let second = Event { ts: 11, body: Body::User { text: s("Fix the store"), images: OwnedVec::new_in(H) } };
    let mut bytes = bytes(MAGIC);
    bytes.extend_from_slice(expect_ok(first.frame(H)).as_slice());
    let boundary = bytes.as_slice().len();
    let frame = expect_ok(second.frame(H));
    let mut source = source(Provider::Harness);
    source.harness_id = Some(42);
    for cut in 0..frame.len() {
        let mut partial = self::bytes(bytes.as_slice());
        partial.extend_from_slice(expect_ok(frame.get(..cut).ok_or(cut)));
        assert!(expect_ok(parse(&source, partial.as_slice(), H)).events.as_slice() == core::slice::from_ref(&first));
    }
    bytes.extend_from_slice(frame.as_slice());
    let parsed = expect_ok(parse(&source, bytes.as_slice(), H));
    assert!(matches!(parsed.events.as_slice(), [a, b] if a == &first && b == &second));
    let s = &parsed.session;
    assert!((s.key.as_str(), s.agent.as_str(), s.chat_id.as_str(), s.harness_id) == ("harness:s42", "claude", "provider-1", Some(42)));
    let resumed = Event { ts: 12, body: Body::Session {
        agent: self::s("claude"), model: self::s("claude-fable-5-2"), session_id: Some(self::s("")), effort: None,
    } };
    bytes.extend_from_slice(expect_ok(resumed.frame(H)).as_slice());
    let resumed = expect_ok(parse(&source, bytes.as_slice(), H));
    assert!(resumed.session.chat_id.as_str() == "provider-1" && resumed.session.effort.is_empty());
    *expect_ok(bytes.as_mut_slice().get_mut(boundary).ok_or(boundary)) = harness_proto::frame::T_DATA;
    let error = expect_err(parse(&source, bytes.as_slice(), H));
    assert!(matches!(error.why, ParseWhy::NotEvent { ty: harness_proto::frame::T_DATA }));
}

/// The real streaming driver feeds the same pure reducer as snapshot parsing, including an interrupted final append.
#[test]
fn streaming_records_equal_snapshots_across_buffer_boundaries_and_partial_appends() {
    use std::io::{BufReader, Cursor};
    let rows = jsonl(&[
        r#"{"type":"user","uuid":"u1","sessionId":"chat-1","message":{"content":"Find λ ownership"}}"#,
        r#"{"type":"assistant","uuid":"a1","message":{"content":[{"type":"text","text":"A borrowed allocation"}]}}"#,
        r#"{"type":"custom-title","sessionId":"chat-1","customTitle":"Ownership"}"#,
        r#"{"type":"custom-title","sessionId":"chat-1","customTitle":"Borrowed ownership"}"#,
        r#"{"type":"user","uuid":"u2","sessionId":"chat-1","message":{"content":"A later request keeps the explicit chat title"}}"#,
    ]);
    let source = source(Provider::Claude);
    for capacity in [1, 3, 17, 1024] {
        for suffix in [b"".as_slice(), b"{\"type\":\"assistant\",\"message\":{"] {
            let mut bytes = bytes(rows.as_slice());
            bytes.extend_from_slice(suffix);
            let snapshot = expect_ok(parse(&source, bytes.as_slice(), H));
            let streamed = expect_ok(read_jsonl(&source, &mut BufReader::with_capacity(capacity, Cursor::new(bytes.as_slice())), H));
            assert!(streamed.session == snapshot.session, "buffer capacity {capacity}");
            assert!(streamed.events == snapshot.events, "buffer capacity {capacity}");
            assert!(streamed.text == snapshot.text, "buffer capacity {capacity}");
            assert!(streamed.session.title.as_str() == "Borrowed ownership");
        }
    }
    let mut bad = rows;
    bad.extend_from_slice(b"{broken}\n");
    let error = expect_err(read_jsonl(&source, &mut Cursor::new(bad.as_slice()), H));
    assert!(matches!(error.why, SourceWhy::Parse { at: Place::Line(6), why: ParseWhy::Json(_) }));

    let mut source = source;
    source.provider = Provider::Harness;
    source.harness_id = Some(8);
    let event = Event { ts: 1, body: Body::User { text: s("Streaming records"), images: OwnedVec::new_in(H) } };
    let mut bytes = bytes(MAGIC);
    bytes.extend_from_slice(expect_ok(event.frame(H)).as_slice());
    bytes.extend_from_slice(&[harness_proto::frame::T_EVENT, 0, 0]);
    let snapshot = expect_ok(parse(&source, bytes.as_slice(), H));
    let streamed = expect_ok(read_harness(&source, &mut BufReader::with_capacity(3, Cursor::new(bytes.as_slice())), H));
    assert!(streamed.session == snapshot.session);
    assert!(streamed.events == snapshot.events);
    assert!(streamed.text == snapshot.text);
}

fn fixture_session() -> Session<TestHeap> {
    Session {
        key: s("c:1"),
        agent: s("c"),
        chat_id: s("1"),
        title: s("t"),
        cwd: s("/"),
        model: s("m"),
        effort: s("e"),
        updated_ms: 5,
        path: s("/p"),
        harness_id: None,
    }
}

/// The session record the index stores, byte for byte as the serde/ciborium encoding wrote it: a canonical map of the
/// ten fields by name (shorter keys first), the path as text, a missing Harness id as null.
const SESSION_CBOR: &[&[u8]] = &[
    b"\xaa",
    b"\x63cwd",
    b"\x61/",
    b"\x63key",
    b"\x63c:1",
    b"\x64path",
    b"\x62/p",
    b"\x65agent",
    b"\x61c",
    b"\x65model",
    b"\x61m",
    b"\x65title",
    b"\x61t",
    b"\x66effort",
    b"\x61e",
    b"\x67chat_id",
    b"\x611",
    b"\x6aharness_id",
    b"\xf6",
    b"\x6aupdated_ms",
    b"\x05",
];

fn joined(pieces: &[&[u8]]) -> Scratch<'static, u8> {
    let mut out = Scratch::new(heap().alloc());
    for piece in pieces {
        out.extend_from_slice(piece);
    }
    out
}

/// Indexes written before this port read back as the same sessions, and this port writes the same bytes.
#[test]
fn session_records_keep_their_wire_shape() {
    let wire = joined(SESSION_CBOR);
    assert!(harness_proto::cbor::encode(&fixture_session(), H).as_slice() == wire.as_slice());
    let read: Session<TestHeap> = expect_ok(harness_proto::cbor::decode(wire.as_slice(), H));
    assert!(read == fixture_session());
    // A key a later writer adds is skipped, not refused (`zz: 0` sorts first: shortest key).
    let mut with_extra: Scratch<'_, &[u8]> = Scratch::new(heap().alloc());
    with_extra.extend_from_slice(&[b"\xab", b"\x62zz", b"\x00"]);
    with_extra.extend_from_slice(&SESSION_CBOR[1..]);
    let read: Session<TestHeap> = expect_ok(harness_proto::cbor::decode(joined(with_extra.as_slice()).as_slice(), H));
    assert!(read == fixture_session());
    // A Harness id round-trips as its number.
    let mut numbered = fixture_session();
    numbered.harness_id = Some(7);
    let read: Session<TestHeap> = expect_ok(harness_proto::cbor::decode(harness_proto::cbor::encode(&numbered, H).as_slice(), H));
    assert!(read == numbered);
}

/// Roots come from the environment's values as handed in; HOME is the one that is required.
#[test]
fn roots_name_each_home_and_refuse_no_home() {
    let vars = RootVars { home: Some("/u"), claude_config_dir: None, codex_home: Some("/c"), harness_home: None };
    let roots = expect_ok(Roots::new(vars, H));
    assert!((roots.claude.as_str(), roots.codex.as_str(), roots.harness.as_str()) == ("/u/.claude", "/c", "/u/.harness"));
    let none = RootVars { home: None, claude_config_dir: None, codex_home: None, harness_home: None };
    assert!(matches!(Roots::new(none, H), Err(RootsError::NoHome)));
}

#[test]
fn codex_multibyte_utf8_stem_fallback_slices_on_char_boundary() {
    let mid = Source {
        path: s("/codex/日本語aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa.jsonl"),
        provider: Provider::Codex,
        modified_ms: 1,
        len: 0,
        harness_id: None,
    };
    let parsed = expect_ok(parse(&mid, b"", H));
    assert_eq!(parsed.session.chat_id.as_str(), "語aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");

    let prefixed = Source {
        path: s("/codex/日本語-11111111-2222-3333-4444-555555555555.jsonl"),
        provider: Provider::Codex,
        modified_ms: 1,
        len: 0,
        harness_id: None,
    };
    let parsed = expect_ok(parse(&prefixed, b"", H));
    assert_eq!(parsed.session.chat_id.as_str(), "11111111-2222-3333-4444-555555555555");
}

#[test]
fn long_title_truncation_leaves_no_trailing_space() {
    let row = text_in(H, |o| {
        o.str(r#"{"type":"user","sessionId":"s1","message":{"content":""#);
        for _ in 0..199 {
            o.byte(b'a');
        }
        o.str(r#" tail"}}"#).byte(b'\n')
    });
    let parsed = expect_ok(parse(&source(Provider::Claude), row.as_bytes(), H));
    assert_eq!(parsed.session.title.len(), 199);
    assert!(!parsed.session.title.ends_with(' '));
}

#[test]
fn truncated_harness_frame_claiming_max_size_does_not_preallocate() {
    use blaze_own::testing::{TestArena, TestArenaOpts};
    use harness_proto::frame::{MAX_FRAME, T_EVENT, head};
    let mut raw = bytes(MAGIC);
    raw.extend_from_slice(&head(T_EVENT, MAX_FRAME));
    let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
    let src = Source {
        path: String::from_str_in("/harness/objects/s9/chat", &arena),
        provider: Provider::Harness,
        modified_ms: 1,
        len: 0,
        harness_id: Some(9),
    };
    let parsed = expect_ok(read_harness(&src, &mut std::io::Cursor::new(raw.as_slice()), &arena));
    assert!(parsed.events.is_empty());
    assert!(arena.used() < (64 << 10));
}

#[test]
fn read_rejects_symlinks_and_parent_traversal() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let dir = TempDir(std::env::temp_dir().join(format!("harness-chat-lib-src-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&dir.0);
    expect_ok(std::fs::create_dir_all(&dir.0));
    let real = dir.0.join("chat.jsonl");
    let row = br#"{"type":"user","sessionId":"s1","message":{"content":"hello"}}"#;
    expect_ok(std::fs::write(&real, row));

    #[cfg(unix)]
    {
        let link = dir.0.join("link.jsonl");
        expect_ok(std::os::unix::fs::symlink(&real, &link));
        let link_str = expect_ok(link.to_str().ok_or("non-utf8 path"));
        let link_src = Source { path: s(link_str), provider: Provider::Claude, modified_ms: 1, len: 0, harness_id: None };
        let err = expect_err(read(&link_src, H));
        assert!(matches!(err.why, SourceWhy::Open(Os::Errno(Errno::Loop))));
    }

    let real_str = expect_ok(real.to_str().ok_or("non-utf8 path"));
    let dir_str = expect_ok(dir.0.to_str().ok_or("non-utf8 path"));
    let traversal = text_in(H, |o| o.str(dir_str).str("/sub/../chat.jsonl"));
    let trav_src = Source { path: traversal, provider: Provider::Claude, modified_ms: 1, len: 0, harness_id: None };
    let err = expect_err(read(&trav_src, H));
    assert!(matches!(err.why, SourceWhy::Open(Os::Errno(Errno::Inval))));

    let ok_src = Source { path: s(real_str), provider: Provider::Claude, modified_ms: 1, len: 0, harness_id: None };
    let parsed = expect_ok(read(&ok_src, H));
    assert_eq!(parsed.session.chat_id.as_str(), "s1");
}
