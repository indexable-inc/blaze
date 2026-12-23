use super::*;
use bstd::test::{expect_err, expect_ok};
use blaze_own::DefaultIn;
use blaze_own::testing::{TestHeap, heap};
use blaze_sim::{Config, Tape};
use blaze_text::Shown;

use crate::source::Provider;

const H: TestHeap = TestHeap;

fn s(text: &str) -> String<TestHeap> {
    String::from_str_in(text, H)
}

fn memory() -> Index<TestHeap> {
    expect_ok(Index::from_connection(expect_ok(Connection::open_in_memory()), s("<simulated chat index>"), H))
}

#[test]
fn refused_search_page_needs_no_allocation_to_report() {
    let grant = blaze_own::testing::FailAt::never(H);
    let path = String::from_str_in("<simulated chat index>", &grant);
    let index = expect_ok(Index::from_connection(expect_ok(Connection::open_in_memory()), path, &grant));
    let next = grant.seen();
    grant.fail_at(next);
    let error = expect_err(index.search("", 1));
    assert!(matches!(error.why, IndexWhy::Allocation { error: AllocFailure::Refused { .. }, .. }));
    assert_eq!(grant.seen(), next + 1);
    assert!(expect_ok(index.search("", 1)).is_empty());
}

fn document(n: u64, title: &str, text: &str, updated: u64) -> (Source<TestHeap>, Parsed<TestHeap>) {
    let path = || text_in(H, |o| o.str("/sim/claude-").int(n).str(".jsonl"));
    let source = Source { path: path(), provider: Provider::Claude, modified_ms: updated, len: expect_ok(u64::try_from(text.len())), harness_id: None };
    let session = Session {
        key: text_in(H, |o| o.str("claude:chat-").int(n)),
        agent: s("claude"),
        chat_id: text_in(H, |o| o.str("chat-").int(n)),
        title: s(title),
        cwd: s("/sim/project"),
        model: s("claude-fable-5-2"),
        effort: s("high"),
        updated_ms: updated,
        path: path(),
        harness_id: None,
    };
    (source, Parsed { session, events: OwnedVec::new_in(H), text: s(text) })
}

/// The source number `n` of `/sim/claude-<n>.jsonl`.
fn number(source: &Source<TestHeap>) -> u64 {
    let stem = crate::source::file_stem(&source.path);
    let digits = expect_ok(stem.strip_prefix("claude-").ok_or(stem));
    expect_ok(digits.parse())
}

fn put(index: &mut Index<TestHeap>, n: u64, title: &str, text: &str, updated: u64) {
    let (source, parsed) = document(n, title, text, updated);
    expect_ok(index.replace(&source, &parsed, false));
}

fn keys(index: &Index<TestHeap>, query: &str) -> Scratch<'static, String<TestHeap>> {
    let mut out = Scratch::new(heap().alloc());
    for hit in expect_ok(index.search(query, 100)).iter() {
        out.push(s(&hit.session.key));
    }
    out
}

/// Whether `got` is exactly `want`, in order.
fn are(got: &[String<TestHeap>], want: &[&str]) -> bool {
    got.len() == want.len() && got.iter().zip(want).all(|(g, w)| g.as_str() == *w)
}

#[test]
fn exact_identity_and_titles_beat_title_tokens_and_body_bm25() -> Result<(), IndexError<TestHeap>> {
    let mut index = memory();
    put(&mut index, 1, "cache", "A short description", 1);
    put(&mut index, 2, "cache cleanup", "A short description", 2);
    put(&mut index, 3, "Investigate the cache", "A short description", 3);
    put(&mut index, 4, "Ordinary conversation", "cache cache cache cache cache", 4);
    assert!(are(keys(&index, "cache").as_slice(), &["claude:chat-1", "claude:chat-2", "claude:chat-3", "claude:chat-4"]));
    put(&mut index, 5, "Mentions an identity", "chat-1 chat-1 chat-1", 5);
    assert!(keys(&index, "chat-1").as_slice().first().is_some_and(|key| key.as_str() == "claude:chat-1"));
    assert!(are(keys(&index, "cache cleanup").as_slice(), &["claude:chat-2"]));
    assert!(keys(&index, "nevermentioned").as_slice().is_empty());
    assert!(keys(&index, "").as_slice().first().is_some_and(|key| key.as_str() == "claude:chat-5"));
    assert!(index.search("cache", 0)?.is_empty());
    let markdown = "## Rendered excerpt\n\nKeep **cache** entries and `code` intact.\n\n- Preserve paragraphs\n- Preserve lists";
    put(&mut index, 6, "Preview formatting", markdown, 6);
    for query in ["", "chat-6", "rendered"] {
        let hits = index.search(query, 100)?;
        let hit = hits.iter().find(|h| h.session.chat_id.as_str() == "chat-6");
        assert!(hit.is_some_and(|h| h.snippet.as_str() == markdown), "all query stages preserve the excerpt's Markdown structure");
    }
    Ok(())
}

#[test]
fn typed_fts_and_like_punctuation_are_text_not_operators() {
    let mut index = memory();
    put(&mut index, 1, "literal_%", "quoted words", 1);
    put(&mut index, 2, "literal wildcard", "other content", 2);
    assert!(keys(&index, "literal_%").as_slice().first().is_some_and(|key| key.as_str() == "claude:chat-1"));
    for q in ["\"", "*", "a:b", "cache OR other", "NOT", "(", "\"word\"*", "_\\%", "界面"] {
        assert!(index.search(q, 20).is_ok(), "typed input {q:?} is never parsed as an FTS expression");
    }
    let long: String<TestHeap> = text_in(H, |o| {
        for _ in 0..=MAX_QUERY_CHARS {
            o.char('a');
        }
        o
    });
    assert!(matches!(expect_err(index.search(&long, 1)).why, IndexWhy::QueryTooLong { most: MAX_QUERY_CHARS }));
}

#[test]
fn provider_renames_patch_search_without_reparsing_unchanged_transcripts() -> Result<(), IndexError<TestHeap>> {
    let mut index = memory();
    put(&mut index, 1, "Original title", "conversation body", 1);
    let mut metadata: Metadata<TestHeap> = HashMap::new_in(H);
    let mut renamed = crate::SessionMetadata::default_in(H);
    renamed.title.push_str("Renamed conversation");
    renamed.effort.push_str("max");
    renamed.updated_ms = 3;
    metadata.insert(s("claude:chat-1"), renamed);
    index.patch_metadata(&metadata)?;
    assert!(keys(&index, "Original").as_slice().is_empty());
    let result = index.search("Renamed", 1)?;
    assert!(result.first().is_some_and(|hit| hit.session.effort.as_str() == "max" && hit.session.updated_ms == 3));
    let original = || document(1, "Original title", "conversation body", 1);
    let mut reread = false;
    let changed = index.refresh_sources(&mut [original().0], |_| {
        reread = true;
        Ok(original().1)
    }, |_, _, _| {})?;
    assert!(!reread && changed == 0, "metadata changes must not reread unchanged transcript bytes");
    assert!(are(keys(&index, "Renamed").as_slice(), &["claude:chat-1"]));
    Ok(())
}

/// What an oracle saw that the invariant forbids: the source and what it did.
struct Broken {
    source: u64,
    what: &'static str,
}

impl Show for Broken {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("source ").int(self.source).str(": ").str(self.what);
    }
}

impl core::fmt::Display for Broken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// The invariant: one unreadable source is reported and loses its old searchable contents, while other source
/// updates commit and remain searchable. The schedule chooses which source fails; all IO is injected.
#[test]
fn a_failed_source_does_not_hide_other_chats_or_serve_stale_text() {
    blaze_sim::check(Config::cases(16), |tape| {
        let fail: u64 = tape.int_in(0..=2u64, "the failing source");
        failed_source(fail, Plant::None).map_err(blaze_sim::Broken::Oracle)
    });
}

fn title(prefix: &str, n: u64) -> String<TestHeap> {
    text_in(H, |o| o.str(prefix).int(n))
}

fn failed_source(fail: u64, plant: Plant) -> Result<(), Broken> {
    let mut index = memory();
    index.plant = plant;
    for n in 0..3 {
        put(&mut index, n, &title("oldtitle", n), &title("stale", n), 1);
    }
    let mut sources = Scratch::new(heap().alloc());
    for n in 0..3 {
        sources.push(document(n, &title("newtitle", n), &title("fresh", n), 2).0);
    }
    let error = expect_err(index.refresh_sources(
        sources.as_mut_slice(),
        |source| {
            let n = number(source);
            if n == fail {
                Err(SourceError { path: s(&source.path), why: SourceWhy::TooLarge { len: 2, most: 1 } })
            } else {
                Ok(document(n, &title("newtitle", n), &title("fresh", n), 2).1)
            }
        },
        |_, _, _| {},
    ));
    assert!(matches!(error.why, IndexWhy::SourcesFailed { count: 1 }));
    let failed = text_in(H, |o| o.str("/sim/claude-").int(fail).str(".jsonl"));
    assert!(matches!(index.diagnostics(), [diagnostic] if diagnostic.path == failed));
    for n in 0..3 {
        if !keys(&index, &title("stale", n)).as_slice().is_empty() {
            return Err(Broken { source: n, what: "kept its stale text" });
        }
        if keys(&index, &title("fresh", n)).as_slice().len() != usize::from(n != fail) {
            return Err(Broken { source: n, what: "hid a successful source or served a failed one" });
        }
    }
    Ok(())
}

#[test]
fn the_oracle_catches_a_failed_source_answered_from_stale_text() {
    assert!(failed_source(1, Plant::KeepFailed).is_err());
}

#[test]
fn harness_owns_a_conversation_when_an_external_copy_is_also_indexed() -> Result<(), IndexError<TestHeap>> {
    let mut index = memory();
    put(&mut index, 1, "External title", "same topic", 90);
    let (mut source, mut parsed) = document(1, "Harness title", "same topic", 80);
    source.path = s("/sim/objects/s7/chat");
    source.provider = Provider::Harness;
    source.harness_id = Some(7);
    parsed.session.path = s("/sim/objects/s7/chat");
    parsed.session.key = s("harness:s7");
    parsed.session.harness_id = Some(7);
    index.replace(&source, &parsed, false)?;
    assert!(are(keys(&index, "chat-1").as_slice(), &["harness:s7"]));
    assert!(are(keys(&index, "same topic").as_slice(), &["harness:s7"]));
    assert!(index.search("", 20)?.first().is_some_and(|hit| hit.session.harness_id == Some(7)));
    let external = || document(1, "External title", "same topic", 90);
    let mut reread = false;
    let changed = index.refresh_sources(&mut [external().0], |source| {
        assert!(source.provider == Provider::Claude);
        reread = true;
        Ok(external().1)
    }, |_, _, _| {})?;
    assert!(!reread && changed == 0, "the unchanged external source must not be reparsed");
    assert!(are(keys(&index, "chat-1").as_slice(), &["claude:chat-1"]), "removing the Harness source reveals the external copy");
    Ok(())
}

fn snapshot(index: &mut Index<TestHeap>) -> Scratch<'static, u8> {
    let image = expect_ok(index.db.serialize(rusqlite::MAIN_DB));
    let mut out = Scratch::new(heap().alloc());
    out.extend_from_slice(&image);
    out
}

fn restore(bytes: &[u8]) -> Index<TestHeap> {
    let mut db = expect_ok(Connection::open_in_memory());
    expect_ok(db.deserialize_read_exact(rusqlite::MAIN_DB, bytes, bytes.len(), false));
    expect_ok(Index::from_connection(db, s("<restored simulated chat index>"), H))
}

/// The invariant: a committed source replacement is visible exactly once, a failed transaction changes nothing,
/// disappeared sources leave no matches, and restoring a committed SQLite image returns exactly the same sessions
/// and rankings as a fresh index of the source snapshot. SQLite's transaction/serialization boundary is trusted;
/// this simulation tests our replacement/deletion decisions without filesystem, sleeps or an OS process.
#[test]
fn incremental_refresh_and_reopen_equal_a_fresh_index() {
    blaze_sim::check(Config::cases(32), |tape| simulate(tape, false).map_err(blaze_sim::Broken::Oracle));
}

/// One chat the source snapshot holds: its title, text and update time.
struct Expected {
    title: String<TestHeap>,
    text: String<TestHeap>,
    updated: u64,
}

fn simulate(tape: &Tape, keep_removed_source: bool) -> Result<(), Broken> {
    let mut index = memory();
    // Indexed by chat number; the oracle walks it in number order, never by hash order.
    let mut expected: [Option<Expected>; 7] = Default::default();
    for revision in 1..=40u64 {
        // The schedule is the tape's, independent of wall time, SQL rowids and hash iteration order: which of seven
        // chats changes, and whether it is removed (one revision in five) rather than written.
        let n = tape.below(7, "which chat");
        let slot = expect_ok(expected.get_mut(expect_ok(usize::try_from(n))).ok_or(n));
        if tape.one_in(5, "the chat is removed") {
            *slot = None;
        } else {
            let text = text_in(H, |o| o.str("needle").int(n).str(" revision ").int(revision));
            *slot = Some(Expected { title: title("topic ", n), text, updated: revision });
        }
        let mut sources = Scratch::new(heap().alloc());
        for (n, e) in expected.iter().enumerate() {
            if let Some(e) = e {
                sources.push(document(expect_ok(u64::try_from(n)), &e.title, &e.text, e.updated).0);
            }
        }
        index.plant = if keep_removed_source { Plant::KeepRemoved } else { Plant::None };
        let _changed = expect_ok(index.refresh_sources(
            sources.as_mut_slice(),
            |s| {
                let n = number(s);
                let e = expect_ok(expected.get(expect_ok(usize::try_from(n))).and_then(Option::as_ref).ok_or(n));
                Ok(document(n, &e.title, &e.text, e.updated).1)
            },
            |_, _, _| {},
        ));
        // Inject a failed write after FTS and metadata changed but before commit. Drop must roll back both.
        let before = keys(&index, "");
        let (s, p) = document(99, "uncommitted", "notvisible", revision);
        assert!(matches!(expect_err(index.replace(&s, &p, true)).why, IndexWhy::Injected { .. }));
        assert!(keys(&index, "").as_slice() == before.as_slice());
        assert!(keys(&index, "notvisible").as_slice().is_empty());
        let bytes = snapshot(&mut index);
        index = restore(bytes.as_slice());
        let mut fresh = memory();
        for (n, e) in expected.iter().enumerate() {
            if let Some(e) = e {
                let (s, p) = document(expect_ok(u64::try_from(n)), &e.title, &e.text, e.updated);
                expect_ok(fresh.replace(&s, &p, false));
            }
        }
        for query in ["", "topic", "needle0", "needle1", "chat-1"] {
            let actual = expect_ok(index.search(query, 100));
            let reference = expect_ok(fresh.search(query, 100));
            let same = actual.len() == reference.len() && actual.iter().zip(reference.iter()).all(|(a, r)| a.session == r.session);
            if !same {
                return Err(Broken { source: revision, what: "the index disagrees with a fresh index of the source snapshot" });
            }
        }
    }
    Ok(())
}

#[test]
fn the_oracle_catches_a_removed_source_kept_in_the_index() {
    assert!(simulate(&Tape::seeded(0x1234_5678_9abc_def0), true).is_err());
}

#[test]
fn another_schema_and_corrupt_metadata_are_refused_by_name() {
    let db = expect_ok(Connection::open_in_memory());
    expect_ok(db.execute_batch("PRAGMA user_version=9; PRAGMA application_id=1212369969;"));
    let error = expect_err(Index::from_connection(db, s("old-chat-index.sqlite"), H));
    assert!(error.index.as_str() == "old-chat-index.sqlite");
    assert!(matches!(error.why, IndexWhy::Schema { app: APP_ID, version: 9 }));
    let mut index = memory();
    put(&mut index, 1, "title", "body", 1);
    assert_eq!(expect_ok(index.db.execute("UPDATE documents SET session=?1", [b"not cbor".as_slice()])), 1);
    let error = expect_err(index.search("", 20));
    assert!(error.index.as_str() == "<simulated chat index>");
    assert!(matches!(error.why, IndexWhy::Record { .. }));
}

#[test]
fn open_refuses_symlink_and_parent_traversal() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let dir = TempDir(std::env::temp_dir().join(format!("harness-chat-lib-idx-{}", std::process::id())));
    let _ = std::fs::remove_dir_all(&dir.0);
    expect_ok(std::fs::create_dir_all(&dir.0));
    #[cfg(unix)]
    {
        let target = dir.0.join("target.sqlite");
        let link = dir.0.join("link.sqlite");
        expect_ok(std::fs::write(&target, b"placeholder"));
        expect_ok(std::os::unix::fs::symlink(&target, &link));

        let link_str = expect_ok(link.to_str().ok_or("non-utf8 path"));
        let err = expect_err(Index::open(link_str, H));
        assert!(matches!(err.why, IndexWhy::Stat(Os::Errno(Errno::Loop))));
    }

    let dir_str = expect_ok(dir.0.to_str().ok_or("non-utf8 path"));
    let traversal = text_in(H, |o| o.str(dir_str).str("/sub/../chat.sqlite"));
    let err = expect_err(Index::open(traversal.as_str(), H));
    assert!(matches!(err.why, IndexWhy::Stat(Os::Errno(Errno::Inval))));
}
