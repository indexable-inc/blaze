//! The local chat search index. One worker owns the connection; a source replacement and its FTS postings commit
//! together. Refresh commits one source at a time, keeping memory bounded and recent results available while the
//! first scan continues. Source discovery/parsing is the driver's IO; `refresh_sources` also takes injected sources
//! and a reader, so the same index decisions run without files or a clock in the seeded tests.
//!
//! Driver over SQLite (rusqlite: FTS5, triggers, `bm25`/`snippet`, pragmas, transactions; blaze-sqlite has none of
//! these yet, the crate's report lists them) and, in [`Index::open`], std's file system.
use core::alloc::Allocator;
use core::num::TryFromIntError;
use core::time::Duration;

use blaze_hash::{HashMap, HashSet};
use blaze_own::{AllocFailure, DropWith, Erased, String, cap, replace_linear};
use blaze_sys::Errno;
use blaze_text::{Put, PutDisplay, Show, Writes, text_in};
use harness_proto::OwnedVec;
use rusqlite::{Connection, OptionalExtension, params};

use crate::metadata::{Metadata, MetadataError, Sql, text_at};
use crate::source::{Os, ParseWhy, SourceError, SourceWhy};
use crate::{Parsed, Roots, Scratch, Session, Source};

const SCHEMA: i64 = 1;
const APP_ID: i64 = 0x4843_4c31;
const MAX_HITS: usize = 200;
const MAX_QUERY_CHARS: usize = 512;
const PROGRESS_EVERY: usize = 16;
const SNIPPET_CHARS: usize = 1600;

// The winning source for a provider conversation is Harness's own chat, then the most recently changed source;
// path breaks ties deterministically. A source without a provider chat id has its own key as its identity.
const VISIBLE: &str = "NOT EXISTS (
    SELECT 1 FROM documents other WHERE other.identity = d.identity AND (
        other.harness > d.harness OR (other.harness = d.harness AND (
            other.updated_ms > d.updated_ms OR (other.updated_ms = d.updated_ms AND other.path < d.path)
        ))
    )
)";

/// A ranked match. The transcript is read only when this result is opened.
pub struct Hit<A: Allocator> {
    pub session: Session<A>,
    pub snippet: String<A>,
}

/// One source the last refresh could not read: its path and why. Its old contents are no longer searchable.
pub struct Failed<A: Allocator> {
    pub path: String<A>,
    pub error: SourceError<A>,
}

impl<A: Allocator> Show for Failed<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(&self.path).str(": ").show(&self.error);
    }
}

/// SQLite's atomic transactions are the persistence boundary; no custom journal or recovery format is added.
/// The schema and parser generation are explicit, so another layout is refused instead of read as an empty cache.
pub struct Index<A: Allocator> {
    db: Connection,
    path: String<A>,
    diagnostics: cap::Vec<Failed<A>>,
    alloc: A,
    #[cfg(test)]
    plant: Plant,
}

impl<A: Allocator> Drop for Index<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.diagnostics, cap::Vec::new()).drop_with(erased.handle());
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Plant {
    #[default]
    None,
    KeepFailed,
    KeepRemoved,
}

/// What the index was doing when SQLite refused, with the source it was about.
pub enum Doing<A: Allocator> {
    Open,
    Stamps,
    Search,
    Read,
    PatchMetadata { source: String<A> },
    Replace { source: String<A> },
    Delete { source: String<A> },
    RemoveDisappeared,
}

/// An index that cannot be opened, refreshed, searched or read: the index's path, and why.
pub struct IndexError<A: Allocator> {
    /// Empty on allocation refusal, when copying the index path could itself fail.
    pub index: String<A>,
    pub why: IndexWhy<A>,
}

pub enum IndexWhy<A: Allocator> {
    Allocation { doing: &'static str, error: AllocFailure },
    /// The file exists and is empty: a lost index is not taken for a fresh one.
    Empty,
    Stat(Os),
    CreateDir { dir: String<A>, os: Os },
    Create(Os),
    Sql { doing: Doing<A>, error: Sql },
    /// No Harness schema version, but tables already there.
    Foreign { objects: i64 },
    /// Another application or schema.
    Schema { app: i64, version: i64 },
    /// A stored integer of `source` that is negative.
    Negative { source: String<A>, what: &'static str, value: i64, cause: TryFromIntError },
    /// An integer of `source` past SQLite's.
    PastSqlite { source: String<A>, what: &'static str, value: u64, cause: TryFromIntError },
    /// A stored session record that is no session: the source (or the search) it was read for.
    Record { of: String<A>, error: harness_proto::cbor::Error<A> },
    /// The parser described `source` under another path.
    ParserPath { source: String<A>, parsed: String<A> },
    /// The simulation's failure before commit.
    Injected { source: String<A> },
    QueryTooLong { most: usize },
    NoConversation { key: String<A> },
    /// The source now reads as another conversation.
    ChangedIdentity { path: String<A>, was: String<A>, now: String<A> },
    /// This many sources failed ([`Index::diagnostics`] names each); the rest are indexed.
    SourcesFailed { count: usize },
    Discover(SourceError<A>),
    Metadata(MetadataError<A>),
    Source(SourceError<A>),
}

impl<A: Allocator> Show for Doing<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Doing::Open => {}
            Doing::Stamps => _ = out.str(" reading source stamps"),
            Doing::Search => _ = out.str(" searching"),
            Doing::Read => _ = out.str(" reading a conversation"),
            Doing::PatchMetadata { source } => _ = out.str(" updating metadata for ").str(source),
            Doing::Replace { source } => _ = out.str(" replacing ").str(source),
            Doing::Delete { source } => _ = out.str(" removing failed source ").str(source),
            Doing::RemoveDisappeared => _ = out.str(" removing disappeared sources"),
        }
    }
}

impl<A: Allocator> Show for IndexError<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let index = self.index.as_str();
        match &self.why {
            IndexWhy::Allocation { doing, error } => _ = out.str("chat index ").str(doing).str(": ").put_display(error),
            IndexWhy::Empty => {
                _ = out.str("chat index ").str(index).str(" already exists but is empty; refusing to treat a lost index as a fresh one");
            }
            IndexWhy::Stat(os) => _ = out.str("chat index ").str(index).str(": ").show(os),
            IndexWhy::CreateDir { dir, os } => _ = out.str("chat index directory ").str(dir).str(": ").show(os),
            IndexWhy::Create(os) => _ = out.str("creating private chat index ").str(index).str(": ").show(os),
            IndexWhy::Sql { doing, error } => _ = out.str("chat index ").str(index).show(doing).str(": ").show(error),
            IndexWhy::Foreign { objects } => {
                _ = out.str("chat index ").str(index).str(" has no Harness schema version but already contains ").int(*objects).str(" objects");
            }
            IndexWhy::Schema { app, version } => {
                _ = out
                    .str("chat index ")
                    .str(index)
                    .str(" uses application 0x")
                    .hex(*app)
                    .str(", schema ")
                    .int(*version)
                    .str("; this Harness reads application 0x")
                    .hex(APP_ID)
                    .str(", schema ")
                    .int(SCHEMA);
            }
            IndexWhy::Negative { source, what, value, .. } => {
                _ = out.str("chat index ").str(index).str(": source ").str(source).str(": stored ").str(what).byte(b' ').int(*value).str(" is negative");
            }
            IndexWhy::PastSqlite { source, what, value, .. } => {
                _ = out.str("chat index source ").str(source).str(": ").str(what).byte(b' ').int(*value).str(" exceeds SQLite's integer range");
            }
            IndexWhy::Record { of, error } => {
                _ = out.str("chat index ").str(index).str(" ").str(of).str(": session record: ").show(error);
            }
            IndexWhy::ParserPath { source, parsed } => {
                _ = out.str("chat index source ").str(source).str(": parser returned different path ").str(parsed);
            }
            IndexWhy::Injected { source } => {
                _ = out.str("chat index ").str(index).str(" replacing ").str(source).str(": injected transaction failure before commit");
            }
            IndexWhy::QueryTooLong { most } => _ = out.str("chat search query exceeds ").int(*most).str(" characters"),
            IndexWhy::NoConversation { key } => {
                _ = out.str("chat index ").str(index).str(" has no conversation ").debug(key.as_str()).str("; refresh the chat list");
            }
            IndexWhy::ChangedIdentity { path, was, now } => {
                _ = out
                    .str("chat source ")
                    .str(path)
                    .str(" changed identity from ")
                    .debug(was.as_str())
                    .str(" to ")
                    .debug(now.as_str())
                    .str("; refresh the chat list");
            }
            IndexWhy::SourcesFailed { count } => {
                _ = out
                    .str("chat index ")
                    .str(index)
                    .str(": ")
                    .int(*count)
                    .str(" transcript source(s) failed; their stale entries were removed; other conversations are indexed");
            }
            IndexWhy::Discover(e) | IndexWhy::Source(e) => _ = out.show(e),
            IndexWhy::Metadata(e) => _ = out.show(e),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl<A: Allocator> core::fmt::Display for IndexError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` in tests: the same text.
impl<A: Allocator> core::fmt::Debug for IndexError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl<A: Allocator> core::error::Error for IndexError<A> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let IndexWhy::Allocation { error, .. } = &self.why {
            return Some(error);
        }
        if let IndexWhy::Discover(error) | IndexWhy::Source(error) = &self.why {
            return core::error::Error::source(error);
        }
        if let IndexWhy::Negative { cause, .. } | IndexWhy::PastSqlite { cause, .. } = &self.why {
            return Some(cause);
        }
        None
    }
}

/// The error for the index at `index`.
fn fail<A: Allocator + Copy>(index: &String<A>, why: IndexWhy<A>) -> IndexError<A> {
    let alloc = *index.allocator();
    let index = if matches!(
        &why,
        IndexWhy::Allocation { .. }
            | IndexWhy::Discover(SourceError { why: SourceWhy::Catalogue(_), .. })
            | IndexWhy::Source(SourceError { why: SourceWhy::Parse { why: ParseWhy::Events(_), .. }, .. })
    ) {
        String::new_in(alloc)
    } else {
        String::from_str_in(index, alloc)
    };
    IndexError { index, why }
}

/// SQLite's refusal while `doing`.
fn sql<A: Allocator + Copy>(index: &String<A>, doing: Doing<A>, error: impl Into<Sql>) -> IndexError<A> {
    fail(index, IndexWhy::Sql { doing, error: error.into() })
}

impl<A: Allocator + Copy> Index<A> {
    /// Open the index at `path`. A corrupt or differently versioned index is an error naming that file.
    ///
    /// # Errors
    /// The file cannot be made or opened, or holds another application's or schema's tables.
    pub fn open(path: &str, alloc: A) -> Result<Self, IndexError<A>> {
        let index = String::from_str_in(path, alloc);
        if path != ":memory:" && crate::source::has_parent_dir(std::path::Path::new(path)) {
            return Err(fail(&index, IndexWhy::Stat(Os::Errno(Errno::Inval))));
        }
        let exists = if path == ":memory:" {
            false
        } else {
            match std::fs::symlink_metadata(path) {
                Ok(m) if m.file_type().is_symlink() => return Err(fail(&index, IndexWhy::Stat(Os::Errno(Errno::Loop)))),
                Ok(m) if !m.is_file() => {
                    let err = if m.is_dir() { Errno::IsDir } else { Errno::Inval };
                    return Err(fail(&index, IndexWhy::Stat(Os::Errno(err))));
                }
                Ok(m) if m.len() == 0 => return Err(fail(&index, IndexWhy::Empty)),
                Ok(_) => true,
                Err(e) if Os::of(&e).not_found() => false,
                Err(e) => return Err(fail(&index, IndexWhy::Stat(Os::of(&e)))),
            }
        };
        if let Some(parent) = crate::source::parent(path).filter(|p| !p.is_empty()) {
            std::fs::create_dir_all(parent)
                .map_err(|e| fail(&index, IndexWhy::CreateDir { dir: String::from_str_in(parent, alloc), os: Os::of(&e) }))?;
        }
        if !exists && path != ":memory:" {
            let mut file = std::fs::OpenOptions::new();
            file.read(true).write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                file.mode(0o600);
            }
            file.open(path).map_err(|e| fail(&index, IndexWhy::Create(Os::of(&e))))?;
        }
        let mut flags = rusqlite::OpenFlags::SQLITE_OPEN_READ_WRITE
            | rusqlite::OpenFlags::SQLITE_OPEN_CREATE
            | rusqlite::OpenFlags::SQLITE_OPEN_NO_MUTEX;
        if path != ":memory:" {
            flags |= rusqlite::OpenFlags::SQLITE_OPEN_NOFOLLOW;
        }
        let db = Connection::open_with_flags(path, flags).map_err(|e| sql(&index, Doing::Open, e))?;
        Self::from_connection(db, index, alloc)
    }

    fn from_connection(mut db: Connection, path: String<A>, alloc: A) -> Result<Self, IndexError<A>> {
        let error = |e: rusqlite::Error| sql(&path, Doing::Open, e);
        // A second writer is reported immediately. Waiting and retrying an index write would stall its search worker.
        db.busy_timeout(Duration::ZERO).map_err(error)?;
        db.execute_batch("PRAGMA mmap_size = 0; PRAGMA foreign_keys = ON; PRAGMA case_sensitive_like = ON;").map_err(error)?;
        let version: i64 = db.pragma_query_value(None, "user_version", |r| r.get(0)).map_err(error)?;
        let app: i64 = db.pragma_query_value(None, "application_id", |r| r.get(0)).map_err(error)?;
        if version == 0 && app == 0 {
            let tables: i64 =
                db.query_row("SELECT count(*) FROM sqlite_schema WHERE name NOT LIKE 'sqlite_%'", [], |r| r.get(0)).map_err(error)?;
            if tables != 0 {
                return Err(fail(&path, IndexWhy::Foreign { objects: tables }));
            }
            let tx = db.transaction().map_err(error)?;
            tx.execute_batch(
                "CREATE TABLE documents (
                    rowid INTEGER PRIMARY KEY,
                    path TEXT NOT NULL UNIQUE,
                    source_agent TEXT NOT NULL,
                    modified_ms INTEGER NOT NULL,
                    len INTEGER NOT NULL,
                    session_key TEXT NOT NULL,
                    key_fold TEXT NOT NULL,
                    chat_id TEXT NOT NULL,
                    id_fold TEXT NOT NULL,
                    title TEXT NOT NULL,
                    title_fold TEXT NOT NULL,
                    identity TEXT NOT NULL,
                    updated_ms INTEGER NOT NULL,
                    harness INTEGER NOT NULL,
                    session BLOB NOT NULL,
                    body TEXT NOT NULL
                );
                CREATE INDEX documents_key ON documents(key_fold);
                CREATE INDEX documents_session ON documents(session_key);
                CREATE INDEX documents_id ON documents(id_fold);
                CREATE INDEX documents_title ON documents(title_fold);
                CREATE INDEX documents_identity ON documents(identity, harness, updated_ms, path);
                CREATE INDEX documents_recent ON documents(updated_ms DESC, session_key);
                CREATE VIRTUAL TABLE documents_fts USING fts5(
                    title, chat_id, body, content='documents', content_rowid='rowid',
                    tokenize='unicode61 remove_diacritics 2'
                );
                CREATE TRIGGER documents_insert AFTER INSERT ON documents BEGIN
                    INSERT INTO documents_fts(rowid,title,chat_id,body) VALUES(new.rowid,new.title,new.chat_id,new.body);
                END;
                CREATE TRIGGER documents_delete AFTER DELETE ON documents BEGIN
                    INSERT INTO documents_fts(documents_fts,rowid,title,chat_id,body)
                        VALUES('delete',old.rowid,old.title,old.chat_id,old.body);
                END;
                CREATE TRIGGER documents_update AFTER UPDATE OF title,chat_id,body ON documents BEGIN
                    INSERT INTO documents_fts(documents_fts,rowid,title,chat_id,body)
                        VALUES('delete',old.rowid,old.title,old.chat_id,old.body);
                    INSERT INTO documents_fts(rowid,title,chat_id,body) VALUES(new.rowid,new.title,new.chat_id,new.body);
                END;
                PRAGMA application_id = 1212369969;
                PRAGMA user_version = 1;",
            )
            .map_err(error)?;
            tx.commit().map_err(error)?;
        } else if version != SCHEMA || app != APP_ID {
            return Err(fail(&path, IndexWhy::Schema { app, version }));
        }
        db.execute_batch("PRAGMA journal_mode = WAL; PRAGMA synchronous = FULL;").map_err(error)?;
        // Prepare the actual reader now, so a damaged/missing table fails at open, not as an empty search.
        db.prepare("SELECT session FROM documents LIMIT 0").map_err(error)?;
        Ok(Self {
            db,
            path,
            diagnostics: cap::Vec::new(),
            alloc,
            #[cfg(test)]
            plant: Plant::None,
        })
    }

    fn s(&self, text: &str) -> String<A> {
        String::from_str_in(text, self.alloc)
    }

    /// Refresh changed sources, preserving successfully committed sources if a later one cannot be read.
    ///
    /// # Errors
    /// As [`Index::refresh_with_progress`].
    pub fn refresh(&mut self, roots: &Roots<A>) -> Result<usize, IndexError<A>> {
        self.refresh_with_progress(roots, |_, _, _| {})
    }

    /// Refresh newest sources first. The callback runs initially, every sixteen sources and at completion; it can
    /// query the committed index to answer UI requests without waiting for the whole corpus to finish.
    ///
    /// # Errors
    /// Discovery or the providers' metadata failing, SQLite refusing, or any source failing to read
    /// ([`IndexWhy::SourcesFailed`]; the others are indexed, and [`Index::diagnostics`] names each failure).
    pub fn refresh_with_progress(&mut self, roots: &Roots<A>, progress: impl FnMut(&Self, usize, usize)) -> Result<usize, IndexError<A>> {
        self.diagnostics.clear();
        let alloc = self.alloc;
        let mut sources = crate::discover(roots, alloc).map_err(|e| fail(&self.path, IndexWhy::Discover(e)))?;
        let metadata = crate::metadata(roots, alloc).map_err(|e| fail(&self.path, IndexWhy::Metadata(e)))?;
        self.patch_metadata(&metadata)?;
        self.refresh_sources(
            sources.as_mut_slice(),
            |source| {
                let mut parsed = crate::read(source, alloc)?;
                crate::apply_metadata(&mut parsed.session, &metadata);
                Ok(parsed)
            },
            progress,
        )
    }

    // A rename/model change in a provider's metadata store does not mean its unchanged multi-megabyte transcript
    // needs parsing again. Patch only affected descriptors, letting the title trigger update FTS when necessary.
    fn patch_metadata(&mut self, metadata: &Metadata<A>) -> Result<(), IndexError<A>> {
        let alloc = self.alloc;
        let mut patched: HashSet<String<A>, A> = HashSet::new_in(alloc); // descriptors matched by both their key and provider identity
        let erased = Erased::new(alloc);
        let mut keys = Scratch::new(erased.handle());
        with alloc = erased.handle() { keys.values.extend_from_iter(metadata.keys().map(|key| key.as_str())) }
        keys.as_mut_slice().sort_unstable();
        for &key in keys.as_slice() {
            let mut rows = Scratch::new(erased.handle());
            {
                let doing = || Doing::PatchMetadata { source: self.s(key) };
                let mut query = self
                    .db
                    .prepare("SELECT path,session FROM documents WHERE session_key=?1 OR identity=?1 ORDER BY path")
                    .map_err(|e| sql(&self.path, doing(), e))?;
                let mut found = query.query([key]).map_err(|e| sql(&self.path, doing(), e))?;
                while let Some(r) = found.next().map_err(|e| sql(&self.path, doing(), e))? {
                    let path = text_at(r, 0).map_err(|e| sql(&self.path, doing(), e))?;
                    let bytes = r.get_ref(1).and_then(|v| v.as_blob().map_err(rusqlite::Error::from)).map_err(|e| sql(&self.path, doing(), e))?;
                    let mut held = Scratch::new(erased.handle());
                    held.extend_from_slice(bytes);
                    rows.push((self.s(path), held));
                }
            }
            for (path, bytes) in rows.as_slice() {
                if patched.contains(path.as_str()) {
                    continue;
                }
                patched.insert(self.s(path));
                let record = |error| fail(&self.path, IndexWhy::Record { of: text_in(alloc, |o| o.str("source ").str(path)), error });
                let old: Session<A> = harness_proto::cbor::decode(bytes.as_slice(), alloc).map_err(record)?;
                // A second decode is the copy that changes: one allocation pass either way, and no `Clone`.
                let mut session: Session<A> = harness_proto::cbor::decode(bytes.as_slice(), alloc).map_err(record)?;
                crate::apply_metadata(&mut session, metadata);
                if old == session {
                    continue;
                }
                let updated = sql_u64(&self.path, session.updated_ms, "chat update time", path)?;
                let payload = harness_proto::cbor::encode(&session, alloc);
                let doing = || Doing::PatchMetadata { source: String::from_str_in(path, alloc) };
                let index = &self.path;
                let tx = self.db.transaction().map_err(|e| sql(index, doing(), e))?;
                if old.title != session.title {
                    let fold = fold_in(&session.title, alloc);
                    tx.execute(
                        "UPDATE documents SET session=?1,updated_ms=?2,title=?3,title_fold=?4 WHERE path=?5",
                        params![payload.as_slice(), updated, session.title.as_str(), fold.as_str(), path.as_str()],
                    )
                    .map_err(|e| sql(index, doing(), e))?;
                } else {
                    tx.execute("UPDATE documents SET session=?1,updated_ms=?2 WHERE path=?3", params![payload.as_slice(), updated, path.as_str()])
                        .map_err(|e| sql(index, doing(), e))?;
                }
                tx.commit().map_err(|e| sql(index, doing(), e))?;
            }
        }
        Ok(())
    }

    fn refresh_sources(
        &mut self,
        sources: &mut [Source<A>],
        mut read: impl FnMut(&Source<A>) -> Result<Parsed<A>, SourceError<A>>,
        mut progress: impl FnMut(&Self, usize, usize),
    ) -> Result<usize, IndexError<A>> {
        self.diagnostics.clear();
        let erased = Erased::new(self.alloc);
        sources.sort_by(|a, b| b.modified_ms.cmp(&a.modified_ms).then_with(|| a.path.as_str().cmp(b.path.as_str())));
        let mut old = self.stamps()?;
        let total = sources.len();
        let mut changed = 0;
        progress(self, 0, total);
        for (at, source) in sources.iter().enumerate() {
            let key = source.path.as_str();
            let same = old.remove(key).is_some_and(|(agent, modified, len)| {
                agent.as_str() == source.provider.name() && modified == source.modified_ms && len == source.len
            });
            if !same {
                match read(source) {
                    Ok(parsed) => {
                        self.replace(source, &parsed, false)?;
                        changed += 1;
                    }
                    Err(error) => {
                        // This source is explicitly failed, not answered from an older indexed copy. Other sources
                        // continue, and the UI can report every named failure alongside successful results.
                        let refused = |error| fail(&self.path, IndexWhy::Allocation { doing: "recording source failure", error });
                        let path = String::try_from_str_in(key, self.alloc).map_err(refused)?;
                        let reserved = with alloc = erased.handle() { self.diagnostics.try_reserve(1) };
                        reserved.map_err(refused)?;
                        if !self.keep_failed() {
                            self.db
                                .execute("DELETE FROM documents WHERE path=?1", [key])
                                .map_err(|e| sql(&self.path, Doing::Delete { source: self.s(key) }, e))?;
                        }
                        with alloc = erased.handle() { self.diagnostics.push(Failed { path, error }) }
                    }
                }
            }
            let done = at + 1;
            if done % PROGRESS_EVERY == 0 || done == total {
                progress(self, done, total);
            }
        }
        if !old.is_empty() && !self.keep_removed() {
            let index = &self.path;
            let mut paths = Scratch::new(erased.handle());
            with alloc = erased.handle() { paths.values.extend_from_iter(old.keys().map(|path| path.as_str())) }
            paths.as_mut_slice().sort_unstable();
            let tx = self.db.transaction().map_err(|e| sql(index, Doing::RemoveDisappeared, e))?;
            for &path in paths.as_slice() {
                tx.execute("DELETE FROM documents WHERE path=?1", [path])
                    .map_err(|e| sql(index, Doing::Delete { source: String::from_str_in(path, self.alloc) }, e))?;
            }
            tx.commit().map_err(|e| sql(index, Doing::RemoveDisappeared, e))?;
            progress(self, total, total);
        }
        if self.diagnostics.is_empty() {
            Ok(changed)
        } else {
            Err(fail(&self.path, IndexWhy::SourcesFailed { count: self.diagnostics.len() }))
        }
    }

    /// Named per-source failures from the last refresh. Search results exclude these sources' previous contents.
    #[must_use]
    pub fn diagnostics(&self) -> &[Failed<A>] {
        &self.diagnostics
    }

    fn keep_failed(&self) -> bool {
        #[cfg(test)]
        {
            self.plant == Plant::KeepFailed
        }
        #[cfg(not(test))]
        {
            false
        }
    }

    fn keep_removed(&self) -> bool {
        #[cfg(test)]
        {
            self.plant == Plant::KeepRemoved
        }
        #[cfg(not(test))]
        {
            false
        }
    }

    /// Each indexed source's path, with the agent, modification time and length it was indexed at.
    fn stamps(&self) -> Result<HashMap<String<A>, (String<A>, u64, u64), A>, IndexError<A>> {
        let error = |e: Sql| fail(&self.path, IndexWhy::Sql { doing: Doing::Stamps, error: e });
        let mut q = self.db.prepare("SELECT path,source_agent,modified_ms,len FROM documents").map_err(|e| error(e.into()))?;
        let mut rows = q.query([]).map_err(|e| error(e.into()))?;
        let mut stamps = HashMap::new_in(self.alloc); // one metadata stamp per source in this refresh
        while let Some(r) = rows.next().map_err(|e| error(e.into()))? {
            let path = text_at(r, 0).map_err(error)?;
            let agent = text_at(r, 1).map_err(error)?;
            let modified: i64 = r.get(2).map_err(|e| error(e.into()))?;
            let len: i64 = r.get(3).map_err(|e| error(e.into()))?;
            let unsigned = |what, value: i64| {
                u64::try_from(value).map_err(|cause| fail(&self.path, IndexWhy::Negative { source: self.s(path), what, value, cause }))
            };
            let modified = unsigned("modification time", modified)?;
            let len = unsigned("length", len)?;
            stamps.insert(self.s(path), (self.s(agent), modified, len));
        }
        Ok(stamps)
    }

    // `fail_before_commit` is used only by the simulation to inject a failed transaction after all its writes.
    fn replace(&mut self, source: &Source<A>, parsed: &Parsed<A>, fail_before_commit: bool) -> Result<(), IndexError<A>> {
        let alloc = self.alloc;
        let s = &parsed.session;
        let path = source.path.as_str();
        if s.path != source.path {
            return Err(fail(&self.path, IndexWhy::ParserPath { source: self.s(path), parsed: self.s(&s.path) }));
        }
        let modified = sql_u64(&self.path, source.modified_ms, "source modification time", path)?;
        let len = sql_u64(&self.path, source.len, "source length", path)?;
        let updated = sql_u64(&self.path, s.updated_ms, "chat update time", path)?;
        let identity = if s.chat_id.is_empty() { self.s(&s.key) } else { text_in(alloc, |o| o.str(&s.agent).byte(b':').str(&s.chat_id)) };
        let payload = harness_proto::cbor::encode(s, alloc);
        let (key_fold, id_fold, title_fold) = (fold_in(&s.key, alloc), fold_in(&s.chat_id, alloc), fold_in(&s.title, alloc));
        let index = &self.path;
        let doing = || Doing::Replace { source: String::from_str_in(path, alloc) };
        let tx = self.db.transaction().map_err(|e| sql(index, doing(), e))?;
        tx.execute(
            "INSERT INTO documents(path,source_agent,modified_ms,len,session_key,key_fold,chat_id,id_fold,title,title_fold,
                identity,updated_ms,harness,session,body) VALUES(?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12,?13,?14,?15)
             ON CONFLICT(path) DO UPDATE SET source_agent=excluded.source_agent,modified_ms=excluded.modified_ms,
                len=excluded.len,session_key=excluded.session_key,key_fold=excluded.key_fold,chat_id=excluded.chat_id,
                id_fold=excluded.id_fold,title=excluded.title,title_fold=excluded.title_fold,identity=excluded.identity,
                updated_ms=excluded.updated_ms,harness=excluded.harness,session=excluded.session,body=excluded.body",
            params![
                path,
                source.provider.name(),
                modified,
                len,
                s.key.as_str(),
                key_fold.as_str(),
                s.chat_id.as_str(),
                id_fold.as_str(),
                s.title.as_str(),
                title_fold.as_str(),
                identity.as_str(),
                updated,
                i64::from(s.harness_id.is_some()),
                payload.as_slice(),
                parsed.text.as_str()
            ],
        )
        .map_err(|e| sql(index, doing(), e))?;
        if fail_before_commit {
            return Err(fail(index, IndexWhy::Injected { source: String::from_str_in(path, alloc) }));
        }
        tx.commit().map_err(|e| sql(index, doing(), e))
    }

    /// Exact id/title, then id/title prefix, title token matches, then weighted BM25 over the conversation.
    /// Typed punctuation is treated as text, never as an FTS expression or SQL.
    ///
    /// # Errors
    /// A query past its length limit, SQLite refusing, a result page that cannot grow, or an invalid session.
    pub fn search(&self, query: &str, limit: usize) -> Result<OwnedVec<Hit<A>, A>, IndexError<A>> {
        let alloc = self.alloc;
        if limit == 0 {
            return Ok(OwnedVec::new_in(alloc));
        }
        if query.chars().count() > MAX_QUERY_CHARS {
            return Err(fail(&self.path, IndexWhy::QueryTooLong { most: MAX_QUERY_CHARS }));
        }
        let limit = limit.min(MAX_HITS);
        let sql_limit = i64::try_from(limit).unwrap_or(i64::MAX);
        let mut out = OwnedVec::try_with_capacity_in(limit, alloc)
            .map_err(|error| fail(&self.path, IndexWhy::Allocation { doing: "reserving search results", error }))?;
        let query = fold_in(query.trim(), alloc);
        let mut seen: HashSet<String<A>, A> = HashSet::new_in(alloc); // one page's keys, preserving SQL rank across stages
        let error = |e: Sql| fail(&self.path, IndexWhy::Sql { doing: Doing::Search, error: e });
        if query.is_empty() {
            let text = text_in(alloc, |o| {
                o.str("SELECT d.session, substr(d.body,1,1600) FROM documents d WHERE ")
                    .str(VISIBLE)
                    .str("\n                ORDER BY d.updated_ms DESC,d.session_key,d.path LIMIT ?1")
            });
            let mut q = self.db.prepare(&text).map_err(|e| error(e.into()))?;
            let mut rows = q.query([sql_limit]).map_err(|e| error(e.into()))?;
            while let Some(r) = rows.next().map_err(|e| error(e.into()))? {
                self.append_hit(&mut out, &mut seen, r)?;
            }
            return Ok(out);
        }
        let prefix = like_prefix_in(&query, alloc);
        let text = text_in(alloc, |o| {
            o.str("SELECT d.session,substr(d.body,1,1600) FROM documents d WHERE ").str(VISIBLE).str(
                " AND (
                d.id_fold=?1 OR d.key_fold=?1 OR d.title_fold=?1 OR
                d.id_fold LIKE ?2 ESCAPE '\\' OR d.key_fold LIKE ?2 ESCAPE '\\' OR d.title_fold LIKE ?2 ESCAPE '\\'
            ) ORDER BY CASE WHEN d.id_fold=?1 OR d.key_fold=?1 OR d.title_fold=?1 THEN 0 ELSE 1 END,
                d.updated_ms DESC,d.session_key,d.path LIMIT ?3",
            )
        });
        {
            let mut q = self.db.prepare(&text).map_err(|e| error(e.into()))?;
            let mut rows = q.query(params![query.as_str(), prefix.as_str(), sql_limit]).map_err(|e| error(e.into()))?;
            while let Some(r) = rows.next().map_err(|e| error(e.into()))? {
                self.append_hit(&mut out, &mut seen, r)?;
            }
        }
        let Some(terms) = fts_terms_in(&query, alloc) else { return Ok(out) };
        let text = text_in(alloc, |o| {
            o.str(
                "SELECT d.session,snippet(documents_fts,2,'','',' … ',80)
                FROM documents_fts JOIN documents d ON d.rowid=documents_fts.rowid
                WHERE documents_fts MATCH ?1 AND ",
            )
            .str(VISIBLE)
            .str("\n                ORDER BY bm25(documents_fts,12.0,16.0,1.0),d.updated_ms DESC,d.session_key,d.path LIMIT ?2")
        });
        for title_only in [true, false] {
            if out.len() >= limit {
                break;
            }
            let expression = if title_only { text_in(alloc, |o| o.str("title : (").str(&terms).byte(b')')) } else { self.s(&terms) };
            let mut q = self.db.prepare(&text).map_err(|e| error(e.into()))?;
            let mut rows = q.query(params![expression.as_str(), sql_limit]).map_err(|e| error(e.into()))?;
            while let Some(r) = rows.next().map_err(|e| error(e.into()))? {
                if out.len() >= limit {
                    break;
                }
                self.append_hit(&mut out, &mut seen, r)?;
            }
        }
        Ok(out)
    }

    /// A result row (session record, excerpt) onto the page, unless its conversation is on it already.
    fn append_hit(&self, out: &mut OwnedVec<Hit<A>, A>, seen: &mut HashSet<String<A>, A>, r: &rusqlite::Row<'_>) -> Result<(), IndexError<A>> {
        let alloc = self.alloc;
        let error = |e: Sql| fail(&self.path, IndexWhy::Sql { doing: Doing::Search, error: e });
        let bytes = r.get_ref(0).and_then(|v| v.as_blob().map_err(rusqlite::Error::from)).map_err(|e| error(e.into()))?;
        let excerpt = text_at(r, 1).map_err(error)?;
        let session: Session<A> = harness_proto::cbor::decode(bytes, alloc)
            .map_err(|e| fail(&self.path, IndexWhy::Record { of: self.s("a search result"), error: e }))?;
        if seen.contains(session.key.as_str()) {
            return Ok(());
        }
        let refused = |error| fail(&self.path, IndexWhy::Allocation { doing: "storing a search result", error });
        let key = session.key.try_clone_in(alloc).map_err(refused)?;
        _ = seen.try_replace(key).map_err(|r| refused(r.why))?;
        let excerpt = excerpt.trim();
        let end = excerpt.char_indices().nth(SNIPPET_CHARS).map_or(excerpt.len(), |(i, _)| i);
        let snippet = String::try_from_str_in(excerpt.get(..end).unwrap_or(excerpt), alloc).map_err(refused)?;
        out.try_push(Hit { session, snippet }).map_err(|r| refused(r.why))
    }

    /// Read a selected chat from its original source, with current contents. The index never owns source logs.
    /// `roots` are the places the index is refreshed from (whose metadata applies).
    ///
    /// # Errors
    /// No such conversation, its source failing to read, or the source now being another conversation.
    pub fn read(&self, key: &str, roots: &Roots<A>) -> Result<Parsed<A>, IndexError<A>> {
        let alloc = self.alloc;
        let error = |e: rusqlite::Error| sql(&self.path, Doing::Read, e);
        let text = text_in(alloc, |o| o.str("SELECT d.session FROM documents d WHERE d.session_key=?1 AND ").str(VISIBLE).str(" LIMIT 1"));
        let mut q = self.db.prepare(&text).map_err(error)?;
        let s: Option<Session<A>> = q
            .query_row([key], |r| {
                let bytes = r.get_ref(0)?.as_blob()?;
                Ok(harness_proto::cbor::decode::<Session<A>, A>(bytes, alloc))
            })
            .optional()
            .map_err(error)?
            .transpose()
            .map_err(|e| fail(&self.path, IndexWhy::Record { of: text_in(alloc, |o| o.str("conversation ").debug(key)), error: e }))?;
        let s = s.ok_or_else(|| fail(&self.path, IndexWhy::NoConversation { key: self.s(key) }))?;
        let parsed = crate::read_session(&s, roots, alloc).map_err(|e| fail(&self.path, IndexWhy::Source(e)))?;
        if parsed.session.key != s.key {
            return Err(fail(&self.path, IndexWhy::ChangedIdentity { path: self.s(&s.path), was: self.s(&s.key), now: self.s(&parsed.session.key) }));
        }
        Ok(parsed)
    }
}

/// `n` as SQLite's integer, or the error naming `what` of `source`.
fn sql_u64<A: Allocator + Copy>(index: &String<A>, n: u64, what: &'static str, source: &str) -> Result<i64, IndexError<A>> {
    i64::try_from(n).map_err(|cause| {
        let source = String::from_str_in(source, *index.allocator());
        fail(index, IndexWhy::PastSqlite { source, what, value: n, cause })
    })
}

/// `s` lowercased character by character (`char::to_lowercase`; `str::to_lowercase`'s final-sigma rule is not
/// applied), the one fold both the stored columns and the query take.
fn fold_in<A: Allocator>(s: &str, alloc: A) -> String<A> {
    let mut out = String::with_capacity_in(s.len().min(4096), alloc);
    for c in s.chars().flat_map(char::to_lowercase) {
        out.push(c);
    }
    out
}

/// `s` as a `LIKE` prefix: its `%`, `_` and `\` escaped, then `%`.
fn like_prefix_in<A: Allocator>(s: &str, alloc: A) -> String<A> {
    let mut out = String::with_capacity_in(s.len().min(4096) + 1, alloc); // one bound SQL prefix
    for c in s.chars() {
        if matches!(c, '%' | '_' | '\\') {
            out.push('\\');
        }
        out.push(c);
    }
    out.push('%');
    out
}

/// Every token is quoted and the final token is a prefix, so ordinary partial typing finds a word without accepting
/// FTS operators from the person. Punctuation-only input still uses the literal id/title stages.
fn fts_terms_in<A: Allocator>(query: &str, alloc: A) -> Option<String<A>> {
    let mut terms = query.split(|c: char| !c.is_alphanumeric()).filter(|s| !s.is_empty()).peekable();
    let mut out = String::new_in(alloc); // one bound FTS query
    while let Some(term) = terms.next() {
        if !out.is_empty() {
            out.push_str(" AND ");
        }
        out.push('"');
        out.push_str(term);
        out.push('"');
        if terms.peek().is_none() {
            out.push('*');
        }
    }
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests;
