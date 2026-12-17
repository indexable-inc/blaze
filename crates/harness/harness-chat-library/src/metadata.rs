//! Read the providers' metadata snapshots once per refresh, separately from their transcript bytes.
//!
//! Driver over SQLite (rusqlite) and std's file system: it opens the providers' own stores read-only and reads their
//! index files; no bstd capability covers either yet (the crate's report lists them). What a row means is decided here
//! on values already read, never by reading again.
use core::alloc::Allocator;

use blaze_data::Value;
use blaze_hash::HashMap;
use blaze_json::{Duplicates, Limits};
use blaze_own::{Alloc, AllocFailure, DefaultIn, Erased, String};
use blaze_sys::Errno;
use blaze_text::{Put, PutDisplay, Show, Writes, text_in};
use rusqlite::{Connection, OpenFlags};

use crate::source::{Os, has_parent_dir, join_in, lossy_in, open_regular_nofollow};
use crate::{Roots, Scratch, Session};

/// What a provider's own store says about a conversation.
pub struct SessionMetadata<A: Allocator> {
    pub title: String<A>,
    pub cwd: String<A>,
    pub model: String<A>,
    pub effort: String<A>,
    pub updated_ms: u64,
}

/// Every field empty, nothing allocated.
impl<A: Allocator + Copy> DefaultIn<A> for SessionMetadata<A> {
    fn try_default_in(alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self {
            title: String::new_in(alloc),
            cwd: String::new_in(alloc),
            model: String::new_in(alloc),
            effort: String::new_in(alloc),
            updated_ms: 0,
        })
    }
}

/// Each conversation's metadata by its key (`claude:<id>`, `codex:<id>`, `harness:<id>`). Order is never read.
pub type Metadata<A> = HashMap<String<A>, SessionMetadata<A>, A>;

/// SQLite's error, or a column that is not the text the reader asked for.
pub enum Sql {
    Engine(rusqlite::Error),
    Column { index: usize, error: rusqlite::types::FromSqlError },
}

impl From<rusqlite::Error> for Sql {
    fn from(e: rusqlite::Error) -> Sql {
        Sql::Engine(e)
    }
}

impl Show for Sql {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Sql::Engine(e) => _ = out.put_display(e),
            Sql::Column { index, error } => _ = out.str("column ").int(*index).str(": ").put_display(error),
        }
    }
}

/// The text of column `index`.
pub(crate) fn text_at<'r>(row: &'r rusqlite::Row<'_>, index: usize) -> Result<&'r str, Sql> {
    row.get_ref(index)?.as_str().map_err(|error| Sql::Column { index, error })
}

/// The text of column `index`, None for null.
pub(crate) fn opt_text_at<'r>(row: &'r rusqlite::Row<'_>, index: usize) -> Result<Option<&'r str>, Sql> {
    row.get_ref(index)?.as_str_or_null().map_err(|error| Sql::Column { index, error })
}

/// A provider store or index that cannot be read: the file, and why.
pub struct MetadataError<A: Allocator> {
    pub path: String<A>,
    pub why: MetadataWhy<A>,
}

pub enum MetadataWhy<A: Allocator> {
    Open(Os),
    List(Os),
    Read(Os),
    /// The file is past `most` bytes.
    TooLarge { most: u64 },
    Sql(Sql),
    /// Codex's `threads` table has no `id` or no `title` column.
    NoIdTitle,
    /// A `session_index.jsonl` line (from 1) or a whole `sessions-index.json` (line None) that is no JSON.
    Json { line: Option<usize>, error: blaze_json::Error },
    /// A Harness object's `meta` column that is no JSON.
    ObjectMeta { id: String<A>, error: blaze_json::Error },
}

impl<A: Allocator> Show for MetadataError<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("chat metadata ").str(&self.path);
        match &self.why {
            MetadataWhy::Open(os) | MetadataWhy::List(os) | MetadataWhy::Read(os) => _ = out.str(": ").show(os),
            MetadataWhy::TooLarge { most } => _ = out.str(" exceeds the ").int(*most).str("-byte limit"),
            MetadataWhy::Sql(e) => _ = out.str(": ").show(e),
            MetadataWhy::NoIdTitle => _ = out.str(": threads has no id/title columns"),
            MetadataWhy::Json { line: Some(line), error } => _ = out.str(" line ").int(*line).str(": ").put_display(error),
            MetadataWhy::Json { line: None, error } => _ = out.str(": ").put_display(error),
            MetadataWhy::ObjectMeta { id, error } => _ = out.byte(b' ').str(id).str(": ").put_display(error),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl<A: Allocator> core::fmt::Display for MetadataError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` in tests: the same text.
impl<A: Allocator> core::fmt::Debug for MetadataError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl<A: Allocator> core::error::Error for MetadataError<A> {}

fn fail<A: Allocator + Copy>(path: &str, why: MetadataWhy<A>, alloc: A) -> MetadataError<A> {
    MetadataError { path: String::from_str_in(path, alloc), why }
}

/// The index files' JSON: as serde_json read it (a later duplicate key wins).
const JSON: Limits = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };

/// Direct Harness metadata wins over a provider's copy of the same conversation.
pub fn apply_metadata<A: Allocator + Copy>(session: &mut Session<A>, all: &Metadata<A>) {
    let alloc = *session.key.allocator();
    let identity = text_in(alloc, |o| o.str(&session.agent).byte(b':').str(&session.chat_id));
    let Some(meta) = all.get(session.key.as_str()).or_else(|| all.get(identity.as_str())) else { return };
    for (to, from) in [(&mut session.title, &meta.title), (&mut session.cwd, &meta.cwd), (&mut session.model, &meta.model), (&mut session.effort, &meta.effort)] {
        if !from.is_empty() {
            to.clear();
            to.push_str(from);
        }
    }
    session.updated_ms = session.updated_ms.max(meta.updated_ms);
}

/// Provider indexes contain names and choices; no credentials or settings files are read.
///
/// # Errors
/// A store or index that exists but cannot be read, or holds what its provider does not write.
pub fn metadata<A: Allocator + Copy>(roots: &Roots<A>, alloc: A) -> Result<Metadata<A>, MetadataError<A>> {
    let mut all = HashMap::new_in(alloc); // small metadata records owned by one refresh
    let codex_home = join_in(&roots.harness, "codex-home", alloc);
    for root in [roots.codex.as_str(), codex_home.as_str()] {
        if let Some(path) = codex_db(root, alloc)? {
            codex_sqlite(&path, &mut all, alloc)?;
        }
        codex_names(&join_in(root, "session_index.jsonl", alloc), &mut all, alloc)?;
    }
    harness_sqlite(&join_in(&roots.harness, "harness.db", alloc), &mut all, alloc)?;
    claude_names(&join_in(&roots.claude, "projects", alloc), &mut all, alloc)?;
    Ok(all)
}

/// The file at `path` (named `shown` in errors), None when there is none.
fn optional_bytes<'a, A: Allocator + Copy>(
    path: &std::path::Path,
    shown: &str,
    alloc: A,
    grant: Alloc<'a>,
) -> Result<Option<Scratch<'a, u8>>, MetadataError<A>> {
    use std::io::Read;
    const LIMIT: u64 = 64 << 20;
    let (file, _) = match open_regular_nofollow(path) {
        Ok(opened) => opened,
        Err(os) if os.not_found() => return Ok(None),
        Err(os) => return Err(fail(shown, MetadataWhy::Open(os), alloc)),
    };
    let mut bytes = Scratch::new(grant); // one provider metadata snapshot, bounded by LIMIT
    let mut chunk = [0u8; 64 << 10];
    let mut limited = file.take(LIMIT + 1);
    loop {
        let n = limited.read(&mut chunk).map_err(|e| fail(shown, MetadataWhy::Read(Os::of(&e)), alloc))?;
        if n == 0 {
            break;
        }
        let part = chunk.get(..n).ok_or_else(|| fail(shown, MetadataWhy::TooLarge { most: LIMIT }, alloc))?;
        bytes.extend_from_slice(part);
    }
    if u64::try_from(bytes.as_slice().len()).unwrap_or(u64::MAX) > LIMIT {
        return Err(fail(shown, MetadataWhy::TooLarge { most: LIMIT }, alloc));
    }
    Ok(Some(bytes))
}

/// The newest `state_<N>.sqlite` in `root`, None when there is none (or no `root`).
fn codex_db<A: Allocator + Copy>(root: &str, alloc: A) -> Result<Option<String<A>>, MetadataError<A>> {
    let entries = match std::fs::read_dir(root) {
        Ok(entries) => entries,
        Err(e) if Os::of(&e).not_found() => return Ok(None),
        Err(e) => return Err(fail(root, MetadataWhy::List(Os::of(&e)), alloc)),
    };
    let mut newest: Option<(u32, String<A>)> = None;
    for entry in entries {
        let entry = entry.map_err(|e| fail(root, MetadataWhy::List(Os::of(&e)), alloc))?;
        let ty = entry.file_type().map_err(|e| fail(root, MetadataWhy::List(Os::of(&e)), alloc))?;
        if !ty.is_file() {
            continue;
        }
        let name = entry.file_name();
        // A name that is not UTF-8 is no `state_<N>.sqlite`: not this file, whatever else it is.
        let Ok(name) = core::str::from_utf8(name.as_encoded_bytes()) else { continue };
        let Some(version) = name.strip_prefix("state_").and_then(|s| s.strip_suffix(".sqlite")).and_then(|s| s.parse::<u32>().ok()) else { continue };
        if newest.as_ref().map_or(true, |(v, _)| version > *v) {
            newest = Some((version, join_in(root, name, alloc)));
        }
    }
    Ok(newest.map(|(_, path)| path))
}

fn readonly<A: Allocator + Copy>(path: &str, alloc: A) -> Result<Connection, MetadataError<A>> {
    Connection::open_with_flags(
        path,
        OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX | OpenFlags::SQLITE_OPEN_NOFOLLOW,
    )
    .map_err(|e| fail(path, MetadataWhy::Sql(Sql::Engine(e)), alloc))
}

fn codex_sqlite<A: Allocator + Copy>(path: &str, all: &mut Metadata<A>, alloc: A) -> Result<(), MetadataError<A>> {
    let sql = |e: Sql| fail(path, MetadataWhy::Sql(e), alloc);
    let db = readonly(path, alloc)?;
    let erased = Erased::new(alloc);
    let mut names = Scratch::new(erased.handle());
    {
        let mut columns = db.prepare("pragma table_info(threads)").map_err(|e| sql(e.into()))?;
        let mut rows = columns.query([]).map_err(|e| sql(e.into()))?;
        while let Some(row) = rows.next().map_err(|e| sql(e.into()))? {
            names.push(String::from_str_in(text_at(row, 1).map_err(sql)?, alloc));
        }
    }
    let has = |name: &str| names.as_slice().iter().any(|s| s.as_str() == name);
    if !has("id") || !has("title") {
        return Err(fail(path, MetadataWhy::NoIdTitle, alloc));
    }
    // Schema is chosen before querying: newer Codex versions add these optional columns.
    let col = |name: &'static str| if has(name) { name } else { "null" };
    let query = text_in(alloc, |o| {
        o.str("select id, coalesce(nullif(")
            .str(col("name"))
            .str(", ''), title, ''), coalesce(")
            .str(col("cwd"))
            .str(", ''), coalesce(")
            .str(col("model"))
            .str(", ''), coalesce(")
            .str(col("reasoning_effort"))
            .str(", ''), coalesce(")
            .str(col("updated_at_ms"))
            .str(", 0) from threads")
    });
    let mut stmt = db.prepare(&query).map_err(|e| sql(e.into()))?;
    let mut rows = stmt.query([]).map_err(|e| sql(e.into()))?;
    while let Some(r) = rows.next().map_err(|e| sql(e.into()))? {
        let s = |i| text_at(r, i).map(|t| String::from_str_in(t, alloc)).map_err(sql);
        let updated: i64 = r.get(5).map_err(|e| sql(e.into()))?;
        let meta = SessionMetadata { title: s(1)?, cwd: s(2)?, model: s(3)?, effort: s(4)?, updated_ms: u64::try_from(updated).unwrap_or(0) };
        let id = text_at(r, 0).map_err(sql)?;
        all.insert(text_in(alloc, |o| o.str("codex:").str(id)), meta);
    }
    Ok(())
}

fn codex_names<A: Allocator + Copy>(path: &str, all: &mut Metadata<A>, alloc: A) -> Result<(), MetadataError<A>> {
    let erased = Erased::new(alloc);
    let Some(bytes) = optional_bytes(std::path::Path::new(path), path, alloc, erased.handle())? else { return Ok(()) };
    let mut at = 0;
    for (i, line) in bytes.as_slice().split_inclusive(|b| *b == b'\n').enumerate() {
        at += line.len();
        if line.iter().all(u8::is_ascii_whitespace) {
            continue;
        }
        let row = match blaze_json::read_in(line, JSON, alloc) {
            Ok(row) => row,
            // Codex appends while this reads: a final line with no newline that ends early (or mid-UTF-8) is that append.
            Err(e)
                if at == bytes.as_slice().len()
                    && !line.ends_with(b"\n")
                    && (matches!(e.what, blaze_json::What::End { .. })
                        || (matches!(e.what, blaze_json::What::Utf8)
                            && core::str::from_utf8(line).err().is_some_and(|u| u.error_len().is_none()))) =>
            {
                break;
            }
            Err(error) => return Err(fail(path, MetadataWhy::Json { line: Some(i + 1), error }, alloc)),
        };
        if let (Some(id), Some(title)) = (row.get("id").and_then(Value::as_str), row.get("thread_name").and_then(Value::as_str)) {
            let entry = all.entry(text_in(alloc, |o| o.str("codex:").str(id))).or_insert_with(|| SessionMetadata::default_in(alloc));
            entry.title.clear();
            entry.title.push_str(title);
        }
    }
    Ok(())
}

fn harness_sqlite<A: Allocator + Copy>(path: &str, all: &mut Metadata<A>, alloc: A) -> Result<(), MetadataError<A>> {
    if has_parent_dir(std::path::Path::new(path)) {
        return Err(fail(path, MetadataWhy::Open(Os::Errno(Errno::Inval)), alloc));
    }
    match std::fs::symlink_metadata(path) {
        Ok(m) if m.file_type().is_symlink() => return Err(fail(path, MetadataWhy::Open(Os::Errno(Errno::Loop)), alloc)),
        Ok(m) if !m.is_file() => {
            let err = if m.is_dir() { Errno::IsDir } else { Errno::Inval };
            return Err(fail(path, MetadataWhy::Open(Os::Errno(err)), alloc));
        }
        Ok(_) => {}
        Err(e) if Os::of(&e).not_found() => return Ok(()),
        Err(e) => return Err(fail(path, MetadataWhy::Open(Os::of(&e)), alloc)),
    }
    let sql = |e: Sql| fail(path, MetadataWhy::Sql(e), alloc);
    let db = readonly(path, alloc)?;
    let mut stmt = db.prepare("select id, name, cwd, meta from objects where kind in ('claude', 'codex')").map_err(|e| sql(e.into()))?;
    let mut rows = stmt.query([]).map_err(|e| sql(e.into()))?;
    while let Some(r) = rows.next().map_err(|e| sql(e.into()))? {
        let id = text_at(r, 0).map_err(sql)?;
        let name = opt_text_at(r, 1).map_err(sql)?;
        let cwd = opt_text_at(r, 2).map_err(sql)?;
        let v = match opt_text_at(r, 3).map_err(sql)? {
            Some(body) => blaze_json::read_in(body.as_bytes(), JSON, alloc)
                .map_err(|error| fail(path, MetadataWhy::ObjectMeta { id: String::from_str_in(id, alloc), error }, alloc))?,
            None => Value::Null,
        };
        let field = |k: &str| v.get(k).and_then(Value::as_str);
        let title = field("label").filter(|s| !s.is_empty()).or_else(|| field("title").filter(|s| !s.is_empty())).or(name).unwrap_or("");
        let meta = SessionMetadata {
            title: String::from_str_in(title, alloc),
            cwd: String::from_str_in(cwd.unwrap_or(""), alloc),
            model: String::from_str_in(field("model").unwrap_or(""), alloc),
            effort: String::from_str_in(field("effort").unwrap_or(""), alloc),
            updated_ms: 0,
        };
        all.insert(text_in(alloc, |o| o.str("harness:").str(id)), meta);
    }
    Ok(())
}

fn claude_names<A: Allocator + Copy>(root: &str, all: &mut Metadata<A>, alloc: A) -> Result<(), MetadataError<A>> {
    let entries = match std::fs::read_dir(root) {
        Ok(entries) => entries,
        Err(e) if Os::of(&e).not_found() => return Ok(()),
        Err(e) => return Err(fail(root, MetadataWhy::List(Os::of(&e)), alloc)),
    };
    for entry in entries {
        let entry = entry.map_err(|e| fail(root, MetadataWhy::List(Os::of(&e)), alloc))?;
        let name = lossy_in(entry.file_name().as_encoded_bytes(), alloc);
        let dir = join_in(root, &name, alloc);
        let ty = entry.file_type().map_err(|e| fail(&dir, MetadataWhy::Open(Os::of(&e)), alloc))?;
        if !ty.is_dir() {
            continue;
        }
        // Read through the entry's own path, so a project directory whose name is not UTF-8 is still read; only the
        // text naming it in an error is lossy.
        let path = entry.path().join("sessions-index.json");
        let shown = join_in(&dir, "sessions-index.json", alloc);
        let erased = Erased::new(alloc);
        let Some(bytes) = optional_bytes(&path, &shown, alloc, erased.handle())? else { continue };
        let v = blaze_json::read_in(bytes.as_slice(), JSON, alloc).map_err(|error| fail(&shown, MetadataWhy::Json { line: None, error }, alloc))?;
        for entry in v.get("entries").and_then(Value::as_list).unwrap_or(&[]) {
            let field = |k: &str| entry.get(k).and_then(Value::as_str);
            if let Some(id) = field("sessionId") {
                let title = field("customTitle").or_else(|| field("summary")).or_else(|| field("firstPrompt")).unwrap_or("");
                let mut meta = SessionMetadata::default_in(alloc);
                meta.title.push_str(title);
                meta.cwd.push_str(field("projectPath").unwrap_or(""));
                all.insert(text_in(alloc, |o| o.str("claude:").str(id)), meta);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;
    use bstd::test::expect_ok;

    const H: TestHeap = TestHeap;

    struct TempDir(std::path::PathBuf);

    impl TempDir {
        fn new(tag: &str) -> Self {
            let dir = std::env::temp_dir().join(format!("harness-chat-lib-meta-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            expect_ok(std::fs::create_dir_all(&dir));
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn metadata_rejects_symlinks_and_tolerates_torn_utf8_codex_names() {
        let dir = TempDir::new("symlink-and-utf8");
        let mut all = HashMap::new_in(H);
        #[cfg(unix)]
        {
            use bstd::test::expect_err;
            let target = dir.0.join("real.jsonl");
            let link = dir.0.join("session_index.jsonl");
            expect_ok(std::fs::write(&target, b"{\"id\":\"a\",\"thread_name\":\"ok\"}\n"));
            expect_ok(std::os::unix::fs::symlink(&target, &link));
            let link_str = expect_ok(link.to_str().ok_or("non-utf8 temp path"));
            let err = expect_err(codex_names(link_str, &mut all, H));
            assert!(matches!(err.why, MetadataWhy::Open(Os::Errno(Errno::Loop))));

            let db_link = dir.0.join("state_999.sqlite");
            expect_ok(std::os::unix::fs::symlink(&target, &db_link));
            let dir_str = expect_ok(dir.0.to_str().ok_or("non-utf8 temp path"));
            assert!(expect_ok(codex_db(dir_str, H)).is_none());
        }

        let torn = dir.0.join("torn.jsonl");
        expect_ok(std::fs::write(&torn, b"{\"id\":\"a\",\"thread_name\":\"first\"}\n{\"id\":\"b\",\"thread_name\":\"\xc3"));
        let torn_str = expect_ok(torn.to_str().ok_or("non-utf8 temp path"));
        expect_ok(codex_names(torn_str, &mut all, H));
        assert_eq!(all.get("codex:a").map(|m| m.title.as_str()), Some("first"));
        assert!(all.get("codex:b").is_none());
    }
}
