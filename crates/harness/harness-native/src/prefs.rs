//! The app's small preferences, in `$HARNESS_HOME/native.json` (default ~/.harness): one JSON object other parts of the
//! app (and other features) share, so a write reads the file, changes one key and writes it back whole (through a
//! temporary file and a rename, so a reader never sees half of it).
//!
//! Keys: `selected` (the session the main pane showed last), `sidebar_width`, `web_width` (the browser pane's, as last
//! dragged), `closed` (objects cmd+W'd, by key: `s14`,
//! `r12`; the older `archived` and `trashed` session ids are read once in its place), `pinned` (objects kept in the
//! tree), `new_kind` (the kind last started from the File > New… picker, highlighted when it opens next) and `chat_kind`
//! (the agent kind a chat was last started with, what cmd+N starts), and `drafts` (each chat's unsent words and pasted
//! pictures by session, `{"s14": {"text", "images"}}`, src/app/chat.rs).
//!
//! The file is the one serde_json wrote before (blaze-json reads it): an object, written with a two-space indent and
//! its keys sorted, as serde_json's `to_vec_pretty` of its (sorted) map wrote it; a duplicate key a hand edit left reads
//! last-wins, as serde_json read it. The object is open: a key this app does not know is kept as it is on every write.
//! A file that cannot be read, or is not a JSON object, is said naming it and NEVER written over: a key asked for reads
//! as absent and a change is not kept, until the person mends or moves the file.
use std::path::PathBuf;

use crate::proto::{self, H, Map, Value};

fn path() -> PathBuf {
    crate::link::home().join("native.json")
}

/// Why the preferences could not be read or kept, naming the file.
pub enum Error {
    Storage { key: &'static str, error: blaze_own::AllocFailure },
    /// The file is there but could not be read.
    Read { path: PathBuf, error: std::io::Error },
    /// The file is not JSON.
    NotJson { path: PathBuf, error: blaze_json::Error },
    /// The file is JSON, but not an object.
    NotObject { path: PathBuf, kind: blaze_data::Kind },
    /// A value JSON cannot say (bytes, a non-finite float) was given.
    Unwritable { path: PathBuf, error: blaze_json::WriteError<H> },
    /// The file (or its temporary twin, or its folder) could not be written.
    Write { path: PathBuf, error: std::io::Error },
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Storage { key, error } => write!(f, "building preference {key}: {error}"),
            Self::Read { path, error } => write!(f, "{}: {error}", path.display()),
            Self::NotJson { path, error } => write!(f, "{}: not JSON: {error}", path.display()),
            Self::NotObject { path, kind } => write!(f, "{}: a JSON {kind}, not an object of preferences", path.display()),
            Self::Unwritable { path, error } => write!(f, "{}: {error}", path.display()),
            Self::Write { path, error } => write!(f, "write {}: {error}", path.display()),
        }
    }
}

/// How the file is read: blaze-json's shipped bounds, a duplicate key last-wins (serde_json's reading of one).
const LIMITS: blaze_json::Limits = blaze_json::Limits { duplicates: blaze_json::Duplicates::LastWins, ..blaze_json::Limits::SHIPPED };

/// The whole object in `a`; none there is an empty one.
fn read(a: H) -> Result<Map, Error> {
    let path = path();
    let bytes = match std::fs::read(&path) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Map::new_in(a)),
        Err(error) => return Err(Error::Read { path, error }),
    };
    let v = blaze_json::read_in(&bytes, LIMITS, a).map_err(|error| Error::NotJson { path: path.clone(), error })?;
    let kind = v.kind();
    v.into_map().ok_or(Error::NotObject { path, kind })
}

/// The value at `key`, if the file has it (in `a`). A file that cannot be read is said, and reads as having nothing.
pub fn get(key: &str, a: H) -> Option<Value> {
    match read(a) {
        Ok(mut m) => m.remove(key),
        Err(e) => {
            eprintln!("harness-native: preferences: {e}; `{key}` is taken as unset");
            None
        }
    }
}

/// Set `key` to `value`, keeping every other key. Not kept (and said) when the file cannot be read: it is never written
/// over.
pub fn set(key: &str, value: Value, a: H) {
    let mut m = match read(a) {
        Ok(m) => m,
        Err(e) => return eprintln!("harness-native: preferences: {e}; `{key}` was not kept and the file is left as it is"),
    };
    m.insert(proto::text(key, a), value);
    if let Err(e) = write(m, a) {
        eprintln!("harness-native: preferences: {e}");
    }
}

/// Publish both sets and retire their legacy keys in the same file replacement.
///
/// # Errors
/// A read, list allocation, encoding or write failure leaves the previous document in place.
pub fn set_marks(
    closed: &std::collections::BTreeSet<String>,
    pinned: &std::collections::BTreeSet<String>,
    a: H,
) -> Result<(), Error> {
    let mut document = read(a)?;
    for (key, items) in [("closed", closed), ("pinned", pinned)] {
        let storage = |error| Error::Storage { key, error };
        let mut list = blaze_own::Vec::try_with_capacity_in(items.len().min(4096), a).map_err(storage)?;
        for item in items {
            let text = proto::Str::try_from_str_in(item, a).map_err(storage)?;
            list.try_push(Value::Text(text)).map_err(|r| storage(r.why))?;
        }
        let name = proto::Str::try_from_str_in(key, a).map_err(storage)?;
        drop(document.insert(name, Value::List(list)));
    }
    for key in ["archived", "trashed", "hidden"] {
        drop(document.remove(key));
    }
    write(document, a)
}

/// Publish a complete JSON document. Each writer owns a distinct sibling until rename.
/// Concurrent saves still replace one another in rename order.
pub(crate) fn replace_json(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::fs;
    use std::io::{ErrorKind, Write};
    use core::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    let (tmp, mut file) = loop {
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_extension(format!("json.{}.{n}.tmp", std::process::id()));
        match fs::File::create_new(&tmp) {
            Ok(file) => break (tmp, file),
            // A previous process with the same pid may have crashed before rename.
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
    };
    let written = file.write_all(bytes);
    drop(file);
    if let Err(e) = written.and_then(|()| fs::rename(&tmp, path)) {
        if let Err(cleanup) = fs::remove_file(&tmp) {
            eprintln!("harness-native: removing {}: {cleanup}", tmp.display());
        }
        return Err(e);
    }
    Ok(())
}

/// Write the whole object (through a temporary file and a rename).
fn write(m: Map, a: H) -> Result<(), Error> {
    let p = path();
    let body = blaze_json::to_string_in(&Value::Map(m), blaze_json::WriteOptions::PRETTY, a)
        .map_err(|error| Error::Unwritable { path: p.clone(), error })?;
    replace_json(&p, body.as_bytes()).map_err(|error| Error::Write { path: p, error })
}

/// The ids listed at `key` (the Archive's `archived`), or None when the file has no such key.
pub fn ids(key: &str, a: H) -> Option<std::collections::BTreeSet<u64>> {
    get(key, a).and_then(|v| v.as_list().map(|l| l.iter().filter_map(Value::as_u64).collect()))
}

/// The strings listed at `key` (`closed`, `pinned`), or None when the file has no such key.
pub fn keys(key: &str, a: H) -> Option<std::collections::BTreeSet<String>> {
    get(key, a).and_then(|v| v.as_list().map(|l| l.iter().filter_map(|x| x.as_str().map(str::to_owned)).collect()))
}

/// The object at `key` (`folds`, `drafts`, `chat_choice`), an empty one when the file has none there (or something
/// that is no object).
pub fn object(key: &str, a: H) -> Map {
    get(key, a).and_then(Value::into_map).unwrap_or_else(|| Map::new_in(a))
}
