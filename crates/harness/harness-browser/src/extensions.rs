//! The extensions installed, as [`Extension`]s: from the profile's `Default/Preferences` and `Default/Secure
//! Preferences` (`extensions.settings`: id -> location, path, state, disable_reasons, and for some the manifest), each
//! one's manifest (`manifest.json` where the preferences hold none), and the unpacked directories under `extensions/`
//! that Chrome has not written into the preferences yet (their id is Chrome's id for the path, [`unpacked_id`]).
//!
//! Chrome's own component extensions (location 5 and 10: the PDF viewer and the like) are not listed.
//!
//! Sans IO: every file is read through the [`Disk`] the caller hands in (disk.rs is the process's, a table in the
//! tests), and paths are bytes joined with `/`. JSON objects are walked in their keys' sorted order, as serde_json's
//! `BTreeMap` map walked them.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Map, Value};
use blaze_json::{Duplicates, Limits};
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, SharedAlloc, String, Vec, cap, replace_linear};
use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::browser::Extension;

/// The host and the in-memory drivers both hand out a local grant for their own heap.
pub trait ScratchAlloc: Allocator + Copy {
    fn grant(&self) -> Alloc<'_>;
}

impl ScratchAlloc for SharedAlloc<'_> {
    fn grant(&self) -> Alloc<'_> {
        self.local()
    }
}

#[cfg(test)]
impl ScratchAlloc for blaze_own::testing::TestHeap {
    fn grant(&self) -> Alloc<'_> {
        blaze_own::testing::heap().alloc()
    }
}

/// Keep the grant alive across early returns, including inside CEF callbacks.
/// The vector never leaves this guard, so every growth and teardown uses the same heap.
#[cfg_attr(test, derive(Debug))]
pub struct Scratch<T, A: ScratchAlloc> {
    values: cap::Vec<T>,
    heap: A,
}

impl<T, A: ScratchAlloc> Scratch<T, A> {
    pub fn new(heap: A) -> Self {
        Self { values: cap::Vec::new(), heap }
    }

    pub fn with_capacity(capacity: usize, heap: A) -> Self {
        let values = with alloc = heap.grant() { cap::Vec::with_capacity(capacity) };
        Self { values, heap }
    }

    pub fn try_reserve(&mut self, n: usize) -> Result<(), AllocFailure> {
        with alloc = self.heap.grant() { self.values.try_reserve(n) }
    }

    pub fn push(&mut self, item: T) {
        with alloc = self.heap.grant() { self.values.push(item) }
    }

    pub fn extend(&mut self, items: impl IntoIterator<Item = T>) {
        with alloc = self.heap.grant() { self.values.extend_from_iter(items) }
    }

    pub fn extend_from_slice(&mut self, items: &[T]) where T: Clone {
        with alloc = self.heap.grant() { self.values.extend_from_slice(items) }
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.values.retain_mut(|item| keep(item));
    }

    pub fn truncate(&mut self, n: usize) {
        self.values.truncate(n);
    }

    #[cfg(test)]
    pub fn remove_shift(&mut self, index: usize) -> T {
        self.values.remove_shift(index)
    }
}

impl<T, A: ScratchAlloc> Drop for Scratch<T, A> {
    fn drop(&mut self) {
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(self.heap.grant());
    }
}

impl<T, A: ScratchAlloc> core::ops::Deref for Scratch<T, A> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.values.as_slice()
    }
}

impl<T, A: ScratchAlloc> core::ops::DerefMut for Scratch<T, A> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.values.as_mut_slice()
    }
}

/// What the listing reads files through: the caller's file system.
pub trait Disk<A: ScratchAlloc> {
    /// A failure of the file system, naming the path.
    type Error: Show;
    /// The bytes of the file at `path`, or `None` when nothing is there.
    fn read(&mut self, path: &[u8], alloc: A) -> Result<Option<Scratch<u8, A>>, Self::Error>;
    /// The names in directory `dir`, or `None` when nothing is there.
    fn names(&mut self, dir: &[u8], alloc: A) -> Result<Option<Scratch<Scratch<u8, A>, A>>, Self::Error>;
    /// Whether a plain file is at `path`.
    fn is_file(&mut self, path: &[u8]) -> bool;
    /// `path` absolute, every link resolved.
    fn canonical(&mut self, path: &[u8], alloc: A) -> Result<Scratch<u8, A>, Self::Error>;
}

/// JSON files of a profile are read under the shipped bounds, a later duplicate key winning as serde_json's did.
const LIMITS: Limits = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };

/// Why the extensions cannot be listed, naming the file or extension.
pub enum ListError<A: ScratchAlloc, E> {
    Disk(E),
    NotJson { path: Scratch<u8, A>, error: blaze_json::Error },
    NotObject { path: Scratch<u8, A> },
    NoDefaultLocale { root: Scratch<u8, A>, text: String<A> },
    NoMessages { root: Scratch<u8, A>, text: String<A>, path: Scratch<u8, A> },
    NoMessage { path: Scratch<u8, A>, root: Scratch<u8, A>, text: String<A> },
    NoName { id: String<A>, root: Scratch<u8, A> },
    NoVersion { id: String<A>, root: Scratch<u8, A> },
    NoManifest { id: String<A>, source: &'static str, prefs: Scratch<u8, A>, root: Scratch<u8, A> },
    WentAway { path: Scratch<u8, A> },
}

/// A path's bytes as text, each byte that is not UTF-8 shown as U+FFFD (as `Path::display` showed it).
pub struct Lossy<'p>(pub &'p [u8]);

impl Show for Lossy<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for chunk in self.0.utf8_chunks() {
            out.str(chunk.valid());
            if !chunk.invalid().is_empty() {
                out.char(char::REPLACEMENT_CHARACTER);
            }
        }
    }
}

impl<A: ScratchAlloc, E: Show> Show for ListError<A, E> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Disk(e) => out.show(e),
            Self::NotJson { path, error } => out.show(&Lossy(path)).str(" is not a JSON object: ").put_display(error),
            Self::NotObject { path } => out.show(&Lossy(path)).str(" is not a JSON object"),
            Self::NoDefaultLocale { root, text } => {
                out.str("the extension at ").show(&Lossy(root)).str(" names its ").str(text).str(" but has no default_locale")
            }
            Self::NoMessages { root, text, path } => out
                .str("the extension at ")
                .show(&Lossy(root))
                .str(" names ")
                .str(text)
                .str(" but ")
                .show(&Lossy(path))
                .str(" is not there"),
            Self::NoMessage { path, root, text } => {
                let key = text.strip_prefix("__MSG_").and_then(|t| t.strip_suffix("__")).unwrap_or(text);
                out.show(&Lossy(path))
                    .str(" has no message ")
                    .str(key)
                    .str(" (the extension at ")
                    .show(&Lossy(root))
                    .str(" names ")
                    .str(text)
                    .str(")")
            }
            Self::NoName { id, root } => out.str("the manifest of extension ").str(id).str(" at ").show(&Lossy(root)).str(" has no name"),
            Self::NoVersion { id, root } => {
                out.str("the manifest of extension ").str(id).str(" at ").show(&Lossy(root)).str(" has no version")
            }
            Self::NoManifest { id, source, prefs, root } => out
                .str("extension ")
                .str(id)
                .str(" (")
                .str(source)
                .str(" in ")
                .show(&Lossy(prefs))
                .str(") has no manifest.json at ")
                .show(&Lossy(root)),
            Self::WentAway { path } => out.show(&Lossy(path)).str(" went away while listing extensions"),
        };
    }
}

/// `base/name`.
fn join<A: ScratchAlloc>(base: &[u8], name: &[u8], alloc: A) -> Scratch<u8, A> {
    let mut p = Scratch::with_capacity(base.len().saturating_add(1).saturating_add(name.len()).min(4096), alloc);
    p.extend_from_slice(base);
    p.push(b'/');
    p.extend_from_slice(name);
    p
}

fn bytes<A: ScratchAlloc>(b: &[u8], alloc: A) -> Scratch<u8, A> {
    let mut v = Scratch::with_capacity(b.len().min(4096), alloc);
    v.extend_from_slice(b);
    v
}

fn text<A: ScratchAlloc>(s: &str, alloc: A) -> String<A> {
    String::from_str_in(s, alloc)
}

/// Chrome's `ManifestLocation` values that mean the Web Store or another packed install, and an unpacked load.
fn source(location: i64) -> Option<&'static str> {
    match location {
        1 | 2 | 3 | 6 | 7 | 9 => Some("store"),
        4 | 8 => Some("unpacked"),
        _ => None, // 0 invalid, 5 and 10 component: Chrome's own
    }
}

/// The unpacked extension directories under `dir/extensions/`, absolute and sorted.
///
/// # Errors
/// A directory that exists but cannot be read, or an entry that cannot be resolved, naming it.
pub fn unpacked_dirs<A: ScratchAlloc, D: Disk<A>>(disk: &mut D, dir: &[u8], alloc: A) -> Result<Scratch<Scratch<u8, A>, A>, ListError<A, D::Error>> {
    let root = join(dir, b"extensions", alloc);
    let mut out = Scratch::new(alloc);
    let Some(names) = disk.names(&root, alloc).map_err(ListError::Disk)? else { return Ok(out) };
    for name in names.iter() {
        let p = join(&root, name, alloc);
        if disk.is_file(&join(&p, b"manifest.json", alloc)) {
            out.push(disk.canonical(&p, alloc).map_err(ListError::Disk)?);
        }
    }
    out.sort_unstable_by(|a, b| a[..].cmp(&b[..]));
    Ok(out)
}

fn read_json<A: ScratchAlloc, D: Disk<A>>(disk: &mut D, path: &[u8], alloc: A) -> Result<Option<Map<A>>, ListError<A, D::Error>> {
    let Some(b) = disk.read(path, alloc).map_err(ListError::Disk)? else { return Ok(None) };
    let v = blaze_json::read_in(&b, LIMITS, alloc).map_err(|error| ListError::NotJson { path: bytes(path, alloc), error })?;
    v.into_map().map(Some).ok_or_else(|| ListError::NotObject { path: bytes(path, alloc) })
}

/// `__MSG_name__` resolved through the extension's `_locales/<default_locale>/messages.json`, as Chrome shows it.
fn localized<A: ScratchAlloc, D: Disk<A>>(disk: &mut D, name: &str, root: &[u8], manifest: &Map<A>, alloc: A) -> Result<String<A>, ListError<A, D::Error>> {
    let Some(key) = name.strip_prefix("__MSG_").and_then(|t| t.strip_suffix("__")) else { return Ok(text(name, alloc)) };
    let Some(locale) = manifest.get("default_locale").and_then(Value::as_str) else {
        return Err(ListError::NoDefaultLocale { root: bytes(root, alloc), text: text(name, alloc) });
    };
    let path = join(&join(&join(root, b"_locales", alloc), locale.as_bytes(), alloc), b"messages.json", alloc);
    let Some(messages) = read_json(disk, &path, alloc)? else {
        return Err(ListError::NoMessages { root: bytes(root, alloc), text: text(name, alloc), path });
    };
    let found = messages.sorted().find(|(k, _)| k.eq_ignore_ascii_case(key)).and_then(|(_, v)| v.get("message")).and_then(Value::as_str);
    match found {
        Some(m) => Ok(text(m, alloc)),
        None => Err(ListError::NoMessage { path, root: bytes(root, alloc), text: text(name, alloc) }),
    }
}

fn popup<A: ScratchAlloc>(manifest: &Map<A>, alloc: A) -> Option<String<A>> {
    ["action", "browser_action"]
        .iter()
        .find_map(|k| manifest.get(k)?.get("default_popup")?.as_str())
        .filter(|s| !s.is_empty())
        .map(|s| text(s, alloc))
}

fn from_manifest<A: ScratchAlloc, D: Disk<A>>(
    disk: &mut D,
    id: String<A>,
    root: &[u8],
    manifest: &Map<A>,
    enabled: bool,
    source: &'static str,
    alloc: A,
) -> Result<Extension<A>, ListError<A, D::Error>> {
    let Some(name) = manifest.get("name").and_then(Value::as_str) else { return Err(ListError::NoName { id, root: bytes(root, alloc) }) };
    let Some(version) = manifest.get("version").and_then(Value::as_str) else {
        return Err(ListError::NoVersion { id, root: bytes(root, alloc) });
    };
    let mut path = String::new_in(alloc);
    Lossy(root).show(&mut path);
    Ok(Extension {
        name: localized(disk, name, root, manifest, alloc)?,
        version: text(version, alloc),
        enabled,
        popup: popup(manifest, alloc),
        source: text(source, alloc),
        path,
        id,
    })
}

/// Whether a preferences entry is enabled: `disable_reasons` empty or 0, and `state` (older profiles) not 0.
fn enabled<A: ScratchAlloc>(entry: &Map<A>) -> bool {
    let reasons_clear = match entry.get("disable_reasons") {
        None | Some(Value::Null) => true,
        Some(Value::List(a)) => a.is_empty(),
        Some(Value::Int(n)) => n.as_i64() == Some(0),
        Some(Value::Float(f)) => *f == 0.0,
        Some(_) => false,
    };
    reasons_clear && entry.get("state").and_then(Value::as_i64) != Some(0)
}

/// Every extension in the profile at `dir/profile` and under `dir/extensions/`, by id.
///
/// # Errors
/// A preferences file or manifest that cannot be read or parsed, naming it.
pub fn list<A: ScratchAlloc, D: Disk<A>>(disk: &mut D, dir: &[u8], alloc: A) -> Result<Vec<Extension<A>, A>, ListError<A, D::Error>> {
    let default = join(&join(dir, b"profile", alloc), b"Default", alloc);
    let mut by_id: BTreeMap<String<A>, Extension<A>, A> = BTreeMap::new_in(alloc);
    for file in ["Preferences", "Secure Preferences"] {
        let path = join(&default, file.as_bytes(), alloc);
        let Some(prefs) = read_json(disk, &path, alloc)? else { continue };
        let Some(settings) = prefs.get("extensions").and_then(|e| e.get("settings")).and_then(Value::as_map) else { continue };
        for (id, entry) in settings.sorted() {
            let Some(entry) = entry.as_map() else { continue };
            let Some(src) = entry.get("location").and_then(Value::as_i64).and_then(source) else { continue };
            let Some(rel) = entry.get("path").and_then(Value::as_str) else { continue };
            let root = if rel.starts_with('/') {
                bytes(rel.as_bytes(), alloc)
            } else {
                join(&join(&default, b"Extensions", alloc), rel.as_bytes(), alloc)
            };
            let read;
            let manifest = match entry.get("manifest").and_then(Value::as_map) {
                Some(m) => m,
                None => {
                    read = read_json(disk, &join(&root, b"manifest.json", alloc), alloc)?.ok_or_else(|| ListError::NoManifest {
                        id: text(id, alloc),
                        source: src,
                        prefs: bytes(&path, alloc),
                        root: bytes(&root, alloc),
                    })?;
                    &read
                }
            };
            let ext = from_manifest(disk, text(id, alloc), &root, manifest, enabled(entry), src, alloc)?;
            by_id.insert(text(id, alloc), ext);
        }
    }
    for root in unpacked_dirs(disk, dir, alloc)?.iter() {
        let id = unpacked_id(root, alloc);
        if by_id.contains_key(&id) {
            continue;
        }
        let mpath = join(root, b"manifest.json", alloc);
        let Some(manifest) = read_json(disk, &mpath, alloc)? else { return Err(ListError::WentAway { path: mpath }) };
        let key = id.clone_in(alloc);
        by_id.insert(key, from_manifest(disk, id, root, &manifest, true, "unpacked", alloc)?);
    }
    let mut out = Vec::with_capacity_in(by_id.len().min(1024), alloc);
    out.extend(by_id.into_iter().map(|(_, e)| e));
    Ok(out)
}

/// Chrome's id for an unpacked extension at absolute path `path` (crx_file::id_util::GenerateIdForPath): the SHA-256
/// of the path's bytes, its first 16 bytes in hex, each hex digit 0-f written a-p.
#[must_use]
pub fn unpacked_id<A: Allocator>(path: &[u8], alloc: A) -> String<A> {
    let h = blaze_sha256::digest(path);
    let mut id = String::with_capacity_in(32, alloc);
    for n in h.iter().take(16).flat_map(|b| [b >> 4, b & 0xf]) {
        id.push(char::from(b'a' + n));
    }
    id
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;

    /// The files of a test, by path; a directory is every path under it.
    struct Table {
        files: BTreeMap<&'static [u8], &'static [u8], TestHeap>,
    }

    struct Never;
    impl Show for Never {
        fn show<P: Put + ?Sized>(&self, _: &mut P) {}
    }

    impl Table {
        fn new() -> Self {
            Self { files: BTreeMap::new_in(TestHeap) }
        }
        fn put(&mut self, path: &'static str, body: &'static str) {
            self.files.insert(path.as_bytes(), body.as_bytes());
        }
    }

    impl Disk<TestHeap> for Table {
        type Error = Never;
        fn read(&mut self, path: &[u8], alloc: TestHeap) -> Result<Option<Scratch<u8, TestHeap>>, Never> {
            Ok(self.files.get(path).map(|b| bytes(b, alloc)))
        }
        fn names(&mut self, dir: &[u8], alloc: TestHeap) -> Result<Option<Scratch<Scratch<u8, TestHeap>, TestHeap>>, Never> {
            let mut out: Scratch<Scratch<u8, TestHeap>, TestHeap> = Scratch::new(alloc);
            for (p, _) in self.files.iter() {
                let Some(rest) = p.strip_prefix(dir).and_then(|r| r.strip_prefix(b"/")) else { continue };
                let name = rest.split(|c| *c == b'/').next().unwrap_or(rest);
                if !out.iter().any(|n| &n[..] == name) {
                    out.push(bytes(name, alloc));
                }
            }
            Ok(if out.is_empty() { None } else { Some(out) })
        }
        fn is_file(&mut self, path: &[u8]) -> bool {
            self.files.contains_key(path)
        }
        fn canonical(&mut self, path: &[u8], alloc: TestHeap) -> Result<Scratch<u8, TestHeap>, Never> {
            Ok(bytes(path, alloc))
        }
    }

    #[test]
    fn ids_are_32_letters_a_to_p() {
        let id = unpacked_id(b"/Users/a/.harness/browser/extensions/x", TestHeap);
        assert_eq!(id.len(), 32);
        assert!(id.bytes().all(|c| (b'a'..=b'p').contains(&c)));
        assert_ne!(id, unpacked_id(b"/Users/a/.harness/browser/extensions/y", TestHeap));
    }

    /// The id of the empty path is SHA-256("")'s first half, e3b0c442..., in letters: the hand-written hash this
    /// replaced gave the same.
    #[test]
    fn the_id_is_the_sha256_in_letters() {
        assert_eq!(unpacked_id(b"", TestHeap).as_str(), "odlameecjipmbmbejkplpemijjgpljce");
    }

    #[test]
    fn lists_preferences_and_unpacked() {
        let mut t = Table::new();
        t.put("/d/profile/Default/Extensions/abc/1.0/manifest.json", r#"{"name":"Store One","version":"1.0","action":{"default_popup":"p.html"}}"#);
        t.put(
            "/d/profile/Default/Secure Preferences",
            r#"{"extensions":{"settings":{"abc":{"location":1,"path":"abc/1.0","disable_reasons":[]},"pdf":{"location":5,"path":"/x"}}}}"#,
        );
        t.put("/d/extensions/mine/manifest.json", r#"{"name":"__MSG_n__","version":"2","default_locale":"en"}"#);
        t.put("/d/extensions/mine/_locales/en/messages.json", r#"{"N":{"message":"Mine"}}"#);
        let Ok(l) = list(&mut t, b"/d", TestHeap) else { panic!("the listing fails") };
        assert_eq!(l.len(), 2);
        let s = l.iter().find(|e| e.id == "abc").unwrap();
        assert_eq!(
            (s.name.as_str(), s.popup.as_ref().map(|p| p.as_str()), s.source.as_str(), s.enabled, s.path.as_str()),
            ("Store One", Some("p.html"), "store", true, "/d/profile/Default/Extensions/abc/1.0")
        );
        let u = l.iter().find(|e| e.source == "unpacked").unwrap();
        assert_eq!(u.name, "Mine");
        assert_eq!(u.id, unpacked_id(b"/d/extensions/mine", TestHeap));
    }

    #[test]
    fn a_missing_message_is_refused_naming_it() {
        let mut t = Table::new();
        t.put("/d/extensions/mine/manifest.json", r#"{"name":"__MSG_n__","version":"2","default_locale":"en"}"#);
        t.put("/d/extensions/mine/_locales/en/messages.json", r#"{"other":{"message":"x"}}"#);
        let Err(e) = list(&mut t, b"/d", TestHeap) else { panic!("the listing passes") };
        let text = blaze_text::text_in(TestHeap, |out| out.show(&e));
        assert!(text.contains("has no message n"), "{text}");
    }
}
