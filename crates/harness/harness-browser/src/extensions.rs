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
use blaze_own::{AllocFailure, BTreeMap, FixedString, Full, String};
use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::OwnedVec;
use harness_proto::browser::Extension;

/// What the listing reads files through: the caller's file system.
pub trait Disk<A: Allocator + Copy> {
    /// A failure of the file system, naming the path.
    type Error: Show;
    /// The bytes of the file at `path`, or `None` when nothing is there.
    fn read(&mut self, path: &[u8], alloc: A) -> Result<Option<OwnedVec<u8, A>>, Self::Error>;
    /// The names in directory `dir`, or `None` when nothing is there.
    fn names(&mut self, dir: &[u8], alloc: A) -> Result<Option<OwnedVec<OwnedVec<u8, A>, A>>, Self::Error>;
    /// Whether a plain file is at `path`.
    fn is_file(&mut self, path: &[u8]) -> bool;
    /// `path` absolute, every link resolved.
    fn canonical(&mut self, path: &[u8], alloc: A) -> Result<OwnedVec<u8, A>, Self::Error>;
}

/// JSON files of a profile are read under the shipped bounds, a later duplicate key winning as serde_json's did.
const LIMITS: Limits = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };

/// Why the extensions cannot be listed, naming the file or extension.
pub enum ListError<A: Allocator + Copy, E> {
    Disk(E),
    Id(Full<char>),
    Alloc(AllocFailure),
    NotJson { path: OwnedVec<u8, A>, error: blaze_json::Error },
    NotObject { path: OwnedVec<u8, A> },
    NoDefaultLocale { root: OwnedVec<u8, A>, text: String<A> },
    NoMessages { root: OwnedVec<u8, A>, text: String<A>, path: OwnedVec<u8, A> },
    NoMessage { path: OwnedVec<u8, A>, root: OwnedVec<u8, A>, text: String<A> },
    NoName { id: String<A>, root: OwnedVec<u8, A> },
    NoVersion { id: String<A>, root: OwnedVec<u8, A> },
    NoManifest { id: String<A>, source: &'static str, prefs: OwnedVec<u8, A>, root: OwnedVec<u8, A> },
    WentAway { path: OwnedVec<u8, A> },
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

impl<A: Allocator + Copy, E: Show> Show for ListError<A, E> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Disk(e) => out.show(e),
            Self::Id(e) => out.str("encoding unpacked extension id: ").put_display(e),
            Self::Alloc(e) => out.str("listing extensions: ").put_display(e),
            Self::NotJson { path, error } => out.show(&Lossy(path.as_slice())).str(" is not a JSON object: ").put_display(error),
            Self::NotObject { path } => out.show(&Lossy(path.as_slice())).str(" is not a JSON object"),
            Self::NoDefaultLocale { root, text } => {
                out.str("the extension at ").show(&Lossy(root.as_slice())).str(" names its ").str(text).str(" but has no default_locale")
            }
            Self::NoMessages { root, text, path } => out
                .str("the extension at ")
                .show(&Lossy(root.as_slice()))
                .str(" names ")
                .str(text)
                .str(" but ")
                .show(&Lossy(path.as_slice()))
                .str(" is not there"),
            Self::NoMessage { path, root, text } => {
                let key = text.strip_prefix("__MSG_").and_then(|t| t.strip_suffix("__")).unwrap_or(text);
                out.show(&Lossy(path.as_slice()))
                    .str(" has no message ")
                    .str(key)
                    .str(" (the extension at ")
                    .show(&Lossy(root.as_slice()))
                    .str(" names ")
                    .str(text)
                    .str(")")
            }
            Self::NoName { id, root } => out.str("the manifest of extension ").str(id).str(" at ").show(&Lossy(root.as_slice())).str(" has no name"),
            Self::NoVersion { id, root } => {
                out.str("the manifest of extension ").str(id).str(" at ").show(&Lossy(root.as_slice())).str(" has no version")
            }
            Self::NoManifest { id, source, prefs, root } => out
                .str("extension ")
                .str(id)
                .str(" (")
                .str(source)
                .str(" in ")
                .show(&Lossy(prefs.as_slice()))
                .str(") has no manifest.json at ")
                .show(&Lossy(root.as_slice())),
            Self::WentAway { path } => out.show(&Lossy(path.as_slice())).str(" went away while listing extensions"),
        };
    }
}

impl<A: Allocator + Copy, E> From<AllocFailure> for ListError<A, E> {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// `base/name`.
fn join<A: Allocator>(base: &[u8], name: &[u8], alloc: A) -> Result<OwnedVec<u8, A>, AllocFailure> {
    let size = base.len().saturating_add(1).saturating_add(name.len());
    let mut p = OwnedVec::try_with_capacity_in(size.min(4096), alloc)?;
    p.try_extend_from_slice(base)?;
    p.try_push(b'/').map_err(|r| r.why)?;
    p.try_extend_from_slice(name)?;
    Ok(p)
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
pub fn unpacked_dirs<A: Allocator + Copy, D: Disk<A>>(disk: &mut D, dir: &[u8], alloc: A) -> Result<OwnedVec<OwnedVec<u8, A>, A>, ListError<A, D::Error>> {
    let root = join(dir, b"extensions", alloc)?;
    let mut out = OwnedVec::new_in(alloc);
    let Some(names) = disk.names(root.as_slice(), alloc).map_err(ListError::Disk)? else { return Ok(out) };
    for name in names.iter() {
        let p = join(root.as_slice(), name.as_slice(), alloc)?;
        if disk.is_file(join(p.as_slice(), b"manifest.json", alloc)?.as_slice()) {
            out.try_push(disk.canonical(p.as_slice(), alloc).map_err(ListError::Disk)?).map_err(|r| r.why)?;
        }
    }
    out.as_mut_slice().sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
    Ok(out)
}

fn read_json<A: Allocator + Copy, D: Disk<A>>(disk: &mut D, path: &[u8], alloc: A) -> Result<Option<Map<A>>, ListError<A, D::Error>> {
    let Some(b) = disk.read(path, alloc).map_err(ListError::Disk)? else { return Ok(None) };
    match blaze_json::read_in(b.as_slice(), LIMITS, alloc).map(Value::into_map) {
        Ok(Some(map)) => Ok(Some(map)),
        Ok(None) => Err(ListError::NotObject { path: OwnedVec::try_from_slice_in(path, alloc)? }),
        Err(error) => Err(ListError::NotJson { path: OwnedVec::try_from_slice_in(path, alloc)?, error }),
    }
}

/// `__MSG_name__` resolved through the extension's `_locales/<default_locale>/messages.json`, as Chrome shows it.
fn localized<A: Allocator + Copy, D: Disk<A>>(disk: &mut D, name: &str, root: &[u8], manifest: &Map<A>, alloc: A) -> Result<String<A>, ListError<A, D::Error>> {
    let Some(key) = name.strip_prefix("__MSG_").and_then(|t| t.strip_suffix("__")) else {
        return Ok(String::try_from_str_in(name, alloc)?);
    };
    let Some(locale) = manifest.get("default_locale").and_then(Value::as_str) else {
        return Err(ListError::NoDefaultLocale { root: OwnedVec::try_from_slice_in(root, alloc)?, text: String::try_from_str_in(name, alloc)? });
    };
    let locales = join(root, b"_locales", alloc)?;
    let path = join(join(locales.as_slice(), locale.as_bytes(), alloc)?.as_slice(), b"messages.json", alloc)?;
    let Some(messages) = read_json(disk, path.as_slice(), alloc)? else {
        return Err(ListError::NoMessages { root: OwnedVec::try_from_slice_in(root, alloc)?, text: String::try_from_str_in(name, alloc)?, path });
    };
    let found = messages.sorted().find(|(k, _)| k.eq_ignore_ascii_case(key)).and_then(|(_, v)| v.get("message")).and_then(Value::as_str);
    match found {
        Some(m) => Ok(String::try_from_str_in(m, alloc)?),
        None => Err(ListError::NoMessage { path, root: OwnedVec::try_from_slice_in(root, alloc)?, text: String::try_from_str_in(name, alloc)? }),
    }
}

fn popup<A: Allocator>(manifest: &Map<A>) -> Option<&str> {
    ["action", "browser_action"]
        .iter()
        .find_map(|k| manifest.get(k)?.get("default_popup")?.as_str())
        .filter(|s| !s.is_empty())
}

fn from_manifest<A: Allocator + Copy, D: Disk<A>>(
    disk: &mut D,
    id: String<A>,
    root: &[u8],
    manifest: &Map<A>,
    enabled: bool,
    source: &'static str,
    alloc: A,
) -> Result<Extension<A>, ListError<A, D::Error>> {
    let Some(name) = manifest.get("name").and_then(Value::as_str) else {
        return Err(ListError::NoName { id, root: OwnedVec::try_from_slice_in(root, alloc)? });
    };
    let Some(version) = manifest.get("version").and_then(Value::as_str) else {
        return Err(ListError::NoVersion { id, root: OwnedVec::try_from_slice_in(root, alloc)? });
    };
    let mut size = blaze_text::Count::new();
    Lossy(root).show(&mut size);
    let mut path = String::try_with_capacity_in(size.bytes, alloc)?;
    Lossy(root).show(&mut path);
    Ok(Extension {
        name: localized(disk, name, root, manifest, alloc)?,
        version: String::try_from_str_in(version, alloc)?,
        enabled,
        popup: popup(manifest).map(|s| String::try_from_str_in(s, alloc)).transpose()?,
        source: String::try_from_str_in(source, alloc)?,
        path,
        id,
    })
}

/// Whether a preferences entry is enabled: `disable_reasons` empty or 0, and `state` (older profiles) not 0.
fn enabled<A: Allocator + Copy>(entry: &Map<A>) -> bool {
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
pub fn list<A: Allocator + Copy, D: Disk<A>>(disk: &mut D, dir: &[u8], alloc: A) -> Result<OwnedVec<Extension<A>, A>, ListError<A, D::Error>> {
    let default = join(join(dir, b"profile", alloc)?.as_slice(), b"Default", alloc)?;
    let mut by_id: BTreeMap<String<A>, Extension<A>, A> = BTreeMap::new_in(alloc);
    for file in ["Preferences", "Secure Preferences"] {
        let path = join(default.as_slice(), file.as_bytes(), alloc)?;
        let Some(prefs) = read_json(disk, path.as_slice(), alloc)? else { continue };
        let Some(settings) = prefs.get("extensions").and_then(|e| e.get("settings")).and_then(Value::as_map) else { continue };
        for (id, entry) in settings.sorted() {
            let Some(entry) = entry.as_map() else { continue };
            let Some(src) = entry.get("location").and_then(Value::as_i64).and_then(source) else { continue };
            let Some(rel) = entry.get("path").and_then(Value::as_str) else { continue };
            let root = if rel.starts_with('/') {
                OwnedVec::try_from_slice_in(rel.as_bytes(), alloc)?
            } else {
                join(join(default.as_slice(), b"Extensions", alloc)?.as_slice(), rel.as_bytes(), alloc)?
            };
            let read;
            let manifest = match entry.get("manifest").and_then(Value::as_map) {
                Some(m) => m,
                None => {
                    let Some(manifest) = read_json(disk, join(root.as_slice(), b"manifest.json", alloc)?.as_slice(), alloc)? else {
                        return Err(ListError::NoManifest { id: String::try_from_str_in(id, alloc)?, source: src, prefs: path, root });
                    };
                    read = manifest;
                    &read
                }
            };
            let ext = from_manifest(disk, String::try_from_str_in(id, alloc)?, root.as_slice(), manifest, enabled(entry), src, alloc)?;
            drop(by_id.try_insert(String::try_from_str_in(id, alloc)?, ext).map_err(|r| r.why)?);
        }
    }
    for root in unpacked_dirs(disk, dir, alloc)?.iter() {
        let root = root.as_slice();
        let id = unpacked_id(root).map_err(ListError::Id)?;
        if by_id.contains_key(id.as_str()) {
            continue;
        }
        let mpath = join(root, b"manifest.json", alloc)?;
        let Some(manifest) = read_json(disk, mpath.as_slice(), alloc)? else { return Err(ListError::WentAway { path: mpath }) };
        let key = String::try_from_str_in(id.as_str(), alloc)?;
        let ext = from_manifest(disk, key.try_clone_in(alloc)?, root, &manifest, true, "unpacked", alloc)?;
        drop(by_id.try_insert(key, ext).map_err(|r| r.why)?);
    }
    let mut out = OwnedVec::try_with_capacity_in(by_id.len().min(1024), alloc)?;
    for (_, extension) in by_id {
        out.try_push(extension).map_err(|r| r.why)?;
    }
    Ok(out)
}

/// Chrome's id for an unpacked extension at absolute path `path` (crx_file::id_util::GenerateIdForPath): the SHA-256
/// of the path's bytes, its first 16 bytes in hex, each hex digit 0-f written a-p.
pub fn unpacked_id(path: &[u8]) -> Result<FixedString<32>, Full<char>> {
    let h = blaze_sha256::digest(path);
    let mut id = FixedString::new();
    for n in h.iter().take(16).flat_map(|b| [b >> 4, b & 0xf]) {
        id.try_push(char::from(b'a' + n))?;
    }
    Ok(id)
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
        fn read(&mut self, path: &[u8], alloc: TestHeap) -> Result<Option<OwnedVec<u8, TestHeap>>, Never> {
            Ok(self.files.get(path).map(|b| OwnedVec::from_slice_in(*b, alloc)))
        }
        fn names(&mut self, dir: &[u8], alloc: TestHeap) -> Result<Option<OwnedVec<OwnedVec<u8, TestHeap>, TestHeap>>, Never> {
            let mut out: OwnedVec<OwnedVec<u8, TestHeap>, TestHeap> = OwnedVec::new_in(alloc);
            for (p, _) in self.files.iter() {
                let Some(rest) = p.strip_prefix(dir).and_then(|r| r.strip_prefix(b"/")) else { continue };
                let name = rest.split(|c| *c == b'/').next().unwrap_or(rest);
                if !out.iter().any(|n| n.as_slice() == name) {
                    out.push(OwnedVec::from_slice_in(name, alloc));
                }
            }
            Ok(if out.is_empty() { None } else { Some(out) })
        }
        fn is_file(&mut self, path: &[u8]) -> bool {
            self.files.contains_key(path)
        }
        fn canonical(&mut self, path: &[u8], alloc: TestHeap) -> Result<OwnedVec<u8, TestHeap>, Never> {
            Ok(OwnedVec::from_slice_in(path, alloc))
        }
    }

    #[test]
    fn a_refused_path_growth_releases_the_partial_path() {
        let base = [b'x'; 4096];
        let points = blaze_own::testing::every_failure(&TestHeap, |alloc| {
            let path = join(&base, b"manifest.json", alloc)?;
            assert!(path.as_slice().starts_with(&base) && path.as_slice().ends_with(b"/manifest.json"));
            Ok::<(), AllocFailure>(())
        });
        assert!(matches!(points, Ok(n) if n > 1), "{points:?}");
    }

    #[test]
    fn ids_are_32_letters_a_to_p() -> Result<(), Full<char>> {
        let id = unpacked_id(b"/Users/a/.harness/browser/extensions/x")?;
        assert_eq!(id.len(), 32);
        assert!(id.bytes().all(|c| (b'a'..=b'p').contains(&c)));
        assert_ne!(id, unpacked_id(b"/Users/a/.harness/browser/extensions/y")?);
        Ok(())
    }

    /// The id of the empty path is SHA-256("")'s first half, e3b0c442..., in letters: the hand-written hash this
    /// replaced gave the same.
    #[test]
    fn the_id_is_the_sha256_in_letters() -> Result<(), Full<char>> {
        assert_eq!(unpacked_id(b"")?.as_str(), "odlameecjipmbmbejkplpemijjgpljce");
        Ok(())
    }

    #[test]
    fn lists_preferences_and_unpacked() -> Result<(), String<TestHeap>> {
        let mut t = Table::new();
        t.put("/d/profile/Default/Extensions/abc/1.0/manifest.json", r#"{"name":"Store One","version":"1.0","action":{"default_popup":"p.html"}}"#);
        t.put(
            "/d/profile/Default/Secure Preferences",
            r#"{"extensions":{"settings":{"abc":{"location":1,"path":"abc/1.0","disable_reasons":[]},"pdf":{"location":5,"path":"/x"}}}}"#,
        );
        t.put("/d/extensions/mine/manifest.json", r#"{"name":"__MSG_n__","version":"2","default_locale":"en"}"#);
        t.put("/d/extensions/mine/_locales/en/messages.json", r#"{"N":{"message":"Mine"}}"#);
        let l = list(&mut t, b"/d", TestHeap).map_err(|e| blaze_text::text_in(TestHeap, |out| out.show(&e)))?;
        assert_eq!(l.len(), 2);
        let s = l.iter().find(|e| e.id == "abc").ok_or_else(|| String::from_str_in("missing store extension", TestHeap))?;
        assert_eq!(
            (s.name.as_str(), s.popup.as_ref().map(|p| p.as_str()), s.source.as_str(), s.enabled, s.path.as_str()),
            ("Store One", Some("p.html"), "store", true, "/d/profile/Default/Extensions/abc/1.0")
        );
        let u = l.iter().find(|e| e.source == "unpacked").ok_or_else(|| String::from_str_in("missing unpacked extension", TestHeap))?;
        assert_eq!(u.name, "Mine");
        assert_eq!(u.id.as_str(), unpacked_id(b"/d/extensions/mine").map_err(|e| blaze_text::text_in(TestHeap, |out| out.put_display(&e)))?.as_str());
        Ok(())
    }

    #[test]
    fn a_missing_message_is_refused_naming_it() -> Result<(), &'static str> {
        let mut t = Table::new();
        t.put("/d/extensions/mine/manifest.json", r#"{"name":"__MSG_n__","version":"2","default_locale":"en"}"#);
        t.put("/d/extensions/mine/_locales/en/messages.json", r#"{"other":{"message":"x"}}"#);
        let Err(e) = list(&mut t, b"/d", TestHeap) else { return Err("the listing passes") };
        let text = blaze_text::text_in(TestHeap, |out| out.show(&e));
        assert!(text.contains("has no message n"), "{text}");
        Ok(())
    }
}
