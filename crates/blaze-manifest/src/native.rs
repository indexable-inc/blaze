//! A workspace's pinned native inputs (docs/v2/plan/design/native-inputs.md, D232): the root
//! manifest's `[workspace.metadata.blaze.native.<name>]` tables and the pin file each names,
//! read strictly. A key the reader does not know is an error naming it, its path and the known
//! keys (blaze-data's [`Cursor::fields`]); nothing is guessed or defaulted past what is written
//! here.
//!
//! ```toml
//! [workspace.metadata.blaze.native.cef]
//! pin = "pins/cef.json"            # workspace-relative; its targets name the archives
//! env = "CEF_PATH"                 # set to `/native/cef` for each granted package's script
//! packages = ["cef-dll-sys"]       # `pkg`, or `pkg/feature`: given only with that feature on
//! ```
//!
//! The pin file is JSON:
//!
//! ```json
//! {"version": "...", "release": "https://host/folder/",
//!  "targets": {"aarch64-apple-darwin": {"name": "x.tar.gz", "size": 123, "sha256": "<hex>",
//!                                       "top": "x", "tree": "<hex>" | "PENDING"}},
//!  "source": {...}, "about": "..."}
//! ```
//!
//! What a script sees is only the mount's guest path (`/native/<name>`) and the tree's digest
//! (in its key): nothing here names a host path, so nothing of the machine reaches a key
//! (rule 21). Fetching, verifying and unpacking the archive is blaze-fetch's `native`. Pure:
//! text in, a table or a refusal out.

use core::alloc::Allocator;
use core::fmt;
use core::ops::Range;

use blaze_data::{Cursor, FromValue, ShapeError, Value};
use blaze_own::{Alloc, String, Vec};
use blaze_toml::Document;

/// The guest folder every native input is mounted under: `/native/<name>`.
pub const MOUNT: &str = "/native";

/// The text a pin's `tree` holds before its digest is known: the fetch refuses it, printing the
/// digest it computed, to be pinned (as base-tools.md's `PENDING`).
pub const PENDING: &str = "PENDING";

/// Variables a script is given by blaze itself, which a native input may not set: an exact name,
/// or a prefix ending in `_`.
const RESERVED: &[&str] = &[
    "OUT_DIR", "TARGET", "HOST", "NUM_JOBS", "OPT_LEVEL", "PROFILE", "DEBUG", "RUSTC", "RUSTDOC", "PATH", "HOME",
    "CARGO_", "DEP_", "RUSTC_", "BLAZE_",
];

/// Every native input the root manifest declares, sorted by name.
pub struct NativeInputs<'a> {
    pub inputs: Vec<NativeInput<'a>, Alloc<'a>>,
}

/// One `[workspace.metadata.blaze.native.<name>]` table.
pub struct NativeInput<'a> {
    /// Its name: lowercase ASCII letters, digits and `-`; its mount is `/native/<name>`.
    pub name: String<Alloc<'a>>,
    /// The pin file, workspace-relative, with no `.`, `..` or empty part.
    pub pin: String<Alloc<'a>>,
    /// The variable set to the mount's guest path for each granted script.
    pub env: String<Alloc<'a>>,
    /// Which packages' build scripts are given it.
    pub grants: Vec<Grant<'a>, Alloc<'a>>,
}

/// A `packages` entry: a package, and the feature it must have on, if any.
pub struct Grant<'a> {
    pub package: String<Alloc<'a>>,
    pub feature: Option<String<Alloc<'a>>>,
}

impl NativeInput<'_> {
    /// The guest path the input is mounted at: `/native/<name>`.
    pub fn mount(&self) -> GuestPath<'_> {
        GuestPath { name: self.name.as_str() }
    }

    /// Whether `package`'s script is given this input, `on` saying which of its features are on.
    pub fn granted(&self, package: &str, on: impl Fn(&str) -> bool) -> bool {
        self.grants.iter().any(|grant| {
            grant.package.as_str() == package
                && match &grant.feature {
                    None => true,
                    Some(feature) => on(feature.as_str()),
                }
        })
    }
}

/// `/native/<name>`, written by [`fmt::Display`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GuestPath<'n> {
    pub name: &'n str,
}

impl fmt::Display for GuestPath<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{MOUNT}/{}", self.name)
    }
}

/// Why the root manifest's native table was refused: where (the table's line and column) and
/// the value's path under `workspace.metadata.blaze.native`, with why.
pub struct NativeRefused<'a> {
    pub line: usize,
    pub column: usize,
    pub span: Range<usize>,
    pub error: ShapeError<Alloc<'a>>,
}

impl fmt::Display for NativeRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Cargo.toml:{}:{}: [workspace.metadata.blaze.native] {}", self.line, self.column, self.error)
    }
}

impl fmt::Debug for NativeRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "NativeRefused({self})")
    }
}

impl core::error::Error for NativeRefused<'_> {}

impl<'a> NativeInputs<'a> {
    /// The native inputs `manifest` (the workspace root's, already read) declares; none when it
    /// has no `[workspace.metadata.blaze.native]`.
    pub fn read<A: Allocator>(manifest: &Document<'_, A>, alloc: Alloc<'a>) -> Result<NativeInputs<'a>, NativeRefused<'a>> {
        let mut inputs = Vec::new_in(alloc);
        let root = manifest.root();
        let Some(table) = root.get("workspace").and_then(|w| w.get("metadata")).and_then(|m| m.get("blaze")).and_then(|b| b.get("native")) else {
            return Ok(NativeInputs { inputs });
        };
        let value = table.to_value_in(alloc);
        let refuse = |at: &blaze_toml::Item<'_, '_, A>, error: ShapeError<Alloc<'a>>| {
            let (line, column) = at.line_col();
            NativeRefused { line, column, span: at.span(), error }
        };
        let cursor = Cursor::root(&value, alloc);
        let map = cursor.map().map_err(|error| refuse(&table, error))?;
        for (name, _) in map.iter() {
            let item = table.get(name).unwrap_or(table);
            let input = cursor.field(name).map_err(|error| refuse(&item, error))?;
            let read = read_input(name, &input).map_err(|error| refuse(&item, error))?;
            // One variable is set by one input: two would make the script's view depend on
            // which was laid last.
            if let Some(first) = inputs.iter().find(|other: &&NativeInput<'_>| other.env.as_str() == read.env.as_str()) {
                let why = Twice { var: read.env.as_str(), first: first.name.as_str() };
                return Err(refuse(&item, input.invalid("variable set by one native input", &why)));
            }
            inputs.push(read);
        }
        inputs.sort_unstable_by(|a: &NativeInput<'_>, b: &NativeInput<'_>| a.name.as_str().cmp(b.name.as_str()));
        Ok(NativeInputs { inputs })
    }

    /// The input called `name`.
    pub fn get(&self, name: &str) -> Option<&NativeInput<'a>> {
        self.inputs.iter().find(|input| input.name.as_str() == name)
    }

    /// Each input `package`'s script is given, `on` saying which of its features are on.
    pub fn granted<'s>(&'s self, package: &'s str, on: &'s dyn Fn(&str) -> bool) -> Granted<'s, 'a>
    where
        'a: 's,
    {
        Granted { iter: self.inputs.iter(), package, on }
    }
}

/// Iterator over the [`NativeInput`]s granted to a package ([`NativeInputs::granted`]).
pub struct Granted<'s, 'a> {
    iter: core::slice::Iter<'s, NativeInput<'a>>,
    package: &'s str,
    on: &'s dyn Fn(&str) -> bool,
}

impl<'s, 'a> Iterator for Granted<'s, 'a> {
    type Item = &'s NativeInput<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(input) = self.iter.next() {
            if input.granted(self.package, self.on) {
                return Some(input);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.iter.len()))
    }
}

struct Twice<'t> {
    var: &'t str,
    first: &'t str,
}

impl fmt::Display for Twice<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}` is already set by the native input `{}`", self.var, self.first)
    }
}

/// Words, for [`Cursor::invalid`].
struct Says(&'static str);

impl fmt::Display for Says {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

fn read_input<'a>(name: &str, c: &Cursor<'_, '_, Alloc<'a>>) -> Result<NativeInput<'a>, ShapeError<Alloc<'a>>> {
    let alloc = *c.alloc();
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-') {
        return Err(c.invalid("native input name", &Says("a name is lowercase ASCII letters, digits and `-`")));
    }
    c.fields(|f| {
        let pin = f.cursor("pin")?;
        let pin_text = pin.text()?;
        if let Err(why) = relative_path(pin_text) {
            return Err(pin.invalid("workspace-relative path", &Says(why)));
        }
        let env = f.cursor("env")?;
        let env_text = env.text()?;
        if let Err(why) = variable(env_text) {
            return Err(env.invalid("variable name", &Says(why)));
        }
        let packages = f.cursor("packages")?;
        let mut grants = Vec::new_in(alloc);
        packages.each(|entry| {
            let text = entry.text()?;
            let (package, feature) = match text.split_once('/') {
                Some((package, feature)) => (package, Some(feature)),
                None => (text, None),
            };
            if crate::names::package_name(package).is_err() {
                return Err(entry.invalid("package name", &Says("not a package name cargo accepts")));
            }
            let feature_bad = match feature {
                None => false,
                Some(feature) => feature.is_empty() || !feature.chars().all(|ch| ch.is_alphanumeric() || matches!(ch, '-' | '_' | '+' | '.')),
            };
            if feature_bad {
                return Err(entry.invalid("feature name", &Says("a feature is letters, digits, `-`, `_`, `+` and `.`")));
            }
            grants.push(Grant { package: String::from_str_in(package, alloc), feature: feature.map(|f| String::from_str_in(f, alloc)) });
            Ok::<(), ShapeError<Alloc<'a>>>(())
        })?;
        if grants.is_empty() {
            return Err(packages.invalid("package list", &Says("an input granted to no package is read by nothing")));
        }
        Ok(NativeInput { name: String::from_str_in(name, alloc), pin: String::from_str_in(pin_text, alloc), env: String::from_str_in(env_text, alloc), grants })
    })
}

/// A workspace-relative path: not absolute, no `\`, no empty, `.` or `..` part.
fn relative_path(path: &str) -> Result<(), &'static str> {
    if path.starts_with('/') || path.contains('\\') {
        return Err("an absolute path, or one with `\\`, is no workspace-relative path");
    }
    match path.split('/').all(|part| !part.is_empty() && part != "." && part != "..") {
        true => Ok(()),
        false => Err("a path with an empty, `.` or `..` part could leave the workspace"),
    }
}

/// `[A-Z_][A-Z0-9_]*`, and none blaze sets itself.
fn variable(name: &str) -> Result<(), &'static str> {
    let mut bytes = name.bytes();
    let first_ok = bytes.next().is_some_and(|b| b.is_ascii_uppercase() || b == b'_');
    if !first_ok || !bytes.all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') {
        return Err("a variable is `[A-Z_][A-Z0-9_]*`");
    }
    let reserved = RESERVED.iter().any(|r| match r.ends_with('_') {
        true => name.starts_with(r),
        false => name == *r,
    });
    match reserved {
        true => Err("blaze sets this variable itself (OUT_DIR, TARGET, HOST, NUM_JOBS, OPT_LEVEL, PROFILE, DEBUG, RUSTC*, RUSTDOC, PATH, HOME, CARGO_*, DEP_*, BLAZE_*)"),
        false => Ok(()),
    }
}

/// A pin file: the archives of one native input, one per target.
pub struct NativePin<'a> {
    pub version: String<Alloc<'a>>,
    /// The URL prefix each archive's `name` is fetched under (percent-encoded by the fetch).
    pub release: String<Alloc<'a>>,
    /// (target triple, archive), sorted by triple.
    pub targets: Vec<(String<Alloc<'a>>, Archive<'a>), Alloc<'a>>,
}

/// One archive of a pin: everything the fetch checks before and after unpacking.
pub struct Archive<'a> {
    /// The file name under the pin's `release`; its suffix names the format.
    pub name: String<Alloc<'a>>,
    /// Its exact length, checked before its digest.
    pub size: u64,
    pub sha256: [u8; 32],
    /// The one folder every entry is under, stripped; `None` keeps the entries' own paths.
    pub top: Option<String<Alloc<'a>>>,
    /// The BLAKE3 of the unpacked tree's listing (blaze-fetch `tree`), or still to be pinned.
    pub tree: TreePin,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TreePin {
    /// `"PENDING"`: the fetch refuses, printing the digest it computed.
    Pending,
    Blake3([u8; 32]),
}

impl<'a> NativePin<'a> {
    /// The pin file's `bytes` read, every owner in `alloc`; the caller names the file in its
    /// error.
    pub fn read(bytes: &[u8], alloc: Alloc<'a>) -> Result<NativePin<'a>, blaze_json::FromJsonError<Alloc<'a>>> {
        let mut pin: NativePin<'a> = blaze_json::from_slice_in(bytes, blaze_json::Limits::SHIPPED, alloc)?;
        pin.targets.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        Ok(pin)
    }

    /// The archive for `target`; a target the pin does not name is the caller's refusal.
    pub fn archive(&self, target: &str) -> Option<&Archive<'a>> {
        self.targets.iter().find(|(triple, _)| triple.as_str() == target).map(|(_, archive)| archive)
    }
}

impl<'a> FromValue<Alloc<'a>> for NativePin<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<NativePin<'a>, ShapeError<Alloc<'a>>> {
        let alloc = *c.alloc();
        c.fields(|f| {
            // Words for a person and where the archives came from: read, so the strict check
            // passes, and in no key (the archives' digests are).
            let _about: Option<String<Alloc<'a>>> = f.take_opt("about")?;
            let _source: Option<Value<Alloc<'a>>> = f.take_opt("source")?;
            let version: String<Alloc<'a>> = f.take("version")?;
            let release = f.cursor("release")?;
            let release_text = release.text()?;
            if !release_text.starts_with("https://") || !release_text.ends_with('/') {
                return Err(release.invalid("release URL", &Says("a release is an `https://` URL ending in `/`")));
            }
            let targets = f.cursor("targets")?;
            let mut read = Vec::new_in(alloc);
            targets.entries(|triple, archive| {
                read.push((String::from_str_in(triple, alloc), archive.get::<Archive<'a>>()?));
                Ok::<(), ShapeError<Alloc<'a>>>(())
            })?;
            if read.is_empty() {
                return Err(targets.invalid("target table", &Says("a pin names at least one target")));
            }
            Ok(NativePin { version, release: String::from_str_in(release_text, alloc), targets: read })
        })
    }
}

impl<'a> FromValue<Alloc<'a>> for Archive<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<Archive<'a>, ShapeError<Alloc<'a>>> {
        let alloc = *c.alloc();
        c.fields(|f| {
            let name = f.cursor("name")?;
            let name_text = name.text()?;
            if name_text.is_empty() || name_text.contains('/') || name_text.contains('\\') || name_text.starts_with('.') {
                return Err(name.invalid("archive name", &Says("a file name: not empty, no `/` or `\\`, not starting with `.`")));
            }
            let size: u64 = f.take("size")?;
            if size == 0 {
                return Err(f.cursor("size")?.invalid("archive size", &Says("an archive is not empty")));
            }
            let sha = f.cursor("sha256")?;
            let sha256 = hex32(sha.text()?).ok_or_else(|| sha.invalid("SHA-256", &Says("64 lowercase hex digits")))?;
            let top = match f.cursor_opt("top")? {
                None => None,
                Some(top) => {
                    let text = top.text()?;
                    if text.is_empty() || text.contains('/') || text == "." || text == ".." {
                        return Err(top.invalid("top folder", &Says("one folder name, no `/`, not `.` or `..`")));
                    }
                    Some(String::from_str_in(text, alloc))
                }
            };
            let tree_at = f.cursor("tree")?;
            let tree_text = tree_at.text()?;
            let tree = match tree_text {
                PENDING => TreePin::Pending,
                hex => TreePin::Blake3(hex32(hex).ok_or_else(|| tree_at.invalid("tree digest", &Says("64 lowercase hex digits, or \"PENDING\"")))?),
            };
            Ok(Archive { name: String::from_str_in(name_text, alloc), size, sha256, top, tree })
        })
    }
}

/// 64 lowercase hex digits as 32 bytes.
fn hex32(text: &str) -> Option<[u8; 32]> {
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let digit = |b: u8| match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    };
    let mut out = [0u8; 32];
    for (i, pair) in bytes.chunks_exact(2).enumerate() {
        out[i] = digit(pair[0])? << 4 | digit(pair[1])?;
    }
    Some(out)
}

#[cfg(test)]
mod tests;
