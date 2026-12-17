//! A workspace's pinned native inputs (docs/plan/design/native-inputs.md, D232): the root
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
//!
//! Packages can also opt into declarative C compilation with `[package.metadata.blaze.native]`
//! or name multiple C units with `[package.metadata.blaze.native.<name>]`.

use core::fmt;
use core::ops::Range;

use blaze_c::CDialect;
use blaze_data::{Cursor, FromValue, ShapeError, Value};
use blaze_own::cap::BrandedVec;
use blaze_own::{Alloc, BTreeMap, BrandedAlloc, LinearGuard, String, Vec};
use blaze_toml::{Document, Item};

pub use blaze_c::CSafetyMode;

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
    pub fn read(manifest: &Document<'_, '_>, alloc: Alloc<'a>) -> Result<NativeInputs<'a>, NativeRefused<'a>> {
        let mut inputs = Vec::new_in(alloc);
        let root = manifest.root();
        let Some(table) = root.get("workspace").and_then(|w| w.get("metadata")).and_then(|m| m.get("blaze")).and_then(|b| b.get("native")) else {
            return Ok(NativeInputs { inputs });
        };
        let value = table.to_value_in(alloc);
        let refuse = |at: &blaze_toml::Item<'_, '_, '_>, error: ShapeError<Alloc<'a>>| {
            let (line, column) = at.line_col();
            NativeRefused { line, column, span: at.span(), error }
        };
        let cursor = Cursor::root(&value, alloc);
        let map = cursor.map().map_err(|error| refuse(&table, error))?;
        let mut variables = BTreeMap::new_in(alloc);
        for (name, _) in map.iter() {
            let item = table.get(name).unwrap_or(table);
            let input = cursor.field(name).map_err(|error| refuse(&item, error))?;
            let read = read_input(name, &input, item).map_err(|error| refuse(&item, error))?;
            // One variable is set by one input: two would make the script's view depend on
            // which was laid last.
            if let Some(first) = variables.insert(read.env.clone_in(alloc), name) {
                let why = Twice { var: read.env.as_str(), first };
                return Err(refuse(&item, input.invalid("variable set by one native input", &why)));
            }
            inputs.push(read);
        }
        inputs.sort_unstable_by(|a: &NativeInput<'_>, b: &NativeInput<'_>| a.name.as_str().cmp(b.name.as_str()));
        Ok(NativeInputs { inputs })
    }

    /// The input called `name`.
    pub fn get(&self, name: &str) -> Option<&NativeInput<'a>> {
        let at = self.inputs.partition_point(|input| input.name.as_str() < name);
        self.inputs.get(at).filter(|input| input.name.as_str() == name)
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

fn read_input<'a>(name: &str, c: &Cursor<'_, '_, Alloc<'a>>, table: Item<'_, '_, '_>) -> Result<NativeInput<'a>, ShapeError<Alloc<'a>>> {
    let alloc = *c.alloc();
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-') {
        return Err(c.invalid("native input name", &Says("a name is lowercase ASCII letters, digits and `-`")));
    }
    c.fields(|f| {
        let pin = f.cursor("pin")?;
        // A TOML date becomes text during lowering. Only a quoted string denotes a path.
        if table.get("pin").is_some_and(|item| item.as_datetime().is_some()) {
            return Err(pin.invalid("TOML string", &Says("found a datetime")));
        }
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

/// A workspace-relative path without a root, drive prefix, NUL or ambiguous component.
fn relative_path(path: &str) -> Result<(), &'static str> {
    if !crate::layout::relative_path(path) {
        if path.contains('\0') {
            return Err("a path cannot contain a NUL byte");
        }
        return Err("a rooted or drive-prefixed path or one with `\\` cannot be used here");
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
            if relative_path(name_text).is_err() || name_text.contains('/') || name_text.starts_with('.') {
                return Err(name.invalid("archive name", &Says("one relative file name not starting with `.`")));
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
                    if relative_path(text).is_err() || text.contains('/') {
                        return Err(top.invalid("top folder", &Says("one relative folder name")));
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
    let mut digits = bytes.iter().copied();
    for octet in &mut out {
        *octet = digit(digits.next()?)? << 4 | digit(digits.next()?)?;
    }
    Some(out)
}

const PACKAGE_NATIVE: &str = "package.metadata.blaze.native";
const DEFAULT_C_UNIT: &str = "default";
const SOURCES: &str = "sources";
const INCLUDE_DIRS: &str = "include_dirs";
const DEFINES: &str = "defines";
const LINK_LIBS: &str = "link_libs";
const SAFETY: &str = "safety";
const DIALECT: &str = "std";
const C_UNIT_FIELDS: &[&str] = &[SOURCES, INCLUDE_DIRS, DEFINES, LINK_LIBS, SAFETY, DIALECT];

/// A package's declarative C units, sorted by name.
#[derive(Debug, PartialEq, Eq)]
pub struct PackageNativeC<'a> {
    pub units: Vec<NativeCUnit<'a>, Alloc<'a>>,
}

/// One native C unit. Source and include paths are relative to the package directory.
#[derive(Debug, PartialEq, Eq)]
pub struct NativeCUnit<'a> {
    pub name: String<Alloc<'a>>,
    pub sources: Vec<String<Alloc<'a>>, Alloc<'a>>,
    pub include_dirs: Vec<String<Alloc<'a>>, Alloc<'a>>,
    pub defines: Vec<NativeCDefine<'a>, Alloc<'a>>,
    pub link_libs: Vec<String<Alloc<'a>>, Alloc<'a>>,
    pub safety: CSafetyMode,
    pub dialect: Option<CDialect>,
}

/// A preprocessor definition spelled `NAME` or `NAME=VALUE` in the manifest.
#[derive(Debug, PartialEq, Eq)]
pub struct NativeCDefine<'a> {
    pub name: String<Alloc<'a>>,
    pub value: Option<String<Alloc<'a>>>,
}

/// Why a package's native table was refused, with its source location.
pub struct PackageNativeRefused<'a> {
    pub line: usize,
    pub column: usize,
    pub span: Range<usize>,
    pub error: ShapeError<Alloc<'a>>,
}

impl fmt::Display for PackageNativeRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Cargo.toml:{}:{}: [{PACKAGE_NATIVE}] {}", self.line, self.column, self.error)
    }
}

impl fmt::Debug for PackageNativeRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PackageNativeRefused({self})")
    }
}

impl core::error::Error for PackageNativeRefused<'_> {}

impl<'a> PackageNativeC<'a> {
    /// Read the package's C units, with the safety default selected by its edition.
    pub fn read(
        manifest: &Document<'_, '_>,
        edition: edition::PackageEdition,
        alloc: Alloc<'a>,
    ) -> Result<Self, PackageNativeRefused<'a>> {
        let mut units = Vec::new_in(alloc);
        let mut table = manifest.root();
        for key in PACKAGE_NATIVE.split('.') {
            let Some(child) = table.get(key) else {
                return Ok(Self { units });
            };
            table = child;
        }
        let value = table.to_value_in(alloc);
        let cursor = Cursor::root(&value, alloc);
        let default_safety = CSafetyMode::default_for_blaze_edition(edition.blaze.is_some());
        let refuse = |at: Item<'_, '_, '_>, error| {
            let (line, column) = at.line_col();
            PackageNativeRefused { line, column, span: at.span(), error }
        };
        let map = cursor.map().map_err(|error| refuse(table, error))?;
        // A named unit may use a field name, such as `sources`, as its table key.
        let flat_field = map.iter().any(|(key, value)| C_UNIT_FIELDS.contains(&key) && value.as_map().is_none());
        let only_scalar_fields = !map.is_empty() && map.iter().all(|(_, value)| value.as_map().is_none());
        if flat_field || only_scalar_fields {
            let unit = read_c_unit(DEFAULT_C_UNIT, &cursor, table, default_safety)
                .map_err(|error| refuse(table, error))?;
            units.push(unit);
        } else {
            for (name, _) in map.iter() {
                let at = table.get(name).unwrap_or(table);
                let unit = cursor.field(name).map_err(|error| refuse(at, error))?;
                units.push(read_c_unit(name, &unit, at, default_safety).map_err(|error| refuse(at, error))?);
            }
            units.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
        }
        Ok(Self { units })
    }

    /// Render a canonical TOML fragment for these units, with each resolved safety mode explicit.
    pub fn render_toml<'b>(&self, alloc: Alloc<'b>) -> String<Alloc<'b>> {
        let mut out = String::new_in(alloc);
        let mut define_text = String::new_in(alloc);
        for unit in self.units.iter() {
            if !out.is_empty() {
                out.push('\n');
            }
            out.push('[');
            out.push_str(PACKAGE_NATIVE);
            if self.units.len() != 1 || unit.name.as_str() != DEFAULT_C_UNIT {
                out.push('.');
                blaze_toml::write_key(unit.name.as_str(), &mut out);
            }
            out.push_str("]\n");
            write_c_list(&mut out, SOURCES, &unit.sources, |text, out| blaze_toml::write_string(text.as_str(), out));
            write_c_list(&mut out, INCLUDE_DIRS, &unit.include_dirs, |text, out| blaze_toml::write_string(text.as_str(), out));
            write_c_list(&mut out, DEFINES, &unit.defines, |define, out| {
                define_text.clear();
                define_text.push_str(define.name.as_str());
                if let Some(value) = &define.value {
                    define_text.push('=');
                    define_text.push_str(value.as_str());
                }
                blaze_toml::write_string(define_text.as_str(), out);
            });
            write_c_list(&mut out, LINK_LIBS, &unit.link_libs, |text, out| blaze_toml::write_string(text.as_str(), out));
            write_c_text(&mut out, SAFETY, unit.safety.as_str());
            if let Some(dialect) = unit.dialect {
                write_c_text(&mut out, DIALECT, dialect.as_str());
            }
        }
        out
    }
}

fn check_c_unit_fields<'a>(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<(), ShapeError<Alloc<'a>>> {
    c.fields(|f| {
        for key in C_UNIT_FIELDS {
            let _known = f.cursor_opt(key)?;
        }
        Ok(())
    })
}

fn read_c_unit<'a>(
    name: &str,
    c: &Cursor<'_, '_, Alloc<'a>>,
    table: Item<'_, '_, '_>,
    default_safety: CSafetyMode,
) -> Result<NativeCUnit<'a>, ShapeError<Alloc<'a>>> {
    // Validate the shape first so an unknown key is reported even when `sources` is absent.
    check_c_unit_fields(c)?;

    let alloc = *c.alloc();
    let path = |entry: &Cursor<'_, '_, Alloc<'a>>, text: &str| {
        relative_path(text).map_err(|why| entry.invalid("package-relative path", &Says(why)))?;
        Ok(String::from_str_in(text, alloc))
    };
    let sources = read_c_list(c, table, SOURCES, path)?;
    if sources.is_empty() {
        return Err(c.field(SOURCES)?.invalid("source list", &Says("a C unit needs at least one source")));
    }
    let include_dirs = read_c_list(c, table, INCLUDE_DIRS, path)?;
    let defines = read_c_list(c, table, DEFINES, |entry, text| {
        let (name, value) = match text.split_once('=') {
            Some((name, value)) => (name, Some(value)),
            None => (text, None),
        };
        let mut chars = name.chars();
        if !chars.next().is_some_and(|c| c == '_' || blaze_unicode::is_xid_start(c))
            || !chars.all(blaze_unicode::is_xid_continue)
        {
            return Err(entry.invalid("C definition", &Says("expected a C identifier as NAME or NAME=VALUE")));
        }
        Ok(NativeCDefine {
            name: String::from_str_in(name, alloc),
            value: value.map(|value| String::from_str_in(value, alloc)),
        })
    })?;
    if defines.len() > 1 {
        BrandedAlloc::scope(alloc, |cx| {
            let names = BrandedVec::with_capacity_in(cx, defines.len().min(crate::MAX_INITIAL_CAPACITY));
            let mut names = LinearGuard::new(names, |v| v.free(cx));
            for (index, define) in defines.iter().enumerate() {
                names.push(cx, (define.name.as_str(), index));
            }
            names.as_mut_slice().sort_unstable();
            for (left, right) in names.iter().zip(names.iter().skip(1)) {
                if left.0 == right.0 {
                    return Err(c.field(DEFINES)?.index(right.1)?.invalid("C definition", &Says("name already defined")));
                }
            }
            Ok(())
        })?;
    }
    let link_libs = read_c_list(c, table, LINK_LIBS, |entry, text| {
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'+' | b'-')) {
            return Err(entry.invalid("library name", &Says("expected one or more ASCII letters, digits, `_`, `+` or `-`")));
        }
        Ok(String::from_str_in(text, alloc))
    })?;
    let safety = match c.field_opt(SAFETY)? {
        None => default_safety,
        Some(safety) => CSafetyMode::parse(safety.text()?)
            .ok_or_else(|| safety.invalid("C safety mode", &Says("expected `checked`, `raw` or `sfi`")))?,
    };
    let dialect = match c.field_opt(DIALECT)? {
        None => None,
        Some(dialect) => {
            let index = dialect.one_of(&CDialect::ALL.map(CDialect::as_str))?;
            Some(*CDialect::ALL.get(index).ok_or_else(|| dialect.invalid("C dialect", &Says("unknown dialect")))?)
        }
    };
    Ok(NativeCUnit { name: String::from_str_in(name, alloc), sources, include_dirs, defines, link_libs, safety, dialect })
}

fn read_c_list<'a, T>(
    c: &Cursor<'_, '_, Alloc<'a>>,
    table: Item<'_, '_, '_>,
    key: &str,
    mut read: impl FnMut(&Cursor<'_, '_, Alloc<'a>>, &str) -> Result<T, ShapeError<Alloc<'a>>>,
) -> Result<Vec<T, Alloc<'a>>, ShapeError<Alloc<'a>>> {
    let mut list = Vec::new_in(*c.alloc());
    if let Some(field) = c.field_opt(key)? {
        let mut items = table.get(key).into_iter().flat_map(|item| item.children());
        field.each(|entry| {
            // Lowering a TOML datetime produces text, but these lists take only quoted strings.
            if items.next().is_some_and(|item| item.as_datetime().is_some()) {
                return Err(entry.invalid("TOML string", &Says("found a datetime")));
            }
            list.push(read(&entry, entry.text()?)?);
            Ok::<(), ShapeError<Alloc<'a>>>(())
        })?;
    }
    Ok(list)
}

fn write_c_list<'a, T>(
    out: &mut String<Alloc<'a>>,
    key: &str,
    values: &[T],
    mut write: impl FnMut(&T, &mut String<Alloc<'a>>),
) {
    if values.is_empty() {
        return;
    }
    out.push_str(key);
    out.push_str(" = [");
    for (index, value) in values.iter().enumerate() {
        if index != 0 {
            out.push_str(", ");
        }
        write(value, out);
    }
    out.push_str("]\n");
}

fn write_c_text(out: &mut String<Alloc<'_>>, key: &str, value: &str) {
    out.push_str(key);
    out.push_str(" = ");
    blaze_toml::write_string(value, out);
    out.push('\n');
}

#[cfg(test)]
mod tests;
