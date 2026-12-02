//! Explicit workspace allowlist for `unsafe` build scripts and proc-macros: the root manifest's
//! `[workspace.metadata.blaze.unsafe-scripts]` table, read strictly.
//!
//! ```toml
//! [workspace.metadata.blaze.unsafe-scripts]
//! my-sys = { reason = "links vendored C library", kind = "build-script" }
//!
//! [workspace.metadata.blaze.unsafe-scripts."my-macro@1.2.3"]
//! reason = "uses raw pointer table"
//! kind = "proc-macro"
//!
//! [workspace.metadata.blaze.unsafe-scripts.other]
//! version = "0.4.0"
//! reason = "legacy codegen script"
//! ```
//!
//! Every entry requires a non-empty `reason`, accepts an optional exact SemVer `version` (either
//! via `"pkg@version"` or `version = "..."`, not both) and an optional `kind` (`"build-script"`,
//! `"proc-macro"`, or `"both"`, defaulting to `"both"`). Unknown keys, empty reasons, invalid
//! kinds, invalid package names or versions, and duplicate `(package, version)` entries are
//! refused with exact line/column locations (rule 3).
//!
//! Cache-key helpers ([`UnsafeScriptAllowlist::policy_digest_for`] and
//! [`UnsafeScriptAllowlist::canonical_policy`] / [`UnsafeScriptAllowlist::write_canonical_policy`])
//! are canonical and ignore free-form `reason` text and TOML key order (rule 21).

use core::alloc::Allocator;
use core::fmt;
use core::ops::Range;

use blaze_data::{Cursor, Shape, ShapeError};
use blaze_own::{Alloc, String, Vec};
use blaze_semver::{Limits as SemverLimits, Version};
use blaze_toml::Document;

const KIND_NAMES: &[&str] = &["build-script", "proc-macro", "both"];
const KNOWN_FIELDS: &[&str] = &["reason", "version", "kind"];

/// Which execution surface an allowlisted package may run with `unsafe`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum UnsafeScriptKind {
    /// Only `build.rs` build scripts.
    BuildScript,
    /// Only proc-macro crates.
    ProcMacro,
    /// Both `build.rs` build scripts and proc-macro crates (the default).
    #[default]
    Both,
}

impl UnsafeScriptKind {
    /// The canonical TOML spelling of this kind.
    pub const fn as_str(self) -> &'static str {
        match self {
            UnsafeScriptKind::BuildScript => "build-script",
            UnsafeScriptKind::ProcMacro => "proc-macro",
            UnsafeScriptKind::Both => "both",
        }
    }

    /// Whether an allowlist entry of `self` authorizes a request of `requested`.
    pub const fn allows(self, requested: UnsafeScriptKind) -> bool {
        match (self, requested) {
            (
                UnsafeScriptKind::Both,
                UnsafeScriptKind::BuildScript | UnsafeScriptKind::ProcMacro | UnsafeScriptKind::Both,
            )
            | (UnsafeScriptKind::BuildScript, UnsafeScriptKind::BuildScript)
            | (UnsafeScriptKind::ProcMacro, UnsafeScriptKind::ProcMacro) => true,
            (UnsafeScriptKind::BuildScript, UnsafeScriptKind::ProcMacro | UnsafeScriptKind::Both)
            | (UnsafeScriptKind::ProcMacro, UnsafeScriptKind::BuildScript | UnsafeScriptKind::Both) => false,
        }
    }
}

impl fmt::Display for UnsafeScriptKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One `[workspace.metadata.blaze.unsafe-scripts.<pkg>]` (or `"<pkg>@<version>"`) entry.
#[derive(Debug)]
pub struct UnsafeScriptEntry<'a> {
    /// Cargo package name (validated by [`crate::names::package_name`]).
    pub package: String<Alloc<'a>>,
    /// Optional exact SemVer version pin (from `"pkg@version"` or `version = "..."`).
    pub version: Option<String<Alloc<'a>>>,
    /// Which execution surface (`build-script`, `proc-macro`, or `both`) is allowed.
    pub kind: UnsafeScriptKind,
    /// Required human-readable justification (non-empty after trimming); ignored by cache keys.
    pub reason: String<Alloc<'a>>,
}

impl UnsafeScriptEntry<'_> {
    /// Whether this entry authorizes `(pkg, version, kind)`.
    pub fn matches(&self, pkg: &str, version: &str, kind: UnsafeScriptKind) -> bool {
        self.package.as_str() == pkg
            && self.kind.allows(kind)
            && match &self.version {
                None => true,
                Some(pinned) => pinned.as_str() == version,
            }
    }

    /// The `reason`-free canonical policy tuple for this entry (rule 21).
    pub fn canonical(&self) -> CanonicalPolicyEntry<'_> {
        CanonicalPolicyEntry {
            package: self.package.as_str(),
            version: self.version.as_ref().map(|v| v.as_str()),
            kind: self.kind,
        }
    }
}

/// Canonical, `reason`-free policy tuple for one allowlist entry (for rule-21 cache keys and
/// policy-equivalence comparisons).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CanonicalPolicyEntry<'a> {
    pub package: &'a str,
    pub version: Option<&'a str>,
    pub kind: UnsafeScriptKind,
}

/// Iterator over [`CanonicalPolicyEntry`] values in canonical sorted order, omitting free-form
/// `reason` text (rule 21).
pub struct CanonicalPolicyIter<'s, 'a> {
    iter: core::slice::Iter<'s, UnsafeScriptEntry<'a>>,
}

impl<'s, 'a> Iterator for CanonicalPolicyIter<'s, 'a> {
    type Item = CanonicalPolicyEntry<'s>;

    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next().map(UnsafeScriptEntry::canonical)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }
}

impl ExactSizeIterator for CanonicalPolicyIter<'_, '_> {}

/// Every `[workspace.metadata.blaze.unsafe-scripts]` entry the root manifest declares, stored in
/// canonical sorted order by `(package, version)`.
#[derive(Debug)]
pub struct UnsafeScriptAllowlist<'a> {
    pub entries: Vec<UnsafeScriptEntry<'a>, Alloc<'a>>,
}

/// Why the root manifest's `unsafe-scripts` table was refused: where (exact 1-based line and
/// column) and the value's path under `workspace.metadata.blaze.unsafe-scripts`, with why.
pub struct UnsafeScriptsRefused<'a> {
    pub line: usize,
    pub column: usize,
    pub span: Range<usize>,
    pub error: ShapeError<Alloc<'a>>,
}

impl fmt::Display for UnsafeScriptsRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Cargo.toml:{}:{}: [workspace.metadata.blaze.unsafe-scripts] {}",
            self.line, self.column, self.error
        )
    }
}

impl fmt::Debug for UnsafeScriptsRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UnsafeScriptsRefused({self})")
    }
}

impl core::error::Error for UnsafeScriptsRefused<'_> {}

impl<'a> UnsafeScriptAllowlist<'a> {
    /// An empty allowlist authorizing no `unsafe` scripts or proc-macros.
    pub fn empty_in(alloc: Alloc<'a>) -> UnsafeScriptAllowlist<'a> {
        UnsafeScriptAllowlist { entries: Vec::new_in(alloc) }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Reads `[workspace.metadata.blaze.unsafe-scripts]` from the workspace root `manifest`;
    /// returns an empty allowlist when the table is absent.
    pub fn read<A: Allocator>(
        manifest: &Document<'_, A>,
        alloc: Alloc<'a>,
    ) -> Result<UnsafeScriptAllowlist<'a>, UnsafeScriptsRefused<'a>> {
        let mut entries = Vec::new_in(alloc);
        let root = manifest.root();
        let Some(table) = root
            .get("workspace")
            .and_then(|w| w.get("metadata"))
            .and_then(|m| m.get("blaze"))
            .and_then(|b| b.get("unsafe-scripts"))
        else {
            return Ok(UnsafeScriptAllowlist { entries });
        };
        let value = table.to_value_in(alloc);
        let cursor = Cursor::root(&value, alloc);
        let map = cursor.map().map_err(|error| refuse(&table, error))?;
        for (raw_key, _) in map.iter() {
            let item = table.get(raw_key).unwrap_or(table);
            let entry_cursor = cursor.field(raw_key).map_err(|error| refuse(&item, error))?;
            let entry = read_entry(raw_key, &entry_cursor, &item)?;
            if let Some(first) = entries.iter().find(|other: &&UnsafeScriptEntry<'_>| {
                other.package.as_str() == entry.package.as_str()
                    && other.version.as_ref().map(|v| v.as_str())
                        == entry.version.as_ref().map(|v| v.as_str())
            }) {
                let why = DuplicateEntry {
                    package: first.package.as_str(),
                    version: first.version.as_ref().map(|v| v.as_str()),
                };
                return Err(refuse(&item, entry_cursor.invalid("unique unsafe-scripts entry", &why)));
            }
            entries.push(entry);
        }
        entries.sort_unstable_by(|a: &UnsafeScriptEntry<'_>, b: &UnsafeScriptEntry<'_>| {
            a.package.as_str().cmp(b.package.as_str()).then_with(|| {
                a.version
                    .as_ref()
                    .map(|v| v.as_str())
                    .cmp(&b.version.as_ref().map(|v| v.as_str()))
            })
        });
        Ok(UnsafeScriptAllowlist { entries })
    }

    /// Returns the allowlist entry authorizing `(pkg, version, kind)`, if any.
    ///
    /// Prefers an exact version-pinned entry over an unpinned entry for `pkg` when both authorize
    /// `kind`.
    pub fn matches(
        &self,
        pkg: &str,
        version: &str,
        kind: UnsafeScriptKind,
    ) -> Option<&UnsafeScriptEntry<'a>> {
        let mut unpinned: Option<&UnsafeScriptEntry<'a>> = None;
        for entry in self.entries.iter() {
            if entry.package.as_str() != pkg || !entry.kind.allows(kind) {
                continue;
            }
            match &entry.version {
                Some(pinned) if pinned.as_str() == version => return Some(entry),
                Some(_) => {}
                None => {
                    if unpinned.is_none() {
                        unpinned = Some(entry);
                    }
                }
            }
        }
        unpinned
    }

    /// Deterministic per-item policy bit for rule-21 cache keys: `true` iff `(pkg, version, kind)`
    /// is allowlisted. Ignores free-form `reason` text, TOML key order, and unrelated entries.
    pub fn policy_digest_for(&self, pkg: &str, version: &str, kind: UnsafeScriptKind) -> bool {
        self.matches(pkg, version, kind).is_some()
    }

    /// Iterates the canonical sorted policy entries without free-form `reason` text (rule 21).
    pub fn canonical_policy<'s>(&'s self) -> CanonicalPolicyIter<'s, 'a> {
        CanonicalPolicyIter { iter: self.entries.iter() }
    }

    /// Writes the canonical sorted policy (excluding free-form `reason` text) to `out`.
    ///
    /// Emits one line per entry (`<pkg>[@<version>]\t<kind>\n`) in sorted `(package, version)`
    /// order. Independent of TOML key order, `"pkg@ver"` vs `version = "..."` spelling, and
    /// `reason` wording.
    pub fn write_canonical_policy(&self, out: &mut impl fmt::Write) -> fmt::Result {
        for entry in self.canonical_policy() {
            out.write_str(entry.package)?;
            if let Some(ver) = entry.version {
                out.write_char('@')?;
                out.write_str(ver)?;
            }
            out.write_char('\t')?;
            out.write_str(entry.kind.as_str())?;
            out.write_char('\n')?;
        }
        Ok(())
    }

    /// Whether two allowlists represent the exact same policy, ignoring `reason` text and original
    /// TOML declaration order.
    pub fn policy_eq(&self, other: &UnsafeScriptAllowlist<'_>) -> bool {
        self.canonical_policy().eq(other.canonical_policy())
    }
}

fn refuse<'a, A: Allocator>(
    at: &blaze_toml::Item<'_, '_, A>,
    error: ShapeError<Alloc<'a>>,
) -> UnsafeScriptsRefused<'a> {
    let (line, column) = at.line_col();
    UnsafeScriptsRefused { line, column, span: at.span(), error }
}

enum FieldRefusal<'a> {
    AtField { field: &'static str, error: ShapeError<Alloc<'a>> },
    AtEntry(ShapeError<Alloc<'a>>),
}

impl<'a> From<ShapeError<Alloc<'a>>> for FieldRefusal<'a> {
    fn from(error: ShapeError<Alloc<'a>>) -> Self {
        FieldRefusal::AtEntry(error)
    }
}

struct DuplicateEntry<'t> {
    package: &'t str,
    version: Option<&'t str>,
}

impl fmt::Display for DuplicateEntry<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.version {
            Some(ver) => write!(
                f,
                "duplicate allowlist entry for `{}` pinned to version `{ver}`",
                self.package
            ),
            None => write!(f, "duplicate allowlist entry for `{}`", self.package),
        }
    }
}

struct VersionAlreadyPinned<'t> {
    key: &'t str,
    key_version: &'t str,
}

impl fmt::Display for VersionAlreadyPinned<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "version `{}` is already pinned in the table key `{}`",
            self.key_version, self.key
        )
    }
}

/// Words, for [`Cursor::invalid`].
struct Says(&'static str);

impl fmt::Display for Says {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

fn read_entry<'a, A: Allocator>(
    raw_key: &str,
    c: &Cursor<'_, '_, Alloc<'a>>,
    item: &blaze_toml::Item<'_, '_, A>,
) -> Result<UnsafeScriptEntry<'a>, UnsafeScriptsRefused<'a>> {
    let alloc = *c.alloc();
    let (pkg_name, key_version) = match raw_key.split_once('@') {
        Some((pkg, ver)) => (pkg, Some(ver)),
        None => (raw_key, None),
    };
    if crate::names::package_name(pkg_name).is_err() {
        return Err(refuse(
            item,
            c.invalid("package name", &Says("not a package name cargo accepts")),
        ));
    }
    if let Some(ver) = key_version {
        if let Err(err) = Version::parse_in(ver, SemverLimits::CARGO, alloc) {
            return Err(refuse(item, c.invalid("semver version", &err)));
        }
    }
    c.fields(|f| {
        let reason_cursor = f
            .cursor("reason")
            .map_err(|error| FieldRefusal::AtField { field: "reason", error })?;
        let reason_text = reason_cursor
            .text()
            .map_err(|error| FieldRefusal::AtField { field: "reason", error })?;
        if reason_text.trim().is_empty() {
            return Err(FieldRefusal::AtField {
                field: "reason",
                error: reason_cursor.invalid(
                    "non-empty reason",
                    &Says("`reason` must not be empty or whitespace-only"),
                ),
            });
        }

        let field_version = match f.cursor_opt("version")? {
            None => None,
            Some(ver_cursor) => {
                let ver_text = ver_cursor
                    .text()
                    .map_err(|error| FieldRefusal::AtField { field: "version", error })?;
                if let Err(err) = Version::parse_in(ver_text, SemverLimits::CARGO, alloc) {
                    return Err(FieldRefusal::AtField {
                        field: "version",
                        error: ver_cursor.invalid("semver version", &err),
                    });
                }
                if let Some(kv) = key_version {
                    let why = VersionAlreadyPinned { key: raw_key, key_version: kv };
                    return Err(FieldRefusal::AtField {
                        field: "version",
                        error: ver_cursor.invalid("single version pin", &why),
                    });
                }
                Some(ver_text)
            }
        };

        let kind = match f.cursor_opt("kind")? {
            None => UnsafeScriptKind::Both,
            Some(kind_cursor) => {
                let idx = kind_cursor
                    .one_of(KIND_NAMES)
                    .map_err(|error| FieldRefusal::AtField { field: "kind", error })?;
                match idx {
                    0 => UnsafeScriptKind::BuildScript,
                    1 => UnsafeScriptKind::ProcMacro,
                    2 => UnsafeScriptKind::Both,
                    _ => unreachable!("KIND_NAMES has 3 entries"),
                }
            }
        };

        let version = key_version.or(field_version).map(|v| String::from_str_in(v, alloc));
        Ok(UnsafeScriptEntry {
            package: String::from_str_in(pkg_name, alloc),
            version,
            kind,
            reason: String::from_str_in(reason_text, alloc),
        })
    })
    .map_err(|failure| match failure {
        FieldRefusal::AtField { field, error } => {
            let at = item.get(field).unwrap_or(*item);
            refuse(&at, error)
        }
        FieldRefusal::AtEntry(error) => {
            let at = if let Shape::UnknownFields { .. } = error.shape {
                item.children()
                    .find(|child| !KNOWN_FIELDS.contains(&child.key()))
                    .unwrap_or(*item)
            } else {
                *item
            };
            refuse(&at, error)
        }
    })
}

#[cfg(test)]
mod tests;
