//! One manifest's text to what the layout needs of it, read once when the text is handed in:
//! `[workspace]` (members, exclude, the package fields and dependencies it offers) and
//! `[package]` (name, edition, targets, dependencies, features), every piece with the byte
//! range of its line. Nothing here knows another manifest or a file.

use blaze_own::cap::{BrandedVec, Vec as CapVec};
use blaze_own::{Alloc, BTreeMap, BrandedAlloc, DropWith, LinearGuard, String, Vec, replace_linear, take_option};
use blaze_semver::{Limits as VersionLimits, Version, VersionReq};
use blaze_toml::{Document, Item, Kind, Limits, Origin};
use edition::PackageEdition;

use super::meta::{AUTHORS, LICENSE_FILE, META_KEYS, README};
use super::{DepKind, ExtraKind, Feature, LayoutError, ManifestId, Span, Text};

type It<'d, 't, 'id> = Item<'d, 't, 'id>;
type Release<'a> = (Text<'a>, Version<Alloc<'a>>);

/// Keep partially parsed rows owned across every validation exit.
fn pending_rows<'a, T>(alloc: Alloc<'a>) -> LinearGuard<CapVec<T>, impl FnOnce(CapVec<T>) + 'a> {
    LinearGuard::new(CapVec::new(), move |rows: CapVec<T>| rows.drop_with(alloc))
}

/// A single Cargo feature name, without dependency activation or forwarding syntax.
fn feature_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else { return false };
    (first == '_' || first.is_ascii_digit() || blaze_unicode::is_xid_start(first))
        && chars.all(|ch| matches!(ch, '-' | '+' | '.') || blaze_unicode::is_xid_continue(ch))
}

/// A target name can become part of an inferred filename or output path.
fn target_name(name: &str) -> bool {
    !matches!(name, "" | "." | "..")
        && !name.contains(['/', '\\', ':'])
        && !name.chars().any(|ch| ch.is_control() || ch.is_whitespace())
}

/// What a manifest's `[workspace]` says.
pub(super) struct RawWorkspace<'a> {
    /// `members`, each with the range of its entry; `None` when the key is absent.
    pub members: Option<CapVec<(Text<'a>, Span)>>,
    /// Normalized literal prefixes for exclusion. Explicit membership takes precedence.
    prefixes: BTreeMap<Text<'a>, bool, Alloc<'a>>,
    /// Glob suffixes indexed by their literal directory. Each ends with an additional
    /// `/**` so a match on a directory can cover its subtree without rescanning every parent.
    globs: BTreeMap<Text<'a>, CapVec<(Text<'a>, Span)>, Alloc<'a>>,
    /// `workspace.package.edition`, read.
    pub edition: Option<PackageEdition>,
    /// Sorted by key once for every inherited edge.
    dependencies: CapVec<RawDep<'a>>,
    /// `workspace.package.version`.
    pub version: Option<Release<'a>>,
    /// `workspace.package`'s metadata keys ([`META_KEYS`]' order), each in the form a crate
    /// reads it ([`Reader::meta_value`]); `None` where the root does not offer the key.
    pub meta: [Option<Text<'a>>; 8],
    /// `workspace.resolver`, as written, with its line.
    pub resolver: Option<(Text<'a>, Span)>,
}

impl Drop for RawWorkspace<'_> {
    fn drop(&mut self) {
        let alloc = *self.globs.allocator();
        take_option(&mut self.members).drop_with(alloc);
        with alloc = alloc {
            for patterns in self.globs.values_mut() {
                replace_linear(patterns, CapVec::new()).drop_with(alloc);
            }
        }
        replace_linear(&mut self.dependencies, CapVec::new()).drop_with(alloc);
    }
}

fn exclusion_pattern<'p, 'a>(pattern: &'p str, at: Span) -> Result<blaze_glob::PathPattern<'p>, LayoutError<'a>> {
    use blaze_glob::PathPatternError;
    blaze_glob::PathPattern::new(pattern).map_err(|error| LayoutError::Expected {
        at,
        key: "workspace.exclude",
        kind: match error {
            PathPatternError::Empty => "a nonempty path pattern",
            PathPatternError::UnclosedClass { .. } => "a pattern with a closing `]` for each character class",
            PathPatternError::UnknownClass { .. } => "a pattern with known POSIX character classes",
            PathPatternError::TrailingEscape { .. } => "a pattern without a trailing escape",
            PathPatternError::SlashInToken { .. } => "a pattern with unescaped slashes outside character classes",
        },
    })
}

impl<'a> RawWorkspace<'a> {
    pub(super) fn excluded(&self, dir: &str) -> Result<bool, LayoutError<'a>> {
        if self.prefixes.is_empty() && self.globs.is_empty() {
            return Ok(false);
        }
        let mut excluded = false;
        let mut base = dir;
        loop {
            match self.prefixes.get(base) {
                Some(true) => return Ok(false),
                Some(false) => excluded = true,
                None => {}
            }
            if !excluded {
                if let Some(patterns) = self.globs.get(base) {
                    // `base` is an ancestor of `dir`. A match excludes its entire subtree,
                    // unless an explicit member wins higher up in the prefix index.
                    for (subtree, at) in patterns.iter() {
                        let invalid = || LayoutError::Expected { at: *at, key: "workspace.exclude", kind: "a valid path pattern" };
                        let tail = dir.strip_prefix(base).ok_or_else(invalid)?.trim_start_matches('/');
                        let direct = subtree.strip_suffix("/**").ok_or_else(invalid)?;
                        // A trailing `/**` requires at least one more segment.
                        if exclusion_pattern(direct, *at)?.matches(tail) || exclusion_pattern(subtree, *at)?.matches(tail) {
                            excluded = true;
                            break;
                        }
                    }
                }
            }
            let Some(up) = super::parent(base) else { return Ok(excluded) };
            base = up;
        }
    }

    pub(super) fn dependency(&self, key: &str) -> Option<&RawDep<'a>> {
        match self.dependencies.binary_search_by(|dep| dep.key.as_str().cmp(key)) {
            Ok(index) => self.dependencies.get(index),
            Err(_) => None,
        }
    }
}

/// A package's metadata key ([`META_KEYS`]) as written.
pub(super) enum RawMeta<'a> {
    Absent,
    /// The value in the form a crate reads it ([`Reader::meta_value`]).
    Written(Text<'a>),
    /// `key.workspace = true`: the line that asks.
    Inherited(Span),
}

/// A package's `build` key as written.
pub(super) enum RawBuild<'a> {
    /// Discover `build.rs` if present. Keep the line of an explicit `build = true`
    /// so edition policy can refuse it even when the file is absent.
    Auto(Option<Span>),
    /// `build = false`.
    None,
    /// `build = "path"`, with its line.
    Path(Text<'a>, Span),
}

/// A package's `version` as written.
pub(super) enum RawVersion<'a> {
    Absent,
    Written(Release<'a>),
    /// `version.workspace = true`: the line that asks.
    Inherited(Span),
}

/// A package's `edition` as written.
pub(super) enum RawEdition {
    Absent,
    Written(PackageEdition, Span),
    /// `edition.workspace = true`: the line that asks.
    Inherited(Span),
}

/// A `[lib]` or `[[bin]]` table.
pub(super) struct RawTarget<'a> {
    pub name: Option<Text<'a>>,
    pub path: Option<Text<'a>>,
    pub proc_macro: bool,
    /// A positive underscored declaration hidden by Cargo's hyphenated spelling.
    pub shadowed_proc_macro: bool,
    /// `doctest` on `[lib]`; `None` when not written (Cargo defaults to `true` for `[lib]`).
    pub doctest: Option<bool>,
    /// `required-features`; empty when not written (the Cargo Book, "Cargo Targets", "The
    /// `required-features` field": "specifies which features the target needs in order to be
    /// built"; it has an effect on `[[bin]]`, `[[example]]`, `[[test]]` and `[[bench]]`).
    pub required_features: Vec<Text<'a>, Alloc<'a>>,
    pub span: Span,
}

/// A `[[test]]`, `[[example]]` or `[[bench]]` table, as written.
pub(super) struct RawExtra<'a> {
    pub kind: ExtraKind,
    pub name: Option<Text<'a>>,
    pub path: Option<Text<'a>>,
    pub harness: Option<bool>,
    pub test: Option<bool>,
    /// `required-features`; empty when not written.
    pub required_features: Vec<Text<'a>, Alloc<'a>>,
    pub span: Span,
}

/// What a manifest's `[package]` says.
pub(super) struct RawPackage<'a> {
    alloc: Alloc<'a>,
    pub span: Span,
    pub name: Text<'a>,
    pub edition: RawEdition,
    /// `package.workspace`: the root's directory, relative to this one.
    pub workspace: Option<(Text<'a>, Span)>,
    pub autolib: bool,
    pub autobins: Option<bool>,
    pub lib: Option<RawTarget<'a>>,
    pub bins: CapVec<RawTarget<'a>>,
    /// `autotests`, `autoexamples`, `autobenches` as written.
    pub autotests: Option<bool>,
    pub autoexamples: Option<bool>,
    pub autobenches: Option<bool>,
    /// The `[[test]]`, `[[example]]` and `[[bench]]` tables, in that order, each in written order.
    pub extras: CapVec<RawExtra<'a>>,
    pub dependencies: CapVec<RawDep<'a>>,
    pub underscored_table: Option<Span>,
    pub features: CapVec<Feature<'a>>,
    pub build: RawBuild<'a>,
    pub links: Option<Text<'a>>,
    pub version: RawVersion<'a>,
    /// The metadata keys, in [`META_KEYS`]' order.
    pub meta: [RawMeta<'a>; 8],
    /// `package.resolver`, as written, with its line.
    pub resolver: Option<(Text<'a>, Span)>,
}

impl Drop for RawPackage<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.bins, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.extras, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.dependencies, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.features, CapVec::new()).drop_with(self.alloc);
    }
}

/// A git dependency's reference.
#[derive(Clone)]
pub enum GitRef<'a> {
    DefaultBranch,
    Branch(Text<'a>),
    Tag(Text<'a>),
    Rev(Text<'a>),
}

impl<'a> GitRef<'a> {
    pub(super) fn clone_in(&self, alloc: Alloc<'a>) -> GitRef<'a> {
        match self {
            GitRef::DefaultBranch => GitRef::DefaultBranch,
            GitRef::Branch(s) => GitRef::Branch(s.clone_in(alloc)),
            GitRef::Tag(s) => GitRef::Tag(s.clone_in(alloc)),
            GitRef::Rev(s) => GitRef::Rev(s.clone_in(alloc)),
        }
    }
}

/// One artifact kind requested by a `-Z bindeps` dependency (`artifact = "..."` or
/// `artifact = [...]`).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ArtifactKind<'a> {
    /// `artifact = "bin"`: all binary targets of the dependency.
    Bin,
    /// `artifact = "bin:<name>"`: a specific binary target of the dependency.
    BinName(Text<'a>),
    /// `artifact = "cdylib"`.
    Cdylib,
    /// `artifact = "staticlib"`.
    Staticlib,
}

impl<'a> ArtifactKind<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> ArtifactKind<'b> {
        match self {
            ArtifactKind::Bin => ArtifactKind::Bin,
            ArtifactKind::BinName(name) => ArtifactKind::BinName(String::from_str_in(name.as_str(), alloc)),
            ArtifactKind::Cdylib => ArtifactKind::Cdylib,
            ArtifactKind::Staticlib => ArtifactKind::Staticlib,
        }
    }

    pub fn push_to(&self, out: &mut Text<'_>) {
        match self {
            ArtifactKind::Bin => out.push_str("bin"),
            ArtifactKind::BinName(name) => {
                out.push_str("bin:");
                out.push_str(name.as_str());
            }
            ArtifactKind::Cdylib => out.push_str("cdylib"),
            ArtifactKind::Staticlib => out.push_str("staticlib"),
        }
    }

    pub fn describe_in<'b>(&self, alloc: Alloc<'b>) -> Text<'b> {
        let mut out = String::new_in(alloc);
        self.push_to(&mut out);
        out
    }
}

/// A `-Z bindeps` artifact dependency specification parsed from a dependency table
/// (`artifact = ...`, optional `lib = true|false`, optional `target = "..."`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ArtifactSpec<'a> {
    /// One or more requested artifact kinds (`bin`, `bin:<name>`, `cdylib`, `staticlib`),
    /// never empty.
    pub kinds: Vec<ArtifactKind<'a>, Alloc<'a>>,
    /// Whether the dependency's library target is also linked (`lib = true`; Cargo defaults
    /// to `false` when `artifact` is specified).
    pub lib: bool,
    /// Optional artifact build target (`target = "target"` or a target triple such as
    /// `"wasm32-unknown-unknown"`).
    pub target: Option<Text<'a>>,
}

impl<'a> ArtifactSpec<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> ArtifactSpec<'b> {
        let mut kinds = Vec::with_capacity_in(self.kinds.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
        for kind in self.kinds.iter() {
            kinds.push(kind.clone_in(alloc));
        }
        ArtifactSpec {
            kinds,
            lib: self.lib,
            target: self.target.as_ref().map(|t| String::from_str_in(t.as_str(), alloc)),
        }
    }

    pub fn push_to(&self, out: &mut Text<'_>) {
        if let [only] = self.kinds.as_slice() {
            out.push_str("artifact = \"");
            only.push_to(out);
            out.push('"');
        } else {
            out.push_str("artifact = [");
            for (i, kind) in self.kinds.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push('"');
                kind.push_to(out);
                out.push('"');
            }
            out.push(']');
        }
        if self.lib {
            out.push_str(", lib = true");
        }
        if let Some(target) = &self.target {
            out.push_str(", target = \"");
            out.push_str(target.as_str());
            out.push('"');
        }
    }

    pub fn describe_in<'b>(&self, alloc: Alloc<'b>) -> Text<'b> {
        let mut out = String::new_in(alloc);
        self.push_to(&mut out);
        out
    }
}

/// One dependency as written.
pub(super) struct RawDep<'a> {
    pub key: Text<'a>,
    pub kind: DepKind,
    pub target: Option<Text<'a>>,
    pub package: Option<Text<'a>>,
    pub version: Option<Text<'a>>,
    /// A path dependency's parsed constraint, shared by all inheriting members.
    pub requirement: Option<VersionReq<Alloc<'a>>>,
    pub path: Option<Text<'a>>,
    pub git: Option<(Text<'a>, GitRef<'a>)>,
    pub registry: Option<Text<'a>>,
    pub workspace: bool,
    pub optional: bool,
    pub default_features: Option<bool>,
    /// The member's edition may itself be inherited, so check this spelling at resolution.
    pub underscored_defaults: Option<Span>,
    pub features: Vec<Text<'a>, Alloc<'a>>,
    pub artifact: Option<Vec<ArtifactKind<'a>, Alloc<'a>>>,
    pub artifact_lib: Option<bool>,
    pub artifact_target: Option<Text<'a>>,
    pub span: Span,
}

/// A manifest read.
pub(super) struct Raw<'a> {
    pub workspace: Option<RawWorkspace<'a>>,
    pub package: Option<RawPackage<'a>>,
    /// Every `[patch.<source>]` entry in this manifest as `(source_key, dep)` (only the workspace
    /// root's is read for non-member path packages).
    pub patches: Vec<(Text<'a>, RawDep<'a>), Alloc<'a>>,
}

/// Reads `text`, the manifest `id`, whose path is `path` (for the error).
pub(super) fn read<'a>(text: &str, id: ManifestId, path: &str, alloc: Alloc<'a>) -> Result<Raw<'a>, LayoutError<'a>> {
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| BrandedAlloc::scope(alloc, |cx| {
        // A single inline table may contain every dependency. Bound the backward
        // scan for each span without allocating an offset for every blank line.
        let mut starts = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
        let mut start = 0;
        // A block's base and the byte after its last newline are bounded by text.len().
        for (index, block) in text.as_bytes().chunks(LINE_BLOCK).enumerate() {
            starts.push(cx, start);
            if let Some(last) = block.iter().rposition(|&b| b == b'\n') {
                start = index * LINE_BLOCK + last + 1;
            }
        }
        starts.push(cx, start);
        let r = Reader { text, starts: starts.as_slice(), id, alloc };
        let root = doc.root();
        let dir = path.rsplit_once('/').map_or("", |(dir, _)| dir);
        let workspace = match root.get("workspace") {
            Some(ws) => Some(r.workspace(ws, dir)?),
            None => None,
        };
        let package = match root.get("package") {
            Some(package) => Some(r.package(root, package, dir)?),
            None => None,
        };
        if workspace.is_some() {
            if let Some((_, at)) = package.as_ref().and_then(|package| package.workspace.as_ref()) {
                return Err(LayoutError::Expected { at: *at, key: "package.workspace", kind: "absent in a workspace root" });
            }
        }
        let mut patches = Vec::new_in(alloc);
        if let Some(patch) = root.get("patch") {
            r.table(patch, "patch")?;
            for source in patch.children() {
                let source_key = source.key();
                r.table(source, "patch")?;
                for entry in source.children() {
                    let dep = r.dep(entry, "patch", DepKind::Normal, None)?;
                    patches.push((String::from_str_in(source_key, alloc), dep));
                }
            }
        }
        Ok(Raw { workspace, package, patches })
    }))
    .map_err(|error| LayoutError::Toml { manifest: String::from_str_in(path, alloc), error })?
}

/// A file path must end in a filename, even before lexical normalization.
pub(super) fn file_path(path: &str) -> bool {
    !matches!(path.rsplit('/').next(), None | Some("" | "." | ".."))
}

const LINE_BLOCK: usize = 256;

struct Reader<'s, 'a> {
    text: &'s str,
    starts: &'s [usize],
    id: ManifestId,
    alloc: Alloc<'a>,
}

impl<'s, 'a> Reader<'s, 'a> {
    /// The range of `item`'s line: from the start of the line its key (or header) starts on,
    /// to the end of its value (or header); a table made by dotted keys ends at its last
    /// value's end.
    fn line(&self, item: It<'_, '_, '_>) -> Span {
        let from = match item.key_span().is_empty() {
            true => item.span().start,
            false => item.key_span().start.min(item.span().start),
        };
        let block = from / LINE_BLOCK;
        let base = block * LINE_BLOCK;
        let start = self.text.as_bytes().get(base..from)
            .and_then(|bytes| bytes.iter().rposition(|&b| b == b'\n'))
            .map(|i| base + i + 1)
            .or_else(|| self.starts.get(block).copied())
            .unwrap_or(0);
        let mut end = item.span().end;
        if item.kind() == Kind::Table && item.origin() == Origin::Dotted {
            for child in item.children() {
                end = end.max(child.span().end);
            }
        }
        Span::new(self.id, start, end)
    }

    fn expected(&self, item: It<'_, '_, '_>, key: &'static str, kind: &'static str) -> LayoutError<'a> {
        LayoutError::Expected { at: self.line(item), key, kind }
    }

    fn text(&self, item: It<'_, '_, '_>, key: &'static str) -> Result<Text<'a>, LayoutError<'a>> {
        match item.as_str() {
            Some(text) => Ok(String::from_str_in(text, self.alloc)),
            None => Err(self.expected(item, key, "a string")),
        }
    }

    fn opt_text(&self, table: It<'_, '_, '_>, key: &'static str) -> Result<Option<Text<'a>>, LayoutError<'a>> {
        match table.get(key) {
            Some(item) => self.text(item, key).map(Some),
            None => Ok(None),
        }
    }

    fn opt_bool(&self, table: It<'_, '_, '_>, key: &'static str) -> Result<Option<bool>, LayoutError<'a>> {
        match table.get(key) {
            Some(item) => match item.as_bool() {
                Some(b) => Ok(Some(b)),
                None => Err(self.expected(item, key, "a bool")),
            },
            None => Ok(None),
        }
    }

    /// Keep the first occurrence of each feature in declaration order. Authors may repeat.
    fn texts(&self, item: It<'_, '_, '_>, key: &'static str) -> Result<Vec<Text<'a>, Alloc<'a>>, LayoutError<'a>> {
        if item.kind() != Kind::Array {
            return Err(self.expected(item, key, "an array of strings"));
        }
        let mut out = Vec::new_in(self.alloc);
        let mut seen: BTreeMap<&str, (), Alloc<'a>> = BTreeMap::new_in(self.alloc);
        for entry in item.children() {
            let text = entry.as_str().ok_or_else(|| self.expected(entry, key, "a string"))?;
            if key == "authors" || seen.insert(text, ()).is_none() {
                out.push(String::from_str_in(text, self.alloc));
            }
        }
        Ok(out)
    }

    fn table(&self, item: It<'_, '_, '_>, key: &'static str) -> Result<(), LayoutError<'a>> {
        match item.kind() {
            Kind::Table => Ok(()),
            Kind::Array | Kind::String | Kind::Integer | Kind::Float | Kind::Bool | Kind::Datetime => Err(self.expected(item, key, "a table")),
        }
    }

    fn workspace(&self, ws: It<'_, '_, '_>, root: &str) -> Result<RawWorkspace<'a>, LayoutError<'a>> {
        self.table(ws, "workspace")?;
        let entries = |key: &str, field: &'static str| {
            let mut out = pending_rows(self.alloc);
            let mut seen = BTreeMap::new_in(self.alloc);
            if let Some(list) = ws.get(key) {
                if list.kind() != Kind::Array {
                    return Err(self.expected(list, field, "an array of strings"));
                }
                for entry in list.children() {
                    let path = entry.as_str().ok_or_else(|| self.expected(entry, field, "a string"))?;
                    if path.is_empty() {
                        return Err(self.expected(entry, field, "a nonempty path"));
                    }
                    if seen.insert(path, ()).is_none() {
                        with alloc = self.alloc { out.push((String::from_str_in(path, self.alloc), self.line(entry))); }
                    }
                }
            }
            Ok(out)
        };
        let mut workspace = RawWorkspace {
            members: if ws.get("members").is_some() {
                Some(LinearGuard::dismiss(entries("members", "workspace.members")?))
            } else {
                None
            },
            prefixes: BTreeMap::new_in(self.alloc),
            globs: BTreeMap::new_in(self.alloc),
            edition: None,
            dependencies: CapVec::new(),
            version: None,
            meta: core::array::from_fn(|_| None),
            resolver: None,
        };
        if ws.get("exclude").is_some() {
            let excluded = entries("exclude", "workspace.exclude")?;
            for (entry, at) in excluded.iter() {
                let at = *at;
                let invalid = || LayoutError::Expected { at, key: "workspace.exclude", kind: "a valid path pattern" };
                let path = super::join(root, entry, self.alloc).ok_or(LayoutError::OutsideAnchor { at })?;
                if let Some(first) = entry.split('/').find(|s| s.contains(['*', '?', '['])) {
                    // Keep the workspace root literal, even when its name contains glob
                    // punctuation. A wildcard followed by `..` must not silently collapse
                    // to a broader exclusion when no directory actually matched.
                    let (prefix, tail) = entry.split_once(first).ok_or_else(invalid)?;
                    if tail.split('/').any(|part| part == "..") {
                        return Err(invalid());
                    }
                    let base = super::join(root, prefix, self.alloc).ok_or(LayoutError::OutsideAnchor { at })?;
                    let pattern = path.strip_prefix(base.as_str()).ok_or_else(invalid)?.trim_start_matches('/');
                    exclusion_pattern(pattern, at)?;
                    let mut subtree = String::from_str_in(pattern, self.alloc);
                    subtree.push_str("/**");
                    with alloc = self.alloc {
                        workspace.globs.entry(base).or_insert_with(CapVec::new).push((subtree, at));
                    }
                } else {
                    workspace.prefixes.insert(path, false);
                }
            }
            if let Some(entries) = &workspace.members {
                for (entry, at) in entries.iter() {
                    if !entry.contains(['*', '?', '[']) {
                        let path = super::join(root, entry, self.alloc).ok_or(LayoutError::OutsideAnchor { at: *at })?;
                        workspace.prefixes.insert(path, true);
                    }
                }
            }
        }
        if let Some(package) = ws.get("package") {
            self.table(package, "workspace.package")?;
            if let Some(item) = package.get("edition") {
                workspace.edition = Some(self.edition_value(item)?.0);
            }
            workspace.version = package.get("version").map(|item| self.release(item, "workspace.package.version")).transpose()?;
            for (at, (slot, key)) in workspace.meta.iter_mut().zip(META_KEYS).enumerate() {
                if let Some(item) = package.get(key) {
                    *slot = Some(self.meta_value(item, at, key, root)?);
                }
            }
        }
        if let Some(deps) = ws.get("dependencies") {
            self.deps(deps, "workspace.dependencies", DepKind::Normal, None, &mut workspace.dependencies)?;
            workspace.dependencies.as_mut_slice().sort_unstable_by(|a, b| a.key.as_str().cmp(b.key.as_str()));
        }
        workspace.resolver = self.resolver(ws, "workspace.resolver")?;
        Ok(workspace)
    }

    /// The metadata key `META_KEYS[at]`'s value `item` in the form a crate reads it (meta.rs):
    /// `authors` an array of strings joined with `:`; `readme` a path, `true` (`README.md`) or
    /// `false` (`""`); every other key a string.
    fn meta_value(&self, item: It<'_, '_, '_>, at: usize, key: &'static str, dir: &str) -> Result<Text<'a>, LayoutError<'a>> {
        if at == AUTHORS {
            let authors = self.texts(item, key)?;
            let mut joined = String::new_in(self.alloc);
            for (i, author) in authors.iter().enumerate() {
                if i > 0 {
                    joined.push(':');
                }
                joined.push_str(author);
            }
            return Ok(joined);
        }
        if at == README {
            if let Some(on) = item.as_bool() {
                return Ok(String::from_str_in(if on { "README.md" } else { "" }, self.alloc));
            }
        }
        if at == README || at == LICENSE_FILE {
            let path = item.as_str().ok_or_else(|| self.expected(item, key, "a string"))?;
            if !file_path(path) {
                return Err(self.expected(item, key, "a file path"));
            }
            let joined = super::join(dir, path, self.alloc).ok_or(LayoutError::OutsideAnchor { at: self.line(item) })?;
            if super::within(dir, &joined) {
                return Err(self.expected(item, key, "a file, not a package directory or its ancestor"));
            }
            return Ok(super::meta::relative_to(&joined, dir, self.alloc));
        }
        self.text(item, key)
    }

    fn resolver(&self, table: It<'_, '_, '_>, key: &'static str) -> Result<Option<(Text<'a>, Span)>, LayoutError<'a>> {
        match table.get("resolver") {
            Some(item) => Ok(Some((self.text(item, key)?, self.line(item)))),
            None => Ok(None),
        }
    }

    fn edition_value(&self, item: It<'_, '_, '_>) -> Result<(PackageEdition, Span), LayoutError<'a>> {
        let span = self.line(item);
        let Some(written) = item.as_str() else { return Err(self.expected(item, "edition", "a string")) };
        match PackageEdition::of_manifest(written) {
            Ok(edition) => Ok((edition, span)),
            Err(why) => Err(LayoutError::Edition { at: span, why }),
        }
    }

    /// `true` when `item` is `{ workspace = true }` (or `x.workspace = true`).
    fn inherits(&self, item: It<'_, '_, '_>, key: &'static str) -> Result<bool, LayoutError<'a>> {
        if item.kind() != Kind::Table {
            return Ok(false);
        }
        match self.opt_bool(item, "workspace")? {
            Some(true) if item.children().count() == 1 => Ok(true),
            None | Some(_) => Err(self.expected(item, key, "a value or `{ workspace = true }`")),
        }
    }

    fn release(&self, item: It<'_, '_, '_>, key: &'static str) -> Result<Release<'a>, LayoutError<'a>> {
        let text = self.text(item, key)?;
        let version = Version::parse_in(&text, VersionLimits::CARGO, self.alloc)
            .map_err(|error| super::invalid_version(self.line(item), key, error))?;
        Ok((text, version))
    }

    fn package(&self, root: It<'_, '_, '_>, package: It<'_, '_, '_>, dir: &str) -> Result<RawPackage<'a>, LayoutError<'a>> {
        self.table(package, "package")?;
        let span = self.line(package);
        let name = match package.get("name") {
            Some(item) => {
                let name = self.text(item, "package.name")?;
                crate::names::package_name(&name).map_err(|_| self.expected(item, "package.name", "a valid package name"))?;
                name
            }
            None => return Err(LayoutError::NoPackageName { at: span }),
        };
        let edition = match package.get("edition") {
            None => RawEdition::Absent,
            Some(item) => match self.inherits(item, "package.edition")? {
                true => RawEdition::Inherited(self.line(item)),
                false => {
                    let (edition, at) = self.edition_value(item)?;
                    RawEdition::Written(edition, at)
                }
            },
        };
        let workspace = match package.get("workspace") {
            Some(item) => {
                let path = self.text(item, "package.workspace")?;
                if path.is_empty() || !super::relative_path(&path) {
                    return Err(LayoutError::OutsideAnchor { at: self.line(item) });
                }
                Some((path, self.line(item)))
            }
            None => None,
        };
        let autolib = self.opt_bool(package, "autolib")?.unwrap_or(true);
        let autobins = self.opt_bool(package, "autobins")?;
        let lib = match root.get("lib") {
            Some(lib) => Some(self.target(lib, "lib")?),
            None => None,
        };
        let mut bins = pending_rows(self.alloc);
        if let Some(list) = root.get("bin") {
            if list.kind() != Kind::Array {
                return Err(self.expected(list, "bin", "an array of tables (`[[bin]]`)"));
            }
            for bin in list.children() {
                let target = self.target(bin, "bin")?;
                with alloc = self.alloc { bins.push(target); }
            }
        }
        let autotests = self.opt_bool(package, "autotests")?;
        let autoexamples = self.opt_bool(package, "autoexamples")?;
        let autobenches = self.opt_bool(package, "autobenches")?;
        let mut extras = pending_rows(self.alloc);
        for kind in ExtraKind::ALL {
            let key = kind.table();
            if let Some(list) = root.get(key) {
                if list.kind() != Kind::Array {
                    return Err(self.expected(list, key, "an array of tables (`[[test]]`, `[[example]]`, `[[bench]]`)"));
                }
                for table in list.children() {
                    let extra = self.extra(table, key, kind)?;
                    with alloc = self.alloc { extras.push(extra); }
                }
            }
        }
        let mut underscored_table = None;
        let mut dependencies = pending_rows(self.alloc);
        self.dep_tables(root, None, &mut underscored_table, &mut dependencies)?;
        if let Some(targets) = root.get("target") {
            self.table(targets, "target")?;
            for cfg in targets.children() {
                self.table(cfg, "target")?;
                let target = String::from_str_in(cfg.key(), self.alloc);
                self.dep_tables(cfg, Some(&target), &mut underscored_table, &mut dependencies)?;
            }
        }
        let mut features = pending_rows(self.alloc);
        if let Some(table) = root.get("features") {
            self.table(table, "features")?;
            // A key can be optional on one platform and mandatory on another. Validate
            // against all declarations before target filtering or pruning dev dependencies.
            let mut aliases = BTreeMap::new_in(self.alloc);
            for dep in dependencies.iter() {
                if dep.optional || !aliases.contains_key(dep.key.as_str()) {
                    aliases.insert(dep.key.as_str(), dep.optional);
                }
            }
            for feature in table.children() {
                if !feature_name(feature.key()) {
                    return Err(self.expected(feature, "features", "a valid feature name"));
                }
                let enables = self.texts(feature, "features")?;
                for edge in enables.iter() {
                    let valid = if let Some(alias) = edge.strip_prefix("dep:") {
                        aliases.get(alias) == Some(&true)
                    } else if let Some((alias, child)) = edge.split_once('/') {
                        feature_name(child) && match alias.strip_suffix('?') {
                            Some(name) => aliases.get(name) == Some(&true),
                            None => aliases.contains_key(alias),
                        }
                    } else {
                        feature_name(edge)
                    };
                    if !valid {
                        return Err(self.expected(feature, "features", "a feature, dependency/feature, or optional dep:name or name?/feature"));
                    }
                }
                let row = Feature {
                    name: String::from_str_in(feature.key(), self.alloc),
                    enables,
                    span: self.line(feature),
                };
                with alloc = self.alloc { features.push(row); }
            }
        }
        let build = match package.get("build") {
            None => RawBuild::Auto(None),
            Some(item) => match (item.as_bool(), item.as_str()) {
                (Some(true), _) => RawBuild::Auto(Some(self.line(item))),
                (Some(false), _) => RawBuild::None,
                (None, Some(path)) => RawBuild::Path(String::from_str_in(path, self.alloc), self.line(item)),
                (None, None) => return Err(self.expected(item, "package.build", "a path or a bool")),
            },
        };
        let links = self.opt_text(package, "links")?;
        let version = match package.get("version") {
            None => RawVersion::Absent,
            Some(item) => match self.inherits(item, "package.version")? {
                true => RawVersion::Inherited(self.line(item)),
                false => RawVersion::Written(self.release(item, "package.version")?),
            },
        };
        let mut meta: [RawMeta<'a>; 8] = core::array::from_fn(|_| RawMeta::Absent);
        for (at, (slot, key)) in meta.iter_mut().zip(META_KEYS).enumerate() {
            if let Some(item) = package.get(key) {
                *slot = match self.inherits(item, key)? {
                    true => RawMeta::Inherited(self.line(item)),
                    false => RawMeta::Written(self.meta_value(item, at, key, dir)?),
                };
            }
        }
        let resolver = self.resolver(package, "package.resolver")?;
        Ok(RawPackage {
            alloc: self.alloc,
            span,
            name,
            edition,
            workspace,
            autolib,
            autobins,
            lib,
            bins: LinearGuard::dismiss(bins),
            autotests,
            autoexamples,
            autobenches,
            extras: LinearGuard::dismiss(extras),
            dependencies: LinearGuard::dismiss(dependencies),
            underscored_table,
            features: LinearGuard::dismiss(features),
            build,
            links,
            version,
            meta,
            resolver,
        })
    }

    fn target_name(&self, table: It<'_, '_, '_>) -> Result<Option<Text<'a>>, LayoutError<'a>> {
        let Some(item) = table.get("name") else { return Ok(None) };
        let name = self.text(item, "name")?;
        if !target_name(&name) {
            return Err(self.expected(item, "name", "a nonempty target name without path separators or whitespace"));
        }
        Ok(Some(name))
    }

    /// A `[[test]]`, `[[example]]` or `[[bench]]` table: `name`, `path`, `harness`, `test` and
    /// `required-features` (the Cargo Book, "Cargo Targets", "Configuring a target").
    fn extra(&self, table: It<'_, '_, '_>, key: &'static str, kind: ExtraKind) -> Result<RawExtra<'a>, LayoutError<'a>> {
        self.table(table, key)?;
        let required_features = match table.get("required-features") {
            Some(item) => self.texts(item, "required-features")?,
            None => Vec::new_in(self.alloc),
        };
        Ok(RawExtra {
            kind,
            name: self.target_name(table)?,
            path: self.opt_text(table, "path")?,
            harness: self.opt_bool(table, "harness")?,
            test: self.opt_bool(table, "test")?,
            required_features,
            span: self.line(table),
        })
    }

    fn target(&self, table: It<'_, '_, '_>, key: &'static str) -> Result<RawTarget<'a>, LayoutError<'a>> {
        self.table(table, key)?;
        let (proc_macro, shadowed) = match self.opt_bool(table, "proc-macro")? {
            Some(it) => (it, table.get("proc_macro").and_then(|item| item.as_bool()) == Some(true)),
            None => (self.opt_bool(table, "proc_macro")?.unwrap_or(false), false),
        };
        // Cargo also recognizes a proc-macro library written with the crate type directly.
        let is_proc_macro = |kinds: It<'_, '_, '_>| {
            if kinds.kind() != Kind::Array || kinds.children().any(|kind| kind.as_str().is_none()) {
                return Err(self.expected(kinds, "crate-type", "an array of strings"));
            }
            Ok(kinds.children().any(|kind| kind.as_str() == Some("proc-macro")))
        };
        let kinds = table.get("crate-type").map(is_proc_macro).transpose()?;
        let underscored = table.get("crate_type").map(is_proc_macro).transpose()?;
        let shadowed_proc_macro = shadowed || key == "lib" && kinds.is_some() && underscored == Some(true);
        let proc_macro = proc_macro || key == "lib" && kinds.or(underscored) == Some(true);
        let required_features = match table.get("required-features") {
            Some(item) => self.texts(item, "required-features")?,
            None => Vec::new_in(self.alloc),
        };
        Ok(RawTarget {
            name: self.target_name(table)?,
            path: self.opt_text(table, "path")?,
            proc_macro,
            shadowed_proc_macro,
            doctest: self.opt_bool(table, "doctest")?,
            required_features,
            span: self.line(table),
        })
    }

    /// The three dependency tables of `table` (the root, or a `target.<cfg>`).
    fn dep_tables(
        &self,
        table: It<'_, '_, '_>,
        target: Option<&Text<'a>>,
        underscored_table: &mut Option<Span>,
        out: &mut CapVec<RawDep<'a>>,
    ) -> Result<(), LayoutError<'a>> {
        const TABLES: [(&str, &str, DepKind); 3] = [
            ("dependencies", "dependencies", DepKind::Normal),
            ("dev-dependencies", "dev_dependencies", DepKind::Dev),
            ("build-dependencies", "build_dependencies", DepKind::Build),
        ];
        for (dashed, underscored, kind) in TABLES {
            if let Some(deps) = table.get(dashed) {
                self.deps(deps, dashed, kind, target, out)?;
            }
            if dashed != underscored {
                if let Some(deps) = table.get(underscored) {
                    // Edition may be inherited. Before 2024 the dashed table takes precedence.
                    if underscored_table.is_none() {
                        *underscored_table = Some(self.line(deps));
                    }
                    if table.get(dashed).is_none() {
                        self.deps(deps, dashed, kind, target, out)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn deps(
        &self,
        deps: It<'_, '_, '_>,
        key: &'static str,
        kind: DepKind,
        target: Option<&Text<'a>>,
        out: &mut CapVec<RawDep<'a>>,
    ) -> Result<(), LayoutError<'a>> {
        self.table(deps, key)?;
        for dep in deps.children() {
            let row = self.dep(dep, key, kind, target)?;
            with alloc = self.alloc { out.push(row); }
        }
        Ok(())
    }

    fn dep(
        &self,
        dep: It<'_, '_, '_>,
        key: &'static str,
        kind: DepKind,
        target: Option<&Text<'a>>,
    ) -> Result<RawDep<'a>, LayoutError<'a>> {
        if crate::names::package_name(dep.key()).is_err() {
            return Err(self.expected(dep, key, "a valid dependency name"));
        }
        let mut raw = RawDep {
            key: String::from_str_in(dep.key(), self.alloc),
            kind,
            target: target.cloned(),
            package: None,
            version: None,
            requirement: None,
            path: None,
            git: None,
            registry: None,
            workspace: false,
            optional: false,
            default_features: None,
            underscored_defaults: None,
            features: Vec::new_in(self.alloc),
            artifact: None,
            artifact_lib: None,
            artifact_target: None,
            span: self.line(dep),
        };
        let shorthand = dep.kind() == Kind::String;
        if !shorthand && dep.kind() != Kind::Table {
            return Err(self.expected(dep, key, "a version string or a table"));
        }
        let version = if shorthand { Some(dep) } else { dep.get("version") };
        let requirement = if let Some(item) = version {
            let text = self.text(item, "version")?;
            let req = VersionReq::parse_in(&text, VersionLimits::CARGO, self.alloc)
                .map_err(|error| super::invalid_version(self.line(item), "version", error))?;
            raw.version = Some(text);
            Some(req)
        } else {
            None
        };
        if shorthand {
            return Ok(raw);
        }
        raw.package = self.opt_text(dep, "package")?;
        if raw.package.as_ref().is_some_and(|name| crate::names::package_name(name).is_err()) {
            return Err(self.expected(dep, "package", "a valid package name"));
        }
        raw.path = self.opt_text(dep, "path")?;
        if let Some(path) = &raw.path {
            raw.requirement = requirement;
            // Absolute Unix dependencies are retained as Source::Outside, never joined.
            let rel = path.strip_prefix('/').unwrap_or(path.as_str());
            if rel.is_empty() || !super::relative_path(rel) {
                return Err(self.expected(dep, "path", "a nonempty slash-separated dependency path"));
            }
        }
        raw.registry = self.opt_text(dep, "registry")?;
        raw.workspace = match self.opt_bool(dep, "workspace")? {
            None => false,
            Some(true) if key != "workspace.dependencies" && key != "patch" => true,
            Some(true) => return Err(self.expected(dep, "workspace", "absent outside a package dependency")),
            Some(false) => return Err(self.expected(dep, "workspace", "`true` when specified")),
        };
        raw.optional = self.opt_bool(dep, "optional")?.unwrap_or(false);
        if raw.optional && (key == "workspace.dependencies" || kind == DepKind::Dev) {
            return Err(self.expected(dep, "optional", "false for workspace and dev dependencies"));
        }
        raw.underscored_defaults = dep.get("default_features").map(|item| self.line(item));
        raw.default_features = match self.opt_bool(dep, "default-features")? {
            Some(it) => Some(it),
            None => self.opt_bool(dep, "default_features")?,
        };
        if let Some(features) = dep.get("features") {
            raw.features = self.texts(features, key)?;
            if raw.features.iter().any(|name| !feature_name(name)) {
                return Err(self.expected(features, "features", "an array of child feature names"));
            }
        }
        raw.artifact = self.opt_artifact(dep)?;
        raw.artifact_lib = self.opt_bool(dep, "lib")?;
        raw.artifact_target = match dep.get("target") {
            Some(item) => {
                let text = self.text(item, "target")?;
                if text.is_empty() || text.as_str().bytes().any(|b| b.is_ascii_whitespace()) {
                    return Err(self.expected(item, "target", "a non-empty target triple or `\"target\"`"));
                }
                Some(text)
            }
            None => None,
        };
        if raw.artifact.is_none() && !raw.workspace {
            if let Some(lib_item) = dep.get("lib") {
                return Err(self.expected(lib_item, "lib", "only valid alongside `artifact = ...`"));
            }
            if let Some(target_item) = dep.get("target") {
                return Err(self.expected(target_item, "target", "only valid alongside `artifact = ...`"));
            }
        }
        if let Some(item) = dep.get("git") {
            let text = item.as_str().ok_or_else(|| self.expected(item, "git", "a string"))?;
            let url = crate::lock::git_url(text, self.alloc)
                .ok_or_else(|| self.expected(dep, "git", "a repository URL without a query or fragment"))?;
            let reference = match (self.opt_text(dep, "branch")?, self.opt_text(dep, "tag")?, self.opt_text(dep, "rev")?) {
                (None, None, None) => GitRef::DefaultBranch,
                (Some(s), None, None) | (None, Some(s), None) | (None, None, Some(s))
                    if s.is_empty() || s.as_str().contains(char::is_control) =>
                {
                    return Err(self.expected(dep, "git", "a non-empty reference without control characters"));
                }
                (Some(branch), None, None) => GitRef::Branch(branch),
                (None, Some(tag), None) => GitRef::Tag(tag),
                (None, None, Some(rev)) => GitRef::Rev(crate::lock::git_rev(rev)),
                (Some(_), Some(_), _) | (Some(_), None, Some(_)) | (None, Some(_), Some(_)) => return Err(LayoutError::GitReferences { at: raw.span }),
            };
            raw.git = Some((url, reference));
        } else if dep.get("branch").is_some() || dep.get("tag").is_some() || dep.get("rev").is_some() {
            return Err(self.expected(dep, "git", "specified with a branch, tag or rev"));
        }
        if raw.git.is_some() && raw.path.is_some() {
            return Err(LayoutError::GitAndPath { at: raw.span });
        }
        if raw.git.is_some() && raw.registry.is_some() {
            return Err(self.expected(dep, "registry", "absent for git dependencies"));
        }
        if raw.workspace && (raw.version.is_some() || raw.path.is_some() || raw.git.is_some() || raw.registry.is_some()) {
            return Err(self.expected(dep, key, "inherited without a local version or source"));
        }
        if !raw.workspace && raw.version.is_none() && raw.path.is_none() && raw.git.is_none() {
            return Err(self.expected(dep, key, "a version, path, git URL or inherited dependency"));
        }
        Ok(raw)
    }

    fn opt_artifact(&self, table: It<'_, '_, '_>) -> Result<Option<Vec<ArtifactKind<'a>, Alloc<'a>>>, LayoutError<'a>> {
        let Some(item) = table.get("artifact") else {
            return Ok(None);
        };
        if let Some(text) = item.as_str() {
            let kind = self.parse_artifact_kind(item, text)?;
            let mut kinds = Vec::with_capacity_in(1, self.alloc);
            kinds.push(kind);
            return Ok(Some(kinds));
        }
        if item.kind() != Kind::Array {
            return Err(self.expected(
                item,
                "artifact",
                "an artifact kind (`\"bin\"`, `\"bin:<name>\"`, `\"cdylib\"`, `\"staticlib\"`) or a non-empty array of them",
            ));
        }
        let mut kinds: Vec<ArtifactKind<'a>, Alloc<'a>> = Vec::new_in(self.alloc);
        let mut seen: BTreeMap<&str, (), Alloc<'a>> = BTreeMap::new_in(self.alloc);
        let mut has_all_bins = false;
        let mut has_named_bin = false;
        for entry in item.children() {
            let Some(text) = entry.as_str() else {
                return Err(self.expected(
                    entry,
                    "artifact",
                    "an artifact kind string (`\"bin\"`, `\"bin:<name>\"`, `\"cdylib\"`, `\"staticlib\"`)",
                ));
            };
            let kind = self.parse_artifact_kind(entry, text)?;
            if seen.insert(text, ()).is_some() {
                return Err(self.expected(entry, "artifact", "unique artifact kinds without duplicates"));
            }
            match &kind {
                ArtifactKind::Bin => {
                    if has_named_bin {
                        return Err(self.expected(entry, "artifact", "either `\"bin\"` or `\"bin:<name>\"`, not both"));
                    }
                    has_all_bins = true;
                }
                ArtifactKind::BinName(_) => {
                    if has_all_bins {
                        return Err(self.expected(entry, "artifact", "either `\"bin\"` or `\"bin:<name>\"`, not both"));
                    }
                    has_named_bin = true;
                }
                ArtifactKind::Cdylib | ArtifactKind::Staticlib => {}
            }
            kinds.push(kind);
        }
        if kinds.is_empty() {
            return Err(self.expected(
                item,
                "artifact",
                "a non-empty array of artifact kinds (`\"bin\"`, `\"bin:<name>\"`, `\"cdylib\"`, `\"staticlib\"`)",
            ));
        }
        Ok(Some(kinds))
    }

    fn parse_artifact_kind(&self, item: It<'_, '_, '_>, text: &str) -> Result<ArtifactKind<'a>, LayoutError<'a>> {
        match text {
            "bin" => Ok(ArtifactKind::Bin),
            "cdylib" => Ok(ArtifactKind::Cdylib),
            "staticlib" => Ok(ArtifactKind::Staticlib),
            _ => {
                if let Some(name) = text.strip_prefix("bin:") {
                    if target_name(name) {
                        return Ok(ArtifactKind::BinName(String::from_str_in(name, self.alloc)));
                    }
                    return Err(self.expected(item, "artifact", "`\"bin:<name>\"` with a valid non-empty binary name"));
                }
                Err(self.expected(item, "artifact", "one of `\"bin\"`, `\"bin:<name>\"`, `\"cdylib\"`, or `\"staticlib\"`"))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{format, string::String};
    use core::fmt::Write;

    use super::{LayoutError, ManifestId, Raw, read};

    fn parse(text: &str) -> Result<Raw<'static>, LayoutError<'static>> {
        read(text, ManifestId(0), "Cargo.toml", blaze_own::testing::heap().alloc())
    }

    #[test]
    fn malformed_or_truncated_manifests_are_not_partial_packages() {
        for text in [
            "[package",
            "[package]\nname = 'unfinished",
            "[package]\nname = \"bad\\q\"",
            "[package]\nname = 'p'\nname = 'q'",
            "[package]\nname = 'p'\n[features]\nx = []\nx = []",
            "[package]\nname = 'p'\n[lib]\n[lib]",
            "[package]\nname = 'p'\n[dependencies]\nx = { version = '1'",
            "[package]\nname = 'p'\n[package.metadata]\nx = 9223372036854775808",
        ] {
            assert!(matches!(parse(text), Err(LayoutError::Toml { .. })), "{text}");
        }
        assert!(matches!(parse("[package]"), Err(LayoutError::NoPackageName { .. })));
        for name in ["", "a/b", "9app", "a::"] {
            assert!(matches!(parse(&format!("[package]\nname = '{name}'")), Err(LayoutError::Expected { key: "package.name", .. })));
        }
    }

    #[test]
    fn versions_are_validated_even_without_local_edges() {
        for (header, field) in [("[package]\nname = 'p'", "package.version"), ("[workspace.package]", "workspace.package.version")] {
            for bad in ["", "1.2", "01.2.3", "18446744073709551616.0.0", "1.2.3-01", "1.2.3+"] {
                let text = format!("{header}\nversion = '{bad}'");
                assert!(matches!(parse(&text), Err(LayoutError::Expected { key, .. }) if key == field), "{text}");
            }
            assert!(parse(&format!("{header}\nversion = '1.2.3-alpha.1+001'")).is_ok());
        }
        for bad in ["''", "'==1'", "{ version = '>=1, ' }", "{ version = '18446744073709551616' }"] {
            let text = format!("[package]\nname = 'p'\n[dependencies]\nx = {bad}");
            assert!(matches!(parse(&text), Err(LayoutError::Expected { key: "version", .. })), "{text}");
        }
    }

    #[test]
    fn reject_ambiguous_inheritance_and_malformed_targets_or_dependencies() {
        for suffix in [
            "edition = { workspace = true, value = '2024' }",
            "version.workspace = false",
            "[lib]\ncrate-type = 'proc-macro'",
            "[lib]\ncrate_type = ['rlib', false]",
            "[[bin]]\nname = '../other'",
            "[[example]]\nname = \"bad\\u0000name\"",
            "[dependencies]\n'bad/name' = '1'",
            "[dependencies]\nx = { version = '1', package = '' }",
            "[dependencies]\nx = {}",
            "[dependencies]\nx = { version = '1', artifact = 'bin:../x' }",
            "[dependencies]\nx = { workspace = true, version = '1' }",
            "[dependencies]\nx = { path = \"a\\u0000b\" }",
        ] {
            let text = format!("[package]\nname = 'p'\n{suffix}");
            assert!(matches!(parse(&text), Err(LayoutError::Expected { .. })), "{text}");
        }
    }

    #[test]
    fn wide_inline_dependencies_and_bounded_metadata_depth() -> Result<(), Box<dyn std::error::Error>> {
        let mut text = String::from("dependencies = {");
        for i in 0..4096 {
            if i != 0 {
                text.push(',');
            }
            write!(text, " d{i} = '1'")?;
        }
        text.push_str(" }\n[package]\nname = 'p'\n");
        let package = parse(&text)?.package.ok_or("missing package in wide manifest")?;
        assert_eq!(package.dependencies.len(), 4096);
        assert!(package.dependencies.iter().all(|dep| dep.span.start == 0));
        text.push_str("[package.metadata]\nx = ");
        text.push_str(&"[".repeat(4096));
        text.push_str(&"]".repeat(4096));
        assert!(matches!(parse(&text), Err(LayoutError::Toml { error, .. }) if matches!(error.what, blaze_toml::What::TooDeep { .. })));
        Ok(())
    }
}
