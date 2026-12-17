//! A workspace's layout from manifest texts, sans-IO: which packages are its members, each
//! one's library and binary targets with their root files, its dependencies (in the
//! workspace, by path, from a registry or from git), its features and its edition, every one
//! with the byte range of its line in its manifest.
//!
//! The reader opens no file and knows no absolute path. Every path is relative to an anchor
//! the caller chose (a checkout's root, say), `/`-separated, with no `.` or `..` left; `""` is
//! the anchor. The reader says what it needs as typed requests ([`Need`]): a manifest's text,
//! or a directory's entries. The caller answers each (in any order, in parallel if it likes)
//! and asks again; one [`Layout::pass`] asks for everything it can see it needs, so the number
//! of passes is the depth of the search (the root above, the members' globs, path
//! dependencies, the target directories), not the number of files.
//!
//! ```text
//! let mut layout = Layout::new("crates/a", alloc);
//! let units = loop {
//!     match layout.pass()? {
//!         Pass::Done(units) => break units,
//!         Pass::Need(needs) => for need in needs.iter() {
//!             match need {
//!                 Need::Manifest(path) => layout.manifest(path, read(path))?, // Some(text) or None
//!                 Need::Listing(dir) => layout.listing(dir, list(dir)),      // Some(entries) or None
//!             }
//!         },
//!     }
//! };
//! ```
//!
//! What it reads as cargo does (the pinned nightly's `src/workspace` and `util/toml/targets`):
//! the root is the start's manifest when it has `[workspace]`, else the one
//! `package.workspace` names, else the nearest one above (up to the anchor) with
//! `[workspace]` whose `exclude` does not leave the start out; members are `members`' globs
//! (only directories match, in name order; a match with no manifest is an error) in order,
//! each followed by its path dependencies under the root's directory, depth first, then the
//! root's own package, all but those `exclude` leaves out; `edition` and dependencies may be
//! inherited with `workspace = true`. The library is `[lib]`, else `src/lib.rs` when it
//! exists; binaries are the `[[bin]]` tables and, unless `autobins = false` (or, in the 2015
//! edition, unless any `[[bin]]` is written), `src/main.rs` (named as the package),
//! `src/bin/<name>.rs` and `src/bin/<name>/main.rs`.
//!
//! Integration tests, examples and benches are read in `extra.rs` ([`ExtraTarget`]: `tests/`,
//! `examples/`, `benches/` and their tables).
//!
//! Not read here, and so never wrong here:
//! `default-members`; a path dependency outside the root's directory is not a member (cargo
//! would look for that directory's own root). The caller stops the search above at the anchor:
//! cargo stops after `CARGO_HOME` and at `target/package`, which the caller chooses the anchor
//! by.

mod extra;
pub mod meta;
#[cfg(test)]
mod meta_tests;
pub mod panic;
pub mod profile;
mod raw;
#[cfg(test)]
mod tests;

use core::fmt;

use blaze_own::cap::{BrandedVec, Vec as CapVec};
use blaze_own::{Alloc, BTreeMap, BrandedAlloc, DropWith, LinearGuard, String, Vec, replace_linear, take_option};
use edition::{NoEdition, PackageEdition};

use raw::{Raw, RawBuild, RawDep, RawEdition, RawMeta, RawPackage, RawTarget, RawVersion, RawWorkspace};

pub use extra::{ExtraKind, ExtraTarget, RefusedTarget, TargetRefused};
pub use meta::{META_KEYS, PackageMeta, PackageMetaVars};
pub use raw::{ArtifactKind, ArtifactSpec, GitRef};

/// Text in the caller's allocator.
pub type Text<'a> = String<Alloc<'a>>;

/// A manifest read, by its index in [`Units::manifests`] (and the order the reader was handed
/// them in).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ManifestId(pub u32);

/// A byte range in one manifest: a line, from its start to the end of the value (or header)
/// on it, so a finding can be placed there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Span {
    pub manifest: ManifestId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    fn new(manifest: ManifestId, start: usize, end: usize) -> Span {
        // A manifest past `u32::MAX` bytes is refused by the TOML reader's limit.
        let narrow = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
        Span { manifest, start: narrow(start), end: narrow(end) }
    }

    pub fn range(self) -> core::ops::Range<usize> {
        let offset = |n: u32| usize::try_from(n).unwrap_or(usize::MAX);
        offset(self.start)..offset(self.end)
    }
}

/// Which table a dependency is in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DepKind {
    Normal,
    Dev,
    Build,
}

/// A request the reader makes of its caller.
#[derive(Clone)]
pub enum Need<'a> {
    /// The text of the manifest at this path (`dir/Cargo.toml`): answer with
    /// [`Layout::manifest`], `None` when there is no such file.
    Manifest(Text<'a>),
    /// The entries of the directory at this path: answer with [`Layout::listing`], `None` when
    /// there is no such directory.
    Listing(Text<'a>),
}

/// One entry of a directory listing.
#[derive(Clone, Copy)]
pub struct Entry<'e> {
    pub name: &'e str,
    pub is_dir: bool,
}

/// What a pass came to.
pub enum Pass<'a> {
    /// The answers it lacks; every one of them, as far as it could see.
    Need(Vec<Need<'a>, Alloc<'a>>),
    Done(Units<'a>),
}

/// A crate target: its name, its root file (anchor-relative), and its line: the `[lib]` or
/// `[[bin]]` table, or for a target found by its file the `[package]` header (`found`).
#[derive(Clone)]
pub struct Target<'a> {
    pub name: Text<'a>,
    pub root: Text<'a>,
    pub span: Span,
    /// Found by its file (`src/lib.rs`, `src/main.rs`, `src/bin/..`), not written.
    pub found: bool,
    pub proc_macro: bool,
    /// Whether documentation tests are enabled for this target (`[lib] doctest = true` by default;
    /// `false` for non-library targets or when `[lib] doctest = false`).
    pub doctest: bool,
    /// A `[[bin]]`'s `required-features`, as written; empty for every other target (a library
    /// or build script has none). The Cargo Book, "Cargo Targets", "The `required-features`
    /// field": "The `required-features` field specifies which features the target needs in
    /// order to be built. If any of the required features are not enabled, the target will be
    /// skipped." Judged where features are known (blaze-unit-graph).
    pub required_features: Vec<Text<'a>, Alloc<'a>>,
}

/// Where a dependency comes from.
#[derive(Clone)]
pub enum Source<'a> {
    /// A member of this workspace: its index in [`Units::members`].
    Member(usize),
    /// A directory by path, outside the workspace's members (anchor-relative).
    Path(Text<'a>),
    /// A registry: the requirement (`None` for none written, which cargo reads as `*`), and the
    /// registry when it is not crates.io.
    Registry { req: Option<Text<'a>>, registry: Option<Text<'a>> },
    Git { url: Text<'a>, reference: GitRef<'a> },
    /// A path dependency whose directory is absolute or leaves the anchor: the path as
    /// written (relative to the manifest's directory, or for an inherited one the root's). The
    /// reader asks for nothing there and it is never a member nor a path package; the caller
    /// decides what it is (blaze's toolchain line, else blaze-unit-graph's
    /// `DepSource::OutsideAnchor`, refused by name when the graph reaches it). The anchor is
    /// what decides this: one above the workspace's root makes `../x` a path package.
    Outside(Text<'a>),
}

impl Source<'_> {
    /// Whether this dependency resolves outside the workspace's members (a registry, git,
    /// excluded path, or outside-anchor dependency).
    pub const fn is_external(&self) -> bool {
        !matches!(self, Source::Member(_))
    }
}

/// A dependency of a member.
#[derive(Clone)]
pub struct Dependency<'a> {
    /// The name the code calls it by (the key).
    pub name: Text<'a>,
    /// The package's own name (`package = ".."`, else the key).
    pub package: Text<'a>,
    pub kind: DepKind,
    /// `[target.<this>.dependencies]`.
    pub target: Option<Text<'a>>,
    pub source: Source<'a>,
    pub optional: bool,
    pub default_features: bool,
    pub features: Vec<Text<'a>, Alloc<'a>>,
    /// `-Z bindeps` artifact dependency specification (`artifact = ...`, `lib`, `target`), if any.
    pub artifact: Option<ArtifactSpec<'a>>,
    /// The member's own line, also for an inherited one.
    pub span: Span,
}

impl Dependency<'_> {
    /// Whether this is a normal `[dependencies]` (or `[target.<cfg>.dependencies]`) entry
    /// resolving outside the workspace's members.
    pub const fn is_external_normal(&self) -> bool {
        matches!(self.kind, DepKind::Normal) && self.source.is_external()
    }
}

/// Error reading `[workspace.metadata.blaze] warnings-as-errors` from a TOML table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WarningsAsErrorsNotBool {
    pub start: usize,
    pub end: usize,
}

/// Reads the optional boolean `[workspace.metadata.blaze] warnings-as-errors` from the
/// `[workspace.metadata.blaze]` table item (defaults to `false` when absent; returns the
/// value's byte span when present with a non-boolean type).
pub fn warnings_as_errors_from_table(blaze: &blaze_toml::Item<'_, '_, '_>) -> Result<bool, WarningsAsErrorsNotBool> {
    let Some(item) = blaze.get("warnings-as-errors") else {
        return Ok(false);
    };
    match item.as_bool() {
        Some(on) => Ok(on),
        None => {
            let span = item.span();
            Err(WarningsAsErrorsNotBool { start: span.start, end: span.end })
        }
    }
}

/// A feature: its name, what it turns on as written, and its line.
#[derive(Clone)]
pub struct Feature<'a> {
    pub name: Text<'a>,
    pub enables: Vec<Text<'a>, Alloc<'a>>,
    pub span: Span,
}

impl<'a> Feature<'a> {
    fn clone_in(&self, alloc: Alloc<'a>) -> Feature<'a> {
        Feature { name: self.name.clone_in(alloc), enables: self.enables.clone_in(alloc), span: self.span }
    }
}

/// A member package.
pub struct Member<'a> {
    /// Its directory, anchor-relative.
    pub dir: Text<'a>,
    pub manifest: ManifestId,
    pub name: Text<'a>,
    /// The `[package]` header's line.
    pub span: Span,
    pub edition: PackageEdition,
    /// The `edition` line, absent when inferred from a `.bl` target or defaulted to Rust 2015.
    pub edition_span: Option<Span>,
    pub lib: Option<Target<'a>>,
    pub bins: Vec<Target<'a>, Alloc<'a>>,
    /// Integration tests, examples and benches, sorted by kind, then name bytes; empty unless
    /// read with [`Layout::with_test_targets`].
    pub extras: Vec<ExtraTarget<'a>, Alloc<'a>>,
    /// Integration tests, examples and benches the rules refuse (a missing file, a path out of
    /// the package, no name, a second of one name): findings on this manifest, left out of
    /// `extras`; sorted by line. Empty unless read with [`Layout::with_test_targets`].
    pub refused_targets: Vec<RefusedTarget<'a>, Alloc<'a>>,
    pub dependencies: Vec<Dependency<'a>, Alloc<'a>>,
    /// Every feature, the implicit ones of optional dependencies included (an optional
    /// dependency no feature names as `dep:<name>`, in every edition).
    pub features: Vec<Feature<'a>, Alloc<'a>>,
    /// The build script: `package.build = "path"`, else `build.rs` in the package's directory
    /// when it is there (a found one is on the `[package]` line), none for `build = false`.
    pub build: Option<Target<'a>>,
    /// `package.links`.
    pub links: Option<Text<'a>>,
    /// `package.version`, the root's `workspace.package.version` when inherited; `None` when
    /// none is written (cargo reads that as `0.0.0`).
    pub version: Option<Text<'a>>,
    /// The `[package]` metadata cargo gives each crate of the package as `CARGO_PKG_*`
    /// (meta.rs), an inherited key the root's `[workspace.package]` value.
    pub meta: PackageMeta<'a>,
    /// The `[patch.<source>]` source table name(s) that directly named this path package in the
    /// workspace root manifest (e.g. `"crates-io"` or a git URL); empty for ordinary members and
    /// unpatched path dependencies.
    pub patched_from: Vec<Text<'a>, Alloc<'a>>,
}

/// A `[patch.<source>]` entry in the root manifest whose `path` is absolute or leaves the
/// layout's anchor: recorded rather than quietly skipped so the unit graph can name it if
/// reached ([`blaze_unit_graph::UnitError::PathOutsideAnchor`]).
#[derive(Clone)]
pub struct OutsidePatch<'a> {
    /// The `[patch.<source>]` table key (e.g. `"crates-io"` or a git URL).
    pub source: Text<'a>,
    /// The dependency key as written in the patch table.
    pub key: Text<'a>,
    /// The package name (`package = ".."`, else `key`).
    pub package: Text<'a>,
    /// The `path` string as written in the manifest (relative to the root's folder, or absolute).
    pub path: Text<'a>,
    pub span: Span,
}

/// A workspace's layout.
pub struct Units<'a> {
    /// Every manifest read, by [`ManifestId`]: its anchor-relative path.
    pub manifests: Vec<Text<'a>, Alloc<'a>>,
    /// The root's manifest; the start's own when it is in no workspace.
    pub root: ManifestId,
    /// In cargo's order (`cargo metadata`'s `workspace_members`).
    pub members: Vec<Member<'a>, Alloc<'a>>,
    /// Non-member path packages in the checkout discovered from the root's `[patch.*]` tables,
    /// excluded path dependencies of workspace members, and their transitive normal/build path
    /// dependencies, sorted by directory; empty unless read with [`Layout::with_path_packages`].
    pub path_packages: Vec<Member<'a>, Alloc<'a>>,
    /// Root `[patch.*]` entries whose `path` is absolute or leaves the layout's anchor, sorted
    /// by `(source, package, path)`; empty unless read with [`Layout::with_path_packages`].
    pub outside_patches: Vec<OutsidePatch<'a>, Alloc<'a>>,
    /// The resolver as written: the root's `workspace.resolver`, else the root package's
    /// `package.resolver`; `None` when neither is written (the default is by edition, which
    /// the feature rules decide, not the reader).
    pub resolver: Option<(Text<'a>, Span)>,
    /// The root's own package's edition when the root is a package; `None` for a virtual root.
    pub root_edition: Option<PackageEdition>,
}

/// Why no layout: each names the place.
pub enum LayoutError<'a> {
    /// The manifest is no TOML.
    Toml { manifest: Text<'a>, error: blaze_toml::Error },
    /// A value of the wrong kind.
    Expected { at: Span, key: &'static str, kind: &'static str },
    /// No manifest where one must be: the start's, a member's, a path dependency's in the
    /// workspace, or the root `package.workspace` names.
    NoManifest { path: Text<'a> },
    /// `[package]` with no `name`.
    NoPackageName { at: Span },
    /// A member's manifest with no `[package]`.
    NotAPackage { manifest: Text<'a> },
    /// The manifest `package.workspace` names has no `[workspace]`.
    NotARoot { at: Span },
    Edition { at: Span, why: NoEdition },
    /// A package declares or discovers a build script on `blaze-2026.11` or `blaze-2027`,
    /// which both eliminate stage Scripts.
    BlazeEditionBuildScript { package: Text<'a>, root: Text<'a>, at: Span },
    /// A package declares a procedural macro library on `blaze-2026.11` or `blaze-2027`,
    /// which both eliminate stage Scripts.
    BlazeEditionProcMacro { package: Text<'a>, at: Span },
    /// `workspace = true` for something the root's `[workspace]` does not offer.
    NotInherited { at: Span, key: &'static str },
    /// A path that leaves the anchor, or is absolute, where one cannot: a `members` glob, a
    /// target's `path`, `package.workspace`. (A path dependency there is [`Source::Outside`].)
    OutsideAnchor { at: Span },
    /// A `members` glob that is no pattern.
    Pattern { at: Span, error: blaze_glob::PatternError },
    /// A `**` in a `members` glob: not read here.
    RecursiveGlob { at: Span },
    /// The start is under the root and not one of its members.
    NotAMember { start: Text<'a>, root: Text<'a> },
    /// A `[[bin]]` with no `path` whose file is in none of the places cargo looks, or a `[lib]`
    /// with no `path` and no `src/lib.rs`/`src/lib.bl`, or a target with no name to take.
    NoTargetFile { at: Span },
    /// Two files provide the same target (e.g. `src/lib.bl` and `src/lib.rs`, or
    /// `src/bin/run.rs` and `src/bin/run/main.rs`).
    AmbiguousTarget { at: Span, first: Text<'a>, second: Text<'a> },
    /// Two members of one name.
    DuplicateName { first: Span, second: Span },
    /// More than one of `branch`, `tag`, `rev`.
    GitReferences { at: Span },
    GitAndPath { at: Span },
    /// `[dev_dependencies]` and `[build_dependencies]` from the 2024 edition on.
    Underscored { at: Span },
    /// An integration test, example or bench refused: the package, the kind, the target (empty
    /// for a table with no name), its line, and the rule.
    Target { package: Text<'a>, kind: ExtraKind, target: Text<'a>, at: Span, why: TargetRefused<'a> },
}

impl fmt::Display for LayoutError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let at = |f: &mut fmt::Formatter<'_>, span: &Span| write!(f, "manifest {} bytes {}..{}: ", span.manifest.0, span.start, span.end);
        match self {
            LayoutError::Toml { manifest, error } => write!(f, "{}: {error}", manifest.as_str()),
            LayoutError::Expected { at: span, key, kind } => {
                at(f, span)?;
                write!(f, "`{key}` must be {kind}")
            }
            LayoutError::NoManifest { path } => write!(f, "{}: no such manifest", path.as_str()),
            LayoutError::NoPackageName { at: span } => {
                at(f, span)?;
                f.write_str("`[package]` has no `name`")
            }
            LayoutError::NotAPackage { manifest } => write!(f, "{}: a member's manifest has no `[package]`", manifest.as_str()),
            LayoutError::NotARoot { at: span } => {
                at(f, span)?;
                f.write_str("`package.workspace` names a manifest with no `[workspace]`")
            }
            LayoutError::Edition { at: span, why } => {
                at(f, span)?;
                write!(f, "the edition is {why}")
            }
            LayoutError::BlazeEditionBuildScript { package, root, at: span } => {
                at(f, span)?;
                write!(
                    f,
                    "package `{}` cannot use build script `{}` (`package.build` or automatic `build.rs` discovery). \
                     Blaze editions `blaze-2026.11` and `blaze-2027` eliminate stage Scripts. \
                     Use declarative native build metadata, set `build = false` for an unused script, \
                     or use a legacy Rust edition (2015–2024) for crates.io compatibility",
                    package.as_str(),
                    root.as_str(),
                )
            }
            LayoutError::BlazeEditionProcMacro { package, at: span } => {
                at(f, span)?;
                write!(
                    f,
                    "package `{}` cannot declare a procedural macro library (such as `[lib] proc-macro = true`). \
                     Blaze editions `blaze-2026.11` and `blaze-2027` eliminate stage Scripts. \
                     Use `#[blaze::reflect]` and `inline for`, or use a legacy Rust edition (2015–2024) for crates.io compatibility",
                    package.as_str(),
                )
            }
            LayoutError::NotInherited { at: span, key } => {
                at(f, span)?;
                write!(f, "`{key}` is inherited with `workspace = true`, and the root's `[workspace]` does not offer it")
            }
            LayoutError::OutsideAnchor { at: span } => {
                at(f, span)?;
                f.write_str("the path leaves the directory the workspace is read under, or is absolute")
            }
            LayoutError::Pattern { at: span, error } => {
                at(f, span)?;
                write!(f, "{error}")
            }
            LayoutError::RecursiveGlob { at: span } => {
                at(f, span)?;
                f.write_str("`**` in `workspace.members` is not read by blaze")
            }
            LayoutError::NotAMember { start, root } => write!(
                f,
                "{}: the package is under the workspace root {} and not one of its members",
                start.as_str(),
                root.as_str()
            ),
            LayoutError::NoTargetFile { at: span } => {
                at(f, span)?;
                f.write_str("no root file for this target where cargo looks")
            }
            LayoutError::AmbiguousTarget { at: span, first, second } => {
                at(f, span)?;
                write!(f, "ambiguous target root: both `{}` and `{}` exist", first.as_str(), second.as_str())
            }
            LayoutError::DuplicateName { first, second } => {
                at(f, second)?;
                write!(f, "a second member of the name the member at manifest {} has", first.manifest.0)
            }
            LayoutError::GitReferences { at: span } => {
                at(f, span)?;
                f.write_str("only one of `branch`, `tag` or `rev` may be given")
            }
            LayoutError::GitAndPath { at: span } => {
                at(f, span)?;
                f.write_str("a dependency is either by `git` or by `path`")
            }
            LayoutError::Underscored { at: span } => {
                at(f, span)?;
                f.write_str("the underscored table name is refused from the 2024 edition on; use the dashed one")
            }
            LayoutError::Target { package, kind, target, at: span, why } => {
                at(f, span)?;
                write!(f, "package `{}`: {} target `{}`: {why}", package.as_str(), kind.table(), target.as_str())
            }
        }
    }
}

impl fmt::Debug for LayoutError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for LayoutError<'_> {}

/// An answer to a manifest request.
enum Answer<'a> {
    Missing,
    Read(Raw<'a>),
}

/// The reader: the answers so far.
pub struct Layout<'a> {
    alloc: Alloc<'a>,
    start: Text<'a>,
    /// Manifests answered, in the order answered (their ids).
    manifests: CapVec<(Text<'a>, Answer<'a>)>,
    /// Path to its index in `manifests`.
    by_path: BTreeMap<Text<'a>, u32, Alloc<'a>>,
    /// Directory to its entries, sorted by name (`None`: no such directory).
    listings: BTreeMap<Text<'a>, Option<CapVec<(Text<'a>, bool)>>, Alloc<'a>>,
    /// Listing answers are infallible. Report malformed entries on the next pass.
    invalid_listing: bool,
    /// Whether the members' integration tests, examples and benches are read
    /// ([`Layout::with_test_targets`]); off by default.
    test_targets: bool,
    /// Whether non-member path packages (`[patch.*]`, excluded member path dependencies, and
    /// their transitive normal/build path dependencies) are read ([`Layout::with_path_packages`]);
    /// off by default.
    path_packages: bool,
}

impl Drop for Layout<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        replace_linear(&mut self.manifests, CapVec::new()).drop_with(alloc);
        with alloc = alloc {
            for entries in self.listings.values_mut() {
                take_option(entries).drop_with(alloc);
            }
        }
    }
}

impl<'a> Layout<'a> {
    /// The same reader, also finding and checking each member's integration tests, examples and
    /// benches ([`Member::extras`]). Only for the workspace the user builds: a dependency is
    /// published without `tests/`, `examples/` and `benches/` as a matter of course and its
    /// targets of those kinds are never built, so a dependency's layout is read with [`Layout::new`]
    /// alone, which finds none of them and reads their tables for shape only.
    pub fn with_test_targets(mut self) -> Layout<'a> {
        self.test_targets = true;
        self
    }

    /// The same reader, also reading non-member path packages reached from the root manifest's
    /// `[patch.*]` tables, excluded `path` dependencies of workspace members, and their transitive
    /// normal/build `path` dependencies ([`Units::path_packages`]). Only for the workspace the user
    /// builds: cargo ignores `[patch]` in fetched dependencies.
    pub fn with_path_packages(mut self) -> Layout<'a> {
        self.path_packages = true;
        self
    }

    /// A reader of the workspace of the package in `start` (anchor-relative; normalized here).
    /// A `start` that leaves the anchor is refused.
    pub fn new(start: &str, alloc: Alloc<'a>) -> Result<Layout<'a>, LayoutError<'a>> {
        let start = match join("", start, alloc) {
            Some(start) => start,
            None => return Err(LayoutError::NoManifest { path: String::from_str_in(start, alloc) }),
        };
        Ok(Layout {
            alloc,
            start,
            manifests: CapVec::new(),
            by_path: BTreeMap::new_in(alloc),
            listings: BTreeMap::new_in(alloc),
            invalid_listing: false,
            test_targets: false,
            path_packages: false,
        })
    }

    /// The text of the manifest at `path` (as a [`Need::Manifest`] named it), `None` when there
    /// is none; read now, so a manifest that is no TOML is refused here.
    pub fn manifest(&mut self, path: &str, text: Option<&str>) -> Result<(), LayoutError<'a>> {
        let Some(path) = join("", path, self.alloc) else {
            return Err(LayoutError::NoManifest { path: String::from_str_in(path, self.alloc) });
        };
        if self.by_path.contains_key(path.as_str()) {
            return Ok(());
        }
        let Ok(index) = u32::try_from(self.manifests.len()) else {
            return Err(LayoutError::Expected {
                at: Span::new(ManifestId(u32::MAX), 0, 0),
                key: "workspace",
                kind: "small enough for every manifest to have a distinct 32-bit ID",
            });
        };
        let id = ManifestId(index);
        let answer = match text {
            Some(text) => Answer::Read(raw::read(text, id, &path, self.alloc)?),
            None => Answer::Missing,
        };
        self.by_path.insert(path.clone_in(self.alloc), id.0);
        with alloc = self.alloc {
            self.manifests.push((path, answer));
        }
        Ok(())
    }

    /// The entries of the directory `dir` (as a [`Need::Listing`] named it), `None` when there
    /// is no such directory.
    pub fn listing(&mut self, dir: &str, entries: Option<&[Entry<'_>]>) {
        let Some(dir) = join("", dir, self.alloc) else {
            self.invalid_listing = true;
            return;
        };
        let alloc = self.alloc;
        with alloc = alloc {
            let slot = self.listings.entry(dir).or_insert(None);
            let Some(entries) = entries else {
                take_option(slot).drop_with(alloc);
                return;
            };
            let mut out = LinearGuard::new(
                CapVec::with_capacity(entries.len().min(crate::MAX_INITIAL_CAPACITY)),
                |rows: CapVec<(Text<'a>, bool)>| rows.drop_with(alloc),
            );
            for entry in entries {
                // Every inferred target and glob appends a name as one component.
                if matches!(entry.name, "" | "." | "..") || entry.name.contains('/') || !relative_path(entry.name) {
                    self.invalid_listing = true;
                    break;
                }
                out.push((String::from_str_in(entry.name, self.alloc), entry.is_dir));
            }
            // glob reads a directory's entries in name order; so do members and binaries here.
            out.as_mut_slice().sort_unstable();
            // Repeated entries must not multiply the frontier at every glob component.
            out.dedup_with(drop);
            if out.windows(2).any(|pair| matches!(pair, [a, b] if a.0 == b.0)) {
                self.invalid_listing = true;
            }
            replace_linear(slot, Some(LinearGuard::dismiss(out))).drop_with(alloc);
        }
    }

    fn answer(&self, id: ManifestId) -> Option<&Answer<'a>> {
        let Ok(at) = usize::try_from(id.0) else { return None };
        self.manifests.get(at).map(|entry| &entry.1)
    }

    /// Everything the answers so far decide: the layout, or every request the reader can see
    /// it needs.
    pub fn pass(&self) -> Result<Pass<'a>, LayoutError<'a>> {
        if self.invalid_listing {
            return Err(LayoutError::Expected {
                at: Span::new(ManifestId(u32::MAX), 0, 0),
                key: "directory listing",
                kind: "anchor-relative with one file or directory per single-component name",
            });
        }
        BrandedAlloc::scope(self.alloc, |grant| {
            let mut p = Passing {
                layout: self,
                scratch: *grant,
                needs: Vec::new_in(self.alloc),
                pending_manifests: BTreeMap::new_in(self.alloc),
                pending_listings: BTreeMap::new_in(self.alloc),
            };
            let units = p.run()?;
            match (units, p.needs.is_empty()) {
                (Some(units), true) => Ok(Pass::Done(units)),
                (None, _) | (Some(_), false) => Ok(Pass::Need(p.needs)),
            }
        })
    }
}

/// A manifest looked up: not asked yet, missing, or read.
enum Look<'l, 'a> {
    Pending,
    Missing,
    Read(ManifestId, &'l Raw<'a>),
}

/// One pass: the answers, and the requests it makes.
struct Passing<'l, 'a, 'id> {
    scratch: BrandedAlloc<'id, Alloc<'a>>,
    layout: &'l Layout<'a>,
    needs: Vec<Need<'a>, Alloc<'a>>,
    pending_manifests: BTreeMap<Text<'a>, (), Alloc<'a>>,
    pending_listings: BTreeMap<Text<'a>, (), Alloc<'a>>,
}

/// Whether a package read into a [`Member`] is a workspace member or a non-member path package.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberRole {
    Workspace,
    PathPackage,
}

/// A member found: its directory, and the manifest read.
struct Found<'l, 'a> {
    dir: Text<'a>,
    id: ManifestId,
    package: &'l RawPackage<'a>,
}

/// Identity at a known directory, before the graph lowers paths to a source kind.
struct LocalPackage<'l, 'a> {
    member: Option<usize>,
    name: &'l str,
    version: Option<&'l (Text<'a>, blaze_semver::Version<Alloc<'a>>)>,
}

fn invalid_version<'a>(at: Span, key: &'static str, error: blaze_semver::Error) -> LayoutError<'a> {
    use blaze_semver::What;
    let kind = match error.what {
        What::End => "complete (the version ended early)",
        What::LeadingZero => "free of leading zeros in version numbers",
        What::Overflow => "within the 64-bit version number limit",
        What::Unexpected(_) => "valid semver (unexpected character)",
        What::EmptyIdentifier => "free of empty version identifiers",
        What::TooManyComparators { .. } => "within the comparator count limit",
        What::TooLong { .. } => "within the version text length limit",
        What::WildcardNotAlone => "a single comparator when using `*`",
        What::AfterWildcard => "free of numbers after a wildcard",
        What::ExpectedComma(_) => "a comma-separated list of comparators",
    };
    LayoutError::Expected { at, key, kind }
}

impl<'l, 'a> LocalPackage<'l, 'a> {
    fn validate(&self, dep: &RawDep<'a>) -> Result<(), LayoutError<'a>> {
        if self.name != dep.package.as_ref().unwrap_or(&dep.key).as_str() {
            return Err(LayoutError::Expected { at: dep.span, key: "package", kind: "the package at the dependency path" });
        }
        if let Some(req) = &dep.requirement {
            let default = blaze_semver::Version::<Alloc<'a>>::new(0, 0, 0);
            if !req.matches(self.version.map_or(&default, |(_, version)| version)) {
                return Err(LayoutError::Expected { at: dep.span, key: "version", kind: "satisfied by the package at the dependency path" });
            }
        }
        Ok(())
    }
}

impl<'l, 'a> Found<'l, 'a> {
    fn local(&self, member: Option<usize>, ws: Option<&'l RawWorkspace<'a>>) -> Result<LocalPackage<'l, 'a>, LayoutError<'a>> {
        let version = match &self.package.version {
            RawVersion::Absent => None,
            RawVersion::Written(version) => Some(version),
            RawVersion::Inherited(span) => match ws.and_then(|ws| ws.version.as_ref()) {
                Some(version) => Some(version),
                None => return Err(LayoutError::NotInherited { at: *span, key: "version" }),
            },
        };
        Ok(LocalPackage { member, name: self.package.name.as_str(), version })
    }
}

/// Discovery order decides both target order and the first diagnostic. Keep the
/// first occurrence of each name indexed separately from the ordered rows.
struct TargetIndex<'a, 'id> {
    scratch: BrandedAlloc<'id, Alloc<'a>>,
    inferred: BrandedVec<'id, (Text<'a>, Text<'a>)>,
    ambiguous: BrandedVec<'id, (Text<'a>, Text<'a>, Text<'a>)>,
    by_name: BTreeMap<Text<'a>, usize, Alloc<'a>>,
    by_conflict: BTreeMap<Text<'a>, usize, Alloc<'a>>,
}

impl Drop for TargetIndex<'_, '_> {
    fn drop(&mut self) {
        replace_linear(&mut self.inferred, BrandedVec::new()).free(&self.scratch);
        replace_linear(&mut self.ambiguous, BrandedVec::new()).free(&self.scratch);
    }
}

impl<'a, 'id> TargetIndex<'a, 'id> {
    fn new(scratch: BrandedAlloc<'id, Alloc<'a>>) -> Self {
        let alloc = *scratch.alloc();
        Self {
            scratch,
            inferred: BrandedVec::new(),
            ambiguous: BrandedVec::new(),
            by_name: BTreeMap::new_in(alloc),
            by_conflict: BTreeMap::new_in(alloc),
        }
    }

    fn first(&self, name: &str) -> Option<&Text<'a>> {
        self.inferred.get(*self.by_name.get(name)?).map(|entry| &entry.1)
    }

    fn conflict(&self, name: &str) -> Option<&(Text<'a>, Text<'a>, Text<'a>)> {
        self.ambiguous.get(*self.by_conflict.get(name)?)
    }

    fn collision(&mut self, name: Text<'a>, first: Text<'a>, second: Text<'a>) {
        self.record(name.clone(), first);
        self.record(name, second);
    }

    fn record(&mut self, name: Text<'a>, root: Text<'a>) {
        if let Some(existing) = self.first(name.as_str()) {
            if !self.by_conflict.contains_key(name.as_str()) {
                let first = existing.clone();
                self.by_conflict.insert(name.clone(), self.ambiguous.len());
                self.ambiguous.push(&self.scratch, (name.clone(), first, root.clone()));
            }
        } else {
            self.by_name.insert(name.clone(), self.inferred.len());
        }
        self.inferred.push(&self.scratch, (name, root));
    }

    // A renamed, written target can claim one of several candidates. Resolve
    // discovery conflicts only among the remaining roots, preserving file order.
    fn exclude_written<'p>(&mut self, dir: &str, paths: impl Iterator<Item = &'p str>) {
        if self.ambiguous.is_empty() {
            return;
        }
        let alloc = *self.scratch.alloc();
        let mut roots = BTreeMap::new_in(alloc);
        for path in paths.filter(|path| raw::file_path(path)) {
            // Invalid paths are diagnosed when resolving the written table.
            if let Some(root) = join(dir, path, alloc) {
                roots.insert(root, ());
            }
        }
        if roots.is_empty() {
            return;
        }
        let mut rows = replace_linear(&mut self.inferred, BrandedVec::new());
        self.by_name.clear();
        let conflicts = core::mem::replace(&mut self.by_conflict, BTreeMap::new_in(alloc));
        self.ambiguous.clear();
        rows.as_mut_slice().reverse();
        while let Some((name, root)) = rows.pop() {
            if !conflicts.contains_key(name.as_str()) || !roots.contains_key(root.as_str()) {
                self.record(name, root);
            }
        }
        rows.free(&self.scratch);
    }
}

impl<'l, 'a, 'id> Passing<'l, 'a, 'id> {
    fn alloc(&self) -> Alloc<'a> {
        self.layout.alloc
    }

    fn look(&mut self, manifest: &str) -> Look<'l, 'a> {
        let layout = self.layout;
        match layout.by_path.get(manifest) {
            Some(&id) => match layout.answer(ManifestId(id)) {
                Some(Answer::Missing) | None => Look::Missing,
                Some(Answer::Read(raw)) => Look::Read(ManifestId(id), raw),
            },
            None => {
                if !self.pending_manifests.contains_key(manifest) {
                    self.pending_manifests.insert(String::from_str_in(manifest, layout.alloc), ());
                    self.needs.push(Need::Manifest(String::from_str_in(manifest, self.alloc())));
                }
                Look::Pending
            }
        }
    }

    /// The entries of `dir`: `None` when not answered yet (asked now), `Some(None)` for no such
    /// directory.
    fn list(&mut self, dir: &str) -> Option<Option<&'l [(Text<'a>, bool)]>> {
        let layout = self.layout;
        match layout.listings.get(dir) {
            Some(entries) => Some(entries.as_ref().map(|it| it.as_slice())),
            None => {
                self.queue_missing_listing(dir);
                None
            }
        }
    }

    fn queue_missing_listing(&mut self, dir: &str) {
        if !self.pending_listings.contains_key(dir) {
            self.pending_listings.insert(String::from_str_in(dir, self.layout.alloc), ());
            self.needs.push(Need::Listing(String::from_str_in(dir, self.layout.alloc)));
        }
    }

    /// Asks for `dir/src` and `dir/src/bin` with the package's manifest, so its targets are
    /// known a pass sooner; a directory that is no package is answered `None` at little cost.
    fn prefetch(&mut self, dir: &str, role: MemberRole) {
        let alloc = self.alloc();
        let src = file(dir, "src", alloc);
        let bin = file(&src, "bin", alloc);
        let extras = role == MemberRole::Workspace && self.layout.test_targets;
        let mut request = |path: &str| {
            if !self.layout.listings.contains_key(path) {
                self.queue_missing_listing(path);
            }
        };
        // The package's own directory: whether `build.rs` is there.
        request(dir);
        request(&src);
        request(&bin);
        // `tests/`, `examples/`, `benches/`: the integration tests, examples and benches, when
        // they are read at all (workspace members only).
        if extras {
            for kind in ExtraKind::ALL {
                request(&file(dir, kind.dir(), alloc));
            }
        }
    }

    fn manifest_of(&self, dir: &str) -> Text<'a> {
        let mut path = String::from_str_in(dir, self.alloc());
        if !path.is_empty() {
            path.push('/');
        }
        path.push_str("Cargo.toml");
        path
    }

    fn missing(&self, path: &str) -> LayoutError<'a> {
        LayoutError::NoManifest { path: String::from_str_in(path, self.alloc()) }
    }

    /// `None` when some answer is still to come.
    fn run(&mut self) -> Result<Option<Units<'a>>, LayoutError<'a>> {
        let alloc = self.alloc();
        let start = self.layout.start.clone_in(alloc);
        let start_manifest = self.manifest_of(&start);
        self.prefetch(&start, MemberRole::Workspace);
        let (start_id, start_raw) = match self.look(&start_manifest) {
            Look::Pending => return Ok(None),
            Look::Missing => return Err(self.missing(&start_manifest)),
            Look::Read(id, raw) => (id, raw),
        };
        let Some((root_dir, root_id, root_ws)) = self.root(&start, start_id, start_raw)? else {
            return Ok(None);
        };
        let scratch = self.scratch;
        let mut members = LinearGuard::new(BrandedVec::new(), |v| v.free(&scratch));
        let mut complete = true;
        match root_ws {
            None => match &start_raw.package {
                Some(package) => members.push(&scratch, Found { dir: start.clone_in(alloc), id: start_id, package }),
                None => return Err(LayoutError::NotAPackage { manifest: start_manifest }),
            },
            Some(ws) => {
                let mut dirs = LinearGuard::new(BrandedVec::new(), |v| v.free(&scratch));
                if let Some(globs) = &ws.members {
                    for (glob, span) in globs.iter() {
                        complete &= self.expand(&root_dir, glob, *span, &mut dirs)?;
                    }
                }
                if !complete {
                    return Ok(None);
                }
                let mut visit = LinearGuard::new(BrandedVec::new(), |v| v.free(&scratch));
                for dir in dirs.iter().rev() {
                    visit.push(&scratch, (dir.clone_in(alloc), false));
                }
                let mut seen: BTreeMap<Text<'a>, (), Alloc<'a>> = BTreeMap::new_in(alloc);
                // The members, then the root's own package, each depth first through its path
                // dependencies.
                for round in 0..2 {
                    if round == 1 {
                        visit.push(&scratch, (root_dir.clone_in(alloc), false));
                    }
                    while let Some((dir, is_path_dep)) = visit.pop() {
                        if seen.contains_key(dir.as_str()) {
                            continue;
                        }
                        // cargo's `find_path_deps`: `exclude` leaves out a glob's match as well
                        // as a path dependency; a path dependency outside the root's directory
                        // is not a member.
                        if (is_path_dep && !within(&dir, &root_dir)) || ws.excluded(&dir)? {
                            continue;
                        }
                        seen.insert(dir.clone_in(alloc), ());
                        let manifest = self.manifest_of(&dir);
                        self.prefetch(&dir, MemberRole::Workspace);
                        let (id, raw) = match self.look(&manifest) {
                            Look::Pending => {
                                complete = false;
                                continue;
                            }
                            Look::Missing => return Err(self.missing(&manifest)),
                            Look::Read(id, raw) => (id, raw),
                        };
                        let Some(package) = &raw.package else {
                            if dir == root_dir {
                                continue;
                            }
                            return Err(LayoutError::NotAPackage { manifest });
                        };
                        if id != root_id && raw.workspace.is_some() {
                            return Err(LayoutError::Expected { at: package.span, key: "workspace", kind: "absent in a non-root member" });
                        }
                        if let Some((rel, at)) = &package.workspace {
                            let declared = join(&dir, rel, alloc).ok_or(LayoutError::OutsideAnchor { at: *at })?;
                            if declared != root_dir {
                                return Err(LayoutError::Expected { at: *at, key: "package.workspace", kind: "the root of the containing workspace" });
                            }
                        }
                        for dep in package.dependencies.iter().rev() {
                            if let Some((path, _)) = dep_path(dep, Some(ws), &root_dir, &dir, alloc)? {
                                visit.push(&scratch, (path, true));
                            }
                        }
                        members.push(&scratch, Found { dir, id, package });
                    }
                }
                if !complete {
                    return Ok(None);
                }
                if !seen.contains_key(start.as_str()) {
                    return Err(LayoutError::NotAMember { start: start_manifest, root: self.manifest_of(&root_dir) });
                }
            }
        }
        // Preserve discovery order for member IDs and duplicate diagnostics.
        let mut names = BTreeMap::new_in(alloc);
        for member in members.iter() {
            if let Some(first) = names.insert(member.package.name.as_str(), member.package.span) {
                return Err(LayoutError::DuplicateName { first, second: member.package.span });
            }
        }
        let root_raw = match self.layout.answer(root_id) {
            Some(Answer::Read(raw)) => raw,
            Some(Answer::Missing) | None => return Err(self.missing(&self.manifest_of(&root_dir))),
        };
        // Non-member path packages: `[patch.*]` entries in the root manifest, excluded path
        // dependencies of workspace members, and their transitive normal/build path dependencies.
        let mut path_found = LinearGuard::new(BrandedVec::new(), |v| v.free(&scratch));
        let mut patch_sources = BTreeMap::new_in(alloc);
        let mut outside_patches: Vec<OutsidePatch<'a>, Alloc<'a>> = Vec::new_in(alloc);
        if self.layout.path_packages {
            let mut seen_paths = BTreeMap::new_in(alloc);
            for member in members.iter() {
                seen_paths.insert(member.dir.clone_in(alloc), ());
            }
            // Pop the entire required member closure before visiting patch-only paths.
            // Otherwise a patch can reach a package first and hide a missing required
            // descendant. Direct patch manifests themselves are always required.
            let mut visit = LinearGuard::new(BrandedVec::new(), |v| v.free(&scratch));
            for (source_key, patch) in root_raw.patches.iter() {
                if let Some(path) = &patch.path {
                    if let Some(joined) = join(&root_dir, path, alloc) {
                        let sources = LinearGuard::new(BrandedVec::<(&Text<'a>, &RawDep<'a>)>::new(), |v| v.free(&scratch));
                        let entry = patch_sources.entry(joined.clone_in(alloc)).or_insert(sources);
                        entry.push(&scratch, (source_key, patch));
                        visit.push(&scratch, (joined, true));
                    } else {
                        let package = patch.package.as_ref().unwrap_or(&patch.key);
                        outside_patches.push(OutsidePatch {
                            source: source_key.clone_in(alloc),
                            key: patch.key.clone_in(alloc),
                            package: package.clone_in(alloc),
                            path: path.clone_in(alloc),
                            span: patch.span,
                        });
                    }
                }
            }
            for member in members.iter() {
                for dep in member.package.dependencies.iter() {
                    if let Some((joined, _)) = dep_path(dep, root_ws, &root_dir, &member.dir, alloc)? {
                        visit.push(&scratch, (joined, false));
                    }
                }
            }
            while let Some((dir, patch_only)) = visit.pop() {
                if seen_paths.contains_key(dir.as_str()) {
                    continue;
                }
                seen_paths.insert(dir.clone_in(alloc), ());
                let optional = patch_only && !patch_sources.contains_key(dir.as_str());
                let manifest = self.manifest_of(&dir);
                self.prefetch(&dir, MemberRole::PathPackage);
                let (id, raw) = match self.look(&manifest) {
                    Look::Pending => {
                        complete = false;
                        continue;
                    }
                    Look::Missing => {
                        if optional {
                            continue;
                        }
                        return Err(self.missing(&manifest));
                    }
                    Look::Read(id, raw) => (id, raw),
                };
                let Some(package) = &raw.package else {
                    if optional {
                        continue;
                    }
                    return Err(LayoutError::NotAPackage { manifest });
                };
                let Some((pkg_root_dir, _, pkg_ws)) = self.root(&dir, id, raw)? else {
                    complete = false;
                    continue;
                };
                for dep in package.dependencies.iter().filter(|dep| dep.kind != DepKind::Dev) {
                    if let Some((dep_dir, _)) = dep_path(dep, pkg_ws, &pkg_root_dir, &dir, alloc)? {
                        if !seen_paths.contains_key(dep_dir.as_str()) {
                            visit.push(&scratch, (dep_dir, patch_only));
                        }
                    }
                }
                path_found.push(&scratch, (Found { dir, id, package }, pkg_ws, pkg_root_dir));
            }
        }
        let mut locals = BTreeMap::new_in(alloc);
        for (i, member) in members.iter().enumerate() {
            locals.insert(member.dir.as_str(), member.local(Some(i), root_ws)?);
        }
        for (found, ws, _) in path_found.iter() {
            locals.insert(found.dir.as_str(), found.local(None, *ws)?);
        }
        let mut out = Vec::with_capacity_in(members.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
        for found in members.iter() {
            match self.member(found, &locals, root_ws, &root_dir, MemberRole::Workspace)? {
                Some(member) => out.push(member),
                None => complete = false,
            }
        }
        let mut path_packages = Vec::with_capacity_in(path_found.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
        for (found, pkg_ws, pkg_root_dir) in path_found.iter() {
            match self.member(found, &locals, *pkg_ws, pkg_root_dir, MemberRole::PathPackage)? {
                Some(pkg) => path_packages.push(pkg),
                None => complete = false,
            }
        }
        if !complete {
            return Ok(None);
        }
        for pkg in out.iter_mut().chain(path_packages.iter_mut()) {
            if let Some(sources) = patch_sources.get(pkg.dir.as_str()) {
                let local = locals.get(pkg.dir.as_str()).ok_or_else(|| LayoutError::NotAPackage { manifest: self.manifest_of(&pkg.dir) })?;
                for &(src, patch) in sources.iter() {
                    // Aliases from one source are adjacent. Validate every declaration before deduplicating.
                    local.validate(patch)?;
                    if pkg.patched_from.last().map_or(true, |existing| existing.as_str() != src.as_str()) {
                        pkg.patched_from.push(src.clone_in(alloc));
                    }
                }
            }
        }
        path_packages.sort_unstable_by(|a, b| a.dir.as_str().cmp(b.dir.as_str()));
        outside_patches.sort_unstable_by(|a, b| {
            (a.source.as_str(), a.package.as_str(), a.path.as_str())
                .cmp(&(b.source.as_str(), b.package.as_str(), b.path.as_str()))
        });
        let mut manifests = Vec::with_capacity_in(self.layout.manifests.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
        for (path, _) in self.layout.manifests.iter() {
            manifests.push(path.clone_in(alloc));
        }
        let root_package = root_raw.package.as_ref();
        let resolver = match (root_ws.and_then(|ws| ws.resolver.as_ref()), root_package.and_then(|p| p.resolver.as_ref())) {
            (Some(written), _) | (None, Some(written)) => Some((written.0.clone_in(alloc), written.1)),
            (None, None) => None,
        };
        let root_edition = out.iter().find(|member| member.manifest == root_id).map(|member| member.edition);
        Ok(Some(Units { manifests, root: root_id, members: out, path_packages, outside_patches, resolver, root_edition }))
    }

    /// The root: its directory, manifest and `[workspace]` (`None` for a start in no
    /// workspace); `Ok(None)` while an answer is still to come.
    fn root(
        &mut self,
        start: &Text<'a>,
        start_id: ManifestId,
        start_raw: &'l Raw<'a>,
    ) -> Result<Option<(Text<'a>, ManifestId, Option<&'l RawWorkspace<'a>>)>, LayoutError<'a>> {
        let alloc = self.alloc();
        if let Some(ws) = &start_raw.workspace {
            return Ok(Some((start.clone_in(alloc), start_id, Some(ws))));
        }
        if let Some((rel, span)) = start_raw.package.as_ref().and_then(|package| package.workspace.as_ref()) {
            let Some(dir) = join(start, rel, alloc) else { return Err(LayoutError::OutsideAnchor { at: *span }) };
            let manifest = self.manifest_of(&dir);
            return match self.look(&manifest) {
                Look::Pending => Ok(None),
                Look::Missing => Err(self.missing(&manifest)),
                Look::Read(id, raw) => match &raw.workspace {
                    Some(ws) => Ok(Some((dir, id, Some(ws)))),
                    None => Err(LayoutError::NotARoot { at: *span }),
                },
            };
        }
        // Every directory above, nearest first, asked at once.
        let mut found = None;
        let mut waiting = false;
        let mut dir = start.as_str();
        while let Some(up) = parent(dir) {
            dir = up;
            let manifest = self.manifest_of(dir);
            match self.look(&manifest) {
                Look::Pending => waiting = true,
                Look::Missing => {}
                Look::Read(id, raw) => {
                    if found.is_none() && !waiting {
                        if let Some(ws) = raw.workspace.as_ref() {
                            if !ws.excluded(start)? {
                                found = Some((String::from_str_in(dir, alloc), id, Some(ws)));
                            }
                        }
                    }
                }
            }
        }
        match (found, waiting) {
            (Some(found), _) => Ok(Some(found)),
            (None, true) => Ok(None),
            (None, false) => Ok(Some((start.clone_in(alloc), start_id, None))),
        }
    }

    /// The directories `glob` (relative to `root`) names, pushed onto `out`; `false` while a
    /// listing is still to come.
    fn expand(&mut self, root: &str, glob: &str, span: Span, out: &mut BrandedVec<'id, Text<'a>>) -> Result<bool, LayoutError<'a>> {
        let alloc = self.alloc();
        let scratch = self.scratch;
        // Validate the whole path even when an earlier wildcard has no matches.
        let literal = join(root, glob, alloc).ok_or(LayoutError::OutsideAnchor { at: span })?;
        let pattern = match blaze_glob::Pattern::new_in(glob, alloc) {
            Ok(pattern) => pattern,
            Err(error) => return Err(LayoutError::Pattern { at: span, error }),
        };
        if !pattern.has_metachars() {
            out.push(&scratch, literal);
            return Ok(true);
        }
        // Component by component: a literal one is joined, a pattern one matched against the
        // listing of the directories so far.
        let frontier = || LinearGuard::new(BrandedVec::<Text<'a>>::new(), |v| v.free(&scratch));
        let mut dirs = frontier();
        dirs.push(&scratch, String::from_str_in(root, alloc));
        let mut complete = true;
        for part in glob.split('/').filter(|part| !part.is_empty() && *part != ".") {
            let mut next = frontier();
            if part == ".." {
                // Siblings collapse to one parent. Re-expanding it once per child
                // multiplies the frontier at every repeated `*/..`.
                {
                    let mut parents: BTreeMap<&str, (), Alloc<'a>> = BTreeMap::new_in(alloc);
                    for dir in dirs.iter() {
                        let Some(up) = parent(dir) else { return Err(LayoutError::OutsideAnchor { at: span }) };
                        if parents.insert(up, ()).is_none() {
                            next.push(&scratch, String::from_str_in(up, alloc));
                        }
                    }
                }
                dirs = next;
                continue;
            }
            if part == "**" {
                return Err(LayoutError::RecursiveGlob { at: span });
            }
            let component = match blaze_glob::Pattern::new_in(part, alloc) {
                Ok(component) => component,
                Err(error) => return Err(LayoutError::Pattern { at: span, error }),
            };
            for dir in dirs.iter() {
                if !component.has_metachars() {
                    match join(dir, part, alloc) {
                        Some(joined) => next.push(&scratch, joined),
                        None => return Err(LayoutError::OutsideAnchor { at: span }),
                    }
                    continue;
                }
                match self.list(dir) {
                    None => complete = false,
                    Some(None) => {}
                    Some(Some(entries)) => {
                        for (name, is_dir) in entries {
                            if *is_dir && component.matches(name) {
                                next.push(&scratch, file(dir, name, alloc));
                            }
                        }
                    }
                }
            }
            dirs = next;
        }
        if !complete {
            return Ok(false);
        }
        for dir in dirs.iter() {
            out.push(&scratch, dir.clone_in(alloc));
        }
        Ok(true)
    }

    /// The member `found` with its targets and dependencies; `None` while a listing is still
    /// to come.
    fn member(
        &mut self,
        found: &Found<'l, 'a>,
        locals: &BTreeMap<&str, LocalPackage<'l, 'a>, Alloc<'a>>,
        ws: Option<&'l RawWorkspace<'a>>,
        root_dir: &str,
        role: MemberRole,
    ) -> Result<Option<Member<'a>>, LayoutError<'a>> {
        let alloc = self.alloc();
        let package = found.package;
        let (mut edition, edition_span) = match &package.edition {
            RawEdition::Absent => (PackageEdition::DEFAULT, None),
            RawEdition::Written(edition, span) => (*edition, Some(*span)),
            RawEdition::Inherited(span) => match ws.and_then(|ws| ws.edition) {
                Some(edition) => (edition, Some(*span)),
                None => return Err(LayoutError::NotInherited { at: *span, key: "edition" }),
            },
        };
        if matches!(&package.edition, RawEdition::Absent) {
            let Some(has_bl) = self.has_bl_target(found, role)? else { return Ok(None) };
            if has_bl {
                edition = PackageEdition::BLAZE_DEFAULT;
            }
        }
        // Check declarations after inheritance and `.bl` inference, before resolving targets.
        if edition.syntax >= edition::Edition::Edition2024 {
            if let Some(at) = package.underscored_table {
                return Err(LayoutError::Underscored { at });
            }
        }
        let forbids_scripts = edition.forbids_scripts_and_proc_macros();
        if forbids_scripts {
            let explicit = match &package.build {
                RawBuild::Path(path, span) => Some((join(&found.dir, path, alloc).unwrap_or_else(|| path.clone_in(alloc)), *span)),
                RawBuild::Auto(Some(span)) => Some((file(&found.dir, "build.rs", alloc), *span)),
                RawBuild::Auto(None) | RawBuild::None => None,
            };
            if let Some((root, at)) = explicit {
                return Err(LayoutError::BlazeEditionBuildScript { package: package.name.clone_in(alloc), root, at });
            }
            if let Some(lib) = package.lib.as_ref().filter(|lib| lib.proc_macro || lib.shadowed_proc_macro) {
                return Err(LayoutError::BlazeEditionProcMacro { package: package.name.clone_in(alloc), at: lib.span });
            }
        }
        // Both asked before either waits, so their listings come in one pass.
        let targets = self.targets(found, edition)?;
        let extras = match role == MemberRole::Workspace && self.layout.test_targets {
            true => self.extras(found, edition),
            false => Some((Vec::new_in(alloc), Vec::new_in(alloc))),
        };
        let (Some((lib, bins)), Some((extras, refused_targets))) = (targets, extras) else { return Ok(None) };
        let build = match &package.build {
            RawBuild::None => None,
            RawBuild::Path(path, span) => Some(Target {
                name: String::from_str_in("build-script-build", alloc),
                root: self.rooted(&found.dir, path, *span)?,
                span: *span,
                found: false,
                proc_macro: false,
                doctest: false,
                required_features: Vec::new_in(alloc),
            }),
            RawBuild::Auto(_) => match self.list(&found.dir) {
                None => return Ok(None),
                Some(entries) => match entries.is_some_and(|entries| entries.iter().any(|(n, d)| n.as_str() == "build.rs" && !*d)) {
                    true => Some(Target {
                        name: String::from_str_in("build-script-build", alloc),
                        root: file(&found.dir, "build.rs", alloc),
                        span: package.span,
                        found: true,
                        proc_macro: false,
                        doctest: false,
                        required_features: Vec::new_in(alloc),
                    }),
                    false => None,
                },
            },
        };
        if forbids_scripts {
            if let Some(build) = build {
                return Err(LayoutError::BlazeEditionBuildScript { package: package.name.clone_in(alloc), root: build.root, at: build.span });
            }
        }
        let local = locals.get(found.dir.as_str()).ok_or_else(|| LayoutError::NotAPackage { manifest: self.manifest_of(&found.dir) })?;
        let version = local.version.map(|(text, _)| text.clone_in(alloc));
        // The metadata, as cargo's normalization makes it (meta.rs).
        let mut values: [Text<'a>; 8] = core::array::from_fn(|_| String::new_in(alloc));
        for (at, ((raw, value), key)) in package.meta.iter().zip(values.iter_mut()).zip(META_KEYS).enumerate() {
            *value = match raw {
                RawMeta::Written(value) => value.clone_in(alloc),
                RawMeta::Inherited(span) => match ws.and_then(|ws| ws.meta.get(at)).and_then(Option::as_ref) {
                    None => return Err(LayoutError::NotInherited { at: *span, key }),
                    // A path the root states is the root's: made relative to this package's
                    // directory (cargo's `resolve_relative_path`).
                    Some(value) if (at == meta::README || at == meta::LICENSE_FILE) && !value.is_empty() => {
                        let from_anchor = self.rooted(root_dir, value, *span)?;
                        if within(&found.dir, &from_anchor) {
                            return Err(LayoutError::Expected { at: *span, key, kind: "a file, not a package directory or its ancestor" });
                        }
                        meta::relative_to(&from_anchor, &found.dir, alloc)
                    }
                    Some(value) => value.clone_in(alloc),
                },
                // Unstated: the first default readme that is a file in the package's directory.
                RawMeta::Absent if at == meta::README => match self.list(&found.dir) {
                    None => return Ok(None),
                    Some(entries) => {
                        let mut readme = "";
                        for name in meta::DEFAULT_READMES {
                            if entries.is_some_and(|entries| entries.iter().any(|(n, d)| n.as_str() == name && !*d)) {
                                readme = name;
                                break;
                            }
                        }
                        String::from_str_in(readme, alloc)
                    }
                },
                RawMeta::Absent => String::new_in(alloc),
            };
        }
        let meta = PackageMeta::new(values);
        let mut dependencies = Vec::with_capacity_in(package.dependencies.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
        for dep in package.dependencies.iter() {
            if role == MemberRole::PathPackage && dep.kind == DepKind::Dev {
                continue;
            }
            dependencies.push(self.dependency(dep, ws, root_dir, &found.dir, locals, edition)?);
        }
        // cargo's implicit features: an optional dependency no feature names as `dep:<name>`
        // is a feature of its own name that turns it on, placed on the dependency's line (the
        // Cargo Book, "Features", "Optional dependencies"). Every edition has them: the
        // proposed 2024 removal did not ship, and tempo (edition 2024) asks for one
        // (`tempo-dkg-onchain-artifacts`'s `commonware-consensus`).
        let mut features = Vec::with_capacity_in(package.features.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
        {
            // A suppressed implicit name is unavailable unless explicitly declared.
            let mut available = BTreeMap::new_in(alloc);
            let mut activations = BTreeMap::new_in(alloc);
            for feature in package.features.iter() {
                available.insert(feature.name.as_str(), true);
                for value in feature.enables.iter() {
                    if let Some(name) = value.strip_prefix("dep:") {
                        activations.insert(name, ());
                        if !available.contains_key(name) {
                            available.insert(name, false);
                        }
                    } else if let Some((name, _)) = value.split_once('/') {
                        if !name.ends_with('?') {
                            activations.insert(name, ());
                        }
                    }
                }
                features.push(feature.clone_in(alloc));
            }
            for dep in dependencies.iter().filter(|dep| dep.optional) {
                if !available.contains_key(dep.name.as_str()) {
                    available.insert(dep.name.as_str(), true);
                    activations.insert(dep.name.as_str(), ());
                    let mut enables = Vec::with_capacity_in(1, alloc);
                    let mut turn_on = String::from_str_in("dep:", alloc);
                    turn_on.push_str(&dep.name);
                    enables.push(turn_on);
                    features.push(Feature { name: dep.name.clone_in(alloc), enables, span: dep.span });
                } else if !activations.contains_key(dep.name.as_str()) {
                    // A same-named feature replaces the implicit one. Weak forwarding
                    // alone can never turn the dependency on.
                    return Err(LayoutError::Expected {
                        at: dep.span,
                        key: "optional",
                        kind: "activated by a feature using dep:name or name/feature",
                    });
                }
            }
            // Resolve local names only after every declaration, including forward and
            // cyclic references, and every implicit feature has been accounted for.
            for feature in package.features.iter() {
                for edge in feature.enables.iter() {
                    if !edge.starts_with("dep:") && !edge.contains('/') && available.get(edge.as_str()) != Some(&true) {
                        return Err(LayoutError::Expected { at: feature.span, key: "features", kind: "a declared or implicit feature" });
                    }
                }
            }
        }
        Ok(Some(Member {
            dir: found.dir.clone_in(alloc),
            manifest: found.id,
            name: package.name.clone_in(alloc),
            span: package.span,
            edition,
            edition_span,
            lib,
            bins,
            extras,
            refused_targets,
            dependencies,
            features,
            build,
            links: package.links.as_ref().map(|s| s.clone_in(alloc)),
            version,
            meta,
            patched_from: Vec::new_in(alloc),
        }))
    }

    /// Whether any declared or auto-discovered target of `found` uses a `.bl` source file;
    /// `None` while any required directory listing is still pending.
    fn has_bl_target(
        &mut self,
        found: &Found<'l, 'a>,
        role: MemberRole,
    ) -> Result<Option<bool>, LayoutError<'a>> {
        let alloc = self.alloc();
        let package = found.package;
        let check_extras = role == MemberRole::Workspace && self.layout.test_targets;
        if package.lib.as_ref().and_then(|t| t.path.as_ref()).is_some_and(|p| edition::is_bl_file(p))
            || package.bins.iter().any(|t| t.path.as_ref().is_some_and(|p| edition::is_bl_file(p)))
            || (check_extras
                && package.extras.iter().any(|t| t.path.as_ref().is_some_and(|p| edition::is_bl_file(p))))
        {
            return Ok(Some(true));
        }
        let dir = &found.dir;
        let Some(src) = join(dir, "src", alloc) else {
            return Err(LayoutError::OutsideAnchor { at: package.span });
        };
        // An explicitly rooted target hides its namesake. When discovery is
        // disabled only a written table without a path still needs inference.
        let infer_lib = package.lib.as_ref().map_or(package.autolib, |lib| lib.path.is_none());
        let mut bins = BTreeMap::new_in(alloc);
        for bin in package.bins.iter() {
            if let Some(name) = &bin.name {
                bins.insert(name.as_str(), bin.path.is_none());
            }
        }
        let infer_bin = |name: &str| bins.get(name).copied().unwrap_or(package.autobins.unwrap_or(true));
        let mut pending = false;
        match self.list(&src) {
            None => pending = true,
            Some(Some(entries)) => {
                if entries
                    .iter()
                    .any(|(n, is_dir)| !*is_dir && (n.as_str() == "lib.bl" && infer_lib
                        || n.as_str() == "main.bl" && infer_bin(package.name.as_str())))
                {
                    return Ok(Some(true));
                }
                if entries.iter().any(|(n, is_dir)| *is_dir && n.as_str() == "bin") {
                    let bin = file(&src, "bin", alloc);
                    match self.dir_has_bl(&bin, infer_bin) {
                        None => pending = true,
                        Some(true) => return Ok(Some(true)),
                        Some(false) => {}
                    }
                }
            }
            Some(None) => {}
        }
        if check_extras {
            for kind in ExtraKind::ALL {
                let base = file(dir, kind.dir(), alloc);
                let auto = extra::auto_written(package, kind).unwrap_or(true);
                let mut names = BTreeMap::new_in(alloc);
                for target in package.extras.iter().filter(|target| target.kind == kind) {
                    if let Some(name) = &target.name {
                        names.insert(name.as_str(), target.path.is_none());
                    }
                }
                match self.dir_has_bl(&base, |name| names.get(name).copied().unwrap_or(auto)) {
                    None => pending = true,
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                }
            }
        }
        if pending { Ok(None) } else { Ok(Some(false)) }
    }

    /// Whether a target directory (`src/bin`, `tests`, `examples`, `benches`) contains any
    /// non-hidden `*.bl` file or `*/main.bl` entry; `None` while any listing is still pending.
    fn dir_has_bl(&mut self, base: &str, infer: impl Fn(&str) -> bool) -> Option<bool> {
        let alloc = self.alloc();
        let entries = match self.list(base)? {
            None => return Some(false),
            Some(entries) => entries,
        };
        let mut pending = false;
        for (name, is_dir) in entries {
            if name.starts_with('.') {
                continue;
            }
            if !*is_dir {
                if name.strip_suffix(".bl").is_some_and(&infer) {
                    return Some(true);
                }
                continue;
            }
            if !infer(name) {
                continue;
            }
            let sub = file(base, name, alloc);
            match self.list(&sub) {
                None => pending = true,
                Some(Some(sub_entries)) => {
                    if sub_entries.iter().any(|(n, d)| !*d && n.as_str() == "main.bl") {
                        return Some(true);
                    }
                }
                Some(None) => {}
            }
        }
        if pending { None } else { Some(false) }
    }

    /// The library and the binaries; `None` while a listing is still to come.
    fn targets(
        &mut self,
        found: &Found<'l, 'a>,
        edition: PackageEdition,
    ) -> Result<Option<(Option<Target<'a>>, Vec<Target<'a>, Alloc<'a>>)>, LayoutError<'a>> {
        let alloc = self.alloc();
        let package = found.package;
        let dir = &found.dir;
        let Some(src) = join(dir, "src", alloc) else { return Err(LayoutError::OutsideAnchor { at: package.span }) };
        let Some(src_entries) = self.list(&src) else { return Ok(None) };
        let has = |entries: Option<&[(Text<'a>, bool)]>, name: &str, want_dir: bool| {
            entries.is_some_and(|entries| entries.iter().any(|(n, d)| n.as_str() == name && *d == want_dir))
        };
        let autobins = package.autobins.unwrap_or(!(edition.syntax == edition::Edition::Edition2015 && !package.bins.is_empty()));
        // The binaries found by their files: `src/main.{bl,rs}`, `src/bin/<name>.{bl,rs}`,
        // `src/bin/<name>/main.{bl,rs}`, each (name, root). Multiple candidates for
        // the same target are recorded in `ambiguous` and reported as an explicit error.
        let mut index = TargetIndex::new(self.scratch);
        match (has(src_entries, "main.bl", false), has(src_entries, "main.rs", false)) {
            (true, true) => {
                index.collision(package.name.clone_in(alloc), file(&src, "main.bl", alloc), file(&src, "main.rs", alloc));
            }
            (true, false) => {
                index.record(package.name.clone_in(alloc), file(&src, "main.bl", alloc));
            }
            (false, true) => {
                index.record(package.name.clone_in(alloc), file(&src, "main.rs", alloc));
            }
            (false, false) => {}
        }
        if has(src_entries, "bin", true) {
            let bin = file(&src, "bin", alloc);
            match self.list(&bin) {
                None => return Ok(None),
                Some(None) => {}
                Some(Some(entries)) => {
                    for (name, is_dir) in entries {
                        // cargo skips hidden entries (`src/bin/.x.rs`).
                        if name.starts_with('.') {
                            continue;
                        }
                        if !is_dir {
                            if let Some((stem, _)) = edition::strip_source_ext(name) {
                                index.record(String::from_str_in(stem, alloc), file(&bin, name, alloc));
                            }
                            continue;
                        }
                        let sub = file(&bin, name, alloc);
                        match self.list(&sub) {
                            None => return Ok(None),
                            Some(sub_entries) => {
                                match (has(sub_entries, "main.bl", false), has(sub_entries, "main.rs", false)) {
                                    (true, true) => {
                                        index.collision(name.clone_in(alloc), file(&sub, "main.bl", alloc), file(&sub, "main.rs", alloc));
                                    }
                                    (true, false) => {
                                        index.record(name.clone_in(alloc), file(&sub, "main.bl", alloc));
                                    }
                                    (false, true) => {
                                        index.record(name.clone_in(alloc), file(&sub, "main.rs", alloc));
                                    }
                                    (false, false) => {}
                                }
                            }
                        }
                    }
                }
            }
        }
        let has_lib_bl = has(src_entries, "lib.bl", false);
        let has_lib_rs = has(src_entries, "lib.rs", false);
        let lib = match &package.lib {
            Some(lib) => {
                let root = match &lib.path {
                    Some(path) => self.rooted(dir, path, lib.span)?,
                    None => match (has_lib_bl, has_lib_rs) {
                        (true, true) => {
                            return Err(LayoutError::AmbiguousTarget {
                                at: lib.span,
                                first: file(&src, "lib.bl", alloc),
                                second: file(&src, "lib.rs", alloc),
                            });
                        }
                        (true, false) => file(&src, "lib.bl", alloc),
                        (false, true) => file(&src, "lib.rs", alloc),
                        (false, false) => return Err(LayoutError::NoTargetFile { at: lib.span }),
                    },
                };
                Some(Target {
                    name: lib_name(lib.name.as_ref(), &package.name, alloc),
                    root,
                    span: lib.span,
                    found: false,
                    proc_macro: lib.proc_macro,
                    doctest: lib.doctest.unwrap_or(true),
                    required_features: Vec::new_in(alloc),
                })
            }
            None if package.autolib => match (has_lib_bl, has_lib_rs) {
                (true, true) => {
                    return Err(LayoutError::AmbiguousTarget {
                        at: package.span,
                        first: file(&src, "lib.bl", alloc),
                        second: file(&src, "lib.rs", alloc),
                    });
                }
                (true, false) => Some(Target {
                    name: lib_name(None, &package.name, alloc),
                    root: file(&src, "lib.bl", alloc),
                    span: package.span,
                    found: true,
                    proc_macro: false,
                    doctest: true,
                    required_features: Vec::new_in(alloc),
                }),
                (false, true) => Some(Target {
                    name: lib_name(None, &package.name, alloc),
                    root: file(&src, "lib.rs", alloc),
                    span: package.span,
                    found: true,
                    proc_macro: false,
                    doctest: true,
                    required_features: Vec::new_in(alloc),
                }),
                (false, false) => None,
            },
            None => None,
        };
        let mut bins: Vec<Target<'a>, Alloc<'a>> = Vec::new_in(alloc);
        let mut names = BTreeMap::new_in(alloc);
        index.exclude_written(dir, package.bins.iter().filter_map(|bin| bin.path.as_ref().map(|p| p.as_str())));
        for bin in package.bins.iter() {
            let target = self.bin(bin, dir, &index)?;
            if names.insert(target.name.clone_in(alloc), ()).is_some() {
                return Err(LayoutError::Expected { at: bin.span, key: "bin.name", kind: "unique within the package" });
            }
            bins.push(target);
        }
        if autobins {
            let mut roots = BTreeMap::new_in(alloc);
            for bin in bins.iter() {
                roots.insert(bin.root.clone_in(alloc), ());
            }
            for (name, first, second) in index.ambiguous.iter() {
                if !names.contains_key(name.as_str()) {
                    return Err(LayoutError::AmbiguousTarget {
                        at: package.span,
                        first: first.clone_in(alloc),
                        second: second.clone_in(alloc),
                    });
                }
            }
            for (name, root) in index.inferred.iter() {
                if index.conflict(name.as_str()).is_some() {
                    continue;
                }
                let taken = names.contains_key(name.as_str()) || roots.contains_key(root.as_str());
                if !taken {
                    names.insert(name.clone_in(alloc), ());
                    roots.insert(root.clone_in(alloc), ());
                    // A binary found by its file has no table, so no `required-features`.
                    bins.push(Target {
                        name: name.clone_in(alloc),
                        root: root.clone_in(alloc),
                        span: package.span,
                        found: true,
                        proc_macro: false,
                        doctest: false,
                        required_features: Vec::new_in(alloc),
                    });
                }
            }
        }
        Ok(Some((lib, bins)))
    }

    fn bin(
        &self,
        bin: &RawTarget<'a>,
        dir: &str,
        index: &TargetIndex<'a, 'id>,
    ) -> Result<Target<'a>, LayoutError<'a>> {
        let alloc = self.alloc();
        let Some(name) = &bin.name else { return Err(LayoutError::NoTargetFile { at: bin.span }) };
        let root = match &bin.path {
            Some(path) => self.rooted(dir, path, bin.span)?,
            None => {
                if let Some((_, first, second)) = index.conflict(name.as_str()) {
                    return Err(LayoutError::AmbiguousTarget {
                        at: bin.span,
                        first: first.clone_in(alloc),
                        second: second.clone_in(alloc),
                    });
                }
                match index.first(name.as_str()) {
                    Some(root) => root.clone_in(alloc),
                    None => return Err(LayoutError::NoTargetFile { at: bin.span }),
                }
            }
        };
        Ok(Target {
            name: name.clone_in(alloc),
            root,
            span: bin.span,
            found: false,
            proc_macro: false,
            doctest: false,
            required_features: bin.required_features.clone_in(alloc),
        })
    }

    fn rooted(&self, dir: &str, path: &str, span: Span) -> Result<Text<'a>, LayoutError<'a>> {
        if !raw::file_path(path) {
            return Err(LayoutError::Expected { at: span, key: "path", kind: "a file path" });
        }
        match join(dir, path, self.alloc()) {
            Some(root) if within(dir, &root) => Err(LayoutError::Expected { at: span, key: "path", kind: "a file path" }),
            Some(root) => Ok(root),
            None => Err(LayoutError::OutsideAnchor { at: span }),
        }
    }

    fn dependency(
        &self,
        dep: &RawDep<'a>,
        ws: Option<&'l RawWorkspace<'a>>,
        root_dir: &str,
        dir: &str,
        locals: &BTreeMap<&str, LocalPackage<'l, 'a>, Alloc<'a>>,
        edition: PackageEdition,
    ) -> Result<Dependency<'a>, LayoutError<'a>> {
        let alloc = self.alloc();
        // An inherited one takes the root's entry, with this one's features added and its
        // `optional`.
        let (from, base) = match dep.workspace {
            false => (dep, dir),
            true => match ws.and_then(|ws| ws.dependency(dep.key.as_str())) {
                Some(entry) => (entry, root_dir),
                None => return Err(LayoutError::NotInherited { at: dep.span, key: "dependencies" }),
            },
        };
        if edition.syntax >= edition::Edition::Edition2024 {
            if let Some(at) = dep.underscored_defaults.or(from.underscored_defaults) {
                return Err(LayoutError::Expected { at, key: "default_features", kind: "spelled `default-features` from edition 2024 on" });
            }
        }
        let package = from.package.as_ref().unwrap_or(&dep.key);
        let source = match (&from.path, &from.git) {
            (Some(path), _) => {
                match join(base, path, alloc) {
                    Some(joined) => match locals.get(joined.as_str()) {
                        Some(local) => {
                            local.validate(from)?;
                            match local.member {
                                Some(index) => Source::Member(index),
                                None => Source::Path(joined),
                            }
                        }
                        None => Source::Path(joined),
                    },
                    None => Source::Outside(path.clone_in(alloc)),
                }
            }
            (None, Some((url, reference))) => Source::Git { url: url.clone_in(alloc), reference: reference.clone_in(alloc) },
            (None, None) => Source::Registry {
                req: from.version.as_ref().map(|s| s.clone_in(alloc)),
                registry: from.registry.as_ref().map(|s| s.clone_in(alloc)),
            },
        };
        let mut features = from.features.clone_in(alloc);
        if dep.workspace && !dep.features.is_empty() {
            let mut seen: BTreeMap<&str, (), Alloc<'a>> = BTreeMap::new_in(alloc);
            for feature in from.features.iter() {
                seen.insert(feature.as_str(), ());
            }
            for feature in dep.features.iter() {
                if seen.insert(feature.as_str(), ()).is_none() {
                    features.push(feature.clone_in(alloc));
                }
            }
        }
        if dep.workspace && dep.package.as_ref().is_some_and(|name| name != package) {
            return Err(LayoutError::Expected { at: dep.span, key: "package", kind: "the package named by the workspace dependency" });
        }
        let default_features = match dep.workspace {
            true => dep.default_features.or(from.default_features).unwrap_or(true),
            false => dep.default_features.unwrap_or(true),
        };
        let artifact_kinds = match (&dep.artifact, dep.workspace) {
            (Some(kinds), _) => Some(kinds),
            (None, true) => from.artifact.as_ref(),
            (None, false) => None,
        };
        let artifact_lib = match (dep.artifact_lib, dep.workspace) {
            (Some(lib), _) => Some(lib),
            (None, true) => from.artifact_lib,
            (None, false) => None,
        };
        let artifact_target = match (&dep.artifact_target, dep.workspace) {
            (Some(target), _) => Some(target),
            (None, true) => from.artifact_target.as_ref(),
            (None, false) => None,
        };
        let artifact = match artifact_kinds {
            Some(raw_kinds) => {
                let mut kinds = Vec::with_capacity_in(raw_kinds.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
                for k in raw_kinds.iter() {
                    kinds.push(k.clone_in(alloc));
                }
                Some(ArtifactSpec {
                    kinds,
                    lib: artifact_lib.unwrap_or(false),
                    target: artifact_target.map(|t| t.clone_in(alloc)),
                })
            }
            None => {
                if artifact_lib.is_some() {
                    return Err(LayoutError::Expected { at: dep.span, key: "lib", kind: "only valid alongside `artifact = ...`" });
                }
                if artifact_target.is_some() {
                    return Err(LayoutError::Expected { at: dep.span, key: "target", kind: "only valid alongside `artifact = ...`" });
                }
                None
            }
        };
        Ok(Dependency {
            name: dep.key.clone_in(alloc),
            package: package.clone_in(alloc),
            kind: dep.kind,
            target: dep.target.as_ref().map(|s| s.clone_in(alloc)),
            source,
            optional: dep.optional,
            default_features,
            features,
            artifact,
            span: dep.span,
        })
    }
}

/// The directory a path dependency names (with its line), joined to the directory it is
/// relative to: the member's, or for an inherited one the root's.
fn dep_path<'a>(
    dep: &RawDep<'a>,
    ws: Option<&RawWorkspace<'a>>,
    root_dir: &str,
    dir: &str,
    alloc: Alloc<'a>,
) -> Result<Option<(Text<'a>, Span)>, LayoutError<'a>> {
    let (path, base) = match dep.workspace {
        false => (dep.path.as_ref(), dir),
        true => match ws.and_then(|ws| ws.dependency(dep.key.as_str())) {
            Some(entry) => (entry.path.as_ref(), root_dir),
            None => return Err(LayoutError::NotInherited { at: dep.span, key: "dependencies" }),
        },
    };
    match path {
        None => Ok(None),
        Some(path) => match join(base, path, alloc) {
            Some(joined) => Ok(Some((joined, dep.span))),
            // Absolute, or out of the anchor: never a member; [`Source::Outside`] says so.
            None => Ok(None),
        },
    }
}

/// The library's name: `[lib] name`, else the package's with `-` as `_`.
fn lib_name<'a>(written: Option<&Text<'a>>, package: &str, alloc: Alloc<'a>) -> Text<'a> {
    if let Some(name) = written {
        return name.clone_in(alloc);
    }
    let mut name = String::new_in(alloc);
    for ch in package.chars() {
        name.push(if ch == '-' { '_' } else { ch });
    }
    name
}

/// `dir/name`, for a name from a listing (one component).
fn file<'a>(dir: &str, name: &str, alloc: Alloc<'a>) -> Text<'a> {
    let mut out = String::from_str_in(dir, alloc);
    if !out.is_empty() {
        out.push('/');
    }
    out.push_str(name);
    out
}

/// `rel` joined to `dir` and normalized (`.` dropped, `..` taking a component off), as cargo
/// normalizes paths without reading the file system; `None` when it leaves the anchor or is
/// absolute.
pub(crate) fn join<'a>(dir: &str, rel: &str, alloc: Alloc<'a>) -> Option<Text<'a>> {
    if !relative_path(rel) {
        return None;
    }
    let mut out = String::from_str_in(dir, alloc);
    for part in rel.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                let cut = out.as_str().rfind('/').unwrap_or(0);
                if out.is_empty() {
                    return None;
                }
                out.truncate(cut);
            }
            part => {
                if !out.is_empty() {
                    out.push('/');
                }
                out.push_str(part);
            }
        }
    }
    Some(out)
}

/// Reject platform-specific roots on every host, including drive prefixes exposed
/// by normalization or by joining one component at a time.
pub(crate) fn relative_path(path: &str) -> bool {
    !path.starts_with('/')
        && !path.contains('\\')
        && !path.contains('\0')
        && !path.split('/').any(|part| matches!(part.as_bytes(), [drive, b':', ..] if drive.is_ascii_alphabetic()))
}

/// The directory above `dir`; `None` for the anchor.
fn parent(dir: &str) -> Option<&str> {
    if dir.is_empty() {
        return None;
    }
    Some(dir.rsplit_once('/').map_or("", |(up, _)| up))
}

/// Whether `path` is `dir` or under it.
fn within(path: &str, dir: &str) -> bool {
    dir.is_empty() || path == dir || (path.starts_with(dir) && path.as_bytes().get(dir.len()) == Some(&b'/'))
}
