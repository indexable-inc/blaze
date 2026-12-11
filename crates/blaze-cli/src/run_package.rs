//! Which workspace a command is in, and what `blaze run` and `blaze test` select in it (run.md,
//! "Run and test read the engine's answer (D147)", piece R3): the workspace's root found by
//! walking up from the folder the command was given, then a member's package and one of its
//! binaries for `run`, the packages (and a binary's tests) for `test`.
//!
//! **The root** ([`locate`]), as cargo finds it (the Cargo book, "The `[workspace]` section":
//! "the root is found by the `workspace` key or by walking parents"; cargo's `find_root`):
//! the package is the nearest folder at or above the one given (`blaze test crates/a`, or
//! `crates/a/src`) that holds a `Cargo.toml`; its root is its own manifest when it has
//! `[workspace]`, else the one `package.workspace` names, else the nearest folder above with
//! `[workspace]` whose `exclude` does not leave it out, else the package alone. The walk up to
//! the start folder is the workspace's one manifest reader's (blaze-manifest `Layout`, started
//! at the package); above the start folder it is the read-only ancestors' (bstd
//! `Fs::ancestors_in`), which can find a root there but give no folder to check it as (a checkout
//! is a `Dir` beneath the start), so such a root is a refusal naming it and how to start
//! there ([`PickError::RootAboveStart`]), never the package read alone against a root that
//! says otherwise.
//!
//! **The selection** (useful, not parity, rule 5; the words a cargo user already types):
//!
//! - The package: `-p <name>` (`--package`) names a member by its package name; `run` takes
//!   one, `test` any number. Else, in a member's folder ([`Select::member`]), that member
//!   (cargo's current package; `default-members` is the root's alone). Else, for `run`, with
//!   `--bin <name>`, the one member that has a binary of that name. Else the root's own
//!   package when the root is one. Else, under a virtual root, the one package with a binary
//!   among the root's `default-members` when it is written, or among all members when it is not
//!   (cargo's `cargo run` in a virtual workspace with one binary). Else a refusal that lists
//!   every package with a binary: "say which: `blaze run -p <name>`". For `test`, the
//!   defaults are the root's `default-members`, else the root's package, else every member.
//! - The binary: `--bin <name>` names one of the package's. Else its one binary. Else a
//!   refusal that lists them: "say which: `--bin <name>`". For `test`, `--bin <name>` keeps
//!   the selected packages that have that binary (its tests alone run: run_names.rs filters the
//!   units by it), a refusal listing the binaries there are when none has it.
//! - The example: `--example <name>` names one of the package's examples (`examples/<name>.rs`,
//!   `examples/<name>/main.rs`, or an `[[example]]` table), run as the program with the
//!   package's dev-dependencies, as cargo runs one. With no `-p`, the one member that has an
//!   example of that name. `--bin` and `--example` may not be given together: they name
//!   different programs.
//!
//! Nothing is guessed past that: a name that matches nothing, or matches twice, is a refusal
//! naming what was asked and what there is (rule 3), never another package run instead.
//!
//! The choice is read from the manifests by the workspace's one manifest reader (blaze-manifest
//! `Layout`) laid from the root (the reader the engine's unit graph is made from, so the names
//! are the graph's units' package names, which run_names.rs selects the units by), plus the
//! root's `workspace.default-members`, which that reader leaves out. The program's crate root
//! names the program in its start list (engine_start.rs `RUN_SHAPE`), so two choices never
//! share one (rule 21).

use blaze_drive::Name;
use blaze_manifest::layout::{Entry, ExtraKind, Layout, Member, Need, Pass, Units};
use blaze_own::Vec;
use bstd::Cx;
use bstd::fs::{AncestorError, AncestorKind, Content, Dir, Durable, EntryKind, Fs, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;
use crate::checkout::Checkout;
use crate::sweep::{FromMeta, Stamp, Stamps};

/// Why run_package.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// The layout's refusal, when the pick fails with another error instead: the root above that
    /// claims the package (named as the cause), or the failed look for it.
    Superseded,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::Superseded => "superseded: the pick fails with another error, which is returned: the root above named as the layout refusal's cause, or the failed look for that root",
        }
    }
}

/// The passes the layout may take (units.rs `MOST_PASSES`; rule 18).
const MOST_PASSES: usize = 64;

/// The manifest's file name in a package's folder.
const MANIFEST: &str = "Cargo.toml";

/// What the command line asks of the choice: `-p <name>`, `--bin <name>` and
/// `--example <name>`, each optional, and the member's folder the command was given.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Select<'a> {
    /// The last `-p`: the package `run` runs.
    pub package: Option<&'a str>,
    /// `--bin <name>`: the package's binary to run.
    pub bin: Option<&'a str>,
    /// `--example <name>`: the package's example to run, instead of a binary.
    pub example: Option<&'a str>,
    /// Every `-p`, in the order given: `test` selects them all; `run` refuses more than one
    /// ([`PickError::SeveralPackages`]).
    pub test_packages: &'a [&'a str],
    /// The folder of the member the command was started in or given, relative to the root
    /// ([`Located::member`]); `""` at the root. With no `-p`, the selected package.
    pub member: &'a str,
}

impl Select<'_> {
    /// Neither flag, at the root: the rule's defaults.
    pub const NONE: Select<'static> = Select { package: None, bin: None, example: None, test_packages: &[], member: "" };
}

/// Where the command's workspace is ([`locate`]).
pub(crate) struct Located<'f> {
    /// The checkout anchor folder: the workspace root, or an enclosing folder when the workspace
    /// reaches path packages above its root (`manifest` then names the nested workspace's
    /// `Cargo.toml` relative to `root`).
    pub(crate) root: Dir<ReadWrite>,
    /// The anchor's path beneath the start folder (`""` for the start folder itself), what a
    /// shown path is joined to (engine_check.rs `Place::checkout`).
    pub(crate) at: &'f str,
    /// The package's folder the command was given, relative to `root` (`""` at the workspace root):
    /// [`Select::member`].
    pub(crate) member: &'f str,
    /// Anchor-relative manifest path when `root` is an enclosing anchor above the workspace root
    /// (e.g. `Some("workspaces/w/Cargo.toml")`); `None` when `root` IS the workspace root.
    pub(crate) manifest: Option<&'f str>,
    /// Optional pre-populated [`crate::source_tree::SourceTree`] (e.g. zero-unpack remote GitHub
    /// PACK v2 decoded directly into an in-memory source tree).
    pub(crate) source_tree: Option<std::sync::Arc<crate::source_tree::SourceTree>>,
}

/// The program chosen: its package, target name (the `--bin` or `--example` chosen), the
/// package's manifest, the target's crate root (each checkout-relative) and the package's edition
/// as a manifest writes it (`2024`,
/// `blaze-2026.11`), what the runner's front end is given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Program<'f> {
    pub package: &'f str,
    /// What `target` names: a binary (`--bin`) or an example (`--example`).
    pub kind: ProgramKind,
    /// The target's name: the binary's (`--bin`) or the example's (`--example`).
    pub target: &'f str,
    pub manifest: &'f str,
    pub root: &'f str,
    pub edition: &'f str,
}

impl<'f> Program<'f> {
    /// The start list's shape (engine_start.rs `RUN_SHAPE`): a binary and an example that share
    /// one crate root (a `[[bin]]` whose path is under `examples/`) are two programs, so the
    /// kind is in the shape beside the root.
    pub(crate) fn run_shape(&self) -> blaze_ids::ContentId {
        let domain = match self.kind {
            ProgramKind::Bin => crate::engine_start::RUN_SHAPE,
            ProgramKind::Example => crate::engine_start::RUN_EXAMPLE_SHAPE,
        };
        blaze_ids::ContentId::of(domain, self.root.as_bytes())
    }

    /// The units of the program's package: where `run`'s closure starts (units.rs names each
    /// member's units by its manifest's path).
    pub fn units(&self) -> Name {
        Name::manifest(self.manifest.as_bytes())
    }

    /// The folder of the target's crate root, with its slash (`src/`, `bin/tempo/src/`): where
    /// the program's own files are (program.rs `sources`).
    pub fn sources(&self) -> &'f str {
        match self.root.rfind('/') {
            Some(at) => &self.root[..=at],
            None => "",
        }
    }
}

type Owned = std::boxed::Box<str, std::alloc::Global>;
type Owneds = std::vec::Vec<Owned, std::alloc::Global>;

/// Why no program was chosen: each names what was asked and what the workspace has.
#[derive(Debug, PartialEq, Eq)]
pub enum PickError {
    /// `-p <asked>` names no member: the members' packages, in the layout's order.
    NoSuchPackage { asked: Owned, packages: Owneds },
    /// The package has no binary target (a library alone).
    NoBinary { package: Owned },
    /// `--bin <asked>` names no binary of `package` (or of any member, `package` `None`): the
    /// binaries there are, each `package/bin`.
    NoSuchBin { asked: Owned, package: Option<Owned>, bins: Owneds },
    /// `--bin <asked>` with no `-p` names a binary of more than one member.
    BinInSeveral { asked: Owned, packages: Owneds },
    /// `--example <asked>` names no example of `package` (or of any member, `package`
    /// `None`): the examples there are, each `package/name`.
    NoSuchExample { asked: Owned, package: Option<Owned>, examples: Owneds },
    /// `--example <asked>` with no `-p` names an example of more than one member.
    ExampleInSeveral { asked: Owned, packages: Owneds },
    /// `--bin` and `--example` together: they name different programs.
    BinAndExample,
    /// The package has several binaries and no `--bin`: each `name (root)`.
    WhichBin { package: Owned, bins: Owneds },
    /// A virtual root, no flag and no one package to run: the packages that have a binary.
    WhichPackage { packages: Owneds },
    /// The root's `default-members` names a path no member is at.
    DefaultNotMember { path: Owned },
    /// The root's `default-members` is not an array of strings, at its line and column.
    DefaultMembers { line: usize, column: usize },
    /// The root manifest could not be read as TOML (its `default-members`, its `[workspace]`).
    RootToml(blaze_toml::Error),
    /// No `Cargo.toml` in the folder given (`""`: the start folder) nor in any folder above it.
    NoManifest { start: Owned },
    /// The nearest `Cargo.toml` is above the start folder (`../Cargo.toml`): blaze reads a
    /// checkout only beneath the folder it starts in.
    ManifestAboveStart { manifest: Owned },
    /// The package's workspace root is above the start folder: the root's manifest
    /// (`../Cargo.toml`) and the package's folder from the start (`.` for the start itself).
    RootAboveStart { manifest: Owned, package: Owned },
    /// A manifest above the start folder could not be read as TOML.
    AboveToml { manifest: Owned, error: blaze_toml::Error },
    /// The folders above the start folder could not be read.
    Above(AncestorError),
    /// The root `package.workspace` names is not above the package's folder, so the package is
    /// not beneath the checkout that root is.
    OutsideRoot { package: Owned, root: Owned },
    /// The member's folder the command was given is no member of the root's layout: its
    /// folder, and the members' packages.
    NotAMember { dir: Owned, packages: Owneds },
    /// `blaze run` with more than one `-p`: it runs one program.
    SeveralPackages { asked: Owneds },
    /// `-p <selector>` query expression matched zero workspace packages.
    EmptySelector { selector: Owned },
    /// `blaze test --bin <asked>`: no selected package has a binary `asked`; the binaries of
    /// the selected packages, each `package/bin`.
    TestBin { asked: Owned, bins: Owneds },
    /// A positional checkout path was given, and no such directory exists beneath the start folder.
    NoSuchDir { dir: Owned },
    /// A positional checkout path was given, and it names a non-directory file.
    NotADirectory { path: Owned },
    /// Opening an enclosing anchor folder above the start folder (for sibling `path = "../..."`
    /// dependencies or repo-internal `#[path = "../..."]` modules) failed.
    EnclosingAnchor { at: Owned, why: Owned },
}

/// Suggests remote-spec syntax when a missing positional directory looks like a truncated remote
/// specifier (`github`, `crate`, `https`, etc.).
fn missing_dir_remote_hint(dir: &str) -> Option<&'static str> {
    let trimmed = dir.trim_end_matches('/');
    if trimmed.eq_ignore_ascii_case("github")
        || trimmed.eq_ignore_ascii_case("crate")
        || trimmed.eq_ignore_ascii_case("crates")
        || trimmed.eq_ignore_ascii_case("https")
        || trimmed.eq_ignore_ascii_case("http")
        || trimmed.starts_with("github/")
        || trimmed.starts_with("crate/")
        || trimmed.starts_with("crates/")
        || trimmed.starts_with("https:")
        || trimmed.starts_with("http:")
    {
        Some("did you mean `github:<owner>/<repo>` or `crate:<name>[@version]`?")
    } else {
        None
    }
}

/// Each item, back-quoted, comma-separated.
fn listed(f: &mut core::fmt::Formatter<'_>, items: &[Owned]) -> core::fmt::Result {
    for (at, item) in items.iter().enumerate() {
        let comma = if at == 0 { "" } else { ", " };
        write!(f, "{comma}`{item}`")?;
    }
    Ok(())
}

impl core::fmt::Display for PickError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let rule = "run_package.rs";
        match self {
            PickError::NoSuchPackage { asked, packages } => {
                write!(f, "`-p {asked}`: the workspace has no package `{asked}`; its packages: ")?;
                listed(f, packages)?;
                write!(f, " ({rule})")
            }
            PickError::NoBinary { package } => write!(
                f,
                "`blaze run`: the package `{package}` has no binary target (no `src/main.rs` and no `[[bin]]`): it is a library, so there is no program to run; `blaze check` and `blaze test` take it ({rule})"
            ),
            PickError::NoSuchBin { asked, package, bins } => {
                match package {
                    Some(package) => write!(f, "`blaze run --bin {asked}`: the package `{package}` has no binary `{asked}`; its binaries: ")?,
                    None => write!(f, "`blaze run --bin {asked}`: no package of the workspace has a binary `{asked}`; the binaries: ")?,
                }
                listed(f, bins)?;
                write!(f, " ({rule})")
            }
            PickError::BinInSeveral { asked, packages } => {
                write!(f, "`blaze run --bin {asked}`: more than one package has a binary `{asked}`, say which: `blaze run -p <name> --bin {asked}`; the packages: ")?;
                listed(f, packages)?;
                write!(f, " ({rule})")
            }
            PickError::NoSuchExample { asked, package, examples } if examples.is_empty() => match package {
                Some(package) => write!(f, "`blaze run --example {asked}`: the package `{package}` has no example targets ({rule})"),
                None => write!(f, "`blaze run --example {asked}`: no package of the workspace has example targets ({rule})"),
            },
            PickError::NoSuchExample { asked, package, examples } => {
                match package {
                    Some(package) => write!(f, "`blaze run --example {asked}`: the package `{package}` has no example `{asked}`; its examples: ")?,
                    None => write!(f, "`blaze run --example {asked}`: no package of the workspace has an example `{asked}`; the examples: ")?,
                }
                listed(f, examples)?;
                write!(f, " ({rule})")
            }
            PickError::ExampleInSeveral { asked, packages } => {
                write!(f, "`blaze run --example {asked}`: more than one package has an example `{asked}`, say which: `blaze run -p <name> --example {asked}`; the packages: ")?;
                listed(f, packages)?;
                write!(f, " ({rule})")
            }
            PickError::BinAndExample => write!(f, "`blaze run`: `--bin` and `--example` name different programs; give one ({rule})"),
            PickError::WhichBin { package, bins } => {
                write!(f, "`blaze run`: the package `{package}` has more than one binary, say which: `blaze run --bin <name>`; its binaries: ")?;
                listed(f, bins)?;
                write!(f, " ({rule})")
            }
            PickError::WhichPackage { packages } if packages.is_empty() => {
                write!(f, "`blaze run`: the workspace's root has no package of its own and no member has a binary target, so there is no program to run ({rule})")
            }
            PickError::WhichPackage { packages } => {
                write!(f, "`blaze run`: the workspace's root has no package of its own and no one package is the program, say which: `blaze run -p <name>`; the packages with a binary: ")?;
                listed(f, packages)?;
                write!(f, " ({rule})")
            }
            PickError::DefaultNotMember { path } => {
                write!(f, "the root's `default-members` names `{path}`, which is no member of the workspace ({rule})")
            }
            PickError::DefaultMembers { line, column } => {
                write!(f, "the root's `default-members` at line {line}, column {column} is not an array of paths ({rule})")
            }
            PickError::RootToml(error) => write!(f, "the workspace root's Cargo.toml: {error} ({rule})"),
            PickError::NoManifest { start } => {
                let start: &str = if start.is_empty() { "the folder blaze was started in" } else { &**start };
                write!(f, "no `Cargo.toml` in `{start}` or in any folder above it: there is no package to read ({rule} `locate`)")
            }
            PickError::ManifestAboveStart { manifest } => write!(
                f,
                "the nearest manifest is `{manifest}`, above the folder blaze was started in; blaze reads a checkout only beneath the folder it starts in: start blaze in that manifest's folder ({rule} `locate`)"
            ),
            PickError::RootAboveStart { manifest, package } => write!(
                f,
                "the package in `{package}` is in the workspace whose root is `{manifest}` (the nearest `[workspace]` above it that does not exclude it, cargo's rule), above the folder blaze was started in; blaze reads a checkout only beneath the folder it starts in: start blaze in the root's folder and give `-p <name>` or this member's folder, or make this package its own root with an empty `[workspace]` in its manifest ({rule} `locate`)"
            ),
            PickError::AboveToml { manifest, error } => write!(f, "`{manifest}`, read while looking for the workspace's root above the start folder: {error} ({rule} `locate`)"),
            PickError::Above(error) => write!(f, "looking for the workspace's root above the start folder: {error} ({rule} `locate`)"),
            PickError::OutsideRoot { package, root } => write!(
                f,
                "the package in `{package}` names the workspace root `{root}`, which is not a folder above it, so the package is not beneath the checkout that root is ({rule} `locate`)"
            ),
            PickError::NotAMember { dir, packages } => {
                write!(f, "`{dir}` is no member's folder of the workspace; its packages: ")?;
                listed(f, packages)?;
                write!(f, " ({rule})")
            }
            PickError::SeveralPackages { asked } => {
                write!(f, "`blaze run` runs one program, and was given more than one `-p`: ")?;
                listed(f, asked)?;
                write!(f, " ({rule})")
            }
            PickError::EmptySelector { selector } => {
                write!(f, "`-p {selector}` matched zero workspace packages ({rule})")
            }
            PickError::TestBin { asked, bins } if bins.is_empty() => {
                write!(f, "`blaze test --bin {asked}`: no selected package has a binary ({rule})")
            }
            PickError::TestBin { asked, bins } => {
                write!(f, "`blaze test --bin {asked}`: no selected package has a binary `{asked}`; their binaries: ")?;
                listed(f, bins)?;
                write!(f, " ({rule})")
            }
            PickError::NoSuchDir { dir } => match missing_dir_remote_hint(dir) {
                Some(hint) => write!(f, "`{dir}`: no such directory ({hint}) ({rule} `locate`)"),
                None => write!(f, "`{dir}`: no such directory beneath the folder blaze was started in ({rule} `locate`)"),
            },
            PickError::NotADirectory { path } => {
                write!(f, "`{path}`: is not a directory ({rule} `locate`)")
            }
            PickError::EnclosingAnchor { at, why } => {
                f.write_str("enclosing checkout anchor `")?;
                f.write_str(at)?;
                f.write_str("`: ")?;
                f.write_str(why)?;
                f.write_str(" (")?;
                f.write_str(rule)?;
                f.write_str(" `locate`)")
            }
        }
    }
}

fn owned(text: &str) -> Owned {
    Owned::from(text)
}

/// One of a workspace member's targets (`--bin` or `--example`), kept in the request frame or
/// decoded from the stat-validated workspace package index record (`BPI1`).
#[derive(Clone, Copy)]
struct IndexedTarget<'f> {
    kind: ProgramKind,
    name: &'f str,
    root: &'f str,
}

/// Which kind of program a selection names: a binary (`--bin` or the package's one) or an
/// example (`--example`). The crate root alone does not name a program: a `[[bin]]` whose
/// `path` is under `examples/` shares its root with the example found there (crates/gpu).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramKind {
    Bin,
    Example,
}

impl ProgramKind {
    /// Its tag in a `BPI2` target row.
    fn word(self) -> u32 {
        match self {
            ProgramKind::Bin => 0,
            ProgramKind::Example => 1,
        }
    }

    fn of_word(word: u32) -> Option<ProgramKind> {
        match word {
            0 => Some(ProgramKind::Bin),
            1 => Some(ProgramKind::Example),
            _ => None,
        }
    }

    /// The unit graph's kind for this target when its `required-features` leave it out.
    pub(crate) fn left_out_kind(self) -> blaze_unit_graph::LeftOutKind {
        match self {
            ProgramKind::Bin => blaze_unit_graph::LeftOutKind::Bin,
            ProgramKind::Example => blaze_unit_graph::LeftOutKind::Example,
        }
    }
}

/// One workspace member's selection metadata, unified across fresh `Layout` runs and `BPI1`
/// stat-validated cache hits (rule 30: one selection path).
#[derive(Clone, Copy)]
struct IndexedMember<'f> {
    name: &'f str,
    dir: &'f str,
    manifest: &'f str,
    edition: &'f str,
    is_root: bool,
    bins: &'f [IndexedTarget<'f>],
    /// The member's examples: a view of the same `BPI2` target table as `bins`.
    examples: &'f [IndexedTarget<'f>],
}

impl<'f> IndexedMember<'f> {
    /// The member's targets of `kind`: its binaries or its examples.
    fn targets(&self, kind: ProgramKind) -> &'f [IndexedTarget<'f>] {
        match kind {
            ProgramKind::Bin => self.bins,
            ProgramKind::Example => self.examples,
        }
    }
}

/// Resolved `workspace.default-members` state in a [`WorkspaceSnapshot`].
enum IndexedDefaults<'f> {
    Absent,
    Empty,
    Listed(&'f [u32]),
    Invalid(Option<PickError>),
}

/// Workspace member table + default-members state used by both [`pick_with_manifest`] and
/// [`test_selection_with_manifest`].
struct WorkspaceSnapshot<'f> {
    members: &'f [IndexedMember<'f>],
    defaults: IndexedDefaults<'f>,
}

fn named<'u, 'f>(members: &'u [IndexedMember<'f>], asked: &str) -> Result<&'u IndexedMember<'f>, PickError> {
    members.iter().find(|member| member.name == asked).ok_or_else(|| PickError::NoSuchPackage {
        asked: owned(asked),
        packages: members.iter().map(|member| owned(member.name)).collect(),
    })
}

/// The member whose folder is `dir` (root-relative); `None` for `""`, the root, whose defaults
/// are the root's rules. A folder no member is at is refused with the members' packages.
fn at_dir<'u, 'f>(members: &'u [IndexedMember<'f>], dir: &str) -> Result<Option<&'u IndexedMember<'f>>, PickError> {
    if dir.is_empty() {
        return Ok(None);
    }
    match members.iter().find(|member| member.dir == dir) {
        Some(member) => Ok(Some(member)),
        None => Err(PickError::NotAMember { dir: owned(dir), packages: members.iter().map(|member| owned(member.name)).collect() }),
    }
}

/// Whether `member` has the target `asked` names in `kind`.
fn has_target(member: &IndexedMember<'_>, kind: ProgramKind, asked: &str) -> bool {
    member.targets(kind).iter().any(|target| target.name == asked)
}

/// The targets of `members` of `kind`, each `package/name`, for a refusal that says what there is.
fn listed_targets<'m, 'f: 'm>(members: impl Iterator<Item = &'m IndexedMember<'f>>, kind: ProgramKind, frame: &Frame) -> Owneds {
    members
        .flat_map(|member| member.targets(kind).iter().map(move |target| (member, target)))
        .map(|(member, target)| owned(bstd::mem::format_in!(frame, "{}/{}", member.name, target.name).as_str()))
        .collect()
}

/// The package and the target `select` chooses from the workspace snapshot.
fn choose<'u, 'f>(snapshot: &'u mut WorkspaceSnapshot<'f>, select: Select<'_>, frame: &Frame) -> Result<(&'u IndexedMember<'f>, &'u IndexedTarget<'f>), PickError> {
    let members = snapshot.members;
    // `--bin` and `--example` name different programs: refused before anything reads either.
    let (kind, asked) = match (select.bin, select.example) {
        (Some(_), Some(_)) => return Err(PickError::BinAndExample),
        (None, Some(example)) => (ProgramKind::Example, Some(example)),
        (bin, None) => (ProgramKind::Bin, bin),
    };
    if select.test_packages.len() > 1 {
        let Some(asked) = asked else {
            return Err(PickError::SeveralPackages { asked: select.test_packages.iter().map(|asked| owned(asked)).collect() });
        };
        let mut selected: Vec<&IndexedMember<'f>, &Frame> = Vec::with_capacity_in(select.test_packages.len(), frame);
        for &pkg in select.test_packages {
            let member = named(members, pkg)?;
            if !selected.iter().any(|seen| core::ptr::eq(*seen, member)) {
                selected.push(member);
            }
        }
        let mut matches = selected.iter().copied().filter_map(|member| {
            member.targets(kind).iter().find(|target| target.name == asked).map(|target| (member, target))
        });
        return match (matches.next(), matches.next()) {
            (Some(found), None) => Ok(found),
            (Some(_), Some(_)) => {
                let packages = selected.iter().filter(|member| has_target(member, kind, asked)).map(|member| owned(member.name)).collect();
                Err(if kind == ProgramKind::Bin {
                    PickError::BinInSeveral { asked: owned(asked), packages }
                } else {
                    PickError::ExampleInSeveral { asked: owned(asked), packages }
                })
            }
            (None, _) => {
                let there = listed_targets(selected.iter().copied(), kind, frame);
                Err(if kind == ProgramKind::Bin {
                    PickError::NoSuchBin { asked: owned(asked), package: None, bins: there }
                } else {
                    PickError::NoSuchExample { asked: owned(asked), package: None, examples: there }
                })
            }
        };
    }
    let with_bins = || -> Owneds { members.iter().filter(|member| !member.bins.is_empty()).map(|member| owned(member.name)).collect() };
    let here = at_dir(members, select.member)?;
    let asked_package = select.package.or_else(|| (select.test_packages.len() == 1).then(|| select.test_packages[0]));
    let member = match (asked_package, asked, here) {
        (Some(asked), _, _) => named(members, asked)?,
        // In a member's folder that member is the package, its targets the ones `--bin` or
        // `--example` names.
        (None, _, Some(member)) => member,
        (None, Some(asked), None) => {
            let mut having = members.iter().filter(|member| has_target(member, kind, asked));
            match (having.next(), having.next()) {
                (Some(member), None) => member,
                (Some(_), Some(_)) => {
                    let packages = members.iter().filter(|member| has_target(member, kind, asked)).map(|member| owned(member.name)).collect();
                    return Err(if kind == ProgramKind::Bin {
                        PickError::BinInSeveral { asked: owned(asked), packages }
                    } else {
                        PickError::ExampleInSeveral { asked: owned(asked), packages }
                    });
                }
                (None, _) => {
                    let there = listed_targets(members.iter(), kind, frame);
                    return Err(if kind == ProgramKind::Bin {
                        PickError::NoSuchBin { asked: owned(asked), package: None, bins: there }
                    } else {
                        PickError::NoSuchExample { asked: owned(asked), package: None, examples: there }
                    });
                }
            }
        }
        (None, None, None) => match members.iter().find(|member| member.is_root) {
            // The root's own package.
            Some(member) => member,
            None => {
                // The members `default-members` names that have a binary (each once); with none
                // written, every member.
                let mut programs: Vec<&IndexedMember<'f>, &Frame> = Vec::new_in(frame);
                match &mut snapshot.defaults {
                    IndexedDefaults::Listed(indices) => {
                        for &idx in *indices {
                            if let Some(member) = u32_to_usize(idx).and_then(|at| members.get(at))
                                && !member.bins.is_empty()
                                && !programs.iter().any(|seen| core::ptr::eq(*seen, member))
                            {
                                programs.push(member);
                            }
                        }
                    }
                    IndexedDefaults::Absent | IndexedDefaults::Empty => {
                        programs.extend(members.iter().filter(|member| !member.bins.is_empty()));
                    }
                    IndexedDefaults::Invalid(err) => {
                        if let Some(err) = err.take() {
                            return Err(err);
                        }
                        return Err(PickError::WhichPackage { packages: with_bins() });
                    }
                }
                match programs.as_slice() {
                    [member] => *member,
                    _ => return Err(PickError::WhichPackage { packages: with_bins() }),
                }
            }
        },
    };
    let target = match asked {
        Some(asked) => match member.targets(kind).iter().find(|target| target.name == asked) {
            Some(target) => target,
            None => {
                let there = listed_targets(core::iter::once(member), kind, frame);
                return Err(if kind == ProgramKind::Bin {
                    PickError::NoSuchBin { asked: owned(asked), package: Some(owned(member.name)), bins: there }
                } else {
                    PickError::NoSuchExample { asked: owned(asked), package: Some(owned(member.name)), examples: there }
                });
            }
        },
        None => match member.bins {
            [] => return Err(PickError::NoBinary { package: owned(member.name) }),
            [bin] => bin,
            bins => {
                let bins = bins.iter().map(|bin| owned(bstd::mem::format_in!(frame, "{} ({})", bin.name, bin.root).as_str())).collect();
                return Err(PickError::WhichBin { package: owned(member.name), bins });
            }
        },
    };
    Ok((member, target))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DefaultPaths {
    Absent,
    Empty,
    Listed,
}

/// Anchor-relative directory of `units.root` (`""` for `"Cargo.toml"`, `"apps"` for `"apps/Cargo.toml"`).
fn root_dir_of<'a>(units: &'a Units<'_>) -> &'a str {
    units
        .manifests
        .get(units.root.0 as usize)
        .and_then(|m| m.as_str().strip_suffix(MANIFEST))
        .map(|dir| dir.strip_suffix('/').unwrap_or(dir))
        .unwrap_or("")
}

/// Visit the members named by the root's `workspace.default-members`. An explicitly empty
/// array selects zero test packages. The existing single-program picker treats it as absent.
fn for_defaults<'u, 'a>(
    root_dir: &str, root_text: &str, members: &'u [Member<'a>], frame: &Frame, mut visit: impl FnMut(&'u Member<'a>),
) -> Result<DefaultPaths, PickError> {
    blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
        let Some(item) = doc.root().get("workspace").and_then(|workspace| workspace.get("default-members")) else { return Ok(DefaultPaths::Absent) };
        let (line, column) = item.line_col();
        if !item.is_array() {
            return Err(PickError::DefaultMembers { line, column });
        }
        let mut paths = DefaultPaths::Empty;
        for entry in item.children() {
            let Some(path) = entry.as_str() else {
                let (line, column) = entry.line_col();
                return Err(PickError::DefaultMembers { line, column });
            };
            let mut path = path.trim_end_matches('/');
            while let Some(rest) = path.strip_prefix("./") {
                path = rest;
            }
            let path = if path == "." { "" } else { path };
            let mut joined = blaze_own::String::new_in(frame);
            let full_path = if root_dir.is_empty() {
                path
            } else if path.is_empty() {
                root_dir
            } else {
                joined.push_str(root_dir);
                joined.push('/');
                joined.push_str(path);
                joined.as_str()
            };
            let member = members.iter().find(|member| member.dir.as_str() == full_path)
                .ok_or_else(|| PickError::DefaultNotMember { path: owned(path) })?;
            visit(member);
            paths = DefaultPaths::Listed;
        }
        Ok(paths)
    })
    .map_err(PickError::RootToml)?
}

/// The workspace the command was given (`checkout`: the start folder, or a folder beneath it),
/// found as the module says: its root as the checkout, and the package's folder from it.
///
/// COST: one read a folder from the one given up to its package; a `[workspace]` root stops at
/// that single manifest read (with zero TOML DOM allocation when `[workspace]` is the leading
/// table header); a standalone package (no `[workspace]`, no `package.workspace`, no
/// workspace-inherited keys, and no `[workspace]` in any parent beneath the start folder) checks
/// only the folders above the start folder (one `getcwd`, one `stat` a folder, nearest first,
/// zero file reads or error allocations on missing ancestors) with zero `Layout` or directory
/// listings; only a member inside a workspace beneath the start folder (or a manifest needing
/// `Layout`'s refusal) walks the layout.
pub(crate) fn locate<'f>(cx: &Cx, fs: &Fs, checkout: &Checkout, frame: &'f Frame) -> Result<Located<'f>, CliError> {
    let manifest_path = crate::units::active_manifest_path(frame);
    locate_with_manifest(cx, fs, checkout, manifest_path, frame)
}

/// Verifies that an explicit positional checkout path (`Checkout::Under(dir)`) actually exists as
/// a directory beneath the start folder (Rule 3: never silently walk up from a nonexistent path
/// into the enclosing workspace).
pub(crate) fn validate_checkout_dir(cx: &Cx, fs: &Fs, checkout: &Checkout) -> Result<(), CliError> {
    let Checkout::Under(dir) = checkout else {
        return Ok(());
    };
    match fs.root().stat(cx, dir) {
        Ok(Some(meta)) if meta.dir => Ok(()),
        Ok(Some(_)) => Err(CliError::RunPackage(PickError::NotADirectory { path: owned(dir.as_str()) })),
        Ok(None) => Err(CliError::RunPackage(PickError::NoSuchDir { dir: owned(dir.as_str()) })),
        Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::NotADirectory) => {
            Err(CliError::RunPackage(PickError::NoSuchDir { dir: owned(dir.as_str()) }))
        }
        Err(error) => Err(error.into()),
    }
}

/// Like [`locate`], with an explicit optional `--manifest-path` (e.g. `Some("apps/Cargo.toml")`).
/// When `manifest_path` is `Some`, keeps the checkout root anchored at the repository root (`.`)
/// so sibling path dependencies (`../crates/*`) remain inside the anchor while `Layout::new(start, alloc)`
/// starts at the manifest's parent directory.
pub(crate) fn locate_with_manifest<'f>(
    cx: &Cx,
    fs: &Fs,
    checkout: &Checkout,
    manifest_path: Option<&str>,
    frame: &'f Frame,
) -> Result<Located<'f>, CliError> {
    let cx = cx.span("blaze: the workspace's root");
    validate_checkout_dir(&cx, fs, checkout)?;
    if let Some(raw) = manifest_path {
        let start = crate::units::manifest_start_dir(raw, frame)?;
        let (anchor_dir, at): (Dir<ReadWrite>, &'f str) = match checkout {
            Checkout::Here => (fs.root(), ""),
            Checkout::Under(dir) => (fs.open_dir(&cx, dir)?, kept(dir.as_str(), frame)?),
        };
        let manifest = manifest_in(start, frame);
        let mut text = Bytes::new_in(frame, "the manifest");
        match anchor_dir.read_all(&cx, &Path::new(manifest)?, &mut text) {
            Ok(_) => {}
            Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => {
                return Err(CliError::RunPackage(PickError::NoManifest { start: owned(manifest) }));
            }
            Err(error) => return Err(error.into()),
        }
        if starts_with_workspace_header(text.as_slice()) {
            return finish_manifest_located(&cx, fs, checkout, anchor_dir, at, start, "", manifest, text.as_slice(), frame);
        }
        if let Ok(text_str) = core::str::from_utf8(text.as_slice())
            && blaze_toml::Document::with_parsed(text_str, blaze_toml::Limits::CARGO, frame, |doc| {
                doc.root().get("workspace").is_some()
            }) == Ok(true)
        {
            return finish_manifest_located(&cx, fs, checkout, anchor_dir, at, start, "", manifest, text.as_slice(), frame);
        }
        let is_root = with_layout(&cx, &anchor_dir, start, frame, |units, _| {
            let root_manifest = units
                .manifests
                .get(units.root.0 as usize)
                .ok_or_else(|| CliError::Text { what: "the layout names no root manifest (run_package.rs)" })?;
            Ok(root_manifest.as_str() == manifest)
        })?;
        let member = if is_root { "" } else { start };
        return finish_manifest_located(&cx, fs, checkout, anchor_dir, at, start, member, manifest, text.as_slice(), frame);
    }
    let start: &'f str = match checkout {
        Checkout::Here => "",
        Checkout::Under(dir) => kept(dir.as_str(), frame)?,
    };
    let here = fs.root();
    // The package's folder: the nearest at or above `start` beneath the start folder with a
    // manifest (cargo's `find_root_manifest_for_wd`). Read directly so the found manifest is not
    // `stat`'d twice before its bytes are parsed.
    let mut package = None;
    let mut package_manifest = MANIFEST;
    let mut dir = start;
    let mut text = Bytes::new_in(frame, "the package's manifest");
    loop {
        text.clear();
        let manifest_path = manifest_in(dir, frame);
        match here.read_all(&cx, &Path::new(manifest_path)?, &mut text) {
            Ok(_) => {
                package = Some(dir);
                package_manifest = manifest_path;
                break;
            }
            Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => {}
            Err(error) => return Err(error.into()),
        }
        match up(dir) {
            Some(above) => dir = above,
            None => break,
        }
    }
    let picked = |why: PickError| CliError::RunPackage(why);
    let Some(package) = package else {
        return Err(match above(&cx, fs, start, Want::Manifest, frame)? {
            Some(manifest) => picked(PickError::ManifestAboveStart { manifest }),
            None => picked(PickError::NoManifest { start: owned(start) }),
        });
    };
    // Fast paths from the already-read manifest (avoiding `with_layout`, which lists the root and
    // `src/` with `getattrlistbulk` and maps a 2 MiB buffer on every edit):
    // 1. Leading `[workspace]` header: no multiline string or array can be open before the first
    //    non-comment line, so cargo's `find_root` stops here without parsing a large root
    //    manifest (e.g. thousands of `[workspace.dependencies]`) into a TOML DOM in `frame`.
    // 2. `[workspace]` anywhere else in a valid TOML manifest: cargo's `find_root` stops here.
    // 3. Standalone package: no `[workspace]`, no `package.workspace`, no `[workspace]` in any
    //    parent folder beneath the start folder, and no `[workspace]` above the start folder that
    //    claims it. When it has `[package]` and no `*.workspace = true` inheritance, it stands
    //    alone as its own root with zero directory listings; otherwise `with_layout` refuses it
    //    with its manifest span.
    if starts_with_workspace_header(text.as_slice()) {
        return finish_located(&cx, fs, here, package, "", Some(text.as_slice()), frame);
    }
    let mut checked_above_none = false;
    if let Ok(text_str) = core::str::from_utf8(text.as_slice())
        && let Ok((has_workspace, has_pkg, pkg_workspace, inherits)) =
            blaze_toml::Document::with_parsed(text_str, blaze_toml::Limits::CARGO, frame, |doc| {
                let has_workspace = doc.root().get("workspace").is_some();
                let pkg = doc.root().get("package");
                let has_pkg = pkg.is_some();
                let pkg_workspace = pkg.and_then(|pkg| pkg.get("workspace")).is_some();
                let inherits = !has_workspace && !pkg_workspace && has_pkg && uses_workspace_inheritance(doc);
                (has_workspace, has_pkg, pkg_workspace, inherits)
            })
    {
        if has_workspace {
            return finish_located(&cx, fs, here, package, "", Some(text.as_slice()), frame);
        }
        if !pkg_workspace && (package.is_empty() || !workspace_beneath(&cx, &here, package, frame)?) {
            if let Some(manifest) = above(&cx, fs, package, Want::Workspace, frame)? {
                return Err(picked(PickError::RootAboveStart { manifest, package: owned(shown_dir(package)) }));
            }
            checked_above_none = true;
            if has_pkg && !inherits {
                return finish_located(&cx, fs, here, package, "", Some(text.as_slice()), frame);
            }
        }
    }
    let laid = with_layout(&cx, &here, package, frame, |units, root_text| {
        let root_manifest = units.manifests.get(units.root.0 as usize).ok_or_else(|| CliError::Text { what: "the layout names no root manifest (run_package.rs)" })?;
        let root = match root_manifest.as_str().strip_suffix(MANIFEST) {
            Some("") => "",
            Some(dir) => match dir.strip_suffix('/') {
                Some(dir) => kept(dir, frame)?,
                None => return Err(CliError::Text { what: "the layout's root manifest is not a folder's `Cargo.toml` (run_package.rs)" }),
            },
            None => return Err(CliError::Text { what: "the layout's root manifest is not a folder's `Cargo.toml` (run_package.rs)" }),
        };
        // The root is a workspace's when the layout found one away from the package, or the
        // package's own manifest has `[workspace]`; else the package stands alone, under the
        // start folder at least.
        let workspace = root_manifest.as_str() != package_manifest || has(root_text, &["workspace"], frame).map_err(picked)?;
        Ok((root, workspace))
    });
    let root = match laid {
        Ok((root, true)) => root,
        Ok((_, false)) if checked_above_none => package,
        Ok((_, false)) => match above(&cx, fs, package, Want::Workspace, frame)? {
            Some(manifest) => return Err(picked(PickError::RootAboveStart { manifest, package: owned(shown_dir(package)) })),
            None => package,
        },
        // A refusal of the layout's (a key `workspace = true` with no root to offer it, say):
        // when nothing beneath the start folder names a root, the root above that claims the
        // package is the cause, and is named; else the layout's words stand.
        Err(refused) => {
            let cause = match checked_above_none {
                true => Ok(None),
                false => match root_beneath(&cx, &here, package, frame) {
                    Ok(true) => Ok(None),
                    Ok(false) => above(&cx, fs, package, Want::Workspace, frame),
                    Err(probe) => Err(probe),
                },
            };
            return Err(match cause {
                Ok(None) => refused,
                Ok(Some(manifest)) => {
                    bstd::error::ignored(refused, Ignore::Superseded);
                    picked(PickError::RootAboveStart { manifest, package: owned(shown_dir(package)) })
                }
                Err(probe) => {
                    bstd::error::ignored(refused, Ignore::Superseded);
                    probe
                }
            });
        }
    };
    let member = match package.strip_prefix(root) {
        _ if root.is_empty() => package,
        Some("") => "",
        Some(rest) if rest.starts_with('/') => &rest[1..],
        _ => return Err(picked(PickError::OutsideRoot { package: owned(shown_dir(package)), root: owned(shown_dir(root)) })),
    };
    finish_located(&cx, fs, here, root, member, None, frame)
}

/// Hard upper bound on ancestor ascent when no enclosing `.git` repository exists (Rule 18).
const MAX_NO_GIT_UP: usize = 8;
/// Hard upper bound on Cargo manifests read while discovering a transitive sibling `path = "../..."`
/// closure above the start folder (Rule 18).
const MAX_ENCLOSING_MANIFESTS: usize = 256;

/// Plan to widen a command's checkout anchor `up` levels above `fs.root()` when the workspace
/// or package reaches sibling `path = "../..."` dependencies (or repo-internal `#[path = "../..."]`
/// module files) outside the start folder.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct WidenedAnchor<'f> {
    /// How many directory levels above `fs.root()` the widened anchor sits (`>= 1`).
    pub(crate) up: u8,
    /// Relative path from `fs.root()` to the widened anchor (`".."`, `"../.."`, ...).
    pub(crate) at: &'f str,
    /// Workspace root directory relative to the widened anchor (e.g. `"verify-worker"` or `"storage/router"`).
    pub(crate) root: &'f str,
    /// Selected member directory relative to the widened anchor (`""` at workspace root).
    pub(crate) member: &'f str,
}

/// Finishes `--manifest-path` location: when started at `Checkout::Here` and the selected
/// workspace reaches sibling `path = "../..."` dependencies (or repo-internal `#[path = "../..."]`
/// module files) above `fs.root()`, widens the anchor within the enclosing repository / valid
/// manifest closure so every path stays anchor-relative.
#[expect(clippy::too_many_arguments, reason = "manifest-path locate context")]
fn finish_manifest_located<'f>(
    cx: &Cx,
    fs: &Fs,
    checkout: &Checkout,
    anchor_dir: Dir<ReadWrite>,
    at: &'f str,
    start: &'f str,
    member: &'f str,
    manifest: &'f str,
    manifest_bytes: &[u8],
    frame: &'f Frame,
) -> Result<Located<'f>, CliError> {
    if matches!(checkout, Checkout::Here)
        && let Some(plan) = plan_enclosing_anchor(cx, fs, &anchor_dir, start, member, Some(manifest_bytes), frame)?
        && !cx.is_simulated()
    {
        let widened = open_ancestor_anchor(cx, fs, plan.at, frame)?;
        return Ok(Located {
            root: widened,
            at: plan.at,
            member: plan.member,
            manifest: Some(manifest_in(plan.root, frame)),
            source_tree: None,
        });
    }
    Ok(Located { root: anchor_dir, at, member, manifest: Some(manifest), source_tree: None })
}

/// Builds a [`Located`] for workspace root `root` beneath `here` (`fs.root()`), with `member`
/// relative to `root`.
///
/// 1. When the workspace reaches sibling `path = "../..."` dependencies (or repo-internal
///    `#[path = "../..."]` modules) above `here`, widens the anchor up to the enclosing `.git`
///    repository root (or minimal verified manifest common ancestor when not in a git repo) while
///    refusing any traversal past that security boundary.
/// 2. Otherwise, when `root` is strictly beneath `here` and its manifests (or target roots) reach
///    outside `root` while staying beneath `here`, keeps `here` as the anchor (`at = ""`,
///    `manifest = Some("<root>/Cargo.toml")`) so every sibling package resolves anchor-relative
///    without `PathOutsideAnchor`.
fn finish_located<'f>(
    cx: &Cx,
    fs: &Fs,
    here: Dir<ReadWrite>,
    root: &'f str,
    member: &'f str,
    root_manifest_bytes: Option<&[u8]>,
    frame: &'f Frame,
) -> Result<Located<'f>, CliError> {
    if let Some(plan) = plan_enclosing_anchor(cx, fs, &here, root, member, root_manifest_bytes, frame)?
        && !cx.is_simulated()
    {
        let widened = open_ancestor_anchor(cx, fs, plan.at, frame)?;
        return Ok(Located {
            root: widened,
            at: plan.at,
            member: plan.member,
            manifest: Some(manifest_in(plan.root, frame)),
            source_tree: None,
        });
    }
    if root.is_empty() {
        return Ok(Located { root: here, at: "", member, manifest: None, source_tree: None });
    }
    if workspace_reaches_parent(cx, &here, root, frame)? || target_roots_climb_out_of_root(cx, &here, root, frame)? {
        let anchor_member = if member.is_empty() {
            ""
        } else {
            join_rel_in(root, member, frame)
        };
        return Ok(Located { root: here, at: "", member: anchor_member, manifest: Some(manifest_in(root, frame)), source_tree: None });
    }
    let root_dir = fs.open_dir(cx, &Path::new(root)?)?;
    Ok(Located { root: root_dir, at: root, member, manifest: None, source_tree: None })
}

/// Opens a native `Dir<ReadWrite>` for the enclosing anchor at relative path `at` (`".."`, `"../.."`),
/// canonicalized via `RealRoot::of_start` and split through `HomeRoot::split_for_fs` (which
/// refuses the filesystem root `/` or `C:\` by construction).
fn open_ancestor_anchor(cx: &Cx, fs: &Fs, at: &str, frame: &Frame) -> Result<Dir<ReadWrite>, CliError> {
    let real = blaze_proc_macro::script_sandbox::RealRoot::of_start(
        crate::scripts::checkout_path(at),
        blaze_own::planted::NoPlant,
    )
    .map_err(|e| CliError::EngineCheck(crate::engine_check::EngineCheckError::ServedRoot(e)))?;
    let abs = real.path().to_str().ok_or_else(|| {
        CliError::RunPackage(PickError::EnclosingAnchor {
            at: owned(at),
            why: owned("resolved anchor path is not valid UTF-8"),
        })
    })?;
    let (parent, leaf) = crate::store::HomeRoot::BlazeHome(abs).split_for_fs().map_err(|e| {
        let msg = bstd::mem::format_in!(frame, "{e}");
        CliError::RunPackage(PickError::EnclosingAnchor {
            at: owned(at),
            why: owned(msg.as_str()),
        })
    })?;
    let leaf_path = Path::new(leaf)?;
    fs.home(cx, parent, &leaf_path).map_err(|e| {
        let msg = bstd::mem::format_in!(frame, "{e}");
        CliError::RunPackage(PickError::EnclosingAnchor {
            at: owned(at),
            why: owned(msg.as_str()),
        })
    })
}

/// Plans whether the workspace rooted at `root` beneath `here` (`fs.root()`) needs the checkout
/// anchor widened above `here` to cover sibling `path = "../..."` dependencies (including
/// transitive chains) or enclosing-repo `#[path = "../..."]` module files.
///
/// Security boundary:
/// - If `here` itself contains `.git`, returns `Ok(None)` immediately (never climbs past a repo root).
/// - If an ancestor contains `.git` at `git_up`, `git_up` is a hard ceiling; paths escaping past
///   `git_up` (e.g. `../../../../../../etc`) are never followed and never trigger widening.
/// - Without `.git`, ascent stops strictly below the filesystem root (`/` on native), caps at
///   [`MAX_NO_GIT_UP`], and only widens to the lowest common ancestor of verified sibling packages
///   whose `Cargo.toml` actually exists and contains `[package]`.
pub(crate) fn plan_enclosing_anchor<'f>(
    cx: &Cx,
    fs: &Fs,
    here: &Dir<ReadWrite>,
    root: &'f str,
    member: &'f str,
    root_manifest_bytes: Option<&[u8]>,
    frame: &'f Frame,
) -> Result<Option<WidenedAnchor<'f>>, CliError> {
    // Hard ceiling 0: `here` is already a git repository root.
    if here.stat(cx, &Path::new(".git")?)?.is_some() {
        return Ok(None);
    }

    // Fast pre-check when root manifest bytes are already in memory: if there is no `..` substring
    // and no `[workspace]` with `members`, the manifest itself cannot reach above `here`. We only
    // proceed further if an enclosing `.git` exists (to check target roots for `#[path = "../..."]`).
    let manifest_may_climb = match root_manifest_bytes {
        Some(bytes) => bytes.windows(2).any(|w| w == b"..") || workspace_has_members_hint(bytes, frame),
        None => true,
    };

    let failed = |error: AncestorError| CliError::RunPackage(PickError::Above(error));
    let ancestors = fs.ancestors_in(cx, frame).map_err(failed)?;
    if ancestors.is_empty() {
        return Ok(None);
    }

    let git_path = Path::new(".git")?;
    let mut git_up: Option<usize> = None;
    for (idx, ancestor) in ancestors.iter().enumerate() {
        match ancestor.stat(cx, &git_path) {
            Ok(Some(_)) => {
                git_up = Some(idx + 1);
                break;
            }
            Ok(None) => {}
            Err(err) if matches!(err.kind, AncestorKind::NotFound | AncestorKind::NotADirectory | AncestorKind::Refused(_)) => {}
            Err(err) => return Err(failed(err)),
        }
    }

    let max_up = match git_up {
        Some(g) => g,
        None => {
            if !manifest_may_climb {
                return Ok(None);
            }
            let available = if cx.is_simulated() {
                ancestors.len()
            } else {
                // On native filesystems the topmost ancestor is `/` (or drive root); never open it.
                ancestors.len().saturating_sub(1)
            };
            available.min(MAX_NO_GIT_UP)
        }
    };
    if max_up == 0 {
        return Ok(None);
    }

    let Some(bounded_ancestors) = ancestors.get(..max_up) else {
        return Ok(None);
    };
    let ceiling_prefix = prefix_from_ancestors(bounded_ancestors, frame);
    let start_dir = join_rel_in(ceiling_prefix, root, frame);

    let mut verified_outside: Vec<&'f str, &'f Frame> = Vec::new_in(frame);
    let mut any_inside_ceiling_outside_here = false;

    if manifest_may_climb {
        // Seed BFS with `start_dir` (and any workspace members beneath `here`).
        // Tuple: `(dir_from_ceiling, is_workspace_member, is_root_manifest)`.
        let mut queue: Vec<(&'f str, bool, bool), &'f Frame> = Vec::new_in(frame);
        let mut seen: blaze_own::BTreeSet<&'f str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
        queue.push((start_dir, true, true));
        seen.insert(start_dir);

        // If `root` is a multi-member workspace beneath `here`, include its members so member-level
        // `path = "../../..."` dependencies are discovered too.
        let root_has_members = match root_manifest_bytes {
            Some(bytes) => workspace_has_members_hint(bytes, frame),
            None => true,
        };
        if root_has_members {
            let mut member_dirs = Vec::new_in(frame);
            collect_local_workspace_members(cx, here, root, &mut member_dirs, frame)?;
            for mdir in member_dirs.iter().copied() {
                let full = join_rel_in(ceiling_prefix, mdir, frame);
                if seen.insert(full) {
                    queue.push((full, true, false));
                }
            }
        }

        let mut bytes = Bytes::new_in(frame, "enclosing anchor manifest");
        let mut head = 0usize;
        while let Some(&(dir, is_member, is_root_manifest)) = queue.get(head) {
            head += 1;
            if head > MAX_ENCLOSING_MANIFESTS {
                break;
            }
            let manifest_rel = manifest_in(dir, frame);
            let Some(()) = read_above_or_here(cx, here, bounded_ancestors, manifest_rel, &mut bytes)? else {
                continue;
            };
            let Ok(text) = core::str::from_utf8(bytes.as_slice()) else {
                continue;
            };
            let mut extracted: Vec<&'f str, &'f Frame> = Vec::new_in(frame);
            let has_package = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| {
                extract_manifest_dep_paths(doc, is_member, is_root_manifest, &mut extracted, frame);
                doc.root().get("package").is_some()
            })
            .unwrap_or(false);

            if has_package && !is_within(dir, ceiling_prefix) {
                verified_outside.push(dir);
            }

            for raw_path in extracted.iter().copied() {
                if raw_path.is_empty() || raw_path.starts_with('/') || raw_path.starts_with('\\') {
                    continue;
                }
                let Some(target) = join_within_ceiling(dir, raw_path, frame) else {
                    // Climbs past the security ceiling (`git_up` or `max_up`): refused by construction.
                    continue;
                };
                if !is_within(target, ceiling_prefix) {
                    any_inside_ceiling_outside_here = true;
                }
                if seen.len() < MAX_ENCLOSING_MANIFESTS && seen.insert(target) {
                    queue.push((target, false, false));
                }
            }
        }
    }

    let chosen_up = match git_up {
        Some(g) => {
            if !verified_outside.is_empty()
                || any_inside_ceiling_outside_here
                || target_roots_climb_into_ceiling(cx, here, root, ceiling_prefix, frame)?
            {
                g
            } else {
                return Ok(None);
            }
        }
        None => {
            if verified_outside.is_empty() {
                return Ok(None);
            }
            let mut lca_depth = max_up;
            for dir in verified_outside.iter().copied() {
                let common = common_segment_count(ceiling_prefix, dir);
                if common < lca_depth {
                    lca_depth = common;
                }
            }
            let needed = max_up.saturating_sub(lca_depth);
            if needed == 0 {
                return Ok(None);
            }
            needed
        }
    };

    let Ok(up) = u8::try_from(chosen_up) else {
        return Ok(None);
    };
    let at = dots_up_in(chosen_up, frame);
    let Some(chosen_ancestors) = ancestors.get(..chosen_up) else {
        return Ok(None);
    };
    let anchor_prefix = prefix_from_ancestors(chosen_ancestors, frame);
    let new_root = join_rel_in(anchor_prefix, root, frame);
    let new_member = if member.is_empty() {
        ""
    } else {
        join_rel_in(new_root, member, frame)
    };
    Ok(Some(WidenedAnchor { up, at, root: new_root, member: new_member }))
}

/// Whether `bytes` is a TOML manifest with a `[workspace]` table that declares a non-empty `members`
/// list (a single-package `[workspace]` like `grim-replay-infra`'s `replay-reader` returns `false`,
/// avoiding directory listings).
fn workspace_has_members_hint(bytes: &[u8], frame: &Frame) -> bool {
    let Ok(text) = core::str::from_utf8(bytes) else {
        return false;
    };
    blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| {
        doc.root()
            .get("workspace")
            .and_then(|ws| ws.get("members"))
            .is_some_and(|list| list.children().next().is_some())
    })
    .unwrap_or(false)
}

/// Collects workspace member directories beneath `here` for a workspace rooted at `root`.
fn collect_local_workspace_members<'f>(
    cx: &Cx,
    here: &Dir<ReadWrite>,
    root: &str,
    out: &mut Vec<&'f str, &'f Frame>,
    frame: &'f Frame,
) -> Result<(), CliError> {
    let erased = blaze_own::Erased::new(frame);
    let Ok(mut layout) = Layout::new(root, erased.handle()) else {
        return Ok(());
    };
    for _ in 0..MOST_PASSES {
        let Ok(pass) = layout.pass() else {
            return Ok(());
        };
        let needs = match pass {
            Pass::Need(needs) => needs,
            Pass::Done(units) => {
                for m in units.members.iter() {
                    out.push(kept(m.dir.as_str(), frame)?);
                }
                return Ok(());
            }
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let mut bytes = Bytes::new_in(frame, "workspace member manifest");
                    let text = match here.read_all(cx, &Path::new(path.as_str())?, &mut bytes) {
                        Ok(_) => {
                            let Ok(text) = core::str::from_utf8(bytes.as_slice()) else {
                                return Ok(());
                            };
                            Some(kept(text, frame)?)
                        }
                        Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => None,
                        Err(error) => return Err(error.into()),
                    };
                    if layout.manifest(path.as_str(), text).is_err() {
                        return Ok(());
                    }
                }
                Need::Listing(dir) => {
                    let listing = crate::sweep::list_dir(cx, here, dir.as_str(), frame)?;
                    let listed_entries: Option<Vec<Entry<'_>, &Frame>> = listing.as_ref().map(|listing| {
                        let mut dir_entries = Vec::with_capacity_in(listing.dirs.len(), frame);
                        dir_entries.extend(listing.entries().map(|(name, is_dir)| Entry { name, is_dir }));
                        dir_entries
                    });
                    layout.listing(dir.as_str(), listed_entries.as_deref());
                }
            }
        }
    }
    Ok(())
}

/// Extracts all relative `path = "..."` strings from a parsed `Cargo.toml` dependency, workspace
/// dependency, and (for root manifests) `[patch.*]` tables.
fn extract_manifest_dep_paths<'f>(
    doc: &blaze_toml::Document<'_, '_>,
    include_dev: bool,
    include_patches: bool,
    out: &mut Vec<&'f str, &'f Frame>,
    frame: &'f Frame,
) {
    let root = doc.root();
    let mut collect_table = |table: blaze_toml::Item<'_, '_, '_>| {
        for dep in table.children() {
            if dep.is_table()
                && let Some(p) = dep.get("path").and_then(|v| v.as_str())
            {
                out.push(frame.alloc_str(p));
            }
        }
    };
    for section in ["dependencies", "build-dependencies"] {
        if let Some(table) = root.get(section) {
            collect_table(table);
        }
    }
    if include_dev && let Some(table) = root.get("dev-dependencies") {
        collect_table(table);
    }
    if let Some(targets) = root.get("target") {
        for target in targets.children() {
            for section in ["dependencies", "build-dependencies"] {
                if let Some(table) = target.get(section) {
                    collect_table(table);
                }
            }
            if include_dev && let Some(table) = target.get("dev-dependencies") {
                collect_table(table);
            }
        }
    }
    if let Some(ws_deps) = root.get("workspace").and_then(|ws| ws.get("dependencies")) {
        collect_table(ws_deps);
    }
    if include_patches && let Some(patches) = root.get("patch") {
        for source_table in patches.children() {
            collect_table(source_table);
        }
    }
}

/// Reads `rel_from_top` (normalized relative path beneath `ancestors.last()`) by stepping down
/// through `ancestors` whenever the leading segment matches `ancestor.toward()` (avoiding
/// `AboveRefused::IntoStart`) and reading from `here` once depth reaches 0.
fn read_above_or_here(
    cx: &Cx,
    here: &Dir<ReadWrite>,
    ancestors: &[bstd::fs::Ancestor],
    rel_from_top: &str,
    bytes: &mut Bytes<'_>,
) -> Result<Option<()>, CliError> {
    let mut cur_up = ancestors.len();
    let mut cur_tail = rel_from_top;
    loop {
        if cur_up == 0 {
            if cur_tail.is_empty() {
                return Ok(None);
            }
            bytes.clear();
            return match here.read_all(cx, &Path::new(cur_tail)?, bytes) {
                Ok(_) => Ok(Some(())),
                Err(error)
                    if matches!(
                        error.kind,
                        bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory | bstd::fs::FsKind::NotADirectory
                    ) =>
                {
                    Ok(None)
                }
                Err(error) => Err(error.into()),
            };
        }
        let Some(anc) = cur_up.checked_sub(1).and_then(|i| ancestors.get(i)) else {
            return Ok(None);
        };
        let toward = anc.toward();
        if cur_tail == toward {
            return Ok(None);
        }
        if let Some(rest) = cur_tail.strip_prefix(toward).and_then(|r| r.strip_prefix('/')) {
            cur_up -= 1;
            cur_tail = rest;
            continue;
        }
        bytes.clear();
        return match anc.read_all(cx, &Path::new(cur_tail)?, bytes) {
            Ok(_) => Ok(Some(())),
            Err(error)
                if matches!(
                    error.kind,
                    AncestorKind::NotFound
                        | AncestorKind::IsADirectory
                        | AncestorKind::NotADirectory
                        | AncestorKind::Refused(_)
                ) =>
            {
                Ok(None)
            }
            Err(error) => Err(CliError::RunPackage(PickError::Above(error))),
        };
    }
}

/// Joins relative `rel` onto normalized ceiling-relative directory `base`. Returns `None` if `rel`
/// is absolute or climbs above the ceiling (security boundary).
fn join_within_ceiling<'f>(base: &str, rel: &str, frame: &'f Frame) -> Option<&'f str> {
    if rel.starts_with('/') || rel.starts_with('\\') {
        return None;
    }
    let mut segs: Vec<&str, &Frame> = Vec::new_in(frame);
    for seg in base.split('/').filter(|s| !s.is_empty() && *s != ".") {
        segs.push(seg);
    }
    for seg in rel.split(['/', '\\']) {
        match seg {
            "" | "." => {}
            ".." => {
                segs.pop()?;
            }
            part => segs.push(part),
        }
    }
    if segs.is_empty() {
        return Some("");
    }
    let total = segs.iter().map(|s| s.len()).sum::<usize>() + segs.len().saturating_sub(1);
    let mut out = blaze_own::String::with_capacity_in(total, frame);
    for (i, seg) in segs.iter().enumerate() {
        if i > 0 {
            out.push('/');
        }
        out.push_str(seg);
    }
    Some(out.into_bump_str())
}

/// Joins two normalized `/`-separated relative paths (`""` is identity).
fn join_rel_in<'f>(a: &'f str, b: &'f str, frame: &'f Frame) -> &'f str {
    if a.is_empty() {
        return b;
    }
    if b.is_empty() {
        return a;
    }
    let mut out = blaze_own::String::with_capacity_in(a.len() + 1 + b.len(), frame);
    out.push_str(a);
    out.push('/');
    out.push_str(b);
    out.into_bump_str()
}

/// Builds the path from `ancestors.last()` down to `here` (`ancestors` is nearest-first).
fn prefix_from_ancestors<'f>(ancestors: &[bstd::fs::Ancestor], frame: &'f Frame) -> &'f str {
    let mut out = blaze_own::String::new_in(frame);
    for lower in ancestors.iter().rev() {
        if !out.is_empty() {
            out.push('/');
        }
        out.push_str(lower.toward());
    }
    out.into_bump_str()
}

/// Formats `up` repetitions of `".."` separated by `'/'` (`1` -> `".."`, `2` -> `"../.."`).
fn dots_up_in<'f>(up: usize, frame: &'f Frame) -> &'f str {
    let mut out = blaze_own::String::with_capacity_in(up.saturating_mul(3), frame);
    for i in 0..up {
        if i > 0 {
            out.push('/');
        }
        out.push_str("..");
    }
    out.into_bump_str()
}

/// Number of shared leading `/`-separated segments between two normalized paths.
fn common_segment_count(a: &str, b: &str) -> usize {
    a.split('/')
        .filter(|s| !s.is_empty())
        .zip(b.split('/').filter(|s| !s.is_empty()))
        .take_while(|(x, y)| x == y)
        .count()
}

/// Checks whether standard crate root files (`src/lib.rs`, `src/main.rs`) under `root` contain a
/// `#[path = "..."]` attribute that climbs above `root` while staying inside the ceiling
/// (`ceiling_prefix` above `here`). Used when inside an enclosing `.git` repo so standalone crates
/// sharing sibling source files via `#[path = "../../sibling/src/foo.rs"]` widen cleanly while
/// paths escaping the repo (e.g. `#[path = "../../../../../../etc/passwd"]`) remain refused.
fn target_roots_climb_into_ceiling(
    cx: &Cx,
    here: &Dir<ReadWrite>,
    root: &str,
    ceiling_prefix: &str,
    frame: &Frame,
) -> Result<bool, CliError> {
    let mut bytes = Bytes::new_in(frame, "crate root for #[path] check");
    let pkg_from_ceiling = join_rel_in(ceiling_prefix, root, frame);
    for rel_file in ["src/lib.rs", "src/main.rs"] {
        let here_path = join_rel_in(root, rel_file, frame);
        bytes.clear();
        match here.read_all(cx, &Path::new(here_path)?, &mut bytes) {
            Ok(_) => {
                if source_has_climbing_path_attr(bytes.as_slice(), "src", pkg_from_ceiling, frame) {
                    return Ok(true);
                }
            }
            Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory | bstd::fs::FsKind::NotADirectory) => {}
            Err(error) => return Err(error.into()),
        }
    }
    Ok(false)
}

/// Like [`target_roots_climb_into_ceiling`] for `Checkout::Under(root)` where `here` is already
/// the enclosing anchor (`ceiling_prefix = ""`).
fn target_roots_climb_out_of_root(
    cx: &Cx,
    here: &Dir<ReadWrite>,
    root: &str,
    frame: &Frame,
) -> Result<bool, CliError> {
    target_roots_climb_into_ceiling(cx, here, root, "", frame)
}

/// Scans Rust source bytes for `#[path = "..."]` literals whose target climbs above `pkg_file_dir`
/// (relative to the package root, e.g. `"src"`) while remaining inside the enclosing ceiling
/// (`pkg_from_ceiling` + `pkg_file_dir`).
fn source_has_climbing_path_attr(bytes: &[u8], pkg_file_dir: &str, pkg_from_ceiling: &str, frame: &Frame) -> bool {
    if !bytes.windows(2).any(|w| w == b"..") || !bytes.windows(4).any(|w| w == b"path") {
        return false;
    }
    let Ok(text) = core::str::from_utf8(bytes) else {
        return false;
    };
    let ceiling_file_dir = join_rel_in(pkg_from_ceiling, pkg_file_dir, frame);
    let mut rest = text;
    while let Some(at) = rest.find("#[") {
        let Some(after_attr) = rest.get(at + 2..) else {
            break;
        };
        rest = after_attr;
        let trimmed = rest.trim_start();
        let Some(after_path) = trimmed.strip_prefix("path") else {
            continue;
        };
        if after_path.as_bytes().first().is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_') {
            continue;
        }
        let after_eq = match after_path.trim_start().strip_prefix('=') {
            Some(s) => s.trim_start(),
            None => continue,
        };
        let Some(literal) = extract_str_literal(after_eq) else {
            continue;
        };
        if literal.starts_with('/') || literal.starts_with('\\') {
            continue;
        }
        // Must climb out of the package root (`join_within_ceiling(pkg_file_dir, literal)` is `None`)
        // AND stay inside the security ceiling (`join_within_ceiling(ceiling_file_dir, literal)` is `Some`).
        if join_within_ceiling(pkg_file_dir, literal, frame).is_none()
            && join_within_ceiling(ceiling_file_dir, literal, frame).is_some()
        {
            return true;
        }
    }
    false
}

/// Extracts the inner slice of a Rust `"..."` or `r#"..."#` string literal at the start of `s`.
fn extract_str_literal(s: &str) -> Option<&str> {
    if let Some(after_q) = s.strip_prefix('"') {
        let end = after_q.find('"')?;
        return after_q.get(..end);
    }
    let after_r = s.strip_prefix('r')?;
    let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
    let body = after_r.get(hashes..)?.strip_prefix('"')?;
    let close = [b'#'; 16];
    let need = close.get(..hashes)?;
    let mut pos = 0usize;
    while let Some(q) = body.get(pos..)?.find('"') {
        let q_abs = pos + q;
        let tail = body.get(q_abs + 1..)?;
        if tail.as_bytes().starts_with(need) {
            return body.get(..q_abs);
        }
        pos = q_abs + 1;
    }
    None
}

/// Whether `path` equals `dir` or lies strictly beneath `dir` (both normalized `/`-separated).
fn is_within(path: &str, dir: &str) -> bool {
    dir.is_empty() || path == dir || (path.starts_with(dir) && path.as_bytes().get(dir.len()) == Some(&b'/'))
}

/// Whether the workspace rooted at `root` (strictly beneath `here`) references any local path
/// package outside `root` (via member/workspace `path` dependencies or root `[patch.*]`).
fn workspace_reaches_parent(cx: &Cx, here: &Dir<ReadWrite>, root: &str, frame: &Frame) -> Result<bool, CliError> {
    let erased = blaze_own::Erased::new(frame);
    let Ok(mut layout) = Layout::new(root, erased.handle()).map(Layout::with_path_packages) else {
        return Ok(false);
    };
    for _ in 0..MOST_PASSES {
        let needs = match layout.pass() {
            Ok(Pass::Need(needs)) => needs,
            Ok(Pass::Done(units)) => {
                if units.path_packages.iter().any(|pkg| !is_within(pkg.dir.as_str(), root)) {
                    return Ok(true);
                }
                for m in units.members.iter() {
                    if m.dependencies.iter().any(|dep| {
                        matches!(&dep.source, blaze_manifest::layout::Source::Path(dir) if !is_within(dir.as_str(), root))
                    }) {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            // A missing manifest outside `root` (e.g. `path = "../../../libs/missing"` inside `here`)
            // still needs `here` as anchor so `units::lay` reports `NoManifest` rather than `PathOutsideAnchor`.
            Err(blaze_manifest::layout::LayoutError::NoManifest { path }) => {
                return Ok(!is_within(path.as_str(), root));
            }
            Err(_) => return Ok(false),
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let mut bytes = Bytes::new_in(frame, "a manifest");
                    let text = match here.read_all(cx, &Path::new(path.as_str())?, &mut bytes) {
                        Ok(_) => match core::str::from_utf8(bytes.as_slice()) {
                            Ok(text) => Some(kept(text, frame)?),
                            Err(_) => return Ok(false),
                        },
                        Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => None,
                        Err(error) => return Err(error.into()),
                    };
                    if layout.manifest(path.as_str(), text).is_err() {
                        return Ok(false);
                    }
                }
                Need::Listing(dir) => {
                    let listing = crate::sweep::list_dir(cx, here, dir.as_str(), frame)?;
                    let entries: Option<Vec<Entry<'_>, &Frame>> = listing.as_ref().map(|listing| {
                        let mut entries = Vec::with_capacity_in(listing.dirs.len(), frame);
                        entries.extend(listing.entries().map(|(name, is_dir)| Entry { name, is_dir }));
                        entries
                    });
                    layout.listing(dir.as_str(), entries.as_deref());
                }
            }
        }
    }
    Ok(false)
}

/// The folder above `dir` beneath the start folder; `None` for the start folder itself.
fn up(dir: &str) -> Option<&str> {
    match dir.rfind('/') {
        Some(cut) => Some(&dir[..cut]),
        None if !dir.is_empty() => Some(""),
        None => None,
    }
}

/// `dir`'s manifest (`Cargo.toml` for the start folder, `a/Cargo.toml` beneath it), in `frame`.
fn manifest_in<'f>(dir: &str, frame: &'f Frame) -> &'f str {
    if dir.is_empty() {
        return MANIFEST;
    }
    let mut joined = blaze_own::String::with_capacity_in(dir.len() + 1 + MANIFEST.len(), frame);
    joined.push_str(dir);
    joined.push('/');
    joined.push_str(MANIFEST);
    joined.into_bump_str()
}

/// Trim leading ASCII horizontal whitespace (TOML `ws`: space and tab).
fn trim_toml_ws_start(mut bytes: &[u8]) -> &[u8] {
    while let Some((&first, rest)) = bytes.split_first() {
        if first == b' ' || first == b'\t' {
            bytes = rest;
        } else {
            break;
        }
    }
    bytes
}

/// Whether `bytes` begins (after optional UTF-8 BOM, blank lines, and `#` comments) with a
/// top-level `[workspace]` TOML table header.
///
/// No multiline string or array can be open before the first non-comment line, so a leading
/// `[workspace]` header unambiguously marks this manifest as a workspace root (Cargo's
/// `find_root` stops immediately) without parsing a large root manifest into a TOML DOM. Any
/// other manifest (`# [workspace]`, `[package]` first, `[workspaces]`, `[[workspace]]`, trailing
/// tokens) returns `false` and falls through to `blaze_toml::Document::parse_in`.
fn starts_with_workspace_header(bytes: &[u8]) -> bool {
    let bytes = bytes.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(bytes);
    for raw_line in bytes.split(|&b| b == b'\n') {
        let line = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
        let trimmed = trim_toml_ws_start(line);
        if trimmed.is_empty() || trimmed.first() == Some(&b'#') {
            continue;
        }
        let Some(after_open) = trimmed.strip_prefix(b"[") else { return false };
        let after_open = trim_toml_ws_start(after_open);
        let Some(after_key) = after_open.strip_prefix(b"workspace") else { return false };
        let after_key = trim_toml_ws_start(after_key);
        let Some(after_close) = after_key.strip_prefix(b"]") else { return false };
        let trailing = trim_toml_ws_start(after_close);
        return trailing.is_empty() || trailing.first() == Some(&b'#');
    }
    false
}

/// A folder beneath the start folder as a refusal shows it: `.` for the start folder.
fn shown_dir(dir: &str) -> &str {
    if dir.is_empty() { "." } else { dir }
}

/// Format an ancestor manifest path (`../../Cargo.toml`) for `up` levels above the start folder.
fn shown_above(up: u8, frame: &Frame) -> Owned {
    let mut shown = blaze_own::String::with_capacity_in(usize::from(up) * 3 + MANIFEST.len(), frame);
    for _ in 0..up {
        shown.push_str("../");
    }
    shown.push_str(MANIFEST);
    owned(shown.as_str())
}

/// Whether `text` (a manifest) has the key at `path` (`["workspace"]`, `["package",
/// "workspace"]`).
fn has(text: &str, path: &[&str], frame: &Frame) -> Result<bool, PickError> {
    blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| {
        let mut item = Some(doc.root());
        for key in path {
            item = item.and_then(|item| item.get(key));
        }
        item.is_some()
    })
    .map_err(PickError::RootToml)
}

/// Whether `doc` contains any Cargo workspace-inheritance entry (`*.workspace = true` under
/// `[package]`, `[lints]`, or any dependency table including `[target.<cfg>.*-dependencies]`).
/// When true, a standalone package without a workspace root falls through to `Layout` so the
/// missing inheritance is refused with its manifest span.
fn uses_workspace_inheritance(doc: &blaze_toml::Document<'_, '_>) -> bool {
    let root = doc.root();
    if let Some(pkg) = root.get("package")
        && pkg.children().any(|child| child.is_table() && child.get("workspace").is_some())
    {
        return true;
    }
    if root.get("lints").is_some_and(|lints| lints.get("workspace").is_some()) {
        return true;
    }
    let dep_table_inherits = |table: blaze_toml::Item<'_, '_, '_>| {
        table.children().any(|dep| dep.is_table() && dep.get("workspace").is_some())
    };
    for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if root.get(section).is_some_and(dep_table_inherits) {
            return true;
        }
    }
    if let Some(targets) = root.get("target") {
        for target in targets.children() {
            for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
                if target.get(section).is_some_and(dep_table_inherits) {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether any folder strictly above `package` beneath the start folder has a `Cargo.toml` with
/// `[workspace]` (or a manifest that cannot be read as UTF-8/TOML, which `Layout` should refuse).
fn workspace_beneath(cx: &Cx, here: &Dir<ReadWrite>, package: &str, frame: &Frame) -> Result<bool, CliError> {
    let mut dir = up(package);
    let mut bytes = Bytes::new_in(frame, "a parent manifest");
    while let Some(at) = dir {
        bytes.clear();
        match here.read_all(cx, &Path::new(manifest_in(at, frame))?, &mut bytes) {
            Ok(_) => {
                if starts_with_workspace_header(bytes.as_slice()) {
                    return Ok(true);
                }
                let Ok(text) = core::str::from_utf8(bytes.as_slice()) else { return Ok(true) };
                match has(text, &["workspace"], frame) {
                    Ok(true) | Err(_) => return Ok(true),
                    Ok(false) => {}
                }
            }
            Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => {}
            Err(error) => return Err(error.into()),
        }
        dir = up(at);
    }
    Ok(false)
}

/// Whether a manifest beneath the start folder names the package's root: the package's own
/// with `[workspace]` or `package.workspace`, or one in a folder above it (up to the start
/// folder) with `[workspace]`. A manifest that is no TOML counts as naming it: the layout's
/// refusal is about it. Read only when the layout refused, so its reads are not kept.
fn root_beneath(cx: &Cx, here: &Dir<ReadWrite>, package: &str, frame: &Frame) -> Result<bool, CliError> {
    let mut dir = Some(package);
    let mut bytes = Bytes::new_in(frame, "a manifest");
    while let Some(at) = dir {
        bytes.clear();
        match here.read_all(cx, &Path::new(manifest_in(at, frame))?, &mut bytes) {
            Ok(_) => {
                if starts_with_workspace_header(bytes.as_slice()) {
                    return Ok(true);
                }
                let Ok(text) = core::str::from_utf8(bytes.as_slice()) else { return Ok(true) };
                let names = match has(text, &["workspace"], frame) {
                    Ok(workspace) => workspace || (at == package && has(text, &["package", "workspace"], frame).unwrap_or(true)),
                    Err(_) => true,
                };
                if names {
                    return Ok(true);
                }
            }
            Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => {}
            Err(error) => return Err(error.into()),
        }
        dir = up(at);
    }
    Ok(false)
}

/// What the walk above the start folder looks for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Want {
    /// Any manifest: the package's, when none is beneath the start folder.
    Manifest,
    /// A `[workspace]` whose `exclude` does not leave the package out (cargo's `find_root`).
    Workspace,
}

/// The nearest folder above the start folder whose `Cargo.toml` is what `want` asks, as its
/// manifest's name from the start folder (`../../Cargo.toml`); `None` when none has one. The
/// package is `package` beneath the start folder (`""`: the start folder).
fn above(cx: &Cx, fs: &Fs, package: &str, want: Want, frame: &Frame) -> Result<Option<Owned>, CliError> {
    let failed = |error: AncestorError| CliError::RunPackage(PickError::Above(error));
    let ancestors = fs.ancestors_in(cx, frame).map_err(failed)?;
    let manifest = Path::new(MANIFEST)?;
    let mut bytes = Bytes::new_in(frame, "a manifest above the start folder");
    for (at, ancestor) in ancestors.iter().enumerate() {
        // `stat` first so missing ancestor manifests skip `Ancestor::read_all`'s error-path
        // formatting allocation, and `Want::Manifest` skips reading the manifest bytes altogether.
        match ancestor.stat(cx, &manifest).map_err(failed)? {
            None => continue,
            Some(meta) if !meta.dir && want == Want::Manifest => {
                return Ok(Some(shown_above(ancestor.up(), frame)));
            }
            Some(_) => {
                bytes.clear();
                match ancestor.read_all(cx, &manifest, &mut bytes) {
                    Ok(_) => {}
                    Err(error) if error.kind == AncestorKind::NotFound => continue,
                    Err(error) => return Err(failed(error)),
                }
            }
        }
        let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| CliError::Text { what: "a manifest above the start folder is not UTF-8 (run_package.rs)" })?;
        let matches = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| -> Result<bool, CliError> {
            let Some(workspace) = doc.root().get("workspace") else { return Ok(false) };
            // The package's path beneath this folder: the folders on the way down to the start
            // folder, then `package`.
            let mut path: Vec<u8, &Frame> = Vec::new_in(frame);
            for lower in ancestors[..=at].iter().rev() {
                if !path.is_empty() {
                    path.push(b'/');
                }
                path.extend_from_slice(lower.toward().as_bytes());
            }
            if !package.is_empty() {
                path.push(b'/');
                path.extend_from_slice(package.as_bytes());
            }
            let path = core::str::from_utf8(path.as_slice()).map_err(|_| CliError::Text { what: "folder names joined by `/` are UTF-8 (run_package.rs)" })?;
            Ok(!left_out(&workspace, path))
        })
        .map_err(|error| CliError::RunPackage(PickError::AboveToml { manifest: shown_above(ancestor.up(), frame), error }))??;
        if matches {
            return Ok(Some(shown_above(ancestor.up(), frame)));
        }
    }
    Ok(None)
}

/// cargo's `is_excluded` (layout.rs `excluded`) for a root above the start folder: `path` (the
/// package's folder from the root) is under an `exclude` entry and under no `members` entry,
/// each read as a path, not a glob.
fn left_out(workspace: &blaze_toml::Item<'_, '_, '_>, path: &str) -> bool {
    let under = |key: &str| workspace.get(key).is_some_and(|list| list.children().any(|entry| entry.as_str().is_some_and(|entry| beneath(path, entry))));
    under("exclude") && !under("members")
}

/// Whether `path` is `entry` or beneath it, both from one root, `.` and empty parts skipped. An
/// entry with `..` leaves the root, and covers nothing here.
fn beneath(path: &str, entry: &str) -> bool {
    let mut parts = path.split('/').filter(|part| !part.is_empty() && *part != ".");
    for want in entry.split('/').filter(|part| !part.is_empty() && *part != ".") {
        if want == ".." || parts.next() != Some(want) {
            return false;
        }
    }
    true
}

/// The program `select` chooses in the checkout at `root` (the workspace's root, [`locate`]),
/// read by the workspace's manifest reader (blaze-manifest `Layout`) through `root`, every text
/// kept in `frame`.
pub(crate) fn pick<'f>(cx: &Cx, root: &Dir<ReadWrite>, select: Select<'_>, frame: &'f Frame) -> Result<Program<'f>, CliError> {
    let manifest_path = crate::units::active_manifest_path(frame);
    pick_with_manifest(cx, root, select, manifest_path, frame)
}

/// Like [`pick`], starting `Layout` at `manifest_path`'s parent directory when given.
pub(crate) fn pick_with_manifest<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    select: Select<'_>,
    manifest_path: Option<&str>,
    frame: &'f Frame,
) -> Result<Program<'f>, CliError> {
    let cx = cx.span("blaze run: which program");
    let start = match manifest_path {
        Some(path) => crate::units::manifest_start_dir(path, frame)?,
        None => "",
    };
    let needs_defaults = select.test_packages.is_empty()
        && select.package.is_none()
        && select.bin.is_none()
        && select.example.is_none()
        && select.member.is_empty();
    let mut snapshot = load_or_build_workspace(&cx, root, start, needs_defaults, frame)?;
    let (member, chosen) = choose(&mut snapshot, select, frame).map_err(CliError::RunPackage)?;
    Ok(Program {
        package: member.name,
        kind: chosen.kind,
        target: chosen.name,
        manifest: member.manifest,
        root: chosen.root,
        edition: member.edition,
    })
}

/// Fast-path classification of default `blaze test` selection from reading ONLY the root
/// `Cargo.toml` (1 read, 0 `getattrlistbulk`, 0 member manifest reads), avoiding `with_layout()`.
pub(crate) enum FastTestSelection<'f> {
    /// Standalone single-package checkout (no `[workspace]`, has `[package]` with literal name
    /// and no `*.workspace = true` inheritance): `total_members == 1` -> `CheckScope::Whole`.
    Standalone(&'f str),
    /// Virtual workspace without `workspace.default-members` (`[workspace]`, no `[package]`):
    /// default selection ALWAYS covers every member (`packages.len() == total_members`) ->
    /// `CheckScope::Whole`, and member package names come from `Standing`'s `CrateList`.
    AllWorkspaceMembers,
    /// Root-package workspace without `workspace.default-members` (`[workspace]` + `[package]`):
    /// default selection is always `[package]`; total member count (1 vs >1) can be resolved from
    /// a standing stored `CrateList` when root `Cargo.toml` has not moved.
    RootPackage(&'f str),
    /// Explicit `-p`, `--bin`, subdir `member`, `workspace.default-members`, or a manifest needing
    /// full layout / error diagnostics.
    NeedsMembers,
}

/// Attempts to classify `select` for `blaze test` from ONLY the root `Cargo.toml` without
/// running `with_layout()` (0 directory listings, 0 member manifest reads). Returns
/// [`FastTestSelection::NeedsMembers`] whenever member manifests, `default-members`, `--bin`,
/// `-p`, subdir `member`, or full layout error diagnostics are needed.
pub(crate) fn fast_test_selection<'f>(cx: &Cx, root: &Dir<ReadWrite>, select: Select<'_>, frame: &'f Frame) -> Result<FastTestSelection<'f>, CliError> {
    if !select.test_packages.is_empty()
        || select.bin.is_some()
        || !select.member.is_empty()
        || crate::units::active_manifest_path(frame).is_some()
    {
        return Ok(FastTestSelection::NeedsMembers);
    }
    let cx = cx.span("blaze test: root manifest fast selection");
    let mut bytes = Bytes::new_in(frame, "the root manifest");
    match root.read_all(&cx, &Path::new(MANIFEST)?, &mut bytes) {
        Ok(_) => {}
        Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory) => {
            return Ok(FastTestSelection::NeedsMembers);
        }
        Err(error) => return Err(error.into()),
    }
    let Ok(text) = core::str::from_utf8(bytes.as_slice()) else {
        return Ok(FastTestSelection::NeedsMembers);
    };
    let Ok(selection) = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| {
        let root_table = doc.root();
        match (root_table.get("workspace"), root_table.get("package")) {
            (None, Some(pkg)) => {
                if let Some(name) = pkg.get("name").and_then(|item| item.as_str())
                    && !name.is_empty()
                    && !uses_workspace_inheritance(doc)
                {
                    return Ok(FastTestSelection::Standalone(kept(name, frame)?));
                }
                Ok(FastTestSelection::NeedsMembers)
            }
            (Some(ws), None) => {
                if ws.get("default-members").is_some() {
                    return Ok(FastTestSelection::NeedsMembers);
                }
                Ok(FastTestSelection::AllWorkspaceMembers)
            }
            (Some(ws), Some(pkg)) => {
                if ws.get("default-members").is_some() {
                    return Ok(FastTestSelection::NeedsMembers);
                }
                if let Some(name) = pkg.get("name").and_then(|item| item.as_str())
                    && !name.is_empty()
                {
                    return Ok(FastTestSelection::RootPackage(kept(name, frame)?));
                }
                Ok(FastTestSelection::NeedsMembers)
            }
            (None, None) => Ok(FastTestSelection::NeedsMembers),
        }
    }) else {
        return Ok(FastTestSelection::NeedsMembers);
    };
    selection
}

/// What `blaze test` selected in the workspace: the sorted, deduplicated package names, any
/// `--bin <name>` crate roots (checkout-relative, sorted, deduplicated), and how many members the
/// workspace has in total (so a selection of every member with no `--bin` runs the whole-workspace
/// check while a strict subset or `--bin` scopes the check to its transitive unit closure).
pub(crate) struct TestSelection<'f> {
    pub(crate) packages: Vec<&'f str, &'f Frame>,
    pub(crate) bin_roots: Vec<&'f str, &'f Frame>,
    pub(crate) total_members: usize,
}

/// The packages `blaze test` runs the tests of, with their optional `--bin` crate roots and the
/// workspace's total member count. Every `-p` given, else the member the command was given
/// ([`Select::member`]), else the root's `default-members`, else the root's package of a real
/// workspace and every member of a virtual one. With `--bin <name>`, the selected packages that
/// have that binary, at least one.
pub(crate) fn test_selection<'f>(cx: &Cx, root: &Dir<ReadWrite>, select: Select<'_>, frame: &'f Frame) -> Result<TestSelection<'f>, CliError> {
    let manifest_path = crate::units::active_manifest_path(frame);
    test_selection_with_manifest(cx, root, select, manifest_path, frame)
}

/// Like [`test_selection`], starting `Layout` at `manifest_path`'s parent directory when given.
pub(crate) fn test_selection_with_manifest<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    select: Select<'_>,
    manifest_path: Option<&str>,
    frame: &'f Frame,
) -> Result<TestSelection<'f>, CliError> {
    let cx = cx.span("blaze test: selected packages");
    let start = match manifest_path {
        Some(path) => crate::units::manifest_start_dir(path, frame)?,
        None => "",
    };
    let needs_defaults = select.test_packages.is_empty() && select.member.is_empty();
    let mut snapshot = load_or_build_workspace(&cx, root, start, needs_defaults, frame)?;
    let members = snapshot.members;
    let total_members = members.len();
    let mut selected: Vec<&IndexedMember<'f>, &Frame> = Vec::new_in(frame);
    if !select.test_packages.is_empty() {
        for package in select.test_packages {
            selected.push(named(members, package).map_err(CliError::RunPackage)?);
        }
    } else if let Some(member) = at_dir(members, select.member).map_err(CliError::RunPackage)? {
        selected.push(member);
    } else {
        match &mut snapshot.defaults {
            IndexedDefaults::Listed(indices) => {
                for &idx in *indices {
                    if let Some(member) = u32_to_usize(idx).and_then(|at| members.get(at)) {
                        selected.push(member);
                    }
                }
            }
            IndexedDefaults::Empty => {}
            IndexedDefaults::Absent => {
                match members.iter().find(|member| member.is_root) {
                    Some(member) => selected.push(member),
                    None => selected.extend(members.iter()),
                }
            }
            IndexedDefaults::Invalid(err) => {
                if let Some(err) = err.take() {
                    return Err(CliError::RunPackage(err));
                }
                return Err(CliError::Text { what: "invalid default-members in workspace package index (run_package.rs)" });
            }
        }
    }
    let mut bin_roots = Vec::new_in(frame);
    if let Some(asked) = select.bin {
        let has_bin = |member: &&IndexedMember<'f>| member.bins.iter().any(|bin| bin.name == asked);
        if !selected.iter().any(has_bin) {
            let bins = selected.iter().flat_map(|member| member.bins.iter().map(move |bin| (member, bin)));
            let bins = bins.map(|(member, bin)| owned(bstd::mem::format_in!(frame, "{}/{}", member.name, bin.name).as_str())).collect();
            return Err(CliError::RunPackage(PickError::TestBin { asked: owned(asked), bins }));
        }
        selected.retain(has_bin);
        for member in selected.iter() {
            for bin in member.bins.iter() {
                if bin.name == asked {
                    bin_roots.push(bin.root);
                }
            }
        }
        bin_roots.sort_unstable();
        bin_roots.dedup();
    }
    selected.sort_unstable_by(|a, b| a.name.cmp(b.name));
    selected.dedup_by(|a, b| core::ptr::eq(*a, *b));
    let mut names = Vec::with_capacity_in(selected.len(), frame);
    for member in selected {
        names.push(member.name);
    }
    Ok(TestSelection { packages: names, bin_roots, total_members })
}

/// The packages `blaze test` runs the tests of, by name, sorted, each once (run_names.rs
/// `tests_of` selects the unit graph's units by them).
pub(crate) fn test_packages<'f>(cx: &Cx, root: &Dir<ReadWrite>, select: Select<'_>, frame: &'f Frame) -> Result<Vec<&'f str, &'f Frame>, CliError> {
    Ok(test_selection(cx, root, select, frame)?.packages)
}

fn kept<'f>(text: &str, frame: &'f Frame) -> Result<&'f str, CliError> {
    Ok(frame.alloc_str(text))
}

// ---- Stat-validated workspace package index record (`BPI1`, rule 51: outputs are records) ----
//
// Repeated `-p <pkg>` selection on warm no-op `blaze check` / `blaze test` / `blaze run` previously
// re-ran `Layout` serially across every workspace member manifest and target directory (~44 ms on
// blaze's 172-member workspace). Persisting a compact binary index record under `.blaze/records/`
// guarded by settled `Stamp` / `Gone` rows for every manifest and directory `Layout` observed cuts
// warm selection to one lock-free batched `Dir::facts_of` stat pass (< 1 ms) while invalidating
// immediately when any manifest, directory listing, or `default-members` changes.

const PKG_INDEX_MAGIC: &[u8; 4] = b"BPI2";
const PKG_INDEX_HEADER: usize = 64;
const PKG_INDEX_MEMBER_ROW: usize = 40;
/// One target row: its kind, its name (offset, length) and its root (offset, length).
const PKG_INDEX_TARGET_ROW: usize = 20;
const PKG_INDEX_GUARD_ROW: usize = 52;
const PKG_INDEX_DEFAULT: &blaze_paths::ConstPath = &blaze_paths::checkout::paths::RECORDS.join("pkg-index");

const DEFAULTS_ABSENT: u8 = 0;
const DEFAULTS_EMPTY: u8 = 1;
const DEFAULTS_LISTED: u8 = 2;
const DEFAULTS_INVALID: u8 = 3;

const GUARD_PRESENT_FILE: u8 = 0;
const GUARD_ABSENT_FILE: u8 = 1;
const GUARD_PRESENT_DIR: u8 = 2;
const GUARD_ABSENT_DIR: u8 = 3;

const MEMBER_IS_ROOT_BIT: u32 = 1 << 31;

#[cfg(test)]
std::thread_local! {
    static PKG_INDEX_HITS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    static PKG_INDEX_MISSES: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

#[cfg(test)]
fn pkg_index_counts() -> (u64, u64) {
    (PKG_INDEX_HITS.with(core::cell::Cell::get), PKG_INDEX_MISSES.with(core::cell::Cell::get))
}

fn pkg_index_path(start: &str, frame: &Frame) -> Result<Path, CliError> {
    if start.is_empty() {
        return Ok(Path::new(PKG_INDEX_DEFAULT.as_str())?);
    }
    let id = Name::manifest(start.as_bytes()).subject.0;
    let prefix = u64::from_le_bytes([id[0], id[1], id[2], id[3], id[4], id[5], id[6], id[7]]);
    let path = bstd::mem::format_in!(frame, "{}/pkg-index-{prefix:016x}", blaze_paths::checkout::RECORDS);
    Ok(Path::new(path.as_str())?)
}

fn read_u32_le(bytes: &[u8], at: usize) -> Option<u32> {
    let slice = bytes.get(at..at.checked_add(4)?)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], at: usize) -> Option<u64> {
    let slice = bytes.get(at..at.checked_add(8)?)?;
    Some(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_stamp(bytes: &[u8], at: usize) -> Option<Stamp> {
    Some(Stamp {
        len: read_u64_le(bytes, at)?,
        mtime_ns: read_u64_le(bytes, at.checked_add(8)?)?,
        ctime_ns: read_u64_le(bytes, at.checked_add(16)?)?,
        ino: read_u64_le(bytes, at.checked_add(24)?)?,
        dev: read_u64_le(bytes, at.checked_add(32)?)?,
    })
}

fn push_stamp(out: &mut Vec<u8, &Frame>, stamp: Stamp) {
    for part in [stamp.len, stamp.mtime_ns, stamp.ctime_ns, stamp.ino, stamp.dev] {
        out.extend_from_slice(&part.to_le_bytes());
    }
}

fn u32_to_usize(value: u32) -> Option<usize> {
    Some(blaze_own::Int::widen_to::<usize>(value))
}

fn usize_to_u32(value: usize) -> Option<u32> {
    if value > blaze_own::Int::widen_to::<usize>(u32::MAX) {
        return None;
    }
    Some(blaze_own::Int::truncate_to::<u32>(value))
}

fn slice_str<'a>(strings: &'a str, off: u32, len: u32) -> Option<&'a str> {
    let start = u32_to_usize(off)?;
    let end = start.checked_add(u32_to_usize(len)?)?;
    strings.get(start..end)
}

#[derive(Clone, Copy)]
struct GuardRow {
    kind: u8,
    stamp: Stamp,
}

/// Attempts to load and stat-validate the persisted `BPI1` workspace package index record.
/// Returns `Ok(None)` on any miss (absent, older magic, malformed, racy/unsettled stamp, or any
/// moved manifest/directory), so the caller rebuilds from `Layout` and refreshes the record.
fn try_load_workspace_index<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    start: &str,
    stamps: &FromMeta,
    needs_defaults: bool,
    frame: &'f Frame,
) -> Result<Option<WorkspaceSnapshot<'f>>, CliError> {
    let index_path = pkg_index_path(start, frame)?;
    let mut raw = Bytes::new_in(frame, "workspace package index");
    match root.read_all(cx, &index_path, &mut raw) {
        Ok(_) => {}
        Err(error) if matches!(error.kind, bstd::fs::FsKind::NotFound | bstd::fs::FsKind::IsADirectory | bstd::fs::FsKind::NotADirectory) => {
            return Ok(None);
        }
        Err(error) => return Err(error.into()),
    }
    let bytes: &'f [u8] = frame.alloc_slice_copy(raw.as_slice());
    if bytes.len() < PKG_INDEX_HEADER || bytes.get(0..4) != Some(PKG_INDEX_MAGIC.as_slice()) {
        return Ok(None);
    }
    let Some(start_len) = read_u32_le(bytes, 4).and_then(u32_to_usize) else { return Ok(None) };
    let Some(members_count) = read_u32_le(bytes, 8).and_then(u32_to_usize) else { return Ok(None) };
    let Some(targets_count) = read_u32_le(bytes, 12).and_then(u32_to_usize) else { return Ok(None) };
    let Some(&defaults_state) = bytes.get(16) else { return Ok(None) };
    let Some(&root_listed) = bytes.get(17) else { return Ok(None) };
    let Some(defaults_count) = read_u32_le(bytes, 20).and_then(u32_to_usize) else { return Ok(None) };
    let Some(guards_count) = read_u32_le(bytes, 24).and_then(u32_to_usize) else { return Ok(None) };
    let Some(strings_bytes) = read_u32_le(bytes, 28).and_then(u32_to_usize) else { return Ok(None) };
    if defaults_state > DEFAULTS_INVALID || root_listed > 1 {
        return Ok(None);
    }
    if needs_defaults && defaults_state == DEFAULTS_INVALID {
        return Ok(None);
    }
    let Some(root_listing_id) = bytes.get(32..64) else { return Ok(None) };

    let start_off = PKG_INDEX_HEADER;
    let Some(strings_off) = start_off.checked_add(start_len) else { return Ok(None) };
    let Some(members_off) = strings_off.checked_add(strings_bytes) else { return Ok(None) };
    let Some(targets_off) = members_count.checked_mul(PKG_INDEX_MEMBER_ROW).and_then(|n| members_off.checked_add(n)) else { return Ok(None) };
    let Some(defaults_off) = targets_count.checked_mul(PKG_INDEX_TARGET_ROW).and_then(|n| targets_off.checked_add(n)) else { return Ok(None) };
    let Some(guards_off) = defaults_count.checked_mul(4).and_then(|n| defaults_off.checked_add(n)) else { return Ok(None) };
    let Some(total_end) = guards_count.checked_mul(PKG_INDEX_GUARD_ROW).and_then(|n| guards_off.checked_add(n)) else { return Ok(None) };
    if bytes.len() != total_end {
        return Ok(None);
    }
    let Some(start_slice) = bytes.get(start_off..strings_off) else { return Ok(None) };
    let Ok(recorded_start) = core::str::from_utf8(start_slice) else { return Ok(None) };
    if recorded_start != start {
        return Ok(None);
    }
    let Some(strings_slice) = bytes.get(strings_off..members_off) else { return Ok(None) };
    let Ok(strings) = core::str::from_utf8(strings_slice) else { return Ok(None) };

    // Validate root directory listing if `Layout` listed `""`.
    if root_listed == 1 {
        let listing = crate::sweep::list_dir(cx, root, "", frame)?;
        let (_, id) = crate::sweep::listing_id(listing.as_ref().map(crate::sweep::Listing::entries));
        if id.0.as_slice() != root_listing_id {
            return Ok(None);
        }
    }

    // Parse & pre-check every guard row (strictly sorted by path bytes, settled stamps).
    let mut guards: Vec<GuardRow, &Frame> = Vec::with_capacity_in(guards_count, frame);
    let mut guard_paths: Vec<Path, &Frame> = Vec::with_capacity_in(guards_count, frame);
    let mut prev_path: Option<&[u8]> = None;
    for i in 0..guards_count {
        let at = guards_off + i * PKG_INDEX_GUARD_ROW;
        let Some(&kind) = bytes.get(at) else { return Ok(None) };
        if kind > GUARD_ABSENT_DIR {
            return Ok(None);
        }
        let Some(path_off) = read_u32_le(bytes, at + 4) else { return Ok(None) };
        let Some(path_len) = read_u32_le(bytes, at + 8) else { return Ok(None) };
        let Some(path_str) = slice_str(strings, path_off, path_len) else { return Ok(None) };
        if let Some(prev) = prev_path
            && prev >= path_str.as_bytes()
        {
            return Ok(None);
        }
        prev_path = Some(path_str.as_bytes());
        let Some(stamp) = read_stamp(bytes, at + 12) else { return Ok(None) };
        if matches!(kind, GUARD_PRESENT_FILE | GUARD_PRESENT_DIR)
            && (stamp.ino == 0 || !stamp.settled(stamps.swept_at_ns(), stamps.granularity_ns()))
        {
            return Ok(None);
        }
        let Ok(path) = Path::new(path_str) else { return Ok(None) };
        guards.push(GuardRow { kind, stamp });
        guard_paths.push(path);
    }

    // Stat-validate all guard paths in one batched `Dir::facts_of` call.
    let mut guard_idx = 0usize;
    for chunk in guard_paths.chunks(blaze_core::STAMP_MOST) {
        let Ok(facts) = root.facts_of(cx, chunk, frame) else {
            return Ok(None);
        };
        for look in facts.iter() {
            let Some(&guard) = guards.get(guard_idx) else { return Ok(None) };
            let valid = match guard.kind {
                GUARD_PRESENT_FILE => stamps.look_proves(guard.stamp, &look, false),
                GUARD_PRESENT_DIR => stamps.look_proves(guard.stamp, &look, true),
                GUARD_ABSENT_FILE | GUARD_ABSENT_DIR => look.kind == EntryKind::Gone,
                _ => false,
            };
            if !valid {
                return Ok(None);
            }
            guard_idx += 1;
        }
    }

    // All guards proved unchanged: decode targets, members, and defaults in-place into `frame`.
    let mut all_targets: Vec<IndexedTarget<'f>, &'f Frame> = Vec::with_capacity_in(targets_count, frame);
    for i in 0..targets_count {
        let at = targets_off + i * PKG_INDEX_TARGET_ROW;
        let Some(kind) = read_u32_le(bytes, at).and_then(ProgramKind::of_word) else { return Ok(None) };
        let Some(name_off) = read_u32_le(bytes, at + 4) else { return Ok(None) };
        let Some(name_len) = read_u32_le(bytes, at + 8) else { return Ok(None) };
        let Some(root_off) = read_u32_le(bytes, at + 12) else { return Ok(None) };
        let Some(root_len) = read_u32_le(bytes, at + 16) else { return Ok(None) };
        let Some(name) = slice_str(strings, name_off, name_len) else { return Ok(None) };
        let Some(root_str) = slice_str(strings, root_off, root_len) else { return Ok(None) };
        all_targets.push(IndexedTarget { kind, name, root: root_str });
    }
    let targets_slice: &'f [IndexedTarget<'f>] = all_targets.into_bump_slice();

    let mut members: Vec<IndexedMember<'f>, &'f Frame> = Vec::with_capacity_in(members_count, frame);
    for i in 0..members_count {
        let at = members_off + i * PKG_INDEX_MEMBER_ROW;
        let Some(name_off) = read_u32_le(bytes, at) else { return Ok(None) };
        let Some(name_len) = read_u32_le(bytes, at + 4) else { return Ok(None) };
        let Some(dir_off) = read_u32_le(bytes, at + 8) else { return Ok(None) };
        let Some(dir_len) = read_u32_le(bytes, at + 12) else { return Ok(None) };
        let Some(manifest_off) = read_u32_le(bytes, at + 16) else { return Ok(None) };
        let Some(manifest_len) = read_u32_le(bytes, at + 20) else { return Ok(None) };
        let Some(edition_off) = read_u32_le(bytes, at + 24) else { return Ok(None) };
        let Some(edition_len) = read_u32_le(bytes, at + 28) else { return Ok(None) };
        let Some(targets_start) = read_u32_le(bytes, at + 32).and_then(u32_to_usize) else { return Ok(None) };
        let Some(targets_word) = read_u32_le(bytes, at + 36) else { return Ok(None) };
        let is_root = (targets_word & MEMBER_IS_ROOT_BIT) != 0;
        let Some(target_count) = u32_to_usize(targets_word & !MEMBER_IS_ROOT_BIT) else { return Ok(None) };
        let Some(targets_end) = targets_start.checked_add(target_count) else { return Ok(None) };
        let Some(member_targets) = targets_slice.get(targets_start..targets_end) else { return Ok(None) };
        // The writer places a member's binaries first, then its examples.
        let split = member_targets.partition_point(|target| target.kind == ProgramKind::Bin);
        let (member_bins, member_examples) = member_targets.split_at(split);
        if !member_examples.iter().all(|target| target.kind == ProgramKind::Example) {
            return Ok(None);
        }
        let Some(name) = slice_str(strings, name_off, name_len) else { return Ok(None) };
        let Some(dir) = slice_str(strings, dir_off, dir_len) else { return Ok(None) };
        let Some(manifest) = slice_str(strings, manifest_off, manifest_len) else { return Ok(None) };
        let Some(edition) = slice_str(strings, edition_off, edition_len) else { return Ok(None) };
        members.push(IndexedMember { name, dir, manifest, edition, is_root, bins: member_bins, examples: member_examples });
    }

    let defaults = match defaults_state {
        DEFAULTS_ABSENT => IndexedDefaults::Absent,
        DEFAULTS_EMPTY => IndexedDefaults::Empty,
        DEFAULTS_LISTED => {
            let mut indices: Vec<u32, &'f Frame> = Vec::with_capacity_in(defaults_count, frame);
            for i in 0..defaults_count {
                let Some(idx) = read_u32_le(bytes, defaults_off + i * 4) else { return Ok(None) };
                let Some(idx_usize) = u32_to_usize(idx) else { return Ok(None) };
                if idx_usize >= members_count {
                    return Ok(None);
                }
                indices.push(idx);
            }
            IndexedDefaults::Listed(indices.into_bump_slice())
        }
        _ => IndexedDefaults::Invalid(None),
    };

    #[cfg(test)]
    PKG_INDEX_HITS.with(|c| c.set(c.get().saturating_add(1)));

    Ok(Some(WorkspaceSnapshot { members: members.into_bump_slice(), defaults }))
}

struct RecordedLayout<'f> {
    guards: Vec<(u8, &'f str), &'f Frame>,
    root_listed: bool,
    root_listing_id: [u8; 32],
}

fn push_interned(strings: &mut Vec<u8, &Frame>, text: &str) -> Option<(u32, u32)> {
    let off = usize_to_u32(strings.len())?;
    let len = usize_to_u32(text.len())?;
    strings.extend_from_slice(text.as_bytes());
    Some((off, len))
}

/// Persists a `BPI1` workspace package index record after stamping all recorded guard paths in one
/// batched `Dir::facts_of` call.
fn write_workspace_index(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    start: &str,
    stamps: &FromMeta,
    snapshot: &WorkspaceSnapshot<'_>,
    recorded: &mut RecordedLayout<'_>,
    frame: &Frame,
) -> Result<(), CliError> {
    // Deduplicate guards by path (keeping the last observation per path) and sort strictly by path bytes.
    recorded.guards.reverse();
    recorded.guards.sort_by(|a, b| a.1.as_bytes().cmp(b.1.as_bytes()));
    recorded.guards.dedup_by(|a, b| a.1.as_bytes() == b.1.as_bytes());

    let mut guard_paths: Vec<Path, &Frame> = Vec::with_capacity_in(recorded.guards.len(), frame);
    for &(_, path_str) in recorded.guards.iter() {
        let Ok(path) = Path::new(path_str) else {
            return Ok(());
        };
        guard_paths.push(path);
    }

    let zero_stamp = Stamp { len: 0, mtime_ns: 0, ctime_ns: 0, ino: 0, dev: 0 };
    let mut guard_stamps: Vec<Stamp, &Frame> = Vec::with_capacity_in(recorded.guards.len(), frame);
    let mut idx = 0usize;
    for chunk in guard_paths.chunks(blaze_core::STAMP_MOST) {
        let Ok(facts) = root.facts_of(cx, chunk, frame) else {
            return Ok(());
        };
        for look in facts.iter() {
            let Some(&(kind, _)) = recorded.guards.get(idx) else { return Ok(()) };
            let expected_kind = match kind {
                GUARD_PRESENT_FILE => Some(EntryKind::File),
                GUARD_PRESENT_DIR => Some(EntryKind::Dir),
                _ => None,
            };
            let stamp = match expected_kind {
                Some(want) if look.kind == want && look.ino != 0 => {
                    let cand = Stamp {
                        len: look.len,
                        mtime_ns: look.modified_ns,
                        ctime_ns: look.changed_ns,
                        ino: look.ino,
                        dev: look.dev,
                    };
                    if cand.settled(stamps.swept_at_ns(), stamps.granularity_ns()) {
                        cand
                    } else {
                        zero_stamp
                    }
                }
                _ => zero_stamp,
            };
            guard_stamps.push(stamp);
            idx += 1;
        }
    }

    let mut strings: Vec<u8, &Frame> = Vec::new_in(frame);
    let mut member_rows: Vec<u8, &Frame> = Vec::with_capacity_in(snapshot.members.len() * PKG_INDEX_MEMBER_ROW, frame);
    let total_targets: usize = snapshot.members.iter().map(|m| m.bins.len() + m.examples.len()).sum();
    let mut target_rows: Vec<u8, &Frame> = Vec::with_capacity_in(total_targets * PKG_INDEX_TARGET_ROW, frame);
    let mut target_cursor: u32 = 0;

    for member in snapshot.members.iter() {
        let Some((name_off, name_len)) = push_interned(&mut strings, member.name) else { return Ok(()) };
        let Some((dir_off, dir_len)) = push_interned(&mut strings, member.dir) else { return Ok(()) };
        let Some((manifest_off, manifest_len)) = push_interned(&mut strings, member.manifest) else { return Ok(()) };
        let Some((edition_off, edition_len)) = push_interned(&mut strings, member.edition) else { return Ok(()) };
        let targets_start = target_cursor;
        let Ok(count) = u32::try_from(member.bins.len() + member.examples.len()) else { return Ok(()) };
        if count >= MEMBER_IS_ROOT_BIT {
            return Ok(());
        }
        let Some(next_cursor) = target_cursor.checked_add(count) else { return Ok(()) };
        target_cursor = next_cursor;
        let targets_word = count | if member.is_root { MEMBER_IS_ROOT_BIT } else { 0 };
        for word in [name_off, name_len, dir_off, dir_len, manifest_off, manifest_len, edition_off, edition_len, targets_start, targets_word] {
            member_rows.extend_from_slice(&word.to_le_bytes());
        }
        // A member's binaries first, then its examples (the reader splits on the kind).
        for target in member.bins.iter().chain(member.examples.iter()) {
            let Some((tname_off, tname_len)) = push_interned(&mut strings, target.name) else { return Ok(()) };
            let Some((troot_off, troot_len)) = push_interned(&mut strings, target.root) else { return Ok(()) };
            for word in [target.kind.word(), tname_off, tname_len, troot_off, troot_len] {
                target_rows.extend_from_slice(&word.to_le_bytes());
            }
        }
    }

    let (defaults_state, defaults_slice): (u8, &[u32]) = match &snapshot.defaults {
        IndexedDefaults::Absent => (DEFAULTS_ABSENT, &[]),
        IndexedDefaults::Empty => (DEFAULTS_EMPTY, &[]),
        IndexedDefaults::Listed(indices) => (DEFAULTS_LISTED, indices),
        IndexedDefaults::Invalid(_) => (DEFAULTS_INVALID, &[]),
    };

    let mut guard_rows: Vec<u8, &Frame> = Vec::with_capacity_in(recorded.guards.len() * PKG_INDEX_GUARD_ROW, frame);
    for (&(kind, path_str), &stamp) in recorded.guards.iter().zip(guard_stamps.iter()) {
        let Some((path_off, path_len)) = push_interned(&mut strings, path_str) else { return Ok(()) };
        guard_rows.extend_from_slice(&[kind, 0, 0, 0]);
        guard_rows.extend_from_slice(&path_off.to_le_bytes());
        guard_rows.extend_from_slice(&path_len.to_le_bytes());
        push_stamp(&mut guard_rows, stamp);
    }

    let Ok(start_len) = u32::try_from(start.len()) else { return Ok(()) };
    let Ok(members_count) = u32::try_from(snapshot.members.len()) else { return Ok(()) };
    let Ok(targets_count) = u32::try_from(total_targets) else { return Ok(()) };
    let Ok(defaults_count) = u32::try_from(defaults_slice.len()) else { return Ok(()) };
    let Ok(guards_count) = u32::try_from(recorded.guards.len()) else { return Ok(()) };
    let Ok(strings_bytes) = u32::try_from(strings.len()) else { return Ok(()) };

    let total_bytes = PKG_INDEX_HEADER
        + start.len()
        + strings.len()
        + member_rows.len()
        + target_rows.len()
        + defaults_slice.len() * 4
        + guard_rows.len();
    let mut out: Vec<u8, &Frame> = Vec::with_capacity_in(total_bytes, frame);
    out.extend_from_slice(PKG_INDEX_MAGIC);
    out.extend_from_slice(&start_len.to_le_bytes());
    out.extend_from_slice(&members_count.to_le_bytes());
    out.extend_from_slice(&targets_count.to_le_bytes());
    out.extend_from_slice(&[defaults_state, u8::from(recorded.root_listed), 0, 0]);
    out.extend_from_slice(&defaults_count.to_le_bytes());
    out.extend_from_slice(&guards_count.to_le_bytes());
    out.extend_from_slice(&strings_bytes.to_le_bytes());
    out.extend_from_slice(&recorded.root_listing_id);
    out.extend_from_slice(start.as_bytes());
    out.extend_from_slice(strings.as_slice());
    out.extend_from_slice(member_rows.as_slice());
    out.extend_from_slice(target_rows.as_slice());
    for &m_idx in defaults_slice.iter() {
        out.extend_from_slice(&m_idx.to_le_bytes());
    }
    out.extend_from_slice(guard_rows.as_slice());

    crate::print::ensure_checkout_ignore(cx, root)?;
    let index_path = pkg_index_path(start, frame)?;
    root.publish(cx, &index_path, Content::bytes(out.as_slice()), Durable::No)?;
    Ok(())
}

/// Loads the stat-validated workspace package index record when warm, or runs `Layout` once,
/// captures all manifest/directory guards, and publishes the updated `BPI2` record.
fn load_or_build_workspace<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    start: &str,
    needs_defaults: bool,
    frame: &'f Frame,
) -> Result<WorkspaceSnapshot<'f>, CliError> {
    let clock = root.world().clock();
    if let Some(clock) = &clock {
        let stamps = FromMeta::now(clock);
        if let Some(hit) = try_load_workspace_index(cx, root, start, &stamps, needs_defaults, frame)? {
            return Ok(hit);
        }
    }
    #[cfg(test)]
    PKG_INDEX_MISSES.with(|c| c.set(c.get().saturating_add(1)));

    let stamps = clock.as_ref().map(FromMeta::now);
    let mut recorded = RecordedLayout {
        guards: Vec::new_in(frame),
        root_listed: false,
        root_listing_id: [0u8; 32],
    };
    // The record carries binaries and examples, so every layout reads the extras (tests, examples,
    // benches) and a warm `--example` hits the index like `--bin`.
    let snapshot = with_layout_inner(cx, root, start, Some(&mut recorded), true, frame, |units, root_text| {
        let raw_members = units.members.as_slice();
        let mut members: Vec<IndexedMember<'f>, &'f Frame> = Vec::with_capacity_in(raw_members.len(), frame);
        for member in raw_members.iter() {
            let manifest = u32_to_usize(member.manifest.0)
                .and_then(|at| units.manifests.get(at))
                .ok_or_else(|| CliError::Text { what: "the layout names a manifest it did not read (run_package.rs)" })?;
            let edition = match member.edition.blaze {
                Some(blaze) => blaze.manifest(),
                None => &*bstd::mem::format_in!(frame, "{}", member.edition.syntax).into_bump_str(),
            };
            let mut bins: Vec<IndexedTarget<'f>, &'f Frame> = Vec::with_capacity_in(member.bins.len(), frame);
            for bin in member.bins.iter() {
                bins.push(IndexedTarget {
                    kind: ProgramKind::Bin,
                    name: kept(bin.name.as_str(), frame)?,
                    root: kept(bin.root.as_str(), frame)?,
                });
            }
            let mut examples: Vec<IndexedTarget<'f>, &'f Frame> = Vec::with_capacity_in(member.extras.len(), frame);
            for target in member.extras.iter().filter(|target| target.kind == ExtraKind::Example) {
                examples.push(IndexedTarget {
                    kind: ProgramKind::Example,
                    name: kept(target.name.as_str(), frame)?,
                    root: kept(target.root.as_str(), frame)?,
                });
            }
            members.push(IndexedMember {
                name: kept(member.name.as_str(), frame)?,
                dir: kept(member.dir.as_str(), frame)?,
                manifest: kept(manifest.as_str(), frame)?,
                edition,
                is_root: member.manifest == units.root,
                bins: bins.into_bump_slice(),
                examples: examples.into_bump_slice(),
            });
        }
        let mut default_indices: Vec<u32, &'f Frame> = Vec::new_in(frame);
        let defaults = match for_defaults(root_dir_of(units), root_text, raw_members, frame, |member| {
            if let Some(pos) = raw_members.iter().position(|cand| core::ptr::eq(cand, member))
                && let Ok(idx) = u32::try_from(pos)
            {
                default_indices.push(idx);
            }
        }) {
            Ok(DefaultPaths::Absent) => IndexedDefaults::Absent,
            Ok(DefaultPaths::Empty) => IndexedDefaults::Empty,
            Ok(DefaultPaths::Listed) => IndexedDefaults::Listed(default_indices.into_bump_slice()),
            Err(err) => IndexedDefaults::Invalid(Some(err)),
        };
        Ok(WorkspaceSnapshot { members: members.into_bump_slice(), defaults })
    })?;

    if let Some(stamps) = &stamps {
        write_workspace_index(cx, root, start, stamps, &snapshot, &mut recorded, frame)?;
    }
    Ok(snapshot)
}

/// The layout of the workspace of the package in `start` (beneath `root`; `""` for `root`
/// itself), then `select` over it and the root manifest's text.
fn with_layout<'f, T>(
    cx: &Cx, root: &Dir<ReadWrite>, start: &str, frame: &'f Frame, select: impl FnOnce(&Units<'_>, &str) -> Result<T, CliError>,
) -> Result<T, CliError> {
    with_layout_inner(cx, root, start, None, false, frame, select)
}

fn with_layout_inner<'f, T>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    start: &str,
    mut recorded: Option<&mut RecordedLayout<'f>>,
    extras: bool,
    frame: &'f Frame,
    select: impl FnOnce(&Units<'_>, &str) -> Result<T, CliError>,
) -> Result<T, CliError> {
    let refused = |why: &dyn core::fmt::Display| CliError::Program(crate::ManifestRefused::of(why, frame));
    // Each manifest read (path, text), for the root's `default-members`.
    let mut read: Vec<(&'f str, &'f str), &'f Frame> = Vec::new_in(frame);
    let erased = blaze_own::Erased::new(frame);
    let laid = Layout::new(start, erased.handle()).map_err(|e| refused(&e))?;
    let mut layout = if extras { laid.with_test_targets() } else { laid };
    for _ in 0..MOST_PASSES {
        let needs = match layout.pass().map_err(|e| refused(&e))? {
            Pass::Need(needs) => needs,
            Pass::Done(units) => {
                let root_path = units.manifests.get(units.root.0 as usize).ok_or_else(|| CliError::Text { what: "the layout names no root manifest (run_package.rs)" })?;
                let (_, text) = read.iter().find(|(path, _)| *path == root_path.as_str())
                    .ok_or_else(|| CliError::Text { what: "the root manifest is absent from the layout's reads (run_package.rs)" })?;
                return select(&units, text);
            }
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let mut bytes = Bytes::new_in(frame, "a manifest");
                    let text = match root.read_all(cx, &Path::new(path.as_str())?, &mut bytes) {
                        Ok(_) => Some(kept(core::str::from_utf8(bytes.as_slice()).map_err(|_| CliError::Text { what: "a manifest is not UTF-8" })?, frame)?),
                        Err(error) if error.kind == bstd::fs::FsKind::NotFound => None,
                        Err(error) => return Err(error.into()),
                    };
                    if let Some(rec) = recorded.as_deref_mut() {
                        let kind = if text.is_some() { GUARD_PRESENT_FILE } else { GUARD_ABSENT_FILE };
                        rec.guards.push((kind, kept(path.as_str(), frame)?));
                    }
                    if let Some(text) = text {
                        read.push((kept(path.as_str(), frame)?, text));
                    }
                    layout.manifest(path.as_str(), text).map_err(|e| refused(&e))?;
                }
                Need::Listing(dir) => {
                    // Direct entries of `dir` (one level, same filter as `units::lay`), never
                    // `Dir::list` (which walks recursively and can truncate or emit nested paths).
                    let listing = crate::sweep::list_dir(cx, root, dir.as_str(), frame)?;
                    if let Some(rec) = recorded.as_deref_mut() {
                        if dir.as_str().is_empty() {
                            rec.root_listed = true;
                            rec.root_listing_id = crate::sweep::listing_id(listing.as_ref().map(crate::sweep::Listing::entries)).1.0;
                        } else {
                            let kind = if listing.is_some() { GUARD_PRESENT_DIR } else { GUARD_ABSENT_DIR };
                            rec.guards.push((kind, kept(dir.as_str(), frame)?));
                        }
                    }
                    let entries: Option<Vec<Entry<'_>, &Frame>> = listing.as_ref().map(|listing| {
                        let mut entries = Vec::with_capacity_in(listing.dirs.len(), frame);
                        entries.extend(listing.entries().map(|(name, is_dir)| Entry { name, is_dir }));
                        entries
                    });
                    layout.listing(dir.as_str(), entries.as_deref());
                }
            }
        }
    }
    Err(CliError::Text { what: "the workspace's layout asked for more than 64 passes (run_package.rs)" })
}

#[cfg(test)]
mod tests {
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::*;

    /// Why these tests drop an error on purpose ([`bstd::error::ignored`]).
    #[derive(Clone, Copy)]
    enum TestIgnore {
        /// A refusal the test asked for, matched ([`refused_as`], [`refused`]).
        Asked,
    }

    impl bstd::error::Why for TestIgnore {
        fn id(self) -> &'static str {
            match self {
                TestIgnore::Asked => "asked: the refusal is the outcome the test asks for and it was matched; nothing goes on from it",
            }
        }
    }

    /// `result` is refused with an error `is` holds for, which ends there; a panic naming `what`
    /// and showing the outcome otherwise.
    #[track_caller]
    fn refused_as<T>(result: Result<T, CliError>, is: impl FnOnce(&CliError) -> bool, what: &str) {
        match result {
            Err(error) if is(&error) => bstd::error::ignored(error, TestIgnore::Asked),
            Err(error) => panic!("{what}: refused otherwise: {error}"),
            Ok(_) => panic!("{what}: passed"),
        }
    }

    /// `result` is refused, by any error, which ends there; a panic naming `what` otherwise.
    #[track_caller]
    fn refused<T>(result: Result<T, CliError>, what: &str) {
        match result {
            Err(error) => bstd::error::ignored(error, TestIgnore::Asked),
            Ok(_) => panic!("{what}: passed"),
        }
    }

    fn checkout<T>(files: &[(&str, &str)], read: impl FnOnce(&Cx, &Dir<ReadWrite>) -> T) -> T {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        for (path, text) in files {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        }
        read(&cx, &root)
    }

    /// The choice `select` makes in a simulated checkout of `files` (path, text), its texts
    /// copied out of the command's frame.
    fn picked(files: &[(&str, &str)], select: Select<'_>) -> Result<(std::string::String, std::string::String, std::string::String), PickError> {
        checkout(files, |cx, root| match pick(cx, root, select, cx.frame()) {
            Ok(program) => Ok((program.package.into(), program.manifest.into(), program.root.into())),
            Err(CliError::RunPackage(why)) => Err(why),
            Err(other) => panic!("a refusal that is not the choice's: {other}"),
        })
    }

    fn package(name: &str) -> std::string::String {
        std::format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n")
    }

    fn strings(items: &[&str]) -> Owneds {
        items.iter().map(|item| owned(item)).collect()
    }

    fn triple(package: &str, manifest: &str, root: &str) -> (std::string::String, std::string::String, std::string::String) {
        (package.into(), manifest.into(), root.into())
    }

    /// A virtual root over `app` and `tool` (each a binary) and `lib` (a library), with the
    /// root's text `root`.
    fn virtual_three(root: &str, test: impl FnOnce(&[(&str, &str)])) {
        let (app, tool, lib) = (package("app"), package("tool"), package("lib"));
        let files = [
            ("Cargo.toml", root),
            ("app/Cargo.toml", app.as_str()),
            ("app/src/main.rs", "fn main() {}"),
            ("tool/Cargo.toml", tool.as_str()),
            ("tool/src/main.rs", "fn main() {}"),
            ("lib/Cargo.toml", lib.as_str()),
            ("lib/src/lib.rs", ""),
        ];
        test(&files);
    }

    const THREE: &str = "[workspace]\nmembers = [\"app\", \"tool\", \"lib\"]\n";

    #[test]
    fn test_selection_honors_workspace_defaults_before_the_root_package() {
        let project = std::format!("{}\n{THREE}", package("here"));
        let explicit = std::format!("{project}default-members = [\"./tool/\", \"lib\", \"tool\"]\n");
        let empty = std::format!("{project}default-members = []\n");
        for (manifest, expected) in [
            (THREE, &["app", "lib", "tool"][..]),
            (project.as_str(), &["here"][..]),
            (explicit.as_str(), &["lib", "tool"][..]),
            (empty.as_str(), &[][..]),
        ] {
            virtual_three(manifest, |files| {
                let mut files = files.to_vec();
                files.push(("src/main.rs", "fn main() {}"));
                checkout(&files, |cx, root| {
                    let defaults = test_packages(cx, root, Select::NONE, cx.frame()).expect("test's default packages");
                    assert_eq!(defaults.as_slice(), expected);
                    let explicit = test_packages(cx, root, asked(&["tool", "app", "tool"]), cx.frame()).expect("the named packages");
                    assert_eq!(explicit.as_slice(), ["app", "tool"]);
                    refused_as(
                        test_packages(cx, root, asked(&["absent", "app"]), cx.frame()),
                        |e| matches!(e, CliError::RunPackage(PickError::NoSuchPackage { .. })),
                        "an absent `-p` is refused by name",
                    );
                });
            });
        }
    }

    /// The checkout's root is a package with `src/main.rs`: it is the program, with no flag.
    #[test]
    fn the_root_package_is_the_program() {
        let hello = package("hello");
        let files = [("Cargo.toml", hello.as_str()), ("src/main.rs", "fn main() {}")];
        assert_eq!(picked(&files, Select::NONE), Ok(triple("hello", "Cargo.toml", "src/main.rs")));
        let lib = [("Cargo.toml", hello.as_str()), ("src/lib.rs", "")];
        assert_eq!(picked(&lib, Select::NONE), Err(PickError::NoBinary { package: owned("hello") }));
    }

    /// Under a virtual root `-p` names the member; a name no member has is refused with the
    /// members' names.
    #[test]
    fn a_virtual_root_runs_the_package_p_names() {
        virtual_three(THREE, |files| {
            assert_eq!(picked(files, Select { package: Some("tool"), ..Select::NONE }), Ok(triple("tool", "tool/Cargo.toml", "tool/src/main.rs")));
            assert_eq!(picked(files, Select { package: Some("lib"), ..Select::NONE }), Err(PickError::NoBinary { package: owned("lib") }));
            assert_eq!(
                picked(files, Select { package: Some("nope"), ..Select::NONE }),
                Err(PickError::NoSuchPackage { asked: owned("nope"), packages: strings(&["app", "tool", "lib"]) })
            );
        });
    }

    /// A virtual root whose `default-members` names one package with a binary (and a library):
    /// that package, with no flag. One that names no member is refused by its path.
    #[test]
    fn a_virtual_root_runs_its_one_default_member() {
        virtual_three("[workspace]\nmembers = [\"app\", \"tool\", \"lib\"]\ndefault-members = [\"./tool/\", \"lib\"]\n", |files| {
            assert_eq!(picked(files, Select::NONE), Ok(triple("tool", "tool/Cargo.toml", "tool/src/main.rs")));
        });
        virtual_three("[workspace]\nmembers = [\"app\", \"tool\", \"lib\"]\ndefault-members = [\"gone\"]\n", |files| {
            assert_eq!(picked(files, Select::NONE), Err(PickError::DefaultNotMember { path: owned("gone") }));
        });
    }

    /// A virtual root with two packages that have a binary and neither flag nor default member:
    /// the refusal names both, and says how to choose.
    #[test]
    fn a_virtual_root_with_two_programs_says_which() {
        virtual_three(THREE, |files| {
            let refused = picked(files, Select::NONE);
            assert_eq!(refused, Err(PickError::WhichPackage { packages: strings(&["app", "tool"]) }));
            let words = refused.err().map(|why| why.to_string()).unwrap_or_default();
            assert!(words.contains("say which: `blaze run -p <name>`") && words.contains("`app`, `tool`"), "{words}");
        });
        // Default members that name both are no choice either.
        virtual_three("[workspace]\nmembers = [\"app\", \"tool\", \"lib\"]\ndefault-members = [\"app\", \"tool\"]\n", |files| {
            assert_eq!(picked(files, Select::NONE), Err(PickError::WhichPackage { packages: strings(&["app", "tool"]) }));
        });
        // One package with a binary in the whole workspace is the program.
        let (app, lib) = (package("app"), package("lib"));
        let one = [
            ("Cargo.toml", "[workspace]\nmembers = [\"app\", \"lib\"]\n"),
            ("app/Cargo.toml", app.as_str()),
            ("app/src/main.rs", "fn main() {}"),
            ("lib/Cargo.toml", lib.as_str()),
            ("lib/src/lib.rs", ""),
        ];
        assert_eq!(picked(&one, Select::NONE), Ok(triple("app", "app/Cargo.toml", "app/src/main.rs")));
    }

    /// `--bin` picks among a package's binaries; with none named, several are refused by name;
    /// with no `-p` it finds the one member holding a binary of that name.
    #[test]
    fn bin_picks_among_a_packages_binaries() {
        let two = std::format!("{}\n[[bin]]\nname = \"extra\"\npath = \"src/extra.rs\"\n", package("two"));
        let files = [("Cargo.toml", two.as_str()), ("src/main.rs", "fn main() {}"), ("src/extra.rs", "fn main() {}")];
        assert_eq!(picked(&files, Select { bin: Some("extra"), ..Select::NONE }), Ok(triple("two", "Cargo.toml", "src/extra.rs")));
        assert_eq!(picked(&files, Select { package: Some("two"), bin: Some("two"), ..Select::NONE }), Ok(triple("two", "Cargo.toml", "src/main.rs")));
        let Err(PickError::WhichBin { package, bins }) = picked(&files, Select::NONE) else { panic!("two binaries and no `--bin`") };
        assert_eq!((package, bins.len()), (owned("two"), 2));
        assert!(matches!(picked(&files, Select { package: Some("two"), bin: Some("nope"), ..Select::NONE }), Err(PickError::NoSuchBin { package: Some(_), .. })));
        virtual_three(THREE, |files| {
            assert_eq!(picked(files, Select { bin: Some("app"), ..Select::NONE }), Ok(triple("app", "app/Cargo.toml", "app/src/main.rs")));
            assert!(matches!(picked(files, Select { bin: Some("nope"), ..Select::NONE }), Err(PickError::NoSuchBin { package: None, .. })));
        });
    }

    /// `--example` picks one of the package's examples, found by file (`examples/<name>.rs`) or
    /// by an `[[example]]` table; with no `-p` it finds the one member holding it; both flags
    /// together are refused, and a name no example has lists the examples there are.
    #[test]
    fn example_picks_among_a_packages_examples() {
        let demo = package("demo");
        let files = [("Cargo.toml", demo.as_str()), ("src/main.rs", "fn main() {}"), ("examples/basic.rs", "fn main() {}")];
        assert_eq!(picked(&files, Select { example: Some("basic"), ..Select::NONE }), Ok(triple("demo", "Cargo.toml", "examples/basic.rs")));
        assert_eq!(picked(&files, Select { package: Some("demo"), example: Some("basic"), ..Select::NONE }), Ok(triple("demo", "Cargo.toml", "examples/basic.rs")));
        // An example is opt-in: with no flag the package's binary is still the program.
        assert_eq!(picked(&files, Select::NONE), Ok(triple("demo", "Cargo.toml", "src/main.rs")));
        // A name no example has: with no `-p`, no package's; with `-p`, that package's.
        assert_eq!(
            picked(&files, Select { example: Some("nope"), ..Select::NONE }),
            Err(PickError::NoSuchExample { asked: owned("nope"), package: None, examples: strings(&["demo/basic"]) })
        );
        assert_eq!(
            picked(&files, Select { package: Some("demo"), example: Some("nope"), ..Select::NONE }),
            Err(PickError::NoSuchExample { asked: owned("nope"), package: Some(owned("demo")), examples: strings(&["demo/basic"]) })
        );
        assert_eq!(picked(&files, Select { bin: Some("demo"), example: Some("basic"), ..Select::NONE }), Err(PickError::BinAndExample));
        // With no `-p`, the one member that has the example is the one.
        let (app, tool) = (package("app"), package("tool"));
        let members = "[workspace]\nmembers = [\"app\", \"tool\"]\n";
        let one = [
            ("Cargo.toml", members),
            ("app/Cargo.toml", app.as_str()),
            ("app/src/main.rs", "fn main() {}"),
            ("app/examples/basic.rs", "fn main() {}"),
            ("tool/Cargo.toml", tool.as_str()),
            ("tool/src/main.rs", "fn main() {}"),
        ];
        assert_eq!(picked(&one, Select { example: Some("basic"), ..Select::NONE }), Ok(triple("app", "app/Cargo.toml", "app/examples/basic.rs")));
        // Two members' examples of that name are refused by name.
        let both = [
            ("Cargo.toml", members),
            ("app/Cargo.toml", app.as_str()),
            ("app/examples/basic.rs", "fn main() {}"),
            ("tool/Cargo.toml", tool.as_str()),
            ("tool/examples/basic.rs", "fn main() {}"),
        ];
        assert_eq!(
            picked(&both, Select { example: Some("basic"), ..Select::NONE }),
            Err(PickError::ExampleInSeveral { asked: owned("basic"), packages: strings(&["app", "tool"]) })
        );
        // A written `[[example]]` table and a nested `examples/<name>/main.rs` are examples too.
        let manifest = std::format!("{}\n[[example]]\nname = \"renamed\"\npath = \"examples/basic.rs\"\n", package("named"));
        let listed = [
            ("Cargo.toml", manifest.as_str()),
            ("src/main.rs", "fn main() {}"),
            ("examples/basic.rs", "fn main() {}"),
            ("examples/nested/main.rs", "fn main() {}"),
        ];
        assert_eq!(picked(&listed, Select { example: Some("renamed"), ..Select::NONE }), Ok(triple("named", "Cargo.toml", "examples/basic.rs")));
        assert_eq!(picked(&listed, Select { example: Some("nested"), ..Select::NONE }), Ok(triple("named", "Cargo.toml", "examples/nested/main.rs")));
        // An example-only package (no binary) is still a program under `--example`.
        let only = package("only");
        let no_bin = [("Cargo.toml", only.as_str()), ("examples/basic.rs", "fn main() {}")];
        assert_eq!(picked(&no_bin, Select { example: Some("basic"), ..Select::NONE }), Ok(triple("only", "Cargo.toml", "examples/basic.rs")));
    }

    /// The program's own files are under its crate root's folder.
    #[test]
    fn the_programs_sources_are_its_roots_folder() {
        let program = Program { package: "tempo", kind: ProgramKind::Bin, target: "tempo", manifest: "bin/tempo/Cargo.toml", root: "bin/tempo/src/main.rs", edition: "2024" };
        assert_eq!((program.sources(), program.units()), ("bin/tempo/src/", Name::manifest(b"bin/tempo/Cargo.toml")));
    }

    /// The selection of the `-p`s `packages`, at the root.
    fn asked<'a>(packages: &'a [&'a str]) -> Select<'a> {
        Select { test_packages: packages, ..Select::NONE }
    }

    /// A simulated start folder holding `files`, with the folders `above` it, read by `read`.
    fn started<T>(files: &[(&str, &str)], above: std::vec::Vec<blaze_core::sim::SimAbove>, read: impl FnOnce(&Cx, &Fs) -> T) -> T {
        let mut world = SimWorld::new(1, Limits::USUAL);
        world.top = u8::MAX;
        world.above = above;
        let io = Io::simulated(world);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let fs = io.need_fs().expect("files");
        let root = fs.root();
        for (path, text) in files {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        }
        read(&cx, &fs)
    }

    /// One folder above the start folder, holding a `Cargo.toml` of `manifest`; the start
    /// folder is `toward` in it.
    fn above_with(toward: &str, manifest: &str) -> std::vec::Vec<blaze_core::sim::SimAbove> {
        let name = blaze_core::FileName::new("Cargo.toml").expect("a name");
        std::vec![blaze_core::sim::SimAbove { toward: toward.into(), files: std::vec![(name, manifest.as_bytes().to_vec())] }]
    }

    /// A member's manifest that inherits its edition from the root.
    fn inheriting(name: &str) -> std::string::String {
        std::format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition.workspace = true\n")
    }

    const TWO: &str = "[workspace]\nmembers = [\"a\", \"b\"]\n\n[workspace.package]\nedition = \"2021\"\n";

    /// A virtual root over `a` (a binary) and `b` (a library), both with `edition.workspace =
    /// true`, the root's `[workspace.package]` giving 2021.
    fn two_members() -> std::vec::Vec<(&'static str, std::string::String)> {
        std::vec![
            ("Cargo.toml", TWO.into()),
            ("a/Cargo.toml", inheriting("a")),
            ("a/src/main.rs", "fn main() {}".into()),
            ("b/Cargo.toml", inheriting("b")),
            ("b/src/lib.rs", std::string::String::new()),
        ]
    }

    fn as_files<'a>(files: &'a [(&'static str, std::string::String)]) -> std::vec::Vec<(&'static str, &'a str)> {
        files.iter().map(|(path, text)| (*path, text.as_str())).collect()
    }

    /// Run.md R3's first test: `test` given a member's folder of a two-member workspace whose
    /// members write `edition.workspace = true` walks up to the root and reads its
    /// `[workspace.package]`: the root is the checkout, the member its default package, and the
    /// program's edition is the root's 2021. Given the member's `src` (no manifest there), the
    /// nearest manifest is the member's. Control: the member's folder opened as the checkout,
    /// today's way (the layout read from it alone), is the refusal run.md quotes ("the root's
    /// `[workspace]` does not offer it").
    #[test]
    fn a_member_folder_reads_the_roots_workspace_package() {
        let files = two_members();
        started(&as_files(&files), std::vec::Vec::new(), |cx, fs| {
            for given in ["a", "a/src"] {
                let checkout = Checkout::Under(Path::new(given).expect("a path"));
                let located = locate(cx, fs, &checkout, cx.frame()).unwrap_or_else(|error| panic!("{given}: {error}"));
                assert_eq!((located.at, located.member), ("", "a"), "given {given}");
                let here = Select { member: located.member, ..Select::NONE };
                let tested = test_packages(cx, &located.root, here, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
                assert_eq!(tested.as_slice(), ["a"]);
                let program = pick(cx, &located.root, here, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
                assert_eq!((program.package, program.manifest, program.root, program.edition), ("a", "a/Cargo.toml", "a/src/main.rs", "2021"));
            }
            // The start folder is the root: no member, the virtual root's defaults (both).
            let located = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!((located.at, located.member), ("", ""));
            let tested = test_packages(cx, &located.root, Select::NONE, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(tested.as_slice(), ["a", "b"]);
            // Control: the member's folder as the checkout itself.
            let alone = fs.root().subdir(&Path::new("a").expect("a path"));
            match pick(cx, &alone, Select::NONE, cx.frame()) {
                Err(CliError::Program(crate::ManifestRefused { why })) => assert!(why.contains("does not offer it"), "{why}"),
                Err(other) => panic!("the member read alone is refused by its layout, not: {other}"),
                Ok(program) => panic!("the member read alone was chosen: {program:?}"),
            }
        });
    }

    /// A start folder whose manifest has `[workspace]` is its own root, found from that one
    /// manifest: the answer is the layout's (the oracle: `with_layout`'s root, read whole), for
    /// a virtual root and a root package, and a member's manifest the layout refuses is left to
    /// the layout's later read. CONTROL: a member's folder (no `[workspace]` of its own) still
    /// walks the layout up to the root, and the refused member there still refuses.
    #[test]
    fn a_workspace_root_at_the_start_is_found_from_its_own_manifest() {
        let rooted = std::format!("{}\n{TWO}", package("here"));
        for root in [TWO, rooted.as_str()] {
            let mut files = two_members();
            files[0].1 = root.into();
            started(&as_files(&files), std::vec::Vec::new(), |cx, fs| {
                let located = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
                let laid = with_layout(cx, &fs.root(), "", cx.frame(), |units, _| Ok(units.manifests[units.root.0 as usize].as_str() == MANIFEST)).expect("the layout");
                assert!(laid, "the oracle: the layout's root is the start folder's manifest");
                assert_eq!((located.at, located.member), ("", ""));
            });
        }
        // `b`'s manifest is no TOML: the root is still found, and the layout refuses it.
        let mut files = two_members();
        files[3].1 = "[package\n".into();
        started(&as_files(&files), std::vec::Vec::new(), |cx, fs| {
            let located = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!((located.at, located.member), ("", ""));
            refused(with_layout(cx, &fs.root(), "", cx.frame(), |_, _| Ok(())), "the layout refuses `b`");
            // CONTROL: from `a`, the layout is walked, and it refuses.
            refused(locate(cx, fs, &Checkout::Under(Path::new("a").expect("a path")), cx.frame()), "a member's folder reads the layout");
        });
    }

    /// A root beneath the start folder (`blaze test ws/a`): the root's path is `ws`, the member
    /// `a` from it.
    #[test]
    fn a_root_beneath_the_start_folder_is_the_checkout() {
        let files = two_members();
        let placed: std::vec::Vec<(std::string::String, &str)> = files.iter().map(|(path, text)| (std::format!("ws/{path}"), text.as_str())).collect();
        let placed: std::vec::Vec<(&str, &str)> = placed.iter().map(|(path, text)| (path.as_str(), *text)).collect();
        started(&placed, std::vec::Vec::new(), |cx, fs| {
            let located = locate(cx, fs, &Checkout::Under(Path::new("ws/b").expect("a path")), cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!((located.at, located.member), ("ws", "b"));
            let tested = test_packages(cx, &located.root, Select { member: located.member, ..Select::NONE }, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(tested.as_slice(), ["b"]);
        });
    }

    /// `-p a -p b` selects both for `test` (sorted, once), and overrides the member the command
    /// was given; an unknown `-p` is refused naming the candidates; `run` refuses two `-p`.
    #[test]
    fn packages_are_selected_by_every_p() {
        let files = two_members();
        started(&as_files(&files), std::vec::Vec::new(), |cx, fs| {
            let root = fs.root();
            let both = test_packages(cx, &root, asked(&["b", "a", "b"]), cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(both.as_slice(), ["a", "b"]);
            let over = test_packages(cx, &root, Select { member: "a", ..asked(&["b"]) }, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(over.as_slice(), ["b"]);
            match test_packages(cx, &root, asked(&["c"]), cx.frame()) {
                Err(CliError::RunPackage(why)) => {
                    assert_eq!(why, PickError::NoSuchPackage { asked: owned("c"), packages: strings(&["a", "b"]) });
                    let words = why.to_string();
                    assert!(words.contains("`-p c`") && words.contains("`a`, `b`"), "{words}");
                }
                other => panic!("an unknown `-p` is refused by name: {:?}", other.map(|names| names.len())),
            }
            let two = Select { package: Some("b"), ..asked(&["a", "b"]) };
            refused_as(pick(cx, &root, two, cx.frame()), |e| matches!(e, CliError::RunPackage(PickError::SeveralPackages { .. })), "one program picked from two packages");
            // Multi-package `-p` with `--bin` resolves the unique matching binary across the selected set.
            let multi_bin = Select { bin: Some("a"), ..asked(&["a", "b"]) };
            let picked_bin = pick(cx, &root, multi_bin, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!((picked_bin.package, picked_bin.target), ("a", "a"));
            let missing_bin = Select { bin: Some("nope"), ..asked(&["a", "b"]) };
            refused_as(
                pick(cx, &root, missing_bin, cx.frame()),
                |e| matches!(e, CliError::RunPackage(PickError::NoSuchBin { .. })),
                "missing bin across multi-package selection",
            );
            assert!(
                PickError::EmptySelector { selector: owned("nonexistent-*") }
                    .to_string()
                    .contains("`-p nonexistent-*` matched zero workspace packages"),
            );
            // A member folder no member is at is refused with the members.
            refused_as(
                test_packages(cx, &root, Select { member: "c", ..Select::NONE }, cx.frame()),
                |e| matches!(e, CliError::RunPackage(PickError::NotAMember { .. })),
                "a member folder no member is at",
            );
        });
    }

    /// `test --bin a` keeps the packages with that binary; one no selected package has is
    /// refused with the binaries there are.
    #[test]
    fn test_bin_keeps_the_packages_with_it() {
        let files = two_members();
        started(&as_files(&files), std::vec::Vec::new(), |cx, fs| {
            let root = fs.root();
            let kept = test_packages(cx, &root, Select { bin: Some("a"), ..Select::NONE }, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(kept.as_slice(), ["a"]);
            match test_packages(cx, &root, Select { bin: Some("nope"), ..Select::NONE }, cx.frame()) {
                Err(CliError::RunPackage(why)) => assert_eq!(why, PickError::TestBin { asked: owned("nope"), bins: strings(&["a/a"]) }),
                other => panic!("an unknown `--bin` is refused: {:?}", other.map(|names| names.len())),
            }
        });
    }

    /// Started in a member whose root is above the start folder: the root is found by the
    /// walk above and named, never the member read alone. Control: a root above that excludes
    /// the member is no root of it, and the layout's own refusal stands; with no folder above,
    /// a lone package is its own root.
    #[test]
    fn a_root_above_the_start_folder_is_named() {
        let member = inheriting("a");
        let files = [("Cargo.toml", member.as_str()), ("src/lib.rs", "")];
        let claims = "[workspace]\nmembers = [\"a\"]\n\n[workspace.package]\nedition = \"2021\"\n";
        started(&files, above_with("a", claims), |cx, fs| match locate(cx, fs, &Checkout::Here, cx.frame()) {
            Err(CliError::RunPackage(why)) => assert_eq!(why, PickError::RootAboveStart { manifest: owned("../Cargo.toml"), package: owned(".") }),
            Err(other) => panic!("the root above is named, not: {other}"),
            Ok(located) => panic!("a root above was taken as {:?}", (located.at, located.member)),
        });
        let excludes = "[workspace]\nmembers = []\nexclude = [\"a\"]\n";
        started(&files, above_with("a", excludes), |cx, fs| {
            refused_as(locate(cx, fs, &Checkout::Here, cx.frame()), |e| matches!(e, CliError::Program(crate::ManifestRefused { .. })), "a member the root above excludes");
        });
        let lone = package("a");
        let files = [("Cargo.toml", lone.as_str()), ("src/main.rs", "fn main() {}")];
        started(&files, std::vec::Vec::new(), |cx, fs| {
            let located = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|error| panic!("{error}"));
            assert_eq!((located.at, located.member), ("", ""));
        });
        // No manifest anywhere: refused by the start folder.
        started(&[("src/main.rs", "fn main() {}")], std::vec::Vec::new(), |cx, fs| {
            refused_as(locate(cx, fs, &Checkout::Here, cx.frame()), |e| matches!(e, CliError::RunPackage(PickError::NoManifest { .. })), "no manifest anywhere");
        });
    }

    /// A standalone single-crate package (at start, from a subdir `src`, or nested in `sub`)
    /// locates directly without walking `Layout`, while preserving exact Cargo workspace rules:
    /// comments mentioning `[workspace]` do not short-circuit parent workspace discovery,
    /// excluded standalone packages without inheritance succeed, excluded packages with
    /// dependency/lints workspace inheritance still refuse via `Layout`, and `package.workspace`
    /// resolves the named root beneath the start folder.
    #[test]
    fn standalone_package_locate_preserves_workspace_discovery_rules() {
        let lone = package("solo");
        let files = [("Cargo.toml", lone.as_str()), ("src/lib.rs", "pub fn f() {}")];
        started(&files, std::vec::Vec::new(), |cx, fs| {
            let here = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((here.at, here.member), ("", ""));
            let from_src = locate(cx, fs, &Checkout::Under(Path::new("src").expect("path")), cx.frame()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((from_src.at, from_src.member), ("", ""));
        });
        // Standalone package nested beneath the start folder with no parent workspace.
        let nested = [("sub/Cargo.toml", lone.as_str()), ("sub/src/lib.rs", "")];
        started(&nested, std::vec::Vec::new(), |cx, fs| {
            for given in ["sub", "sub/src"] {
                let located = locate(cx, fs, &Checkout::Under(Path::new(given).expect("path")), cx.frame()).unwrap_or_else(|e| panic!("{given}: {e}"));
                assert_eq!((located.at, located.member), ("sub", ""), "given {given}");
            }
        });
        // A comment `# [workspace]` must NOT fool the `[workspace]` fast path: parent workspace
        // above the start folder is still discovered.
        let commented = std::format!("# [workspace]\n{lone}");
        let claims = "[workspace]\nmembers = [\"solo\"]\n";
        started(&[("Cargo.toml", commented.as_str()), ("src/lib.rs", "")], above_with("solo", claims), |cx, fs| {
            match locate(cx, fs, &Checkout::Here, cx.frame()) {
                Err(CliError::RunPackage(why)) => assert_eq!(why, PickError::RootAboveStart { manifest: owned("../Cargo.toml"), package: owned(".") }),
                Err(other) => panic!("the root above is named, not: {other}"),
                Ok(located) => panic!("a root above was taken as {:?}", (located.at, located.member)),
            }
        });
        // Excluded by parent workspace above: standalone without inheritance succeeds.
        let excludes = "[workspace]\nmembers = []\nexclude = [\"solo\"]\n";
        started(&files, above_with("solo", excludes), |cx, fs| {
            let located = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((located.at, located.member), ("", ""));
        });
        // Excluded by parent workspace above, but inherits a dependency: falls through to `Layout`
        // and refuses with `ManifestRefused`.
        let dep_inherit = std::format!("{lone}\n[dependencies]\nfoo = {{ workspace = true }}\n");
        started(&[("Cargo.toml", dep_inherit.as_str()), ("src/lib.rs", "")], above_with("solo", excludes), |cx, fs| {
            refused_as(locate(cx, fs, &Checkout::Here, cx.frame()), |e| matches!(e, CliError::Program(crate::ManifestRefused { .. })), "an excluded package that inherits a dependency");
        });
        // Explicit `package.workspace = ".."` beneath start resolves the named workspace root.
        let explicit_ws = "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\nworkspace = \"..\"\n";
        let ws_files = [
            ("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n"),
            ("a/Cargo.toml", explicit_ws),
            ("a/src/lib.rs", ""),
        ];
        started(&ws_files, std::vec::Vec::new(), |cx, fs| {
            let located = locate(cx, fs, &Checkout::Under(Path::new("a").expect("path")), cx.frame()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((located.at, located.member), ("", "a"));
        });
    }

    #[test]
    fn fast_test_selection_classifies_root_manifests_without_layout() {
        // 1. Standalone package -> Standalone(name) for default select; NeedsMembers for -p/--bin/member.
        let solo = package("solo");
        checkout(&[("Cargo.toml", solo.as_str())], |cx, root| {
            let f = fast_test_selection(cx, root, Select::NONE, cx.frame()).expect("fast solo");
            assert!(matches!(f, FastTestSelection::Standalone("solo")));
            let with_p = fast_test_selection(cx, root, Select { test_packages: &["solo"], ..Select::NONE }, cx.frame()).expect("with -p");
            assert!(matches!(with_p, FastTestSelection::NeedsMembers));
            let with_bin = fast_test_selection(cx, root, Select { bin: Some("app"), ..Select::NONE }, cx.frame()).expect("with --bin");
            assert!(matches!(with_bin, FastTestSelection::NeedsMembers));
            let with_member = fast_test_selection(cx, root, Select { member: "sub", ..Select::NONE }, cx.frame()).expect("with member");
            assert!(matches!(with_member, FastTestSelection::NeedsMembers));
        });

        // 2. Virtual workspace without default-members -> AllWorkspaceMembers; with default-members -> NeedsMembers.
        checkout(&[("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n")], |cx, root| {
            let f = fast_test_selection(cx, root, Select::NONE, cx.frame()).expect("fast virtual");
            assert!(matches!(f, FastTestSelection::AllWorkspaceMembers));
        });
        checkout(&[("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\ndefault-members = [\"crates/a\"]\n")], |cx, root| {
            let f = fast_test_selection(cx, root, Select::NONE, cx.frame()).expect("fast virtual defaults");
            assert!(matches!(f, FastTestSelection::NeedsMembers));
        });

        // 3. Root-package workspace (ripgrep shape) -> RootPackage(name).
        let rg_root = std::format!("{}\n[workspace]\nmembers = [\"crates/*\"]\n", package("ripgrep"));
        checkout(&[("Cargo.toml", rg_root.as_str())], |cx, root| {
            let f = fast_test_selection(cx, root, Select::NONE, cx.frame()).expect("fast ripgrep");
            assert!(matches!(f, FastTestSelection::RootPackage("ripgrep")));
        });
    }

    #[test]
    fn leading_workspace_header_fast_path_and_edge_cases() {
        assert!(starts_with_workspace_header(b"[workspace]\nmembers = []\n"));
        assert!(starts_with_workspace_header(b"\xEF\xBB\xBF\n# header comment\n  \t[ workspace ] # root\r\nmembers = []\r\n"));
        assert!(!starts_with_workspace_header(b"# [workspace]\n[package]\nname = \"a\"\n"));
        assert!(!starts_with_workspace_header(b"[package]\nname = \"a\"\n[workspace]\n"));
        assert!(!starts_with_workspace_header(b"[workspaces]\n"));
        assert!(!starts_with_workspace_header(b"[[workspace]]\n"));
        assert!(!starts_with_workspace_header(b"[workspace] trailing\n"));
        assert!(!starts_with_workspace_header(b"[package]\ndesc = \"\"\"\n[workspace]\n\"\"\"\n"));

        // Leading BOM + comments + `[workspace]` locates directly without scanning parent dirs.
        let bom_ws = "\u{FEFF}# leading comment\n\n[ workspace ] # root\nmembers = [\"a\"]\n";
        let files = [("Cargo.toml", bom_ws), ("a/Cargo.toml", "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n")];
        started(&files, above_with("child", "[workspace]\nmembers = [\"child\"]\n"), |cx, fs| {
            let located = locate(cx, fs, &Checkout::Here, cx.frame()).unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((located.at, located.member), ("", ""));
        });
    }

    #[test]
    fn manifest_path_apps_workspace_locates_at_repo_root_and_selects_members() {
        let root_ws = "[workspace]\nmembers = [\"crates/shared\"]\n";
        let shared_toml = package("shared");
        let apps_ws = "\
[workspace]
members = [\"demo\", \"helper\"]
default-members = [\"demo\"]

[workspace.dependencies]
shared = { path = \"../crates/shared\" }
";
        let demo_toml = "\
[package]
name = \"demo\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
shared.workspace = true
";
        let helper_toml = package("helper");
        let files = [
            ("Cargo.toml", root_ws),
            ("crates/shared/Cargo.toml", shared_toml.as_str()),
            ("crates/shared/src/lib.rs", "pub fn shared() {}\n"),
            ("apps/Cargo.toml", apps_ws),
            ("apps/demo/Cargo.toml", demo_toml),
            ("apps/demo/src/main.rs", "fn main() {}\n"),
            ("apps/helper/Cargo.toml", helper_toml.as_str()),
            ("apps/helper/src/lib.rs", ""),
        ];
        started(&files, std::vec::Vec::new(), |cx, fs| {
            let located = locate_with_manifest(cx, fs, &Checkout::Here, Some("apps/Cargo.toml"), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((located.at, located.member), ("", ""), "anchor stays at repo root");

            let picked = pick_with_manifest(cx, &located.root, Select::NONE, Some("apps/Cargo.toml"), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(
                (picked.package, picked.target, picked.manifest, picked.root),
                ("demo", "demo", "apps/demo/Cargo.toml", "apps/demo/src/main.rs")
            );

            let sel = test_selection_with_manifest(cx, &located.root, Select::NONE, Some("apps/Cargo.toml"), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(sel.packages.as_slice(), &["demo"]);
            assert_eq!(sel.total_members, 2);

            let member_loc = locate_with_manifest(cx, fs, &Checkout::Here, Some("apps/demo/Cargo.toml"), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((member_loc.at, member_loc.member), ("", "apps/demo"));

            refused_as(
                locate_with_manifest(cx, fs, &Checkout::Here, Some("missing/Cargo.toml"), cx.frame()),
                |e| matches!(e, CliError::RunPackage(PickError::NoManifest { .. })),
                "missing --manifest-path is refused",
            );
        });
    }

    #[test]
    fn nested_workspace_with_parent_path_dep_keeps_enclosing_anchor() {
        let outer_ws = "[workspace]\nmembers = [\"libs/*\"]\nexclude = [\"workspaces/w\", \"isolated\"]\n";
        let inner_toml = package("inner");
        let nested_ws = "[workspace]\nmembers = [\"app\"]\n";
        let app_toml = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
inner = { path = \"../../../libs/inner\" }
";
        let isolated_ws = "[workspace]\nmembers = [\"solo\"]\n";
        let solo_toml = package("solo");
        let files = [
            ("Cargo.toml", outer_ws),
            ("libs/inner/Cargo.toml", inner_toml.as_str()),
            ("libs/inner/src/lib.rs", "pub fn inner() {}\n"),
            ("workspaces/w/Cargo.toml", nested_ws),
            ("workspaces/w/app/Cargo.toml", app_toml),
            ("workspaces/w/app/src/main.rs", "fn main() {}\n"),
            ("isolated/Cargo.toml", isolated_ws),
            ("isolated/solo/Cargo.toml", solo_toml.as_str()),
            ("isolated/solo/src/lib.rs", ""),
        ];
        started(&files, std::vec::Vec::new(), |cx, fs| {
            let loc = locate(cx, fs, &Checkout::Under(Path::new("workspaces/w").expect("path")), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((loc.at, loc.member, loc.manifest), ("", "", Some("workspaces/w/Cargo.toml")));

            let member_loc = locate(cx, fs, &Checkout::Under(Path::new("workspaces/w/app").expect("path")), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(
                (member_loc.at, member_loc.member, member_loc.manifest),
                ("", "workspaces/w/app", Some("workspaces/w/Cargo.toml"))
            );

            // Control: a nested workspace without parent path deps still narrows to its own dir.
            let iso = locate(cx, fs, &Checkout::Under(Path::new("isolated").expect("path")), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            assert_eq!((iso.at, iso.member, iso.manifest), ("isolated", "", None));
        });
    }

    #[test]
    fn nonexistent_positional_dir_fails_immediately_with_remote_hint() {
        let files = two_members();
        started(&as_files(&files), std::vec::Vec::new(), |cx, fs| {
            // `blaze run github` / `crate` / `https` inside a workspace root MUST fail immediately
            // with `NoSuchDir` + remote-spec hint, NEVER walking up into the enclosing workspace!
            for raw in ["github", "crate", "https"] {
                let checkout = Checkout::Under(Path::new(raw).expect("path"));
                match locate(cx, fs, &checkout, cx.frame()) {
                    Err(CliError::RunPackage(PickError::NoSuchDir { dir })) => {
                        assert_eq!(dir.as_ref(), raw);
                        let rendered = PickError::NoSuchDir { dir }.to_string();
                        assert!(
                            rendered.contains("no such directory")
                                && rendered.contains("github:<owner>/<repo>")
                                && rendered.contains("crate:<name>[@version]"),
                            "expected remote-spec hint for `{raw}`, got: {rendered}"
                        );
                    }
                    Err(other) => panic!("expected NoSuchDir for `{raw}`, got: {other}"),
                    Ok(located) => panic!("nonexistent `{raw}` silently fell back to {:?}", (located.at, located.member)),
                }
            }
            // Any ordinary missing directory fails cleanly naming the path without falling back to `.`.
            let missing = Checkout::Under(Path::new("does-not-exist").expect("path"));
            match locate(cx, fs, &missing, cx.frame()) {
                Err(CliError::RunPackage(PickError::NoSuchDir { dir })) => {
                    assert_eq!(dir.as_ref(), "does-not-exist");
                    let rendered = PickError::NoSuchDir { dir }.to_string();
                    assert!(rendered.contains("does-not-exist") && rendered.contains("no such directory"), "{rendered}");
                    assert!(!rendered.contains("github:<owner>/<repo>"), "{rendered}");
                }
                Err(other) => panic!("expected NoSuchDir for `does-not-exist`, got: {other}"),
                Ok(located) => panic!("nonexistent dir silently fell back to {:?}", (located.at, located.member)),
            }
            // Passing a regular file path fails cleanly with `NotADirectory`.
            let file_path = Checkout::Under(Path::new("Cargo.toml").expect("path"));
            match locate(cx, fs, &file_path, cx.frame()) {
                Err(CliError::RunPackage(PickError::NotADirectory { path })) => {
                    assert_eq!(path.as_ref(), "Cargo.toml");
                }
                Err(other) => panic!("expected NotADirectory for `Cargo.toml`, got: {other}"),
                Ok(located) => panic!("regular file was accepted as checkout: {:?}", (located.at, located.member)),
            }
        });
    }

    /// Causality & invalidation test (rule 23): repeated `-p` selection and `pick` hit the
    /// stat-validated `BPI1` workspace package index (`hits > 0`), never trust racy same-tick
    /// writes, and invalidate immediately when a manifest, glob member directory, `default-members`,
    /// or index magic changes.
    #[test]
    fn package_index_hits_invalidates_and_rejects_previous_magic() {
        let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let clock = io.need_clock().expect("clock");
        let root = io.need_fs().expect("fs").open_dir(&cx, &Path::new("ws").expect("path")).expect("open");
        let write = |path: &str, text: &str| {
            root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No)
                .expect("write");
        };
        let ws_toml = "[workspace]\nmembers = [\"crates/*\"]\n";
        let a_toml = package("alpha");
        let b_toml = package("beta");
        write("Cargo.toml", ws_toml);
        write("crates/a/Cargo.toml", &a_toml);
        write("crates/a/src/main.rs", "fn main() {}\n");
        write("crates/b/Cargo.toml", &b_toml);
        write("crates/b/src/lib.rs", "");

        // 1. Cold call at t=0: misses and writes unsettled stamps (racy same tick).
        let (h0, m0) = pkg_index_counts();
        let sel1 = test_selection(&cx, &root, asked(&["alpha"]), cx.frame()).expect("cold -p alpha");
        let (h1, m1) = pkg_index_counts();
        bstd::test::assert_eq!(sel1.packages.as_slice(), ["alpha"]);
        bstd::test::assert_eq!(sel1.total_members, 2);
        bstd::test::assert_eq!(h1 - h0, 0, "cold call must not hit");
        bstd::test::assert_eq!(m1 - m0, 1, "cold call must miss once");

        // 2. Same-tick repeat (no clock advance): racy stamps must NOT be trusted as a hit.
        let sel_racy = test_selection(&cx, &root, asked(&["alpha"]), cx.frame()).expect("racy repeat");
        let (h2, m2) = pkg_index_counts();
        bstd::test::assert_eq!(sel_racy.packages.as_slice(), ["alpha"]);
        bstd::test::assert_eq!(h2 - h1, 0, "racy same-tick write must not hit");
        bstd::test::assert_eq!(m2 - m1, 1, "racy repeat must miss");

        // 3. Advance clock past granularity (50 ms): first call settles stamps on disk, then repeat HITS!
        clock.sleep(&cx, core::time::Duration::from_millis(50)).expect("advance clock");
        let sel_settle = test_selection(&cx, &root, asked(&["beta"]), cx.frame()).expect("settle -p beta");
        bstd::test::assert_eq!(sel_settle.packages.as_slice(), ["beta"]);
        let (h3, m3) = pkg_index_counts();
        bstd::test::assert_eq!(h3 - h2, 0, "re-indexing after racy write misses once to write settled stamps");
        bstd::test::assert_eq!(m3 - m2, 1);

        let sel_hit = test_selection(&cx, &root, asked(&["alpha"]), cx.frame()).expect("warm hit -p alpha");
        let (h4, m4) = pkg_index_counts();
        bstd::test::assert_eq!(sel_hit.packages.as_slice(), ["alpha"]);
        bstd::test::assert_eq!(sel_hit.total_members, 2);
        bstd::test::assert_eq!(h4 - h3, 1, "warm settled repeat MUST hit BPI1 index");
        bstd::test::assert_eq!(m4 - m3, 0, "warm settled repeat must not miss");

        // `pick` also shares the exact same validated BPI1 index and hits!
        let picked_hit = pick(&cx, &root, Select { package: Some("alpha"), ..Select::NONE }, cx.frame()).expect("warm hit pick");
        let (h5, m5) = pkg_index_counts();
        bstd::test::assert_eq!((picked_hit.package, picked_hit.target, picked_hit.root), ("alpha", "alpha", "crates/a/src/main.rs"));
        bstd::test::assert_eq!(h5 - h4, 1, "warm pick MUST hit BPI1 index");
        bstd::test::assert_eq!(m5 - m4, 0);

        // 4. Negative control: edit member Cargo.toml (rename package) -> immediate invalidation!
        clock.sleep(&cx, core::time::Duration::from_millis(50)).expect("advance clock");
        let renamed = package("alpha-renamed");
        write("crates/a/Cargo.toml", &renamed);
        clock.sleep(&cx, core::time::Duration::from_millis(50)).expect("settle rename");
        let sel_renamed = test_selection(&cx, &root, asked(&["alpha-renamed"]), cx.frame()).expect("renamed pkg");
        let (h6, m6) = pkg_index_counts();
        bstd::test::assert_eq!(sel_renamed.packages.as_slice(), ["alpha-renamed"]);
        bstd::test::assert_eq!(h6 - h5, 0, "manifest edit MUST invalidate BPI1 index");
        bstd::test::assert_eq!(m6 - m5, 1);

        // Next call after settled refresh hits again.
        let sel_hit2 = test_selection(&cx, &root, asked(&["alpha-renamed"]), cx.frame()).expect("warm hit after rename");
        let (h7, m7) = pkg_index_counts();
        bstd::test::assert_eq!(sel_hit2.packages.as_slice(), ["alpha-renamed"]);
        bstd::test::assert_eq!(h7 - h6, 1);
        bstd::test::assert_eq!(m7 - m6, 0);

        // 5. Negative control: add a new member directory under `crates/*` glob -> immediate invalidation!
        let c_toml = package("gamma");
        write("crates/c/Cargo.toml", &c_toml);
        write("crates/c/src/lib.rs", "");
        clock.sleep(&cx, core::time::Duration::from_millis(50)).expect("settle new crate");
        let sel_gamma = test_selection(&cx, &root, asked(&["gamma"]), cx.frame()).expect("new glob member");
        let (h8, m8) = pkg_index_counts();
        bstd::test::assert_eq!(sel_gamma.packages.as_slice(), ["gamma"]);
        bstd::test::assert_eq!(sel_gamma.total_members, 3);
        bstd::test::assert_eq!(h8 - h7, 0, "new glob directory MUST invalidate BPI1 index");
        bstd::test::assert_eq!(m8 - m7, 1);

        // 6. Negative control: edit root Cargo.toml `default-members` -> immediate invalidation!
        write("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\ndefault-members = [\"crates/b\"]\n");
        clock.sleep(&cx, core::time::Duration::from_millis(50)).expect("settle defaults edit");
        let sel_defaults = test_selection(&cx, &root, Select::NONE, cx.frame()).expect("default-members");
        let (h9, m9) = pkg_index_counts();
        bstd::test::assert_eq!(sel_defaults.packages.as_slice(), ["beta"]);
        bstd::test::assert_eq!(sel_defaults.total_members, 3);
        bstd::test::assert_eq!(h9 - h8, 0, "root Cargo.toml edit MUST invalidate BPI1 index");
        bstd::test::assert_eq!(m9 - m8, 1);

        // 7. Negative control: corrupt/older magic on disk -> cleanly misses and rebuilds!
        let idx_path = Path::new(PKG_INDEX_DEFAULT.as_str()).expect("index path");
        root.publish(&cx, &idx_path, Content::bytes(b"BPI0corrupt"), Durable::No).expect("corrupt index");
        let sel_rebuilt = test_selection(&cx, &root, asked(&["gamma"]), cx.frame()).expect("rebuilt after corrupt");
        let (h10, m10) = pkg_index_counts();
        bstd::test::assert_eq!(sel_rebuilt.packages.as_slice(), ["gamma"]);
        bstd::test::assert_eq!(h10 - h9, 0, "corrupt/older magic must miss and rebuild");
        bstd::test::assert_eq!(m10 - m9, 1);
    }

    fn sim_above(toward: &str, files: &[(&str, &str)]) -> blaze_core::sim::SimAbove {
        blaze_core::sim::SimAbove {
            toward: toward.into(),
            files: files
                .iter()
                .map(|(path, text)| (blaze_core::FileName::new(path).expect("above filename"), text.as_bytes().to_vec()))
                .collect(),
        }
    }

    fn started_above<T>(
        files: &[(&str, &str)],
        above: &[(&str, &[(&str, &str)])],
        read: impl FnOnce(&Cx, &Fs) -> T,
    ) -> T {
        started(
            files,
            above.iter().map(|(toward, entries)| sim_above(toward, entries)).collect(),
            read,
        )
    }

    /// Multi-package silo repos without a top-level `[workspace]` (e.g. `grim-replay-infra`):
    /// starting inside `verify-worker/`, `storage/router/`, `storage/` (with `Checkout::Under("router")`),
    /// or a standalone crate using repo-internal `#[path = "../../coordinator/src/credentials.rs"]`
    /// widens cleanly to the enclosing `.git` root.
    #[test]
    fn enclosing_anchor_widens_for_sibling_and_transitive_path_deps_inside_git_repo() {
        // 1. 1-level sub-package (`verify-worker -> ../replay-reader -> ../reencode/v5 -> ./vendor/grimrply`).
        let verify_toml = "\
[package]
name = \"grim-verify-worker\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grim-replay-reader = { path = \"../replay-reader\" }
grimrply = { path = \"../reencode/v5/vendor/grimrply\" }
";
        let reader_toml = "\
[package]
name = \"grim-replay-reader\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grim-v5-storage = { path = \"../reencode/v5\" }

[workspace]
";
        let v5_toml = "\
[package]
name = \"grim-v5-storage\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grimrply = { path = \"vendor/grimrply\" }

[workspace]
";
        let grimrply_toml = package("grimrply");
        let files = [("Cargo.toml", verify_toml), ("src/main.rs", "fn main() {}\n")];
        let above_files: &[(&str, &str)] = &[
            (".git/HEAD", "ref: refs/heads/main\n"),
            ("replay-reader/Cargo.toml", reader_toml),
            ("reencode/v5/Cargo.toml", v5_toml),
            ("reencode/v5/vendor/grimrply/Cargo.toml", grimrply_toml.as_str()),
        ];
        started_above(&files, &[("verify-worker", above_files)], |cx, fs| {
            let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(verify_toml.as_bytes()), cx.frame())
                .expect("plan enclosing anchor");
            bstd::test::assert_eq!(
                plan,
                Some(WidenedAnchor { up: 1, at: "..", root: "verify-worker", member: "" })
            );
        });

        // 2. 2-level sub-package (`storage/router` depending on `../dependencies` and `../../reencode/v5`).
        let router_toml = "\
[package]
name = \"grim-s3-router\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grim-recording-dependencies = { path = \"../dependencies\" }
grim-v5-storage = { path = \"../../reencode/v5\" }
";
        let deps_toml = package("grim-recording-dependencies");
        let router_files = [("Cargo.toml", router_toml), ("src/lib.rs", "")];
        let router_up1: &[(&str, &str)] = &[("dependencies/Cargo.toml", deps_toml.as_str())];
        let router_up2: &[(&str, &str)] = &[
            (".git/HEAD", "ref: refs/heads/main\n"),
            ("reencode/v5/Cargo.toml", v5_toml),
        ];
        started_above(&router_files, &[("router", router_up1), ("storage", router_up2)], |cx, fs| {
            let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(router_toml.as_bytes()), cx.frame())
                .expect("plan 2-level enclosing anchor");
            bstd::test::assert_eq!(
                plan,
                Some(WidenedAnchor { up: 2, at: "../..", root: "storage/router", member: "" })
            );
        });

        // 3. Intermediate dir (`storage/`) with `Checkout::Under("router")` climbing above `storage/`.
        let storage_files = [
            ("router/Cargo.toml", router_toml),
            ("router/src/lib.rs", ""),
            ("dependencies/Cargo.toml", deps_toml.as_str()),
            ("dependencies/src/lib.rs", ""),
        ];
        started_above(&storage_files, &[("storage", router_up2)], |cx, fs| {
            let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "router", "", Some(router_toml.as_bytes()), cx.frame())
                .expect("plan intermediate enclosing anchor");
            bstd::test::assert_eq!(
                plan,
                Some(WidenedAnchor { up: 1, at: "..", root: "storage/router", member: "" })
            );
        });

        // 4. Standalone crate with NO `path = "../..."` in Cargo.toml, ONLY repo-internal `#[path = "../../..."]`.
        let solo_toml = package("solo-tool");
        let solo_main = "#[path = \"../../coordinator/src/credentials.rs\"]\nmod credentials;\nfn main() {}\n";
        let solo_files = [("Cargo.toml", solo_toml.as_str()), ("src/main.rs", solo_main)];
        let solo_up: &[(&str, &str)] = &[
            (".git/HEAD", "ref: refs/heads/main\n"),
            ("coordinator/src/credentials.rs", "pub const OK: u32 = 1;\n"),
        ];
        started_above(&solo_files, &[("solo-tool", solo_up)], |cx, fs| {
            let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(solo_toml.as_bytes()), cx.frame())
                .expect("plan #[path] enclosing anchor");
            bstd::test::assert_eq!(
                plan,
                Some(WidenedAnchor { up: 1, at: "..", root: "solo-tool", member: "" })
            );
        });

        // 5. Same standalone `#[path]` crate invoked via `Checkout::Under("solo-tool")` from repo root.
        let repo_files = [
            ("coordinator/src/credentials.rs", "pub const OK: u32 = 1;\n"),
            ("solo-tool/Cargo.toml", solo_toml.as_str()),
            ("solo-tool/src/main.rs", solo_main),
        ];
        started_above(&repo_files, &[], |cx, fs| {
            let loc = locate(cx, fs, &Checkout::Under(Path::new("solo-tool").expect("path")), cx.frame())
                .unwrap_or_else(|e| panic!("{e}"));
            bstd::test::assert_eq!((loc.at, loc.member, loc.manifest), ("", "", Some("solo-tool/Cargo.toml")));
        });
    }

    /// Without an enclosing `.git` directory, anchor widening picks the exact lowest common ancestor
    /// of verified sibling `Cargo.toml` packages (including transitive `path = "../../..."` chains),
    /// never climbing higher than needed.
    #[test]
    fn enclosing_anchor_without_git_picks_minimal_verified_lca_and_follows_transitive_chain() {
        let app_toml = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
mid = { path = \"../mid\" }
";
        let mid_with_leaf = "\
[package]
name = \"mid\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
leaf = { path = \"../../leaf\" }
";
        let mid_solo = package("mid");
        let leaf_toml = package("leaf");
        let app_files = [("Cargo.toml", app_toml), ("src/main.rs", "fn main() {}\n")];

        // Transitive 2-level chain (`a/b/app -> a/b/mid -> a/leaf`) with an unrelated 3rd ancestor:
        // picks exact LCA `up = 2` (NOT `up = 3`).
        let up1_trans: &[(&str, &str)] = &[("mid/Cargo.toml", mid_with_leaf)];
        let up2_leaf: &[(&str, &str)] = &[("leaf/Cargo.toml", leaf_toml.as_str())];
        let up3_unrel: &[(&str, &str)] = &[("unrelated/Cargo.toml", "[package]\nname = \"u\"\nversion = \"0.1.0\"\n")];
        started_above(&app_files, &[("app", up1_trans), ("b", up2_leaf), ("a", up3_unrel)], |cx, fs| {
            let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(app_toml.as_bytes()), cx.frame())
                .expect("plan non-git transitive");
            bstd::test::assert_eq!(plan, Some(WidenedAnchor { up: 2, at: "../..", root: "b/app", member: "" }));
        });

        // Control: 1-level sibling dep without transitive climb picks exact LCA `up = 1` (NOT `up = 2`).
        let up1_solo: &[(&str, &str)] = &[("mid/Cargo.toml", mid_solo.as_str())];
        started_above(&app_files, &[("app", up1_solo), ("b", up2_leaf)], |cx, fs| {
            let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(app_toml.as_bytes()), cx.frame())
                .expect("plan non-git 1-level");
            bstd::test::assert_eq!(plan, Some(WidenedAnchor { up: 1, at: "..", root: "app", member: "" }));
        });
    }

    /// Security controls (Rule 25 + Code Review Trust): anchor widening NEVER crosses `.git`, NEVER
    /// follows absolute paths, NEVER widens for escaping `../../../../../../etc`, and without `.git`
    /// NEVER widens for missing sibling targets.
    #[test]
    fn enclosing_anchor_security_controls_refuse_escapes_and_absolute_paths() {
        let escape_toml = "\
[package]
name = \"evil\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
etc = { path = \"../../../../../../etc\" }
";
        let abs_toml = "\
[package]
name = \"evil-abs\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
etc = { path = \"/etc/passwd\" }
";
        let missing_toml = "\
[package]
name = \"missing-sib\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
ghost = { path = \"../does-not-exist\" }
";
        let sibling_toml = "\
[package]
name = \"at-git-root\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
outside = { path = \"../outside-repo\" }
";
        let outside_pkg = package("outside-repo");
        let git_head: &[(&str, &str)] = &[(".git/HEAD", "ref: refs/heads/main\n")];
        let outside_files: &[(&str, &str)] = &[("outside-repo/Cargo.toml", outside_pkg.as_str())];
        let unrelated_files: &[(&str, &str)] = &[("unrelated/Cargo.toml", outside_pkg.as_str())];

        // 1. Inside `.git` at `up = 1`, `../../../../../../etc` climbs past `.git` -> refused (`None`).
        started_above(
            &[("Cargo.toml", escape_toml), ("src/lib.rs", "")],
            &[("evil", git_head)],
            |cx, fs| {
                let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(escape_toml.as_bytes()), cx.frame())
                    .expect("escape inside git");
                bstd::test::assert_eq!(plan, None, "escaping path past .git must not widen");
            },
        );

        // 2. `.git` at `here` (`up = 0`) is a hard ceiling: `../outside-repo` NEVER climbs above `.git`.
        started_above(
            &[(".git/HEAD", "ref: refs/heads/main\n"), ("Cargo.toml", sibling_toml), ("src/lib.rs", "")],
            &[("repo", outside_files)],
            |cx, fs| {
                let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(sibling_toml.as_bytes()), cx.frame())
                    .expect("escape past local git root");
                bstd::test::assert_eq!(plan, None, "must never widen above a checkout that already contains .git");
            },
        );

        // 3. `#[path = "../../../../../../etc/passwd"]` escapes `.git` -> refused (`None`).
        let evil_src = "#[path = \"../../../../../../etc/passwd\"]\nmod passwd;\nfn main() {}\n";
        let plain_toml = package("evil-attr");
        started_above(
            &[("Cargo.toml", plain_toml.as_str()), ("src/main.rs", evil_src)],
            &[("evil-attr", git_head)],
            |cx, fs| {
                let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(plain_toml.as_bytes()), cx.frame())
                    .expect("escape #[path] inside git");
                bstd::test::assert_eq!(plan, None, "escaping #[path] past .git must not widen");
            },
        );

        // 4. Without `.git`: escaping `../../../../../../etc`, absolute `/etc/passwd`, and missing sibling -> all `None`.
        for (label, toml) in [
            ("escape without git", escape_toml),
            ("absolute path", abs_toml),
            ("missing sibling without git", missing_toml),
        ] {
            started_above(
                &[("Cargo.toml", toml), ("src/lib.rs", "")],
                &[("app", unrelated_files)],
                |cx, fs| {
                    let plan = plan_enclosing_anchor(cx, fs, &fs.root(), "", "", Some(toml.as_bytes()), cx.frame())
                        .expect(label);
                    bstd::test::assert_eq!(plan, None, "{label} must not widen");
                },
            );
        }
    }
}
