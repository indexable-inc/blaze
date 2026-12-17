//! `cargo new` and `cargo init`, made by blaze with no cargo: `src/ops/cargo_new.rs` and
//! `src/util/vcs.rs` of cargo 1.101.0 (cad07cf8e5). For a package of a Rust edition it writes
//! what cargo writes, byte for byte: the manifest, the source file, the ignore file, the
//! repository, and the workspace's `members`. For a package of a blaze edition
//! (docs/plan/design/std.md, "The blaze edition: opting in") the manifest says
//! `edition = "blaze-2026.11"` and the source is on bstd: a `main` that takes `&Cx` and the
//! one grant it uses, `out: Out` (D104), and writes its line through it. Which it writes when no edition is asked is
//! [`default_edition`]. cargo runs rustfmt on the source file it writes, which is formatted already;
//! blaze runs no rustfmt. A git repository is made by `git init`, where cargo has libgit2.
//!
//! The manifest is written by blaze-toml's writers in the layout cargo's toml_edit gives a new
//! document; the root manifest's `members` gets the new package by a [`blaze_toml::Edit`],
//! which keeps every other byte and follows the array's own layout (where cargo's toml_edit,
//! pushing and then sorting, can leave a sorted one-line array's spaces out of place).

#![feature(allocator_api)]
#![forbid(unsafe_code)]

use core::fmt;
use std::alloc::Global;
use std::ffi::OsString;
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};

use blaze_data::Value;
use blaze_manifest::names::{NameError, NameFault};
use blaze_own::{AllocFailure, IntoIn};
use blaze_toml::{Document, EditError, Item, Limits, Origin, write_string};

/// The edition `cargo new` writes when none is asked.
const LATEST_STABLE: &str = "2024";

/// Whether this blaze ships bstd with itself and gives it to every crate of a blaze edition
/// (docs/plan/design/std.md, row S5d). Not yet: a package of the edition names bstd as a
/// dependency, so `new` can write one only where it is told where bstd is
/// ([`NewOptions::bstd`]). Turning this to `true` makes the blaze edition what `new` and
/// `init` write when no edition is asked, with no `bstd` line.
pub const BSTD_SHIPS: bool = false;

/// The digest of the bstd source tree the release this blaze is ships beside it
/// (`bstd-<digest>.tar.xz`: crates/blaze-std, the crates of blaze it depends on by path and a
/// workspace manifest of just them, digested as the library is), when it ships one: given to
/// the build of a release as `BLAZE_BSTD_DIGEST` by the step that made the archive
/// (harness/library.py `archive` with `"tree": "bstd"`, in release.yaml's notes job), none
/// for a build of the tree. A shipped bstd is placed at
/// `<machine>/bstd/<digest>/bstd` and its records are a sealed layer as the library's are
/// (`cli::store::shipped` of blaze-cargo, the one list of what ships); a package names it there
/// with `--bstd`. A bstd that is a path into a checkout is no shipped tree: its sources can
/// change, so it is built in its home like any path crate.
pub const BSTD_DIGEST: Option<&str> = match option_env!("BLAZE_BSTD_DIGEST") {
    Some(digest) if !digest.is_empty() => Some(digest),
    Some(_) | None => None,
};

/// The edition written when none is asked: the latest blaze edition where a package of it
/// can be built (bstd ships, or `bstd` says where it is), else Rust's latest. `--rust` on the
/// command line asks for Rust's by name, whatever this is.
pub fn default_edition(bstd: bool) -> &'static str {
    match BSTD_SHIPS || bstd {
        true => edition::BlazeEdition::LATEST.manifest(),
        false => LATEST_STABLE,
    }
}

/// The `main.rs` of a package of a blaze edition: each grant it uses named as a parameter
/// (D104: here only standard output, `out: Out`), its line through it, the write's error
/// returned to the entry.
const BLAZE_MAIN: &str = "\
fn main(cx: &Cx, out: Out) -> Result<(), Error> {
    out.line(cx, \"Hello, world!\")?;
    Ok(())
}
";

/// The `lib.rs` of a package of a blaze edition. No test module: a test of the edition takes
/// the simulation's `Io`, which is not built yet (std.md, row S5b).
const BLAZE_LIB: &str = "\
pub fn add(left: u64, right: u64) -> u64 {
    left + right
}
";

/// What a command says on its way, as cargo's shell says it.
pub trait Shell {
    /// `    Creating binary (application) `x` package`.
    fn status(&mut self, word: &str, rest: &str);
    fn warn(&mut self, text: &str);
    fn note(&mut self, text: &str);
    /// A line of standard error as it is.
    fn line(&mut self, text: &str);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VersionControl {
    Git,
    Hg,
    Pijul,
    Fossil,
    NoVcs,
}

impl VersionControl {
    pub const VALUES: [&str; 5] = ["git", "hg", "pijul", "fossil", "none"];

    pub fn parse(name: &str) -> Option<VersionControl> {
        Some(match name {
            "git" => VersionControl::Git,
            "hg" => VersionControl::Hg,
            "pijul" => VersionControl::Pijul,
            "fossil" => VersionControl::Fossil,
            "none" => VersionControl::NoVcs,
            _ => return None,
        })
    }
}

#[derive(Debug)]
pub struct NewOptions {
    pub version_control: Option<VersionControl>,
    pub kind: NewProjectKind,
    pub auto_detect_kind: bool,
    /// Absolute path to the directory for the new package.
    pub path: PathBuf,
    pub name: Option<String>,
    pub edition: Option<String>,
    pub registry: Option<String>,
    /// Where bstd's package (crates/blaze-std) is, as the manifest's `bstd` dependency will
    /// say it: needed by a package of a blaze edition until blaze ships bstd
    /// ([`BSTD_SHIPS`]), and what makes that edition the default.
    pub bstd: Option<String>,
}

/// What cargo's configuration and environment say that `new` and `init` read.
pub struct Settings<'a> {
    pub cwd: &'a Path,
    pub home: Option<&'a Path>,
    /// `cargo-new.vcs`.
    pub vcs: Option<VersionControl>,
    /// Why the new manifest's workspace does not read, said as cargo says it: blaze-manifest's
    /// `Workspace::new` of it.
    // dyn: asked once per `new` or `init`.
    pub check_workspace: &'a dyn Fn(&Path) -> Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewProjectKind {
    Bin,
    Lib,
}

impl NewProjectKind {
    fn is_bin(self) -> bool {
        self == NewProjectKind::Bin
    }
}

impl fmt::Display for NewProjectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            NewProjectKind::Bin => "binary (application)",
            NewProjectKind::Lib => "library",
        }
        .fmt(f)
    }
}

struct SourceFileInformation {
    relative_path: String,
    bin: bool,
}

struct MkOptions<'a> {
    version_control: Option<VersionControl>,
    path: &'a Path,
    name: &'a str,
    source_files: Vec<SourceFileInformation>,
    edition: Option<(&'a str, edition::PackageEdition)>,
    registry: Option<&'a str>,
    bstd: Option<&'a str>,
}

/// What a file operation was doing, in cargo's words for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Doing {
    /// `failed to read `{path}``.
    Read,
    /// `failed to open: {path}`, an ignore file.
    Open,
    /// `failed to write: {path}`, an ignore file.
    Append,
    /// `failed to write `{path}``.
    Write,
    /// `failed to create directory `{path}``.
    CreateDir,
}

/// Why `new` or `init` refused, or failed, in cargo's words; the cause, where there is one, is
/// its [`source`](core::error::Error::source), as cargo's `Caused by:` shows it.
#[derive(Debug)]
pub enum NewError {
    /// The package manifest or workspace member could not be buffered.
    ManifestAlloc(AllocFailure),
    /// `--bin` and `--lib` both.
    BothKinds,
    /// No directory name to take the package's name from.
    NoName { path: PathBuf },
    NonUnicodeName { name: OsString },
    /// A name that is no package name: blaze-manifest's refusal, then the help.
    InvalidName { name: String, fault: NameFault, help: String },
    Keyword { name: String, help: String },
    /// `deps`, `examples`, `build` or `incremental`, for a package with a binary.
    ArtifactName { name: String, help: String },
    /// `test`.
    TestName { help: String },
    WindowsReserved { name: String, help: String },
    /// Two binaries `init` found, either of which could be the main one.
    TwoBinaries { first: String, second: String },
    TwoLibraries { first: String, second: String },
    /// `new` of a path that is there.
    Exists { path: PathBuf },
    /// `init` of the home directory.
    InHome,
    /// `init` where a Cargo.toml is.
    IsPackage,
    /// `init` with more than one repository's directory there and no `--vcs`.
    ManyVcs,
    /// A line of an ignore file that is not UTF-8: its index from 0, as cargo counts it.
    IgnoreNotUtf8 { line: usize },
    Io { doing: Doing, path: PathBuf, error: std::io::Error },
    /// A version control program that did not start.
    Spawn { program: &'static str, error: std::io::Error },
    /// One that started and failed.
    Exited { program: &'static str, status: ExitStatus },
    /// `git init` failed: its standard error.
    GitInit { path: PathBuf, stderr: String },
    /// A blaze edition asked for with no bstd to give it.
    NeedsBstd { edition: String },
    /// An entry of the root manifest's `members`, or of its `exclude` when `exclude`, that is
    /// not a string, as written.
    NotAString { exclude: bool, written: String },
    Pattern { pattern: String, error: blaze_glob::PatternError },
    /// The root manifest's `members` could not be edited.
    Edit { path: PathBuf, error: EditError<Global> },
    NoParent { path: PathBuf },
    /// The package's path and the workspace's are not both absolute.
    NotRelative { package: PathBuf, workspace: PathBuf },
    NonUnicodePath { path: PathBuf },
    /// What making the package was refused or failed by.
    Create { name: String, path: PathBuf, source: Box<NewError> },
}

impl fmt::Display for NewError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NewError::ManifestAlloc(error) => write!(f, "failed to buffer manifest data: {error}"),
            NewError::BothKinds => f.write_str("can't specify both lib and binary outputs"),
            NewError::NoName { path } => {
                write!(f, "cannot auto-detect package name from path {:?} ; use --name to override", path.as_os_str())
            }
            NewError::NonUnicodeName { name } => write!(f, "cannot create package with a non-unicode name: {name:?}"),
            NewError::InvalidName { name, fault, help } => write!(f, "{}{help}", NameError { name, fault: *fault }),
            NewError::Keyword { name, help } => write!(f, "invalid package name `{name}`: it is a Rust keyword{help}"),
            NewError::ArtifactName { name, help } => {
                write!(f, "invalid package name `{name}`: it conflicts with cargo's build directory names{help}")
            }
            NewError::TestName { help } => {
                write!(f, "invalid package name `test`: it conflicts with Rust's built-in test library{help}")
            }
            NewError::WindowsReserved { name, help } => {
                write!(f, "invalid package name `{name}`: it is a reserved Windows filename{help}")
            }
            NewError::TwoBinaries { first, second } => write!(
                f,
                "multiple possible binary sources found:\n  {first}\n  {second}\n\
                 cannot automatically generate Cargo.toml as the main target would be ambiguous"
            ),
            NewError::TwoLibraries { first, second } => {
                write!(f, "cannot have a package with multiple libraries, found both `{first}` and `{second}`")
            }
            NewError::Exists { path } => {
                write!(f, "destination `{}` already exists\n\nUse `cargo init` to initialize the directory", path.display())
            }
            NewError::InHome => f.write_str(
                "cannot create package in the home directory\n\n\
                 help: use `cargo init <path>` to create a package in a different directory",
            ),
            NewError::IsPackage => f.write_str(
                "`cargo init` cannot be run on existing Cargo packages\n\
                 help: use `cargo new` to create a package in a new subdirectory",
            ),
            NewError::ManyVcs => f.write_str(
                "more than one of .hg, .git, .pijul, .fossil configurations found and the ignore file can't be filled in as a result. specify --vcs to override detection",
            ),
            NewError::IgnoreNotUtf8 { line } => write!(f, "Character at line {line} is invalid. Cargo only supports UTF-8."),
            NewError::Io { doing, path, .. } => match doing {
                Doing::Read => write!(f, "failed to read `{}`", path.display()),
                Doing::Open => write!(f, "failed to open: {}", path.display()),
                Doing::Append => write!(f, "failed to write: {}", path.display()),
                Doing::Write => write!(f, "failed to write `{}`", path.display()),
                Doing::CreateDir => write!(f, "failed to create directory `{}`", path.display()),
            },
            NewError::Spawn { program, .. } => write!(f, "could not execute process `{program}` (never executed)"),
            NewError::Exited { program, status } => write!(f, "process didn't exit successfully: `{program}` ({status})"),
            NewError::GitInit { path, stderr } => write!(f, "failed to make a git repository at `{}`: {stderr}", path.display()),
            NewError::NeedsBstd { edition } => write!(
                f,
                "a package of the blaze edition `{edition}` needs bstd, which blaze does not ship with \
                 itself yet (docs/plan/design/std.md, row S5d): say where its package is with \
                 `--bstd <PATH>` (crates/blaze-std of blaze's source)"
            ),
            NewError::NotAString { exclude: true, written } => write!(f, "invalid non-string exclude path `{written}`"),
            NewError::NotAString { exclude: false, written } => write!(f, "invalid non-string member `{written}`"),
            NewError::Pattern { pattern, .. } => write!(f, "cannot build glob pattern from `{pattern}`"),
            NewError::Edit { path, error } => write!(f, "failed to add the package to `members` in `{}`: {error}", path.display()),
            NewError::NoParent { path } => {
                write!(f, "workspace root manifest doesn't have a parent directory `{}`", path.display())
            }
            NewError::NotRelative { package, workspace } => write!(
                f,
                "path comparison requires two absolute paths; package_path: `{}`, workspace_path: `{}`",
                package.display(),
                workspace.display()
            ),
            NewError::NonUnicodePath { path } => write!(f, "invalid unicode component in path `{}`", path.display()),
            NewError::Create { name, path, .. } => write!(f, "failed to create package `{name}` at `{}`", path.display()),
        }
    }
}

impl core::error::Error for NewError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            NewError::ManifestAlloc(error) => Some(error),
            NewError::Io { error, .. } | NewError::Spawn { error, .. } => Some(error),
            NewError::Pattern { error, .. } => Some(error),
            NewError::Create { source, .. } => Some(source.as_ref()),
            NewError::BothKinds | NewError::NoName { .. } | NewError::NonUnicodeName { .. }
            | NewError::InvalidName { .. } | NewError::Keyword { .. } | NewError::ArtifactName { .. }
            | NewError::TestName { .. } | NewError::WindowsReserved { .. } | NewError::TwoBinaries { .. }
            | NewError::TwoLibraries { .. } | NewError::Exists { .. } | NewError::InHome
            | NewError::IsPackage | NewError::ManyVcs | NewError::IgnoreNotUtf8 { .. }
            | NewError::Exited { .. } | NewError::GitInit { .. } | NewError::NeedsBstd { .. }
            | NewError::NotAString { .. } | NewError::Edit { .. } | NewError::NoParent { .. }
            | NewError::NotRelative { .. } | NewError::NonUnicodePath { .. } => None,
        }
    }
}

fn io_error(doing: Doing, path: &Path) -> impl FnOnce(std::io::Error) -> NewError + '_ {
    move |error| NewError::Io { doing, path: path.to_path_buf(), error }
}

impl NewOptions {
    fn explicit_edition(&self) -> Result<Option<(&str, edition::PackageEdition)>, NewError> {
        let Some(text) = self.edition.as_deref() else {
            return Ok(None);
        };
        let parsed = validate_edition(&self.path, text, self.bstd.as_deref())?;
        Ok(Some((text, parsed)))
    }

    pub fn new(
        version_control: Option<VersionControl>,
        bin: bool,
        lib: bool,
        path: PathBuf,
        name: Option<String>,
        edition: Option<String>,
        registry: Option<String>,
    ) -> Result<NewOptions, NewError> {
        let auto_detect_kind = !bin && !lib;
        let kind = match (bin, lib) {
            (true, true) => return Err(NewError::BothKinds),
            (false, true) => NewProjectKind::Lib,
            (true, false) | (false, false) => NewProjectKind::Bin,
        };
        Ok(NewOptions {
            version_control,
            kind,
            auto_detect_kind,
            path,
            name,
            edition,
            registry,
            bstd: None,
        })
    }
}

fn get_name<'a>(path: &'a Path, opts: &'a NewOptions) -> Result<&'a str, NewError> {
    if let Some(ref name) = opts.name {
        return Ok(name);
    }
    let file_name = path.file_name().ok_or_else(|| NewError::NoName { path: path.to_path_buf() })?;
    file_name.to_str().ok_or_else(|| NewError::NonUnicodeName { name: file_name.to_owned() })
}

fn is_keyword(name: &str) -> bool {
    [
        "Self", "abstract", "as", "async", "await", "become", "box", "break", "const", "continue",
        "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "if",
        "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv",
        "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "try",
        "type", "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
    ]
    .contains(&name)
}

fn is_windows_reserved(name: &str) -> bool {
    [
        "con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7", "com8",
        "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9",
    ]
    .contains(&name.to_ascii_lowercase().as_str())
}

fn is_conflicting_artifact_name(name: &str) -> bool {
    ["deps", "examples", "build", "incremental"].contains(&name)
}

fn check_name(
    name: &str,
    show_name_help: bool,
    has_bin: bool,
    shell: &mut impl Shell,
) -> Result<(), NewError> {
    // If --name is already used to override, no point in suggesting it again as a fix.
    let name_help = if show_name_help {
        "\nnote: the directory name is used as the package name\
        \nhelp: to override the package name, pass `--name <pkgname>`"
    } else {
        ""
    };
    let bin_help = || {
        let mut help = String::from(name_help);
        // Only suggest `bin.name` for valid crate names because it is used for `--crate`.
        if has_bin && validate_crate_name(name) {
            help.push_str(&format!(
                "\n\
                help: to name the binary \"{name}\", use a valid package \
                name, and set the binary name to be different from the package. \
                This can be done by setting the binary filename to `src/bin/{name}.rs` \
                or change the name in Cargo.toml with:\n\
                \n    \
                [[bin]]\n    \
                name = \"{name}\"\n    \
                path = \"src/main.rs\"\n\
            "
            ));
        }
        help
    };
    blaze_manifest::names::package_name(name)
        .map_err(|e| NewError::InvalidName { name: name.to_owned(), fault: e.fault, help: bin_help() })?;

    if is_keyword(name) {
        return Err(NewError::Keyword { name: name.to_owned(), help: bin_help() });
    }
    if is_conflicting_artifact_name(name) {
        if has_bin {
            return Err(NewError::ArtifactName { name: name.to_owned(), help: name_help.to_owned() });
        }
        shell.warn(&format!(
            "package `{name}` will not support binary executables with that name, it conflicts with cargo's build directory names"
        ));
    }
    if name == "test" {
        return Err(NewError::TestName { help: bin_help() });
    }
    if ["core", "std", "alloc", "proc_macro", "proc-macro"].contains(&name) {
        shell.warn(&format!(
            "package name `{name}` may be confused with the package with that name in Rust's standard library\n\
            It is recommended to use a different name to avoid problems.{}",
            bin_help()
        ));
    }
    if is_windows_reserved(name) {
        if cfg!(windows) {
            return Err(NewError::WindowsReserved { name: name.to_owned(), help: name_help.to_owned() });
        }
        shell.warn(&format!(
            "package name `{name}` is a reserved Windows filename\n\
            This package will not work on Windows platforms."
        ));
    }
    if name.chars().any(|ch| ch > '\x7f') {
        shell.warn(&format!(
            "invalid package name `{name}`: contains non-ASCII characters\n\
            Non-ASCII crate names are not supported by Rust."
        ));
    }
    let name_in_lowercase = name.to_lowercase();
    if name != name_in_lowercase {
        shell.warn(&format!(
            "package name `{name}` is not snake_case or kebab-case which is recommended for package names, consider `{name_in_lowercase}`"
        ));
    }
    Ok(())
}

/// rustc's `validate_crate_name`.
fn validate_crate_name(name: &str) -> bool {
    !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '-' || c == '_')
}

/// Warns if the path has characters that will break `env::join_paths`.
fn check_path(path: &Path, shell: &mut impl Shell) {
    if std::env::join_paths([path]).is_err() {
        let path = path.to_string_lossy();
        shell.warn(&format!(
            "the path `{path}` contains invalid PATH characters (usually `:`, `;`, or `\"`)\n\
            It is recommended to use a different name to avoid problems."
        ));
    }
}

fn detect_source_paths_and_types(
    path: &Path,
    name: &str,
    detected_files: &mut Vec<SourceFileInformation>,
) -> Result<(), NewError> {
    enum H {
        Bin,
        Lib,
        Detect,
    }
    let tests = [
        ("src/main.bl".to_owned(), H::Bin),
        ("src/main.rs".to_owned(), H::Bin),
        ("main.bl".to_owned(), H::Bin),
        ("main.rs".to_owned(), H::Bin),
        (format!("src/{name}.bl"), H::Detect),
        (format!("src/{name}.rs"), H::Detect),
        (format!("{name}.bl"), H::Detect),
        (format!("{name}.rs"), H::Detect),
        ("src/lib.bl".to_owned(), H::Lib),
        ("src/lib.rs".to_owned(), H::Lib),
        ("lib.bl".to_owned(), H::Lib),
        ("lib.rs".to_owned(), H::Lib),
    ];
    for (pp, handling) in tests {
        // Conventional filenames already have an unambiguous role.
        if matches!(handling, H::Detect) && matches!(name, "main" | "lib") {
            continue;
        }
        if !regular_entry(&path.join(&pp), false)? {
            continue;
        }
        let bin = match handling {
            H::Bin => true,
            H::Lib => false,
            H::Detect => {
                let file = path.join(&pp);
                std::fs::read_to_string(&file).map_err(io_error(Doing::Read, &file))?.contains("fn main")
            }
        };
        detected_files.push(SourceFileInformation { relative_path: pp, bin });
    }

    // All candidates belong to the same package. Keep the first path of each kind.
    let mut previous_bin_relpath: Option<&str> = None;
    let mut previous_lib_relpath: Option<&str> = None;
    for i in detected_files.iter() {
        if i.bin {
            if let Some(first) = previous_bin_relpath {
                return Err(NewError::TwoBinaries {
                    first: first.to_owned(),
                    second: i.relative_path.clone(),
                });
            }
            previous_bin_relpath = Some(&i.relative_path);
        } else {
            if let Some(plp) = previous_lib_relpath {
                return Err(NewError::TwoLibraries { first: plp.to_owned(), second: i.relative_path.clone() });
            }
            previous_lib_relpath = Some(&i.relative_path);
        }
    }
    Ok(())
}

fn plan_new_source_file(bin: bool) -> SourceFileInformation {
    let relative_path = if bin { "src/main.bl" } else { "src/lib.bl" };
    SourceFileInformation { relative_path: relative_path.to_owned(), bin }
}

fn calculate_new_project_kind(
    requested_kind: NewProjectKind,
    auto_detect_kind: bool,
    found_files: &[SourceFileInformation],
) -> NewProjectKind {
    let bin_file = found_files.iter().find(|x| x.bin);
    let kind_from_files = if !found_files.is_empty() && bin_file.is_none() {
        NewProjectKind::Lib
    } else {
        NewProjectKind::Bin
    };
    if auto_detect_kind {
        return kind_from_files;
    }
    requested_kind
}

fn validate_edition(path: &Path, written: &str, bstd: Option<&str>) -> Result<edition::PackageEdition, NewError> {
    let edition = edition::PackageEdition::of_manifest(written).map_err(|error| {
        io_error(Doing::Write, &path.join("Cargo.toml"))(std::io::Error::new(ErrorKind::InvalidInput, error))
    })?;
    if edition.is_blaze() && !BSTD_SHIPS && bstd.is_none() {
        return Err(NewError::NeedsBstd { edition: written.to_owned() });
    }
    Ok(edition)
}

pub fn new(
    opts: &NewOptions,
    settings: &Settings<'_>,
    shell: &mut impl Shell,
) -> Result<(), NewError> {
    let path = &opts.path;
    let name = get_name(path, opts)?;
    match std::fs::symlink_metadata(path) {
        Ok(_) => return Err(NewError::Exists { path: path.clone() }),
        Err(err) if err.kind() == ErrorKind::NotFound => {}
        Err(err) => return Err(io_error(Doing::Read, path)(err)),
    }
    check_path(path, shell);
    let is_bin = opts.kind.is_bin();
    check_name(name, opts.name.is_none(), is_bin, shell)?;
    // A rejected explicit edition must leave the destination available for a retry.
    let edition = opts.explicit_edition()?;
    // Claim the leaf exclusively. A concurrent creator must not turn `new`
    // into an implicit `init` of a directory (or symlink) it supplied.
    if let Some(parent) = path.parent() {
        create_dir_all(parent)?;
    }
    match std::fs::create_dir(path) {
        Ok(()) => {}
        Err(err) if err.kind() == ErrorKind::AlreadyExists => {
            return Err(NewError::Exists { path: path.clone() });
        }
        Err(err) => return Err(io_error(Doing::CreateDir, path)(err)),
    }
    shell.status("Creating", &format!("{} `{name}` package", opts.kind));

    let mkopts = MkOptions {
        version_control: opts.version_control,
        path,
        name,
        source_files: vec![plan_new_source_file(opts.kind.is_bin())],
        edition,
        registry: opts.registry.as_deref(),
        bstd: opts.bstd.as_deref(),
    };
    mk(settings, shell, &mkopts).map_err(creating(name, path))
}

/// `error` as what making the package `name` at `path` failed by.
fn creating<'a>(name: &'a str, path: &'a Path) -> impl FnOnce(NewError) -> NewError + 'a {
    move |error| {
        // Reporting a refused allocation must not allocate more context.
        if matches!(&error, NewError::ManifestAlloc(_)) {
            return error;
        }
        NewError::Create { name: name.to_owned(), path: path.to_path_buf(), source: Box::new(error) }
    }
}

pub fn init(
    opts: &NewOptions,
    settings: &Settings<'_>,
    shell: &mut impl Shell,
) -> Result<NewProjectKind, NewError> {
    let path = &opts.path;
    if let Some(home) = settings.home {
        if path == home {
            return Err(NewError::InHome);
        }
        if path.try_exists().map_err(io_error(Doing::Read, path))?
            && home.try_exists().map_err(io_error(Doing::Read, home))?
            && path.canonicalize().map_err(io_error(Doing::Read, path))?
                == home.canonicalize().map_err(io_error(Doing::Read, home))?
        {
            return Err(NewError::InHome);
        }
    }
    let name = get_name(path, opts)?;
    // Validate before using a caller-supplied name as a path component.
    if blaze_manifest::names::package_name(name).is_err() {
        // Preserve the directory-name override advice before source detection.
        check_name(name, opts.name.is_none(), opts.kind.is_bin(), shell)?;
    }
    if regular_entry(&path.join("Cargo.toml"), false)? {
        return Err(NewError::IsPackage);
    }
    regular_entry(&path.join("src"), true)?;
    let mut src_paths_types = vec![];
    detect_source_paths_and_types(path, name, &mut src_paths_types)?;
    let kind = calculate_new_project_kind(opts.kind, opts.auto_detect_kind, &src_paths_types);
    shell.status("Creating", &format!("{kind} package"));
    check_path(path, shell);

    let has_bin = kind.is_bin();
    if src_paths_types.is_empty() {
        src_paths_types.push(plan_new_source_file(has_bin));
    } else if let [file] = src_paths_types.as_mut_slice() {
        if file.bin != has_bin {
            let file_type = if file.bin { NewProjectKind::Bin } else { NewProjectKind::Lib };
            shell.warn(&format!("file `{}` seems to be a {file_type} file", file.relative_path));
            file.bin = has_bin;
        }
    } else if let [first, second, ..] = src_paths_types.as_slice() {
        if !has_bin {
            return Err(NewError::TwoLibraries {
                first: first.relative_path.clone(),
                second: second.relative_path.clone(),
            });
        }
    }

    check_name(name, opts.name.is_none(), has_bin, shell)?;

    // Reject explicit edition errors before initializing a repository.
    let edition = opts.explicit_edition().map_err(creating(name, path))?;

    let mut version_control = opts.version_control;
    if version_control.is_none() {
        let mut num_detected_vcses = 0;
        for vcs in [VersionControl::Git, VersionControl::Hg, VersionControl::Pijul, VersionControl::Fossil] {
            if has_repository(path, vcs)? {
                version_control = Some(vcs);
                num_detected_vcses += 1;
            }
        }
        if num_detected_vcses > 1 {
            return Err(NewError::ManyVcs);
        }
    }

    let mkopts = MkOptions {
        version_control,
        path,
        name,
        source_files: src_paths_types,
        edition,
        registry: opts.registry.as_deref(),
        bstd: opts.bstd.as_deref(),
    };
    mk(settings, shell, &mkopts).map_err(creating(name, path))?;
    Ok(kind)
}

/// The entries of an ignore file, in the forms of git, mercurial and fossil.
struct IgnoreList {
    ignore: Vec<String>,
    hg_ignore: Vec<String>,
    fossil_ignore: Vec<String>,
}

impl IgnoreList {
    fn new() -> IgnoreList {
        IgnoreList { ignore: Vec::new(), hg_ignore: Vec::new(), fossil_ignore: Vec::new() }
    }

    fn push(&mut self, ignore: &str, hg_ignore: &str, fossil_ignore: &str) {
        self.ignore.push(ignore.to_owned());
        self.hg_ignore.push(hg_ignore.to_owned());
        self.fossil_ignore.push(fossil_ignore.to_owned());
    }

    fn items(&self, vcs: VersionControl) -> &[String] {
        match vcs {
            VersionControl::Hg => &self.hg_ignore,
            VersionControl::Fossil => &self.fossil_ignore,
            VersionControl::Git | VersionControl::Pijul | VersionControl::NoVcs => &self.ignore,
        }
    }

    /// The content of a new ignore file for `vcs`.
    fn format_new(&self, vcs: VersionControl) -> String {
        self.items(vcs).join("\n") + "\n"
    }

    /// What is appended to the ignore file `existing` for `vcs`: the entries it lacks, and
    /// those it has commented out.
    fn format_existing(&self, existing: &[u8], vcs: VersionControl) -> Result<String, NewError> {
        let mut existing_items = Vec::new();
        for (i, line) in existing.split(|it| *it == b'\n').enumerate() {
            let line = line.strip_suffix(b"\r").unwrap_or(line);
            match core::str::from_utf8(line) {
                Ok(s) => existing_items.push(s.to_owned()),
                Err(_) => return Err(NewError::IgnoreNotUtf8 { line: i }),
            }
        }
        let ignore_items = self.items(vcs);
        let mut out = String::new();
        if vcs == VersionControl::Fossil && !existing.is_empty() && !existing.ends_with(b"\n") {
            out.push('\n');
        }
        // Fossil does not support `#` comments.
        if vcs != VersionControl::Fossil {
            out.push_str("\n\n# Added by cargo\n");
            if ignore_items.iter().any(|item| existing_items.contains(item)) {
                out.push_str("#\n# already existing elements were commented out\n");
            }
            out.push('\n');
        }
        for item in ignore_items {
            if existing_items.contains(item) {
                if vcs == VersionControl::Fossil {
                    // Just merge for Fossil.
                    continue;
                }
                out.push('#');
            }
            out.push_str(item);
            out.push('\n');
        }
        Ok(out)
    }
}

/// Writes the ignore file to `base_path`, or appends to the one there what it lacks.
fn write_ignore_file(
    base_path: &Path,
    list: &IgnoreList,
    vcs: VersionControl,
) -> Result<(), NewError> {
    // Fossil only supports project-level settings in a dedicated subdirectory.
    if vcs == VersionControl::Fossil {
        let dir = base_path.join(".fossil-settings");
        if !regular_entry(&dir, true)? {
            std::fs::create_dir(&dir).map_err(io_error(Doing::CreateDir, &dir))?;
        }
    }
    let files = match vcs {
        VersionControl::Git => vec![base_path.join(".gitignore")],
        VersionControl::Hg => vec![base_path.join(".hgignore")],
        VersionControl::Pijul => vec![base_path.join(".ignore")],
        // Fossil has a cleaning functionality configured in a separate file.
        VersionControl::Fossil => vec![
            base_path.join(".fossil-settings/ignore-glob"),
            base_path.join(".fossil-settings/clean-glob"),
        ],
        VersionControl::NoVcs => return Ok(()),
    };
    for fp_ignore in files {
        let exists = regular_entry(&fp_ignore, false)?;
        let mut file = std::fs::OpenOptions::new()
            .read(exists)
            .append(true)
            .create_new(!exists)
            .open(&fp_ignore)
            .map_err(io_error(Doing::Open, &fp_ignore))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let metadata = file.metadata().map_err(io_error(Doing::Read, &fp_ignore))?;
            let entry = std::fs::symlink_metadata(&fp_ignore).map_err(io_error(Doing::Read, &fp_ignore))?;
            if !entry.is_file() || entry.dev() != metadata.dev() || entry.ino() != metadata.ino()
                || metadata.nlink() != 1
            {
                return Err(io_error(Doing::Append, &fp_ignore)(std::io::Error::new(
                    ErrorKind::InvalidInput, "ignore file changed or has multiple links",
                )));
            }
        }
        // Inspect the same file to which we will append, even across renames.
        let ignore = if exists {
            let mut existing = Vec::new();
            file.read_to_end(&mut existing).map_err(io_error(Doing::Read, &fp_ignore))?;
            list.format_existing(&existing, vcs)?
        } else {
            list.format_new(vcs)
        };
        file.write_all(ignore.as_bytes()).map_err(io_error(Doing::Append, &fp_ignore))?;
    }
    Ok(())
}

fn create_dir_all(path: &Path) -> Result<(), NewError> {
    std::fs::create_dir_all(path).map_err(io_error(Doing::CreateDir, path))
}

/// Only missing entries may be created. Never follow a child symlink or read a device.
fn regular_entry(path: &Path, directory: bool) -> Result<bool, NewError> {
    match std::fs::symlink_metadata(path) {
        Ok(meta) if (directory && meta.is_dir()) || (!directory && meta.is_file()) => Ok(true),
        Ok(_) => Err(io_error(Doing::Open, path)(std::io::Error::new(
            ErrorKind::InvalidInput, "unexpected entry type or symbolic link",
        ))),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
        Err(err) => Err(io_error(Doing::Read, path)(err)),
    }
}

fn create_file(path: &Path, contents: &[u8]) -> Result<std::fs::File, NewError> {
    let mut file = std::fs::File::create_new(path).map_err(io_error(Doing::Write, path))?;
    if let Err(error) = file.write_all(contents) {
        drop(file);
        std::fs::remove_file(path).map_err(io_error(Doing::Write, path))?;
        return Err(io_error(Doing::Write, path)(error));
    }
    Ok(file)
}

fn command(program: &str, dir: &Path) -> Command {
    let mut command = Command::new(program);
    command.current_dir(dir);
    command
}

/// Runs a version control program as cargo runs it, its output shown, failing as cargo fails.
fn exec(program: &'static str, cwd: &Path, args: &[&std::ffi::OsStr]) -> Result<(), NewError> {
    let status = command(program, cwd).args(args).status().map_err(|error| NewError::Spawn { program, error })?;
    if !status.success() {
        return Err(NewError::Exited { program, status });
    }
    Ok(())
}

/// Whether `path` is in a git repository and not ignored there, or in a mercurial one: cargo's
/// `existing_vcs_repo`.
fn existing_vcs_repo(path: &Path, cwd: &Path) -> bool {
    let quiet = |program: &str, dir: &Path, args: &[&std::ffi::OsStr]| {
        command(program, dir)
            .args(args)
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .stdin(Stdio::null())
            .stderr(Stdio::null())
            .output()
            .ok()
            .filter(|it| it.status.success())
    };
    let in_git_repo = || {
        if !path.is_dir() {
            return false;
        }
        let Some(found) = quiet("git", path, &["rev-parse".as_ref(), "--show-toplevel".as_ref()])
        else {
            return false;
        };
        let workdir = PathBuf::from(String::from_utf8_lossy(&found.stdout).trim_end_matches('\n'));
        // The working directory itself is not checked for being ignored.
        if matches!((workdir.canonicalize(), path.canonicalize()), (Ok(root), Ok(dir)) if root == dir) {
            return true;
        }
        let asked = ["check-ignore".as_ref(), "-q".as_ref(), "--".as_ref(), path.as_os_str()];
        quiet("git", &workdir, &asked).is_none()
    };
    let in_hg_repo = || {
        let asked = ["--cwd".as_ref(), path.as_os_str(), "root".as_ref()];
        quiet("hg", cwd, &asked).is_some()
    };
    in_git_repo() || in_hg_repo()
}

/// Git worktrees use a regular file in place of the repository directory.
/// A dangling symlink must never be treated as a place to initialize a VCS.
fn has_repository(path: &Path, vcs: VersionControl) -> Result<bool, NewError> {
    let (marker, directory) = match vcs {
        VersionControl::Git => (".git", None),
        VersionControl::Hg => (".hg", Some(true)),
        VersionControl::Pijul => (".pijul", Some(true)),
        VersionControl::Fossil => (".fossil", Some(false)),
        VersionControl::NoVcs => return Ok(false),
    };
    let entry = path.join(marker);
    if let Some(directory) = directory {
        return regular_entry(&entry, directory);
    }
    match std::fs::symlink_metadata(&entry) {
        Ok(meta) if meta.is_file() || meta.is_dir() => Ok(true),
        Ok(_) => Err(io_error(Doing::Open, &entry)(std::io::Error::new(
            ErrorKind::InvalidInput, "unexpected repository entry type or symbolic link",
        ))),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
        Err(err) => Err(io_error(Doing::Read, &entry)(err)),
    }
}

/// Makes the repository of `vcs` at `path`, unless there is one.
fn init_vcs(path: &Path, vcs: VersionControl, cwd: &Path) -> Result<(), NewError> {
    if has_repository(path, vcs)? {
        return Ok(());
    }
    let os = |it: &Path| it.as_os_str().to_owned();
    match vcs {
        VersionControl::Git => {
            create_dir_all(path)?;
            let done = command("git", path)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .args(["init", "--quiet"])
                .stdin(Stdio::null())
                .output()
                .map_err(|error| NewError::Spawn { program: "git", error })?;
            if !done.status.success() {
                let stderr = String::from_utf8_lossy(&done.stderr).trim().to_owned();
                return Err(NewError::GitInit { path: path.to_path_buf(), stderr });
            }
        }
        VersionControl::Hg => {
            exec("hg", cwd, &["init".as_ref(), "--".as_ref(), &os(path)])?;
        }
        VersionControl::Pijul => {
            exec("pijul", cwd, &["init".as_ref(), "--".as_ref(), &os(path)])?;
        }
        VersionControl::Fossil => {
            // fossil doesn't create the directory.
            create_dir_all(path)?;
            let db_path = path.join(".fossil");
            exec("fossil", cwd, &["init".as_ref(), "--".as_ref(), &os(&db_path)])?;
            exec("fossil", path, &["open".as_ref(), "--".as_ref(), ".fossil".as_ref()])?;
        }
        VersionControl::NoVcs => create_dir_all(path)?,
    }
    Ok(())
}

fn mk(settings: &Settings<'_>, shell: &mut impl Shell, opts: &MkOptions<'_>) -> Result<(), NewError> {
    let path = opts.path;
    let name = opts.name;

    // The entries of mutually-incompatible VCSs are kept in sync by pushing them together.
    let mut ignore = IgnoreList::new();
    ignore.push("/target", "^target$", "target");

    let vcs = opts.version_control.unwrap_or_else(|| {
        let in_existing_vcs = existing_vcs_repo(path.parent().unwrap_or(path), settings.cwd);
        match (settings.vcs, in_existing_vcs) {
            (None, false) => VersionControl::Git,
            (Some(opt), false) => opt,
            (None, true) | (Some(_), true) => VersionControl::NoVcs,
        }
    });

    // `Cargo.toml`, with the `[lib]` and `[[bin]]` sections needed.
    let edition = opts.edition.map_or(default_edition(opts.bstd.is_some()), |(text, _)| text);
    // Inheritance must select both the source template and the bstd dependency.
    let mut inherited_edition = None;
    let mut manifest = NewManifest::new(name, edition, opts.registry);

    for i in &opts.source_files {
        if i.bin {
            if i.relative_path != "src/main.bl" && i.relative_path != "src/main.rs" {
                manifest.bins.push(i.relative_path.as_str());
            }
        } else if i.relative_path != "src/lib.bl" && i.relative_path != "src/lib.rs" {
            manifest.lib = Some(i.relative_path.as_str());
        }
    }

    init_vcs(path, vcs, settings.cwd)?;
    // Resolve symlinks and parent components together, once for all package writes.
    let canonical = path.canonicalize().map_err(io_error(Doing::Read, path))?;
    let path = canonical.as_path();
    let manifest_path = path.join("Cargo.toml");
    let mut pending = None;
    // An intermediate package manifest need not be the workspace root.
    for dir in path.ancestors().skip(1) {
        let root_manifest_path = dir.join("Cargo.toml");
        if !regular_entry(&root_manifest_path, false)? {
            continue;
        }
        let root_manifest =
            std::fs::read_to_string(&root_manifest_path).map_err(io_error(Doing::Read, &root_manifest_path))?;
        // The root manifest may not be valid; inheriting its workspace's keys is a best effort
        // that blocks nothing, and `check_workspace` below says why it does not read.
        let parsed = Document::with_parsed(&root_manifest, Limits::CARGO, Global, |workspace_document| -> Result<bool, NewError> {
            let Some(workspace) = workspace_document.root().get("workspace") else {
                return Ok(false);
            };
            let display_path = get_display_path(&root_manifest_path, path)?;
            let can_be_a_member = can_be_workspace_member(&display_path, workspace_document, workspace)?;
            if can_be_a_member {
                // toml_edit's `as_table`: a `[workspace.package]` or dotted table, not an
                // inline one.
                if let Some(workspace_package_keys) = workspace
                    .get("package")
                    .filter(|package| package.is_table() && package.origin() != Origin::Inline)
                {
                    if opts.edition.is_none() {
                        if let Some(inherited) = workspace_package_keys.get("edition").and_then(|item| item.as_str()) {
                            inherited_edition = Some(inherited.to_owned());
                        }
                    }
                    manifest.inherit(opts, workspace_package_keys);
                }
                if workspace.get("lints").is_some() {
                    manifest.lints = true;
                }
                if let Some(text) = plan_member(&root_manifest_path, workspace_document, &display_path)? {
                    pending = Some((root_manifest_path.clone(), text, root_manifest.clone(), display_path));
                }
            }
            Ok(can_be_a_member)
        });
        match parsed {
            Ok(Ok(false)) => {}
            Ok(Ok(true)) | Err(_) => break,
            Ok(Err(error)) => return Err(error),
        }
    }

    let package_edition = match opts.edition {
        Some((_, parsed)) => parsed,
        None => validate_edition(path, inherited_edition.as_deref().unwrap_or(edition), opts.bstd)?,
    };
    if package_edition.is_blaze() {
        manifest.std = opts.bstd;
    }
    let manifest_text = manifest.text().map_err(NewError::ManifestAlloc)?;
    write_ignore_file(path, &ignore, vcs)?;

    // The source files, with their directories, unless they are there.
    for i in &opts.source_files {
        let path_of_source_file = path.join(&i.relative_path);
        if let Some(src_dir) = path_of_source_file.parent() {
            if !regular_entry(src_dir, true)? {
                std::fs::create_dir(src_dir).map_err(io_error(Doing::CreateDir, src_dir))?;
            }
        }
        let default_file_content: &[u8] = if package_edition.is_blaze() {
            match i.bin {
                true => BLAZE_MAIN.as_bytes(),
                false => BLAZE_LIB.as_bytes(),
            }
        } else if i.bin {
            b"\
fn main() {
    println!(\"Hello, world!\");
}
"
        } else {
            b"\
pub fn add(left: u64, right: u64) -> u64 {
    left + right
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_works() {
        let result = add(2, 2);
        assert_eq!(result, 4);
    }
}
"
        };
        if !regular_entry(&path_of_source_file, false)? {
            create_file(&path_of_source_file, default_file_content)?;
        }
    }

    create_file(&manifest_path, manifest_text.as_str().as_bytes())?;
    if let Some((root_manifest_path, text, original, member)) = pending {
        write_atomic(&root_manifest_path, original.as_bytes(), text.as_str().as_bytes())?;
        let root = root_manifest_path.parent().unwrap_or(Path::new(""));
        shell.status("Adding", &format!("`{member}` as member of workspace at `{}`", root.display()));
    }

    if let Some(why) = (settings.check_workspace)(&manifest_path) {
        shell
            .warn("compiling this new package may not work due to invalid workspace configuration");
        shell.line("");
        shell.line(&why);
    }

    shell.note(
        "see more `Cargo.toml` keys and their definitions at https://doc.rust-lang.org/cargo/reference/manifest.html",
    );
    Ok(())
}

/// The new package's manifest, laid out as cargo's toml_edit lays out the new document it
/// builds: `[package]`'s keys in the order they are set (a key inherited from the workspace
/// taken out and put last, as `key.workspace = true`), then `[dependencies]`, each `[[bin]]`,
/// `[lib]` and `[lints]`, a blank line before every header after the first.
struct NewManifest<'a> {
    name: &'a str,
    /// Each key of `[package]`, with its value or, inherited, none.
    package: Vec<(String, Option<PackageValue<'a>>)>,
    /// Where bstd's package is, for the `std` dependency of a blaze edition.
    std: Option<&'a str>,
    /// The path of each `[[bin]]`, named as the package is.
    bins: Vec<&'a str>,
    lib: Option<&'a str>,
    /// `[lints] workspace = true`.
    lints: bool,
}

/// A value of the new `[package]`.
enum PackageValue<'a> {
    Text(&'a str),
    /// `publish = ["<registry>"]`.
    Registry(&'a str),
}

impl<'a> NewManifest<'a> {
    fn new(name: &'a str, edition: &'a str, registry: Option<&'a str>) -> NewManifest<'a> {
        let mut package = vec![
            ("name".to_owned(), Some(PackageValue::Text(name))),
            ("version".to_owned(), Some(PackageValue::Text("0.1.0"))),
            ("edition".to_owned(), Some(PackageValue::Text(edition))),
        ];
        if let Some(registry) = registry {
            package.push(("publish".to_owned(), Some(PackageValue::Registry(registry))));
        }
        NewManifest { name, package, std: None, bins: Vec::new(), lib: None, lints: false }
    }

    /// Each key of the workspace's `[workspace.package]` inherited, but an edition or registry
    /// the command line names.
    fn inherit(&mut self, opts: &MkOptions<'_>, workspace_package_keys: Item<'_, '_, '_>) {
        for key in workspace_package_keys.children().map(|it| it.key()) {
            // Only inheritable fields may affect the package. This also bounds the
            // retain below independently of how many extra keys the workspace has.
            if !matches!(key, "authors" | "categories" | "description" | "documentation"
                | "edition" | "exclude" | "homepage" | "include" | "keywords" | "license"
                | "license-file" | "publish" | "readme" | "repository" | "rust-version" | "version")
            {
                continue;
            }
            if key == "edition" && opts.edition.is_some() {
                continue;
            }
            if key == "publish" && opts.registry.is_some() {
                continue;
            }
            self.package.retain(|(it, _)| it != key);
            self.package.push((key.to_owned(), None));
        }
    }

    fn text(&self) -> Result<blaze_own::String<Global>, AllocFailure> {
        // TOML's infallible writer emits at most a six-byte Unicode escape per
        // input byte, two triple delimiters and an optional opening newline.
        let quoted = |text: &str, out: &mut blaze_own::String<Global>| -> Result<(), AllocFailure> {
            out.try_reserve(text.len().saturating_mul(6).saturating_add(7))?;
            write_string(text, out);
            Ok(())
        };
        let mut out = blaze_own::String::new_in(Global);
        out.try_push_str("[package]\n")?;
        for (key, value) in &self.package {
            // Both the built-in keys and the inheritance whitelist are bare keys.
            out.try_push_str(key)?;
            match value {
                Some(PackageValue::Text(text)) => {
                    out.try_push_str(" = ")?;
                    quoted(text, &mut out)?;
                }
                Some(PackageValue::Registry(registry)) => {
                    out.try_push_str(" = [")?;
                    quoted(registry, &mut out)?;
                    out.try_push(']')?;
                }
                None => out.try_push_str(".workspace = true")?,
            }
            out.try_push('\n')?;
        }
        out.try_push_str("\n[dependencies]\n")?;
        if let Some(bstd) = self.std {
            out.try_push_str(edition::BlazeEdition::STD)?;
            out.try_push_str(" = { package = ")?;
            quoted("blaze-std", &mut out)?;
            out.try_push_str(", path = ")?;
            quoted(bstd, &mut out)?;
            out.try_push_str(" }\n")?;
        }
        for path in &self.bins {
            out.try_push_str("\n[[bin]]\nname = ")?;
            quoted(self.name, &mut out)?;
            out.try_push_str("\npath = ")?;
            quoted(path, &mut out)?;
            out.try_push('\n')?;
        }
        if let Some(path) = self.lib {
            out.try_push_str("\n[lib]\npath = ")?;
            quoted(path, &mut out)?;
            out.try_push('\n')?;
        }
        if self.lints {
            out.try_push_str("\n[lints]\nworkspace = true\n")?;
        }
        Ok(out)
    }
}

/// The text of `item` as `doc` writes it, for a message.
fn written(doc: &Document<'_, '_>, item: Item<'_, '_, '_>) -> String {
    let span = item.span();
    match doc.text().get(span.clone()) {
        Some(text) => text.to_owned(),
        None => format!("<invalid TOML span {span:?}>"),
    }
}

/// Prepare the edit now, publish it only after the package exists.
fn plan_member(
    root_manifest_path: &Path,
    workspace_document: &Document<'_, '_>,
    display_path: &str,
) -> Result<Option<blaze_own::String<Global>>, NewError> {
    let Some(workspace) = workspace_document.root().get("workspace") else {
        return Ok(None);
    };
    let edit_error = |error| NewError::Edit { path: root_manifest_path.to_path_buf(), error };
    let mut edit = blaze_toml::Edit::new_in(workspace_document, Global);
    // toml_edit's `as_array_mut`: an array written `[ ]`, not one of tables.
    let mut literal = blaze_own::String::new_in(Global);
    for ch in display_path.chars() {
        match ch {
            '*' => literal.try_push_str("[*]"),
            '?' => literal.try_push_str("[?]"),
            '[' => literal.try_push_str("[[]"),
            c => literal.try_push(c),
        }
        .map_err(NewError::ManifestAlloc)?;
    }
    match workspace.get("members") {
        Some(members) if !members.is_array() || members.origin() != Origin::Value => {
            return Err(NewError::NotAString { exclude: false, written: written(workspace_document, members) });
        }
        Some(members) => {
            // Track the stable insertion point while validating, without buffering the list.
            let mut previous = "";
            let mut sorted = true;
            let mut count = 0;
            let mut index = 0;
            for member in members.children() {
                let Some(pat) = member.as_str() else {
                    return Err(NewError::NotAString { exclude: false, written: written(workspace_document, member) });
                };
                // Layout expands one directory at a time. A '*' in "crates/*"
                // cannot cover the grandchild "crates/group/pkg".
                if pat.starts_with('/') || pat.split('/').any(|part| part == "**") {
                    return Err(io_error(Doing::Read, root_manifest_path)(std::io::Error::new(
                        ErrorKind::InvalidInput, format!("unsupported workspace member pattern {pat:?}"),
                    )));
                }
                let mut names = display_path.split('/');
                let mut covered = true;
                for part in pat.split('/').filter(|part| !part.is_empty() && *part != ".") {
                    let pattern = blaze_glob::Pattern::new_in(part, Global)
                        .map_err(|error| NewError::Pattern { pattern: pat.to_owned(), error })?;
                    covered &= names.next().map_or(false, |name| pattern.matches(name));
                }
                if covered && names.next().is_none() {
                    return Ok(None);
                }
                sorted &= previous <= pat;
                previous = pat;
                count += 1;
                if pat <= literal.as_str() {
                    index = count;
                }
            }
            // Cargo appends to unsorted lists and preserves the order of equal members.
            if !sorted {
                index = count;
            }
            edit.insert(members, index, &Value::Text(literal)).map_err(edit_error)?;
        }
        None => {
            let members: Value<Global> = Value::List(
                [Value::Text(literal)].try_into_in(Global).map_err(|refused| NewError::ManifestAlloc(refused.why))?,
            );
            edit.set(workspace, "members", &members).map_err(edit_error)?;
        }
    }
    edit.finish().map(Some).map_err(edit_error)
}

/// Writes `contents` to `path` by a file beside it renamed over it.
fn write_atomic(path: &Path, original: &[u8], contents: &[u8]) -> Result<(), NewError> {
    let dir = path.parent().unwrap_or(Path::new("."));
    // A single exclusive staging name serializes competing scaffolders. Compare
    // after acquiring it so a plan made before another publication cannot win.
    let temp = dir.join(".Cargo.toml.blaze-new");
    let meta = std::fs::metadata(path).map_err(io_error(Doing::Read, path))?;
    let file = create_file(&temp, contents)?;
    let publish = || {
        file.set_permissions(meta.permissions()).map_err(io_error(Doing::Write, &temp))?;
        drop(file);
        if std::fs::read(path).map_err(io_error(Doing::Read, path))?.as_slice() != original {
            return Err(io_error(Doing::Write, path)(std::io::Error::new(
                ErrorKind::AlreadyExists, "workspace manifest changed during package creation",
            )));
        }
        std::fs::rename(&temp, path).map_err(io_error(Doing::Write, path))
    };
    let result = publish();
    if result.is_err() {
        std::fs::remove_file(&temp).map_err(io_error(Doing::Write, &temp))?;
    }
    result
}

/// The package's path relative to the workspace root, by `/`.
fn get_display_path(root_manifest_path: &Path, package_path: &Path) -> Result<String, NewError> {
    let workspace_root =
        root_manifest_path.parent().ok_or_else(|| NewError::NoParent { path: root_manifest_path.to_path_buf() })?;
    let relpath = diff_paths(package_path, workspace_root).ok_or_else(|| NewError::NotRelative {
        package: package_path.to_path_buf(),
        workspace: workspace_root.to_path_buf(),
    })?;
    let mut components = Vec::new();
    for comp in relpath.iter() {
        let comp = comp.to_str().ok_or_else(|| NewError::NonUnicodePath { path: relpath.clone() })?;
        components.push(comp);
    }
    Ok(components.join("/"))
}

/// Constructs a relative path from `base` to `path`.
///
/// Returns `None` if one path is absolute and the other is relative, if their prefixes differ, or
/// if `base` has an unmatched `..` component.
fn diff_paths(path: &Path, base: &Path) -> Option<PathBuf> {
    use std::path::Component;

    if path.is_absolute() != base.is_absolute() {
        return None;
    }

    let mut ita = path.components().filter(|c| !matches!(c, Component::CurDir));
    let mut itb = base.components().filter(|c| !matches!(c, Component::CurDir));
    let mut out = PathBuf::new();
    loop {
        match (ita.next(), itb.next()) {
            (None, None) => break,
            (Some(a), Some(b)) if a == b => continue,
            (Some(a), None) => {
                if matches!(a, Component::Prefix(_) | Component::RootDir) {
                    return None;
                }
                out.push(a.as_os_str());
                for rem in ita {
                    out.push(rem.as_os_str());
                }
                break;
            }
            (None, Some(b)) => {
                if matches!(b, Component::Prefix(_) | Component::RootDir | Component::ParentDir) {
                    return None;
                }
                out.push(Component::ParentDir.as_os_str());
                for rem in itb {
                    if matches!(rem, Component::Prefix(_) | Component::RootDir | Component::ParentDir) {
                        return None;
                    }
                    out.push(Component::ParentDir.as_os_str());
                }
                break;
            }
            (Some(a), Some(b)) => {
                if matches!(a, Component::Prefix(_) | Component::RootDir)
                    || matches!(b, Component::Prefix(_) | Component::RootDir | Component::ParentDir)
                {
                    return None;
                }
                out.push(Component::ParentDir.as_os_str());
                for rem in itb {
                    if matches!(rem, Component::Prefix(_) | Component::RootDir | Component::ParentDir) {
                        return None;
                    }
                    out.push(Component::ParentDir.as_os_str());
                }
                out.push(a.as_os_str());
                for rem in ita {
                    out.push(rem.as_os_str());
                }
                break;
            }
        }
    }
    Some(out)
}

/// Whether `[workspace.exclude]` leaves the package out.
fn can_be_workspace_member(
    display_path: &str,
    workspace_document: &Document<'_, '_>,
    workspace: Item<'_, '_, '_>,
) -> Result<bool, NewError> {
    // Layout normalizes literal prefixes and gives an explicit member
    // precedence over exclusions before looking for an outer workspace.
    let covers = |pat: &str| {
        let mut prefix = Vec::new();
        for part in pat.split('/') {
            match part {
                "" | "." => {}
                ".." => {
                    if prefix.pop().is_none() {
                        return false;
                    }
                }
                name => prefix.push(name),
            }
        }
        !pat.starts_with('/') && display_path.split('/').take(prefix.len()).eq(prefix)
    };
    // toml_edit's `as_array`: an array written `[ ]`, not one of tables.
    if let Some(exclude) = workspace.get("exclude") {
        if !exclude.is_array() || exclude.origin() != Origin::Value {
            return Err(NewError::NotAString { exclude: true, written: written(workspace_document, exclude) });
        }
        for member in exclude.children() {
            let Some(pat) = member.as_str() else {
                return Err(NewError::NotAString { exclude: true, written: written(workspace_document, member) });
            };
            if covers(pat) {
                if let Some(members) = workspace.get("members") {
                    for entry in members.children() {
                        let Some(member) = entry.as_str() else {
                            return Err(NewError::NotAString { exclude: false, written: written(workspace_document, entry) });
                        };
                        if covers(member) {
                            return Ok(true);
                        }
                    }
                }
                return Ok(false);
            }
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{diff_paths, get_display_path};

    fn diff(path: &str, base: &str) -> Option<PathBuf> {
        diff_paths(Path::new(path), Path::new(base))
    }

    #[test]
    fn diff_paths_handles_absolute_paths() {
        assert_eq!(diff("/a/b", "/a/b"), Some(PathBuf::from("")));
        assert_eq!(diff("/", "/"), Some(PathBuf::from("")));
        assert_eq!(diff("/a/b/c", "/a/b"), Some(PathBuf::from("c")));
        assert_eq!(diff("/a/b/c/d", "/a"), Some(PathBuf::from("b/c/d")));
        assert_eq!(diff("/a/b", "/"), Some(PathBuf::from("a/b")));
        assert_eq!(diff("/a/b", "/a/b/c"), Some(PathBuf::from("..")));
        assert_eq!(diff("/", "/a/b"), Some(PathBuf::from("../..")));
        assert_eq!(diff("/a/b", "/a/c"), Some(PathBuf::from("../b")));
        assert_eq!(diff("/a/b/c", "/a/d/e"), Some(PathBuf::from("../../b/c")));
        assert_eq!(diff("/x/y", "/a/b"), Some(PathBuf::from("../../x/y")));
    }

    #[test]
    fn diff_paths_handles_relative_paths() {
        assert_eq!(diff("a/b", "a/b"), Some(PathBuf::from("")));
        assert_eq!(diff(".", "."), Some(PathBuf::from("")));
        assert_eq!(diff("a/b/c", "a/b"), Some(PathBuf::from("c")));
        assert_eq!(diff("a/b", "a/b/c"), Some(PathBuf::from("..")));
        assert_eq!(diff("a/b", "a/c"), Some(PathBuf::from("../b")));
        assert_eq!(diff("a/b/c", "a/d/e"), Some(PathBuf::from("../../b/c")));
        assert_eq!(diff("./a/b", "a/c"), Some(PathBuf::from("../b")));
        assert_eq!(diff("a/b", "."), Some(PathBuf::from("a/b")));
        assert_eq!(diff("../a", "../b"), Some(PathBuf::from("../a")));
        assert_eq!(diff("../a", ".."), Some(PathBuf::from("a")));
        assert_eq!(diff("..", "../a"), Some(PathBuf::from("..")));
        assert_eq!(diff("a/../b", "a"), Some(PathBuf::from("../b")));
    }

    #[test]
    fn diff_paths_rejects_mismatched_roots_and_unmatched_parent_in_base() {
        assert_eq!(diff("/a/b", "a/b"), None);
        assert_eq!(diff("a/b", "/a/b"), None);
        assert_eq!(diff("a", ".."), None);
        assert_eq!(diff("a", "../b"), None);
        assert_eq!(diff("/a", "/a/b/.."), None);
        assert_eq!(diff("/a/x", "/a/y/.."), None);
    }

    #[test]
    fn get_display_path_joins_relative_components() {
        let display = get_display_path(Path::new("/ws/Cargo.toml"), Path::new("/ws/crates/foo"))
            .expect("nested package path is relative to workspace root");
        assert_eq!(display, "crates/foo");
        let sibling = get_display_path(Path::new("/ws/sub/Cargo.toml"), Path::new("/ws/other/bar"))
            .expect("sibling package path is relative to workspace root");
        assert_eq!(sibling, "../other/bar");
    }

    struct SilentShell;
    impl super::Shell for SilentShell {
        fn status(&mut self, _: &str, _: &str) {}
        fn warn(&mut self, _: &str) {}
        fn note(&mut self, _: &str) {}
        fn line(&mut self, _: &str) {}
    }

    #[test]
    fn new_scaffolds_bl_and_init_preserves_existing_rs_and_rejects_dual() -> std::io::Result<()> {
        let base = std::env::temp_dir().join(format!("blaze-new-bl-test-{}", std::process::id()));
        if let Err(error) = std::fs::remove_dir_all(&base) {
            if error.kind() != std::io::ErrorKind::NotFound {
                return Err(error);
            }
        }
        std::fs::create_dir_all(&base).expect("mkdir base");

        let no_check = |_: &Path| None;
        let settings = super::Settings {
            cwd: &base,
            home: None,
            vcs: Some(super::VersionControl::NoVcs),
            check_workspace: &no_check,
        };
        let mut shell = SilentShell;

        // 1. `blaze new` bin creates `src/main.bl` with no redundant `[[bin]]`.
        let bin_dir = base.join("app_bl");
        let bin_opts = super::NewOptions::new(
            Some(super::VersionControl::NoVcs),
            true,
            false,
            bin_dir.clone(),
            None,
            None,
            None,
        )
        .expect("bin opts");
        super::new(&bin_opts, &settings, &mut shell).expect("new bin");
        assert!(bin_dir.join("src/main.bl").is_file());
        assert!(!bin_dir.join("src/main.rs").exists());
        let bin_toml = std::fs::read_to_string(bin_dir.join("Cargo.toml")).expect("read bin Cargo.toml");
        assert!(!bin_toml.contains("[[bin]]"), "src/main.bl is auto-discovered: {bin_toml}");

        // 2. `blaze new --lib` creates `src/lib.bl` with no redundant `[lib]`.
        let lib_dir = base.join("lib_bl");
        let lib_opts = super::NewOptions::new(
            Some(super::VersionControl::NoVcs),
            false,
            true,
            lib_dir.clone(),
            None,
            None,
            None,
        )
        .expect("lib opts");
        super::new(&lib_opts, &settings, &mut shell).expect("new lib");
        assert!(lib_dir.join("src/lib.bl").is_file());
        assert!(!lib_dir.join("src/lib.rs").exists());
        let lib_toml = std::fs::read_to_string(lib_dir.join("Cargo.toml")).expect("read lib Cargo.toml");
        assert!(!lib_toml.contains("[lib]"), "src/lib.bl is auto-discovered: {lib_toml}");

        // 3. `blaze init` in a dir with existing `src/main.rs` preserves it without creating `src/main.bl`.
        let rs_dir = base.join("existing_rs");
        std::fs::create_dir_all(rs_dir.join("src")).expect("mkdir rs src");
        let orig = "fn main() { /* keep */ }\n";
        std::fs::write(rs_dir.join("src/main.rs"), orig).expect("write main.rs");
        let init_opts = super::NewOptions::new(
            Some(super::VersionControl::NoVcs),
            false,
            false,
            rs_dir.clone(),
            None,
            None,
            None,
        )
        .expect("init opts");
        let kind = super::init(&init_opts, &settings, &mut shell).expect("init existing rs");
        assert_eq!(kind, super::NewProjectKind::Bin);
        assert_eq!(std::fs::read_to_string(rs_dir.join("src/main.rs")).expect("read main.rs"), orig);
        assert!(!rs_dir.join("src/main.bl").exists(), "init must not create duplicate src/main.bl");

        // 4. `blaze init` with both `src/main.bl` and `src/main.rs` refuses ambiguity explicitly.
        let dual_dir = base.join("dual_bin");
        std::fs::create_dir_all(dual_dir.join("src")).expect("mkdir dual src");
        std::fs::write(dual_dir.join("src/main.bl"), "fn main() {}\n").expect("write main.bl");
        std::fs::write(dual_dir.join("src/main.rs"), "fn main() {}\n").expect("write main.rs");
        let dual_opts = super::NewOptions::new(
            Some(super::VersionControl::NoVcs),
            false,
            false,
            dual_dir.clone(),
            None,
            None,
            None,
        )
        .expect("dual opts");
        match super::init(&dual_opts, &settings, &mut shell) {
            Err(super::NewError::TwoBinaries { first, second }) => {
                assert_eq!(first, "src/main.bl");
                assert_eq!(second, "src/main.rs");
            }
            other => panic!("expected TwoBinaries for dual main.bl + main.rs, got {other:?}"),
        }

        // A member package can itself contain a new package. Its own manifest
        // must not hide the workspace, and the parent's '*' covers one level.
        let root = base.join("workspace");
        let parent = root.join("crates/group");
        std::fs::create_dir_all(&parent).expect("mkdir workspace member");
        std::fs::write(root.join("Cargo.toml"), "[workspace]\nmembers = [\"crates/*\"]\n").expect("workspace");
        std::fs::write(parent.join("Cargo.toml"), "[package]\nname = \"group\"\n").expect("parent");
        let mut nested = bin_opts;
        nested.path = parent.join("nested");
        super::new(&nested, &settings, &mut shell).expect("nested package");
        let members = std::fs::read_to_string(root.join("Cargo.toml")).expect("read workspace");
        assert!(members.contains("crates/group/nested"), "{members}");

        nested.path = parent.join("invalid_edition");
        nested.edition = Some("2023".to_owned());
        assert!(super::new(&nested, &settings, &mut shell).is_err());
        assert!(!nested.path.exists());
        assert!(super::init(&nested, &settings, &mut shell).is_err());
        assert!(!nested.path.exists());
        nested.edition = Some(edition::BlazeEdition::LATEST.manifest().to_owned());
        assert!(matches!(super::new(&nested, &settings, &mut shell), Err(super::NewError::NeedsBstd { .. })));
        assert!(!nested.path.exists());
        assert!(super::init(&nested, &settings, &mut shell).is_err());
        assert!(!nested.path.exists());
        assert_eq!(std::fs::read_to_string(root.join("Cargo.toml")).expect("reread workspace"), members);

        #[cfg(unix)]
        {
            let marker = parent.join(".git");
            std::os::unix::fs::symlink("missing", &marker).expect("dangling git marker");
            assert!(super::has_repository(&parent, super::VersionControl::Git).is_err());
        }

        std::fs::remove_dir_all(&base)
    }
}
