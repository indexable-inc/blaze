//! `blaze fmt`: rustfmt's `src/cargo-fmt/main.rs` at rust-lang/rust 12433c307 (MIT or
//! Apache-2.0). The workspace comes from `blaze-manifest`'s layout reader ([`crate::workspace`])
//! instead of `cargo metadata`, the
//! arguments are read by hand instead of by clap, and rustfmt runs in this process through
//! [`crate::cli::main`] instead of as a child.

// Inspired by Paul Woolcock's cargo-fmt (https://github.com/pwoolcoc/cargo-fmt/).

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::env;
use core::hash::{Hash, Hasher};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use blaze_own::Alloc;
use edition::Edition;

use crate::workspace::{self, Package};

const fn is_nightly() -> bool {
    match option_env!("CFG_RELEASE_CHANNEL") {
        None => true,
        Some(c) => matches!(c.as_bytes(), b"nightly" | b"dev"),
    }
}

const MESSAGE_FORMATS: &str = if is_nightly() {
    "short|json|human"
} else {
    "short|human"
};

#[derive(Default)]
pub struct Opts {
    /// No output printed to stdout
    quiet: bool,

    /// Use verbose output
    verbose: bool,

    /// Print rustfmt version and exit
    version: bool,

    /// Specify package to format
    packages: Vec<String>,

    /// Specify path to Cargo.toml
    manifest_path: Option<String>,

    message_format: Option<String>,

    /// Options passed to rustfmt
    rustfmt_options: Vec<String>,

    /// Format all packages, and also their local path-based dependencies
    format_all: bool,

    /// Run rustfmt in check mode
    check: bool,
}

fn help() -> String {
    format!(
        "Formats every target of the current package (or, at a workspace's root, of every member)
with blaze's formatter: no rustfmt or cargo-fmt is started. Each target is formatted with its
edition, under the nearest rustfmt.toml or .rustfmt.toml.

Usage: blaze fmt [OPTIONS] [-- <rustfmt_options>...]
       blaze fmt [rustfmt_options] <FILE.rs>...

Arguments:
  [rustfmt_options]...  Options passed to rustfmt

Options:
  -q, --quiet
          No output printed to stdout
  -v, --verbose
          Use verbose output
      --version
          Print rustfmt version and exit
  -p, --package <package>...
          Specify package to format
      --manifest-path <manifest-path>
          Specify path to Cargo.toml
      --message-format <message-format>
          Specify message-format: {MESSAGE_FORMATS}
      --all
          Format all packages, and also their local path-based dependencies
      --check
          Run rustfmt in check mode
  -h, --help
          Print help"
    )
}

/// What clap makes of cargo-fmt's arguments: the options, help asked for, or a usage error.
enum Parsed {
    Opts(Opts),
    Help,
    Error(String),
}

fn parse_opts(args: Vec<String>) -> Parsed {
    let mut opts = Opts::default();
    let mut args = args.into_iter().peekable();
    let is_flag = |a: &str| a.starts_with('-') && a.len() > 1;
    while let Some(arg) = args.next() {
        let (name, mut attached) = match arg.split_once('=') {
            Some((n, v)) if n.starts_with("--") => (n, Some(v)),
            Some(_) | None => (arg.as_str(), None),
        };
        let had_attached = attached.is_some();
        if had_attached && !matches!(name, "--package" | "--manifest-path" | "--message-format") {
            return Parsed::Error(format!("unexpected argument '{arg}' found"));
        }
        let mut value = |what: &str| {
            attached.take().map(str::to_owned)
                .or_else(|| args.next_if(|a| !is_flag(a)))
                .ok_or_else(|| format!("a value is required for '{what}' but none was supplied"))
        };
        match name {
            "--" => {
                opts.rustfmt_options.extend(args.by_ref());
                break;
            }
            "-q" | "--quiet" => opts.quiet = true,
            "-v" | "--verbose" => opts.verbose = true,
            "--version" => opts.version = true,
            "--all" => opts.format_all = true,
            "--check" => opts.check = true,
            "-h" | "--help" => return Parsed::Help,
            "-p" | "--package" => {
                match value("--package <package>...") {
                    Ok(v) => opts.packages.push(v),
                    Err(e) => return Parsed::Error(e),
                }
                if !had_attached {
                    while let Some(more) = args.next_if(|a| !is_flag(a)) {
                        opts.packages.push(more);
                    }
                }
            }
            "--manifest-path" if opts.manifest_path.is_some() => {
                return Parsed::Error("multiple --manifest-path arguments".to_owned());
            }
            "--manifest-path" => match value("--manifest-path <manifest-path>") {
                Ok(v) => opts.manifest_path = Some(v),
                Err(e) => return Parsed::Error(e),
            },
            "--message-format" if opts.message_format.is_some() => {
                return Parsed::Error("multiple --message-format arguments".to_owned());
            }
            "--message-format" => match value("--message-format <message-format>") {
                Ok(v) => opts.message_format = Some(v),
                Err(e) => return Parsed::Error(e),
            },
            _ => return Parsed::Error(format!("unexpected argument '{arg}' found")),
        }
    }
    if opts.format_all && !opts.packages.is_empty() {
        return Parsed::Error("cannot combine --all and --package".to_owned());
    }
    Parsed::Opts(opts)
}

/// Runs `cargo fmt` with `args`, the arguments after `fmt`, and returns its exit code. The
/// workspace is read, and each rustfmt run ([`crate::cli::main`]) takes its allocator, in
/// `alloc`.
pub fn main(args: Vec<String>, alloc: Alloc<'_>) -> i32 {
    let exit_status = execute(args, alloc);
    if let Err(error) = io::stdout().flush() {
        eprintln!("error: flushing formatter output: {error}");
        return FAILURE;
    }
    exit_status
}

const SUCCESS: i32 = 0;
const FAILURE: i32 = 1;
/// clap's exit code for arguments it cannot read.
const USAGE: i32 = 2;

fn execute(args: Vec<String>, alloc: Alloc<'_>) -> i32 {
    let opts = match parse_opts(args) {
        Parsed::Opts(opts) => opts,
        Parsed::Help => {
            println!("{}", help());
            return SUCCESS;
        }
        Parsed::Error(msg) => {
            eprintln!(
                "error: {msg}\n\nUsage: blaze fmt [OPTIONS] [-- <rustfmt_options>...]\n\n\
                 For more information, try '--help'."
            );
            return USAGE;
        }
    };

    let verbosity = match (opts.verbose, opts.quiet) {
        (false, false) => Verbosity::Normal,
        (false, true) => Verbosity::Quiet,
        (true, false) => Verbosity::Verbose,
        (true, true) => {
            print_usage_to_stderr("quiet mode and verbose mode are not compatible");
            return FAILURE;
        }
    };

    if opts.version {
        return crate::cli::main(vec![String::from("--version")], alloc);
    }
    let separator = opts.rustfmt_options.iter().position(|s| s == "--")
        .unwrap_or(opts.rustfmt_options.len());
    let strategy = CargoFmtStrategy::from_opts(&opts);
    let mut rustfmt_args = opts.rustfmt_options;
    // Inject options before rustfmt's own --. After it, even --check is a filename.
    let positional = rustfmt_args.split_off(separator);
    if opts.check {
        let check_flag = "--check";
        if !rustfmt_args.iter().any(|o| o == check_flag) {
            rustfmt_args.push(check_flag.to_owned());
        }
    }
    if let Some(message_format) = opts.message_format {
        if let Err(msg) = convert_message_format_to_rustfmt_args(&message_format, &mut rustfmt_args)
        {
            print_usage_to_stderr(&msg);
            return FAILURE;
        }
    }

    let direct = rustfmt_args.iter().any(|s| {
        ["--print-config", "-h", "--help", "-V", "--version"].contains(&s.as_str())
            || s.starts_with("--help=")
            || s.starts_with("--print-config=")
    });
    rustfmt_args.extend(positional);
    if direct {
        return crate::cli::grouped(
            rustfmt_args, crate::cli::Sources::Direct, verbosity == Verbosity::Quiet, alloc,
        );
    }
    if opts.manifest_path.as_ref().is_some_and(|path| !Path::new(path).ends_with("Cargo.toml")) {
        print_usage_to_stderr("the manifest-path must be a path to a Cargo.toml file");
        return FAILURE;
    }
    let manifest = opts.manifest_path.as_deref().map(Path::new);
    match get_targets(&strategy, manifest, alloc) {
        Ok(targets) => run_rustfmt(targets, rustfmt_args, verbosity, alloc),
        Err(error) => {
            print_usage_to_stderr(&error.to_string());
            FAILURE
        }
    }
}

fn convert_message_format_to_rustfmt_args(
    message_format: &str,
    rustfmt_args: &mut Vec<String>,
) -> Result<(), String> {
    let mut contains_emit_mode = false;
    let mut contains_check = false;
    let mut contains_list_files = false;
    for arg in rustfmt_args.iter() {
        if arg.starts_with("--emit") {
            contains_emit_mode = true;
        }
        if arg == "--check" {
            contains_check = true;
        }
        if arg == "-l" || arg == "--files-with-diff" {
            contains_list_files = true;
        }
    }
    match message_format {
        "short" => {
            if !contains_list_files {
                rustfmt_args.push(String::from("-l"));
            }
            Ok(())
        }
        "json" => {
            if !is_nightly() {
                return Err(String::from(
                    "--message-format json is only supported in nightly builds",
                ));
            }
            if contains_emit_mode {
                return Err(String::from(
                    "cannot include --emit arg when --message-format is set to json",
                ));
            }
            if contains_check {
                return Err(String::from(
                    "cannot include --check arg when --message-format is set to json",
                ));
            }
            rustfmt_args.push(String::from("--emit"));
            rustfmt_args.push(String::from("json"));
            Ok(())
        }
        "human" => Ok(()),
        _ => Err(format!(
            "invalid --message-format value: {message_format}. Allowed values are: \
                {MESSAGE_FORMATS}"
        )),
    }
}

fn print_usage_to_stderr(reason: &str) {
    eprintln!("{reason}");
    eprintln!("{}", help());
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verbosity {
    Verbose,
    Normal,
    Quiet,
}

/// Target uses a `path` field for equality and hashing.
#[derive(Debug)]
pub struct Target {
    /// A path to the main source file of the target.
    path: PathBuf,
    /// A kind of target (`lib`, `proc-macro`, `bin`, `test`, ...: [`crate::workspace`]).
    kind: &'static str,
    /// Rust edition for this target: its package's.
    edition: Edition,
}

/// The targets of `package`, their paths canonical.
fn add_targets(package: &Package, targets: &mut BTreeSet<Target>) -> io::Result<()> {
    for (path, kind) in &package.targets {
        let path = canonical_input(path)?;
        targets.insert(Target { path, kind: *kind, edition: package.edition });
    }
    Ok(())
}

fn canonical_input(path: &Path) -> io::Result<PathBuf> {
    path.canonicalize().map_err(|e| io::Error::new(e.kind(), format!("{}: {e}", path.display())))
}

impl PartialEq for Target {
    fn eq(&self, other: &Target) -> bool {
        self.path == other.path
    }
}

impl PartialOrd for Target {
    fn partial_cmp(&self, other: &Target) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Target {
    fn cmp(&self, other: &Target) -> Ordering {
        self.path.cmp(&other.path)
    }
}

impl Eq for Target {}

impl Hash for Target {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.path.hash(state);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum CargoFmtStrategy {
    /// Format every packages and dependencies.
    All,
    /// Format packages that are specified by the command line argument.
    Some(Vec<String>),
    /// Format the root packages only.
    Root,
}

impl CargoFmtStrategy {
    pub fn from_opts(opts: &Opts) -> CargoFmtStrategy {
        match (opts.format_all, opts.packages.is_empty()) {
            (false, true) => CargoFmtStrategy::Root,
            (true, _) => CargoFmtStrategy::All,
            (false, false) => CargoFmtStrategy::Some(opts.packages.clone()),
        }
    }
}

/// Based on the specified `CargoFmtStrategy`, returns a set of main source files.
fn get_targets(
    strategy: &CargoFmtStrategy,
    manifest_path: Option<&Path>,
    alloc: Alloc<'_>,
) -> Result<BTreeSet<Target>, io::Error> {
    let mut targets = BTreeSet::new();
    let manifest = match manifest_path {
        Some(path) => path.to_owned(),
        None => {
            let dir = env::current_dir()?;
            workspace::nearest_manifest(&dir).map_err(io::Error::other)?.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::NotFound,
                    format!("no Cargo.toml in {} or any directory above it", dir.display()),
                )
            })?
        }
    };
    let manifest = canonical_input(&manifest)?;

    match *strategy {
        CargoFmtStrategy::Root => get_targets_root_only(&manifest, &mut targets, alloc)?,
        CargoFmtStrategy::All => {
            get_all_targets(manifest, &mut targets, alloc)?
        }
        CargoFmtStrategy::Some(ref hitlist) => {
            get_targets_with_hitlist(&manifest, hitlist, &mut targets, alloc)?
        }
    }

    if targets.is_empty() {
        Err(io::Error::other("Failed to find targets".to_owned()))
    } else {
        Ok(targets)
    }
}

fn get_targets_root_only(
    manifest: &Path,
    targets: &mut BTreeSet<Target>,
    alloc: Alloc<'_>,
) -> Result<(), io::Error> {
    let (root, packages) = workspace::read(manifest, alloc).map_err(io::Error::other)?;
    let in_workspace_root = canonical_input(&root.join("Cargo.toml"))? == manifest;

    for package in &packages {
        if in_workspace_root || canonical_input(&package.manifest_path)? == manifest {
            add_targets(package, targets)?;
        }
    }

    Ok(())
}

fn get_all_targets(
    manifest: PathBuf,
    targets: &mut BTreeSet<Target>,
    alloc: Alloc<'_>,
) -> Result<(), io::Error> {
    // Names are local aliases. Canonical manifests identify dependencies across
    // workspaces, including cycles through symlinks. Process each workspace once.
    let mut visited = HashSet::new();
    let mut pending = vec![manifest];
    while let Some(manifest) = pending.pop() {
        if !visited.insert(manifest.clone()) {
            continue;
        }
        let (root, packages) = workspace::read(&manifest, alloc).map_err(io::Error::other)?;
        visited.insert(canonical_input(&root.join("Cargo.toml"))?);
        for package in &packages {
            visited.insert(canonical_input(&package.manifest_path)?);
            add_targets(package, targets)?;
        }
        for package in &packages {
            for path in &package.path_dependencies {
                let dependency = canonical_input(&path.join("Cargo.toml"))?;
                if !visited.contains(&dependency) {
                    pending.push(dependency);
                }
            }
        }
    }

    Ok(())
}

fn get_targets_with_hitlist(
    manifest: &Path,
    hitlist: &[String],
    targets: &mut BTreeSet<Target>,
    alloc: Alloc<'_>,
) -> Result<(), io::Error> {
    let (_, packages) = workspace::read(manifest, alloc).map_err(io::Error::other)?;
    let mut workspace_hitlist: BTreeSet<&str> = hitlist.iter().map(|s| s.as_str()).collect();

    for package in &packages {
        if workspace_hitlist.remove(package.name.as_str()) {
            add_targets(package, targets)?;
        }
    }

    if let Some(package) = workspace_hitlist.first() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("package `{package}` is not a member of the workspace"),
        ));
    }
    Ok(())
}

fn run_rustfmt(
    targets: BTreeSet<Target>,
    fmt_args: Vec<String>,
    verbosity: Verbosity,
    alloc: Alloc<'_>,
) -> i32 {
    let mut groups = BTreeMap::new();
    for target in targets {
        if verbosity == Verbosity::Verbose {
            eprintln!("[{} ({})] {:?}", target.kind, target.edition, target.path);
        }
        let path = match target.path.into_os_string().into_string() {
            Ok(path) => path,
            Err(path) => {
                eprintln!("error: target path is not UTF-8: {path:?}");
                return FAILURE;
            }
        };
        groups.entry(Some(target.edition)).or_insert_with(Vec::new).push(path);
    }
    crate::cli::grouped(
        fmt_args, crate::cli::Sources::Workspace(groups), verbosity == Verbosity::Quiet, alloc,
    )
}
