//! `blaze fmt`: blaze's formatter, run in this process; no rustfmt or cargo-fmt is started.
//!
//! - Given `.rs` files before any `--` it is rustfmt over them ([`crate::cli::main`]): `blaze
//!   fmt [--check] src/main.rs`. Each file is formatted with the edition of the package of the
//!   workspace it belongs to (each target takes its package's: [`crate::workspace`]), unless
//!   `--edition` is passed. A file in no package gets rustfmt's own rule: rustfmt.toml's
//!   `edition`, else 2015.
//! - Otherwise it is cargo-fmt over the workspace's targets ([`crate::cargo_fmt::main`]): the
//!   current package, or the whole workspace at its root, `-p NAME`, `--all` (with local path
//!   dependencies), `--check` (exit 1 with the diff), `--manifest-path`, `-v`/`-q`, and
//!   rustfmt's own options and files after `--`.
//!
//! Either way the nearest rustfmt.toml or .rustfmt.toml is read for each file; an option in it
//! that blaze fmt does not run is an error naming the option and the file
//! (`Config::from_toml_for_style_edition`), never ignored.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use blaze_own::Alloc;
use edition::Edition;

use crate::FmtError;
use crate::workspace;

/// Runs `blaze fmt` with `args`, the words after `fmt`, and returns its exit code. Workspaces
/// are read, and each run takes its allocator, in `alloc`: the caller's, from its entry.
pub fn main(args: Vec<String>, alloc: Alloc<'_>) -> i32 {
    if !names_files(&args) {
        return crate::cargo_fmt::main(args, alloc);
    }
    if picks_edition(&args) {
        return crate::cli::main(args, alloc);
    }
    let groups = match by_edition(&args, alloc) {
        Ok(groups) => groups,
        Err(EditionError::Input { path, error }) => {
            eprintln!("error: blaze fmt: resolving {}: {error}", path.display());
            return 1;
        }
        Err(EditionError::Workspace(error)) => {
            eprintln!("error: blaze fmt: {error:#}");
            return 1;
        }
    };
    // The options, then each edition's files: one rustfmt run per edition, as
    // cargo-fmt runs one per edition of the targets. The first failing run's code is the exit
    // code, and every run happens.
    let (before, after) = split_args(&args);
    let rest: Vec<&str> = before // alloc: the command line without its files
        .iter()
        .filter(|word| !is_file(word))
        .map(String::as_str)
        .collect();
    let mut code = 0;
    for (edition, files) in groups {
        // alloc: one command line per edition
        let mut words: Vec<String> = rest.iter().map(|&it| it.to_owned()).collect();
        if let Some(edition) = edition {
            words.extend(["--edition".to_owned(), edition.number().to_string()]);
        }
        // Keep leading dashes in positional filenames out of getopts' option parser.
        if !after.is_empty() {
            words.push("--".to_owned());
        }
        words.extend(files);
        let status = crate::cli::main(words, alloc);
        if code == 0 {
            code = status;
        }
    }
    code
}

/// Whether `args` name source files before `--`. cargo-fmt takes no positional argument, and
/// none of its values (a package, a manifest, a message format) ends in `.rs`.
fn names_files(args: &[String]) -> bool {
    split_args(args).0.iter().any(|word| is_file(word))
}

/// In file mode every word after `--` is also a positional file, grouped once.
fn files_of(args: &[String]) -> impl Iterator<Item = &str> {
    let (before, after) = split_args(args);
    before.iter().filter(|word| is_file(word)).chain(after.iter().skip(1)).map(String::as_str)
}

/// Keep the separator at the start of the second slice when present.
fn split_args(args: &[String]) -> (&[String], &[String]) {
    args.split_at(args.iter().position(|word| word == "--").unwrap_or(args.len()))
}

fn is_file(word: &str) -> bool {
    !word.starts_with('-') && word.ends_with(".rs")
}

/// Whether the command line says the edition itself, or prints instead of formatting: then
/// rustfmt reads it as it is.
fn picks_edition(args: &[String]) -> bool {
    split_args(args).0.iter().any(|it| {
        it == "--edition"
            || it.starts_with("--edition=")
            || it == "--print-config"
            || it.starts_with("--print-config=")
    })
}

enum EditionError {
    Input { path: PathBuf, error: std::io::Error },
    Workspace(FmtError),
}

/// The files `args` name, grouped by the edition of the package each belongs to
/// (`None`: in no package), in a fixed order.
fn by_edition(
    args: &[String],
    alloc: Alloc<'_>,
) -> Result<BTreeMap<Option<Edition>, Vec<String>>, EditionError> {
    let mut packages = Packages::default();
    let mut groups: BTreeMap<Option<Edition>, Vec<String>> = BTreeMap::new();
    for file in files_of(args) {
        let edition = packages.edition_of(Path::new(file), alloc)?;
        groups.entry(edition).or_default().push(file.to_owned()); // alloc: the file's name
    }
    Ok(groups)
}

/// The workspaces read so far, by their root, each with its members' editions.
#[derive(Default)]
struct Packages {
    /// The root of the workspace each manifest found so far is in.
    roots: HashMap<PathBuf, PathBuf>,
    read: HashMap<PathBuf, Members>,
}

#[derive(Default)]
struct Members {
    dirs: HashMap<PathBuf, Edition>,
    targets: HashMap<PathBuf, Edition>,
}

impl Members {
    fn add_target(&mut self, path: PathBuf, edition: Edition) {
        self.targets.entry(path).or_insert(edition);
    }

    fn owner_edition(&self, file: &Path) -> Option<Edition> {
        self.targets
            .get(file)
            .or_else(|| file.ancestors().find_map(|dir| self.dirs.get(dir)))
            .copied()
    }
}

impl Packages {
    /// The edition `file` is formatted with: its package's, the package being the member one of
    /// whose targets it is the source of, else the member whose directory holds it most closely
    /// (a target takes its package's edition: [`crate::workspace`]); `None` when it is in no
    /// package, or does not exist (rustfmt then says so, as for any file it can't open).
    fn edition_of(&mut self, file: &Path, alloc: Alloc<'_>) -> Result<Option<Edition>, EditionError> {
        let file = match file.canonicalize() {
            Ok(path) => path,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(EditionError::Input { path: file.to_owned(), error }),
        };
        let Some(manifest) = file.parent().and_then(workspace::nearest_manifest) else {
            return Ok(None);
        };
        let members = self.members(&manifest, alloc).map_err(EditionError::Workspace)?;
        Ok(members.owner_edition(&file))
    }

    /// The members of the workspace `manifest` is in, each workspace read once, in `alloc`.
    fn members(&mut self, manifest: &Path, alloc: Alloc<'_>) -> Result<&Members, FmtError> {
        if let Some(root) = self.roots.get(manifest) {
            return Ok(&self.read[root]);
        }
        let workspace_error = |error| FmtError::Workspace {
            manifest: manifest.to_owned(),
            error,
        };
        let (root, packages) = workspace::read(manifest, alloc).map_err(workspace_error)?;
        let mut members = Members::default();
        let io_at = |path: PathBuf, error| workspace_error(workspace::WorkspaceError::Io { path, error });
        for package in packages {
            let dir = package.dir.canonicalize().map_err(|error| io_at(package.dir, error))?;
            // Preserve the original scan's last deepest directory and first exact target.
            members.dirs.insert(dir, package.edition);
            for (src, _) in package.targets {
                match src.canonicalize() {
                    Ok(path) => members.add_target(path, package.edition),
                    // A missing target cannot match a canonical input file.
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                    Err(error) => return Err(io_at(src, error)),
                }
            }
        }
        self.roots.insert(manifest.to_owned(), root.clone());
        self.roots.insert(root.join("Cargo.toml"), root.clone());
        for dir in members.dirs.keys() {
            self.roots.entry(dir.join("Cargo.toml")).or_insert_with(|| root.clone());
        }
        Ok(self.read.entry(root).or_insert(members))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(text: &str) -> Vec<String> {
        text.split_whitespace().map(str::to_owned).collect()
    }

    #[test]
    fn first_exact_target_wins_over_deepest_directory() {
        let mut members = Members::default();
        members.dirs.insert(PathBuf::from("outer"), Edition::Edition2018);
        members.dirs.insert(PathBuf::from("outer/inner"), Edition::Edition2021);
        let shared = Path::new("outer/inner/src/lib.rs");
        members.add_target(shared.to_owned(), Edition::Edition2018);
        members.add_target(shared.to_owned(), Edition::Edition2021);
        assert_eq!(members.owner_edition(shared), Some(Edition::Edition2018));
        assert_eq!(members.owner_edition(Path::new("outer/inner/src/mod.rs")), Some(Edition::Edition2021));
        assert_eq!(members.owner_edition(Path::new("other/lib.rs")), None);
    }

    #[test]
    fn files_are_rustfmt_and_the_rest_cargo_fmt() {
        assert!(names_files(&words("src/main.rs")));
        assert!(names_files(&words("--check --edition 2021 a.rs b.rs")));
        assert!(!names_files(&words("--check -p ripgrep")));
        assert!(!names_files(&words("--all -- --config max_width=60 x.rs")));
        assert!(!names_files(&words("--manifest-path a/Cargo.toml")));
        assert!(!names_files(&[]));
        let line = words("--check a.rs --config x=1 b.rs -- c.rs -d.rs");
        let named: Vec<&str> = files_of(&line).collect();
        assert_eq!(named, ["a.rs", "b.rs", "c.rs", "-d.rs"]);
    }

    #[test]
    fn an_edition_on_the_command_line_wins() {
        assert!(picks_edition(&words("--edition 2018 a.rs")));
        assert!(picks_edition(&words("--edition=2018 a.rs")));
        assert!(!picks_edition(&words("--check a.rs")));
        assert!(!picks_edition(&words("a.rs -- --edition=2018 --print-config")));
    }
}
