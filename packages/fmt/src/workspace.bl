//! The workspace `blaze fmt` formats, read by `blaze_manifest::layout`'s sans-IO reader driven
//! over the file system here, anchored at the volume root: the members, their targets' root files and
//! editions, and their path dependencies, which cargo-fmt reads from `cargo metadata --no-deps`.
//!
//! Two differences from cargo's reading, both of what the layout reader does not read:
//! - a per-target `edition` key (`[lib] edition = ..`, rare) is not read: every target takes its
//!   package's edition;
//! - a target's kind is `lib`, `proc-macro`, `bin`, `test`, `example`, `bench` or
//!   `custom-build`: a library's crate types are not read (the kind is only printed, by `-v`).

use core::fmt;
use std::io;
use std::path::{Path, PathBuf};

use blaze_manifest::layout::{Entry, ExtraKind, Layout, LayoutError, Need, Pass, Source, Units};
use blaze_own::Alloc;

/// A member package, as cargo-fmt reads one from `cargo metadata --no-deps`.
pub struct Package {
    pub name: String,
    /// Its directory.
    pub dir: PathBuf,
    pub manifest_path: PathBuf,
    /// The package's edition, which each of its targets is formatted with.
    pub edition: edition::Edition,
    /// Each target's root file and kind.
    pub targets: Vec<(PathBuf, &'static str)>,
    /// Directories of path dependencies outside this workspace.
    pub path_dependencies: Vec<PathBuf>,
}

/// Why no workspace was read; each names the place.
#[derive(Debug)]
pub enum WorkspaceError {
    Io { path: PathBuf, error: io::Error },
    /// A directory entry whose name is no UTF-8, which the layout reader cannot be told of.
    NotUtf8 { dir: PathBuf },
    /// The layout reader's refusal, rendered here (its error borrows the allocator).
    Layout { manifest: PathBuf, message: String },
    /// More passes than any real workspace's search takes: the reader kept asking.
    Passes { manifest: PathBuf, passes: usize },
}

impl fmt::Display for WorkspaceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WorkspaceError::Io { path, error } => write!(f, "{}: {error}", path.display()),
            WorkspaceError::NotUtf8 { dir } => {
                write!(f, "{}: an entry's name is not UTF-8", dir.display())
            }
            WorkspaceError::Layout { manifest, message } => {
                write!(f, "reading the workspace of {}: {message}", manifest.display())
            }
            WorkspaceError::Passes { manifest, passes } => write!(
                f,
                "reading the workspace of {}: still asking for files after {passes} passes",
                manifest.display()
            ),
        }
    }
}

impl core::error::Error for WorkspaceError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            WorkspaceError::Io { error, .. } => Some(error),
            WorkspaceError::NotUtf8 { .. }
            | WorkspaceError::Layout { .. }
            | WorkspaceError::Passes { .. } => None,
        }
    }
}

/// The bound on the reader's passes: each is one level of the search (the root above, member
/// globs, path dependencies, target directories), far fewer than this in any workspace.
const PASSES: usize = 64;

/// The nearest `Cargo.toml` in `dir` or a directory above it, as cargo finds the manifest when
/// none is named.
pub fn nearest_manifest(dir: &Path) -> Result<Option<PathBuf>, WorkspaceError> {
    for parent in dir.ancestors() {
        let path = parent.join("Cargo.toml");
        match std::fs::metadata(&path) {
            Ok(meta) if meta.is_file() => return Ok(Some(path)),
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(WorkspaceError::Io { path, error }),
        }
    }
    Ok(None)
}

fn io_at(path: &Path) -> impl FnOnce(io::Error) -> WorkspaceError + '_ {
    move |error| WorkspaceError::Io { path: path.to_owned(), error }
}

/// The workspace root's directory and its members, for the package whose manifest is
/// `manifest`.
pub fn read(manifest: &Path, alloc: Alloc<'_>) -> Result<(PathBuf, Vec<Package>), WorkspaceError> {
    let manifest = manifest.canonicalize().map_err(io_at(manifest))?;
    // Layout walks slash-separated paths. Keep the Windows drive or UNC prefix
    // in the filesystem anchor so parent searches stay on the same volume.
    let anchor = manifest.ancestors().last().unwrap_or(&manifest);
    let dir = manifest.parent().unwrap_or(anchor);
    let relative = dir.strip_prefix(anchor).map_err(|error| WorkspaceError::Layout {
        manifest: manifest.clone(),
        message: error.to_string(),
    })?;
    let Some(start) = relative.to_str() else {
        return Err(WorkspaceError::NotUtf8 { dir: dir.to_owned() });
    };
    #[cfg(windows)]
    let normalized = start.replace('\\', "/");
    #[cfg(windows)]
    let start = normalized.as_str();
    let refused =
        |e: LayoutError<'_>| WorkspaceError::Layout { manifest: manifest.clone(), message: e.to_string() };
    let mut layout = Layout::new(start, alloc).map_err(refused)?.with_test_targets();
    for _ in 0..PASSES {
        let needs = match layout.pass().map_err(refused)? {
            Pass::Done(units) => return packages(anchor, &units).map_err(|message| {
                WorkspaceError::Layout { manifest: manifest.clone(), message }
            }),
            Pass::Need(needs) => needs,
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let file = anchor.join(path.as_str());
                    let text = match std::fs::read_to_string(&file) {
                        Ok(text) => Some(text),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                        Err(error) => return Err(WorkspaceError::Io { path: file, error }),
                    };
                    layout.manifest(path.as_str(), text.as_deref()).map_err(refused)?;
                }
                Need::Listing(dir) => {
                    let at = anchor.join(dir.as_str());
                    let listed = match std::fs::read_dir(&at) {
                        Ok(listed) => {
                            let mut names = Vec::new(); // alloc: the directory's entries, for this answer
                            for entry in listed {
                                let entry = entry.map_err(io_at(&at))?;
                                let is_dir = entry.file_type().map_err(io_at(&at))?.is_dir();
                                let Ok(name) = entry.file_name().into_string() else {
                                    return Err(WorkspaceError::NotUtf8 { dir: at });
                                };
                                names.push((name, is_dir));
                            }
                            Some(names)
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                        Err(error) => return Err(WorkspaceError::Io { path: at, error }),
                    };
                    let entries: Option<Vec<Entry<'_>>> = listed.as_ref().map(|names| {
                        names.iter().map(|(name, is_dir)| Entry { name, is_dir: *is_dir }).collect()
                    });
                    layout.listing(dir.as_str(), entries.as_deref());
                }
            }
        }
    }
    Err(WorkspaceError::Passes { manifest, passes: PASSES })
}

/// The root's directory and the members, their paths absolute under `anchor`.
fn packages(anchor: &Path, units: &Units<'_>) -> Result<(PathBuf, Vec<Package>), String> {
    let manifest_of = |id: blaze_manifest::layout::ManifestId| {
        let index = usize::try_from(id.0)
            .map_err(|err| format!("workspace manifest index {}: {err}", id.0))?;
        units.manifests.get(index)
            .map(|path| anchor.join(path.as_str()))
            .ok_or_else(|| format!("missing manifest for workspace index {}", id.0))
    };
    let root_manifest = manifest_of(units.root)?;
    let root = root_manifest.parent().unwrap_or(anchor).to_owned();
    let members = units.members.iter().map(|m| {
        let mut targets = Vec::new(); // alloc: the member's targets, kept for the run
        if let Some(lib) = &m.lib {
            targets.push((anchor.join(lib.root.as_str()), if lib.proc_macro { "proc-macro" } else { "lib" }));
        }
        for bin in m.bins.iter() {
            targets.push((anchor.join(bin.root.as_str()), "bin"));
        }
        for extra in m.extras.iter() {
            let kind = match extra.kind {
                ExtraKind::Test => "test",
                ExtraKind::Example => "example",
                ExtraKind::Bench => "bench",
            };
            targets.push((anchor.join(extra.root.as_str()), kind));
        }
        if let Some(build) = &m.build {
            targets.push((anchor.join(build.root.as_str()), "custom-build"));
        }
        let path_dependencies = m
            .dependencies
            .iter()
            .filter_map(|d| {
                let dir = match &d.source {
                    Source::Path(dir) => anchor.join(dir.as_str()),
                    // Read under `/`, only an absolute path leaves the anchor.
                    Source::Outside(path) => PathBuf::from(path.as_str()),
                    Source::Member(_) | Source::Registry { .. } | Source::Git { .. } => return None,
                };
                Some(dir)
            })
            .collect(); // alloc: the member's path dependencies, kept for the run
        Ok(Package {
            name: m.name.as_str().to_owned(),
            dir: anchor.join(m.dir.as_str()),
            manifest_path: manifest_of(m.manifest)?,
            edition: m.edition.syntax,
            targets,
            path_dependencies,
        })
    });
    Ok((root, members.collect::<Result<Vec<_>, String>>()?)) // alloc: the workspace's members
}
