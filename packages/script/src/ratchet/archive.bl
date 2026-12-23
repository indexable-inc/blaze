//! Materialize a base commit in a temporary directory from a Git tar archive.

use std::path::{Path, PathBuf};

use super::{APPS_MANIFEST, BaseError, commit_id};
use crate::git;

/// The base's tree as files, for a ratchet to count it: `crates/`, the root manifest and
/// `tools/` of the commit, from `git archive`, in a temporary directory removed when this is.
pub struct BaseTree {
    pub(super) dir: PathBuf,
}

impl Drop for BaseTree {
    fn drop(&mut self) {
        if let Err(e) = std::fs::remove_dir_all(&self.dir) {
            if e.kind() != std::io::ErrorKind::NotFound {
                eprintln!("ratchet: cannot remove {}: {e}", self.dir.display());
            }
        }
    }
}

impl BaseTree {
    pub(super) fn new() -> std::io::Result<Self> {
        let parent = std::fs::canonicalize(blaze_core::temp::base())?;
        let dir = parent.join(crate::engine::unique("blaze-ratchet-base-"));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        // Only successful, exclusive creation grants permission to remove the directory.
        builder.create(&dir)?;
        Ok(Self { dir })
    }

    /// The base's checkout root.
    pub fn root(&self) -> PathBuf {
        self.dir.join("tree")
    }
}

/// [`BaseTree`] of the commit `base` of the checkout at `root`.
pub fn base_tree(root: &Path, base: &str) -> Result<BaseTree, BaseError> {
    let failed = |what: &'static str| move |why: String| BaseError::Git { base: base.to_owned(), what, why };
    let tree = BaseTree::new().map_err(|e| failed("make a directory for its tree")(e.to_string()))?;
    let tar = tree.dir.join("base.tar");
    let tar_arg = tar.to_str().ok_or_else(|| failed("archive its tree")("non-UTF-8 archive path".to_owned()))?;
    let id = commit_id(root, base)?;
    let has_apps = !git(root, &["ls-tree", "--name-only", &id, "--", APPS_MANIFEST])
        .map_err(failed("list its tree"))?
        .trim()
        .is_empty();
    let with_apps = ["archive", "--format=tar", "-o", tar_arg, id.as_str(), "--", "Cargo.toml", APPS_MANIFEST, "crates", "tools"];
    let without_apps = ["archive", "--format=tar", "-o", tar_arg, id.as_str(), "--", "Cargo.toml", "crates", "tools"];
    let args: &[&str] = if has_apps { &with_apps } else { &without_apps };
    git(root, args).map_err(failed("archive its tree"))?;
    untar(&tar, &tree.root()).map_err(|why| BaseError::Archive { base: base.to_owned(), why })?;
    Ok(tree)
}

/// Writes the regular files and directories of the tar archive `tar` (as `git archive` writes
/// one: ustar headers, pax `path` records for long names) under `into`; links are not written,
/// and a path that leaves `into` is refused. `Err` says what could not be read or written.
pub(super) fn untar(tar: &Path, into: &Path) -> Result<(), String> {
    use std::io::Read;
    let file = std::fs::File::open(tar).map_err(|e| format!("{}: {e}", tar.display()))?;
    let mut reader = std::io::BufReader::new(file);
    let mut header = [0u8; 512];
    // The path a pax header gave the entry after it.
    let mut long: Option<String> = None;
    // Bounded: each turn reads at least a header's 512 bytes of a file of finite length.
    loop {
        reader.read_exact(&mut header).map_err(|e| format!("{}: a header: {e}", tar.display()))?;
        if header.iter().all(|b| *b == 0) {
            return Ok(());
        }
        let field = |from: usize, len: usize| -> Result<String, String> {
            let raw = &header[from..from + len];
            let end = raw.iter().position(|b| *b == 0).unwrap_or(len);
            std::str::from_utf8(&raw[..end]).map(str::to_owned).map_err(|e| format!("tar field at {from}: {e}"))
        };
        let name = field(0, 100)?;
        let size = u64::from_str_radix(field(124, 12)?.trim(), 8).map_err(|err| format!("{name:?}: its size is not octal: {err}"))?;
        let kind = header[156];
        let mut payload = (&mut reader).take(size);
        let mut data = Vec::new();
        let mut file = None;
        if matches!(kind, b'0' | 0 | b'5') {
            let path = match long.take() {
                Some(path) => path,
                None if &header[257..262] == b"ustar" && header[345] != 0 => format!("{}/{name}", field(345, 155)?),
                None => name.clone(),
            };
            let parts: Vec<&str> = path.split('/').filter(|it| !it.is_empty() && *it != ".").collect();
            if path.starts_with('/') || parts.is_empty() || parts.iter().any(|part| {
                !matches!(Path::new(part).components().next(), Some(std::path::Component::Normal(name)) if name == std::ffi::OsStr::new(part))
            }) {
                return Err(format!("{path:?} leaves the directory it is written into"));
            }
            let full = parts.iter().fold(into.to_path_buf(), |at, part| at.join(part));
            if kind == b'5' {
                std::fs::create_dir_all(&full).map_err(|e| format!("{}: {e}", full.display()))?;
            } else {
                let made = full.parent().map_or(Ok(()), std::fs::create_dir_all)
                    .and_then(|()| std::fs::OpenOptions::new().write(true).create_new(true).open(&full));
                file = Some(made.map_err(|e| format!("{}: {e}", full.display()))?);
            }
        } else if !matches!(kind, b'x' | b'g') {
            // A link consumes its own pax header just like a file.
            long = None;
        }
        let copied = match file {
            Some(mut out) => std::io::copy(&mut payload, &mut out),
            None if kind == b'x' => std::io::copy(&mut payload, &mut data),
            None => std::io::copy(&mut payload, &mut std::io::sink()),
        }.map_err(|e| format!("{name:?}: {e}"))?;
        if copied != size {
            return Err(format!("{name:?}: expected {size} bytes, read {copied}"));
        }
        let pad = usize::try_from((512 - size % 512) % 512).map_err(|e| e.to_string())?;
        reader.read_exact(&mut header[..pad]).map_err(|e| format!("{name:?}: its padding: {e}"))?;
        if kind == b'x' {
            long = pax_path(&data).map_err(|why| format!("{name:?}: {why}"))?;
        }
    }
}

/// The `path` of a pax extended header's records (`<len> <key>=<value>\n` each), if it has one.
fn pax_path(data: &[u8]) -> Result<Option<String>, String> {
    let mut at = 0;
    let mut out = None;
    // Bounded: every turn moves `at` forward by a record's length, at least 1.
    while at < data.len() {
        let space = data[at..].iter().position(|b| *b == b' ').ok_or("a pax record with no length")?;
        let len: usize = std::str::from_utf8(&data[at..at + space]).ok().and_then(|it| it.parse().ok()).ok_or("a pax record's length")?;
        if len <= space || len > data.len() - at {
            return Err("a pax record's length runs past its header".to_owned());
        }
        let record = &data[at + space + 1..at + len];
        let record = record.strip_suffix(b"\n").unwrap_or(record);
        if let Some(value) = record.strip_prefix(b"path=") {
            out = Some(std::str::from_utf8(value).map_err(|e| format!("pax path: {e}"))?.to_owned());
        }
        at += len;
    }
    Ok(out)
}
