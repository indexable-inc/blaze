//! Resolve a checkout and pin its optional comparison commit before reading any tables.
use std::path::{Path, PathBuf};

use blaze_script::{fail, run};

/// Keep Git paths and blobs exact. Lossy decoding can turn distinct file names
/// into the same path or silently change a ratchet row.
pub(super) fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let mut argv = vec!["git"];
    argv.extend_from_slice(args);
    let ran = run(&argv, root)?;
    if ran.status != 0 {
        return Err(format!("`git {}` in {} exited {}: {}", args.join(" "), root.display(), ran.status, ran.err().trim()));
    }
    String::from_utf8(ran.stdout).map_err(|e| format!("`git {}` in {} returned non-UTF-8 output: {e}", args.join(" "), root.display()))
}

pub(super) fn resolve(script: &str, root: &str, base: Option<&str>) -> (PathBuf, Option<String>) {
    let root = std::fs::canonicalize(root).unwrap_or_else(|e| fail(script, &format!("{root}: {e}")));
    if !root.is_dir() {
        fail(script, &format!("{} is not a directory", root.display()));
    }
    let base = base.map(|name| {
        if name.trim().is_empty() || name.starts_with('-') {
            fail(script, &format!("invalid comparison base {name:?}"));
        }
        let spec = format!("{name}^{{commit}}");
        let output = git(&root, &["rev-parse", "--verify", "--end-of-options", &spec])
            .unwrap_or_else(|e| fail(script, &format!("cannot resolve base {name:?}: {e}")));
        let id = output.trim();
        if !matches!(id.len(), 40 | 64) || !id.bytes().all(|b| b.is_ascii_hexdigit()) {
            fail(script, &format!("unexpected commit id for {name:?}: {output:?}"));
        }
        id.to_owned()
    });
    (root, base)
}
