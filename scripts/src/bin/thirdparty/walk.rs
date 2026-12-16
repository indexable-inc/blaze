use std::path::{Path, PathBuf};
use blaze_script::fail;
use super::SCRIPT;

/// Regular Rust sources under crates, sorted by path components. Never follow
/// links, even at the initial directory or the final file.
pub(super) fn rust_files(root: &Path, skip_dir: impl Fn(&str) -> bool) -> Vec<Vec<String>> {
    let top = root.join("crates");
    let meta = std::fs::symlink_metadata(&top)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", top.display())));
    if !meta.is_dir() {
        fail(SCRIPT, &format!("{}: expected a directory, not a link or file", top.display()));
    }
    let mut out = Vec::new();
    let mut todo = vec![vec!["crates".to_owned()]];
    // Bounded: each directory is listed once, and links to directories are not followed.
    while let Some(dir) = todo.pop() {
        let full: PathBuf = dir.iter().fold(root.to_path_buf(), |path, part| path.join(part));
        let unreadable = |e: std::io::Error| -> ! { fail(SCRIPT, &format!("{}: {e}", full.display())) };
        let listed = std::fs::read_dir(&full).unwrap_or_else(|e| unreadable(e));
        for entry in listed {
            let entry = entry.unwrap_or_else(|e| unreadable(e));
            let name = entry.file_name().into_string().unwrap_or_else(|bad| fail(SCRIPT, &format!("{}: non-UTF-8 name {bad:?}", full.display())));
            let kind = entry.file_type().unwrap_or_else(|e| {
                fail(SCRIPT, &format!("{}: {e}", entry.path().display()))
            });
            if kind.is_dir() {
                if name == "target" || skip_dir(&name) {
                    continue;
                }
            } else if !kind.is_file() || !name.ends_with(".rs") {
                continue;
            }
            let mut parts = dir.clone();
            parts.push(name);
            if kind.is_dir() {
                todo.push(parts);
            } else {
                out.push(parts);
            }
        }
    }
    out.sort();
    out
}
