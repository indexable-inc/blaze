use std::path::{Path, PathBuf};
use blaze_script::fail;
use super::SCRIPT;

/// `(root / "crates").rglob("*.rs")`, sorted as Python sorts paths (part by part), each as its
/// parts from the root. Directories that are links are not entered, as rglob does not.
pub(super) fn rust_files(root: &Path) -> Vec<Vec<String>> {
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
            if name == "target" {
                continue;
            }
            let mut parts = dir.clone();
            parts.push(name.clone());
            let is_dir = entry.file_type().unwrap_or_else(|e| unreadable(e)).is_dir();
            if !is_dir && name.ends_with(".rs") {
                out.push(parts.clone());
            }
            if is_dir {
                todo.push(parts);
            }
        }
    }
    out.sort();
    out
}
