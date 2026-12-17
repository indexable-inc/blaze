//! Deterministic Rust inputs for corpus minimization, Smith and superopt.
//! Unlike the workspace lint walk, callers own the root, budget and errors.
use std::{collections::BTreeMap, fs, path::Path};

pub(crate) fn read(root: &Path, max_files: usize) -> Result<BTreeMap<String, String>, String> {
    let mut sources = BTreeMap::new();
    let mut pending = vec![root.to_path_buf()];
    if max_files == 0 {
        return Err("source file limit must be positive".to_owned());
    }
    while let Some(path) = pending.pop() {
        let kind = fs::symlink_metadata(&path)
            .map_err(|e| format!("inspect {}: {e}", path.display()))?.file_type();
        if kind.is_dir() {
            if path != root && path.file_name().is_some_and(|name| {
                name == "target" || name == ".blaze" || name == ".git" || name == "node_modules"
            }) {
                continue;
            }
            let entries = fs::read_dir(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
            let start = pending.len();
            for entry in entries {
                let entry = entry.map_err(|e| format!("read entry in {}: {e}", path.display()))?;
                pending.push(entry.path());
            }
            // Reverse sibling order for a lexicographic depth-first pop, even at the limit.
            pending.get_mut(start..)
                .ok_or_else(|| format!("source queue shrank while reading {}", path.display()))?
                .sort_by(|a, b| b.cmp(a));
        } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            let rel = if path == root {
                path.file_name().map(Path::new)
            } else {
                Some(path.strip_prefix(root).map_err(|e| format!("{}: {e}", path.display()))?)
            }.ok_or_else(|| format!("missing source filename: {}", path.display()))?;
            let name = rel.to_str().ok_or_else(|| format!("non-UTF-8 source path: {rel:?}"))?;
            if cfg!(unix) && name.contains('\\') {
                return Err(format!("literal backslash in source path: {name:?}"));
            }
            let text = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
            sources.insert(name.replace(std::path::MAIN_SEPARATOR, "/"), text);
            if sources.len() == max_files {
                break;
            }
        }
    }
    if sources.is_empty() {
        return Err(format!("no regular .rs sources in {} (unpack .crate archives first)", root.display()));
    }
    Ok(sources)
}
