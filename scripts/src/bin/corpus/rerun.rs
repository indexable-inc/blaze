//! Compiler identity and deterministic selection of the next regression wave.
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read as _,
    path::{Path, PathBuf},
};

use super::ledger::{LedgerEntry, PassLayer};

pub(crate) fn compute_blaze_binary_digest(blaze_bin: &str) -> Result<String, String> {
    let path = Path::new(blaze_bin);
    let executable = if path.components().count() > 1 {
        path.to_path_buf()
    } else {
        let paths = std::env::var_os("PATH").ok_or("PATH missing while resolving Blaze")?;
        std::env::split_paths(&paths)
            .map(|dir| dir.join(path))
            .find(|candidate| {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt as _;
                    candidate.metadata().is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
                }
                #[cfg(not(unix))]
                candidate.is_file()
            })
            .ok_or_else(|| format!("cannot find executable {blaze_bin:?} on PATH"))?
    };
    let mut file = std::fs::File::open(&executable)
        .map_err(|e| format!("open {} for SHA-256: {e}", executable.display()))?;
    let mut hasher = blaze_sha256::Sha256::new();
    let mut buffer = [0u8; 16 * 1024];
    loop {
        let count = file.read(&mut buffer)
            .map_err(|e| format!("hash {}: {e}", executable.display()))?;
        if count == 0 {
            break;
        }
        hasher.update(buffer.get(..count).ok_or("invalid executable read length")?);
    }
    Ok(blaze_hex::Hex(&hasher.finish()).to_string())
}

#[must_use]
pub(crate) struct RerunPlan {
    pub(crate) repro_files: Vec<PathBuf>,
    pub(crate) priority_inner_loop_crates: Vec<String>,
    pub(crate) to_run: Vec<String>,
    pub(crate) skipped_passing: Vec<String>,
}

/// Collect sizes separately so the planner never touches a live filesystem.
/// Only direct children of the configured repro directory can become inputs.
pub(crate) fn repro_sizes(root: &Path) -> Result<BTreeMap<PathBuf, u64>, String> {
    let files = match std::fs::read_dir(root) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(e) => return Err(format!("list {}: {e}", root.display())),
    };
    let mut sizes = BTreeMap::new();
    for file in files {
        let path = file.map_err(|e| format!("read {}: {e}", root.display()))?.path();
        let meta = std::fs::symlink_metadata(&path)
            .map_err(|e| format!("stat {}: {e}", path.display()))?;
        if meta.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            sizes.insert(path, meta.len());
        } else if meta.is_dir() && path.join("Cargo.toml").is_file() {
            let bytes = super::dir_size_bytes(&path);
            sizes.insert(path, bytes);
        }
    }
    Ok(sizes)
}

pub(crate) fn plan_smart_rerun(
    ids: &[String],
    previous: &BTreeMap<String, LedgerEntry>,
    digest: &str,
    profiles: &BTreeMap<String, String>,
    target: PassLayer,
    sizes: &BTreeMap<PathBuf, u64>,
) -> RerunPlan {
    let mut repro_files: Vec<_> = sizes.keys().cloned().collect();
    repro_files.sort_by_key(|path| sizes.get(path).copied());
    let mut representatives = BTreeMap::new();
    let mut to_run = Vec::new();
    let mut skipped_passing = Vec::new();
    for id in ids {
        if let Some(entry) = previous.get(id) {
            if profiles.get(id).is_some_and(|profile| entry.reusable_pass(digest, profile, target)) {
                skipped_passing.push(id.clone());
                continue;
            }
            if let Some(cluster) = &entry.cluster_id
                && entry.fail_kind.is_failure()
            {
                // A tiny blocked consumer cannot reproduce its root's failure in isolation.
                // Retain it only when the current selection excludes every direct root.
                let victim = entry.blocked_by.is_some() || entry.root_failing_crate.is_some()
                    || !entry.fail_kind.is_direct_failure();
                let key = (victim, (entry.loc == 0, entry.loc, entry.elapsed_ms, id.len(), id));
                let best = representatives.entry(cluster).or_insert(key);
                *best = (*best).min(key);
            }
        }
        to_run.push(id.clone());
    }
    let mut choices: Vec<_> = representatives.into_values().map(|(_, size)| size).collect();
    choices.sort();
    let priority_inner_loop_crates: Vec<String> =
        choices.into_iter().map(|(_, _, _, _, id)| id.clone()).collect();
    let first: BTreeSet<_> = priority_inner_loop_crates.iter().collect();
    to_run.retain(|id| !first.contains(id));
    to_run.splice(..0, priority_inner_loop_crates.iter().cloned());
    RerunPlan { repro_files, priority_inner_loop_crates, to_run, skipped_passing }
}
