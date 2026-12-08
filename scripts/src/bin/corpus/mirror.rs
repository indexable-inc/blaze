//! Shared-CAS flat local crate mirror (`--sync-mirror <dir>` / `--mirror <dir>`):
//! caches top-N crates.io crate lists and `.crate` tarballs ONCE so repeated 5,000-crate runs
//! never re-hit crates.io or re-download archives.

use std::path::{Path, PathBuf};

use blaze_script::run_within;

use super::{
    CURL_TIMEOUT, CrateSpec, USER_AGENT, load_list_file, load_top_crates, valid_crate_name,
    valid_registry_token,
};

/// Summary counts from a `--sync-mirror` pass.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct MirrorSyncStats {
    pub(crate) cached_hits: usize,
    pub(crate) downloaded: usize,
    pub(crate) failed: usize,
}

/// Returns the flat canonical tarball filename `<name>-<version>.crate` after validating inputs.
pub(crate) fn tarball_path(mirror_dir: &Path, name: &str, version: &str) -> Option<PathBuf> {
    if !valid_crate_name(name) || !valid_registry_token(version) {
        return None;
    }
    Some(mirror_dir.join(format!("{name}-{version}.crate")))
}

/// Looks up an existing non-empty `.crate` archive in `mirror_dir`.
pub(crate) fn find_tarball(mirror_dir: &Path, name: &str, version: &str) -> Option<PathBuf> {
    let candidate = tarball_path(mirror_dir, name, version)?;
    let meta = std::fs::metadata(&candidate).ok()?;
    (meta.is_file() && meta.len() > 0).then_some(candidate)
}

/// Loads the top-N crate list from `<mirror_dir>/top-<limit>.txt` if cached; otherwise fetches
/// from crates.io once (unless `offline`) and persists it in the mirror directory.
pub(crate) fn load_or_fetch_top_list(
    mirror_dir: &Path,
    limit: usize,
    offline: bool,
) -> Result<Vec<CrateSpec>, String> {
    let cache_file = mirror_dir.join(format!("top-{limit}.txt"));
    if cache_file.is_file() {
        let mut specs = load_list_file(&cache_file, Some(limit))?;
        attach_mirrored_tarballs(mirror_dir, &mut specs);
        return Ok(specs);
    }
    if offline {
        return Err(format!(
            "offline mode: cached top-{limit} list not found at {}",
            cache_file.display()
        ));
    }
    std::fs::create_dir_all(mirror_dir)
        .map_err(|e| format!("create mirror dir {}: {e}", mirror_dir.display()))?;
    let mut specs = load_top_crates(limit, Some(&cache_file))?;
    attach_mirrored_tarballs(mirror_dir, &mut specs);
    Ok(specs)
}

fn attach_mirrored_tarballs(mirror_dir: &Path, specs: &mut [CrateSpec]) {
    for spec in specs {
        if spec.tarball.is_none() {
            spec.tarball = find_tarball(mirror_dir, &spec.name, &spec.version);
        }
    }
}

/// Downloads any missing `.crate` tarballs for `specs` into `mirror_dir` (atomic `.part` -> final
/// rename) and skips every archive already present on disk.
pub(crate) fn sync_mirror(
    mirror_dir: &Path,
    specs: &[CrateSpec],
    offline: bool,
    work_dir: &Path,
) -> Result<MirrorSyncStats, String> {
    std::fs::create_dir_all(mirror_dir)
        .map_err(|e| format!("create mirror dir {}: {e}", mirror_dir.display()))?;
    let abs_mirror = std::path::absolute(mirror_dir)
        .map_err(|e| format!("resolve mirror dir {}: {e}", mirror_dir.display()))?;
    let mut stats = MirrorSyncStats::default();
    for spec in specs {
        if spec.project.is_some() {
            continue;
        }
        if find_tarball(&abs_mirror, &spec.name, &spec.version).is_some() {
            stats.cached_hits += 1;
            continue;
        }
        if offline {
            stats.failed += 1;
            continue;
        }
        let Some(final_path) = tarball_path(&abs_mirror, &spec.name, &spec.version) else {
            stats.failed += 1;
            continue;
        };
        let part_path = abs_mirror.join(format!("{}-{}.crate.part", spec.name, spec.version));
        let url = format!(
            "https://static.crates.io/crates/{}/{}-{}.crate",
            spec.name, spec.name, spec.version
        );
        let part_str = part_path.to_string_lossy().into_owned();
        let ran = run_within(
            &[
                "curl",
                "-fsSL",
                "--max-time",
                "30",
                "-A",
                USER_AGENT,
                "-o",
                &part_str,
                &url,
            ],
            work_dir,
            CURL_TIMEOUT,
        );
        match ran {
            Ok(Some(out))
                if out.status == 0
                    && std::fs::metadata(&part_path).is_ok_and(|m| m.is_file() && m.len() > 0) =>
            {
                std::fs::rename(&part_path, &final_path).map_err(|e| {
                    format!(
                        "commit mirrored tarball {} -> {}: {e}",
                        part_path.display(),
                        final_path.display()
                    )
                })?;
                stats.downloaded += 1;
            }
            _ => {
                if part_path.exists() {
                    let _ = std::fs::remove_file(&part_path);
                }
                stats.failed += 1;
            }
        }
    }
    Ok(stats)
}
