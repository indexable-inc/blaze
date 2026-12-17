//! Shared-CAS flat local crate mirror (`--sync-mirror <dir>` / `--mirror <dir>`):
//! caches top-N crates.io crate lists and `.crate` tarballs ONCE so repeated 5,000-crate runs
//! never re-hit crates.io or re-download archives.

use std::path::{Path, PathBuf};

use blaze_script::run_within;

use super::{
    CURL_TIMEOUT, CrateSpec, USER_AGENT, load_list_file, load_top_crates, valid_crate_name,
    valid_registry_token,
};

/// Own only an exclusively created staging file beside its destination.
struct StagingFile(PathBuf);

impl StagingFile {
    fn create(dest: &Path) -> Result<(Self, std::fs::File), String> {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        if dest.file_name().is_none() {
            return Err(format!("missing destination name: {}", dest.display()));
        }
        for _ in 0..128 {
            let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let path = dest.with_extension(format!("part.{}.{n}", std::process::id()));
            if path == dest {
                continue;
            }
            match std::fs::OpenOptions::new().write(true).create_new(true).open(&path) {
                Ok(file) => return Ok((Self(path), file)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("create staging file {}: {e}", path.display())),
            }
        }
        Err(format!("no free staging name after 128 attempts for {}", dest.display()))
    }

    fn commit(mut self, dest: &Path) -> Result<(), String> {
        std::fs::rename(&self.0, dest)
            .map_err(|e| format!("rename {} -> {}: {e}", self.0.display(), dest.display()))?;
        self.0.clear();
        Ok(())
    }
}

impl Drop for StagingFile {
    fn drop(&mut self) {
        if self.0.as_os_str().is_empty() { return; }
        match std::fs::remove_file(&self.0) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => super::write_stderr(&format!("remove {}: {e}\n", self.0.display())),
        }
    }
}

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
pub(crate) fn find_tarball(
    mirror_dir: &Path,
    name: &str,
    version: &str,
) -> Result<Option<PathBuf>, String> {
    let candidate = tarball_path(mirror_dir, name, version)
        .ok_or_else(|| format!("invalid mirror package {name:?}@{version:?}"))?;
    match std::fs::symlink_metadata(&candidate) {
        Ok(meta) if meta.is_file() && meta.len() > 0 => Ok(Some(candidate)),
        Ok(_) => Err(format!("expected nonempty regular archive {}", candidate.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("inspect {}: {e}", candidate.display())),
    }
}

/// Loads the top-N crate list from `<mirror_dir>/top-<limit>.txt` if cached; otherwise fetches
/// from crates.io once (unless `offline`) and persists it in the mirror directory.
pub(crate) fn load_or_fetch_top_list(
    mirror_dir: &Path,
    limit: usize,
    offline: bool,
) -> Result<Vec<CrateSpec>, String> {
    let cache_file = mirror_dir.join(format!("top-{limit}.txt"));
    if cache_file.try_exists().map_err(|e| format!("inspect {}: {e}", cache_file.display()))? {
        let mut specs = load_list_file(&cache_file, Some(limit))?;
        attach_mirrored_tarballs(mirror_dir, &mut specs)?;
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
    attach_mirrored_tarballs(mirror_dir, &mut specs)?;
    Ok(specs)
}

fn attach_mirrored_tarballs(mirror_dir: &Path, specs: &mut [CrateSpec]) -> Result<(), String> {
    for spec in specs {
        if spec.tarball.is_none() {
            spec.tarball = find_tarball(mirror_dir, &spec.name, &spec.version)?;
        }
    }
    Ok(())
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
        if find_tarball(&abs_mirror, &spec.name, &spec.version)?.is_some() {
            stats.cached_hits = stats.cached_hits.saturating_add(1);
            continue;
        }
        if offline {
            stats.failed = stats.failed.saturating_add(1);
            continue;
        }
        let Some(final_path) = tarball_path(&abs_mirror, &spec.name, &spec.version) else {
            stats.failed = stats.failed.saturating_add(1);
            continue;
        };
        let (stage, file) = StagingFile::create(&final_path)?;
        drop(file);
        let part_path = &stage.0;
        let url = format!(
            "https://static.crates.io/crates/{}/{}-{}.crate",
            spec.name, spec.name, spec.version
        );
        let part_str = part_path.to_str().ok_or_else(|| format!("non-UTF8 path {}", part_path.display()))?;
        let ran = run_within(
            &[
                "curl",
                "-fsSL",
                "--max-time",
                "30",
                "-A",
                USER_AGENT,
                "-o",
                part_str,
                &url,
            ],
            work_dir,
            CURL_TIMEOUT,
        );
        let cause = match ran {
            Ok(Some(out)) if out.status == 0 => match std::fs::metadata(part_path) {
                Ok(m) if m.is_file() && m.len() > 0 => {
                    stage.commit(&final_path)?;
                    stats.downloaded = stats.downloaded.saturating_add(1);
                    continue;
                }
                Ok(_) => "empty or non-file download".to_owned(),
                Err(e) => format!("inspect {}: {e}", part_path.display()),
            },
            Ok(Some(out)) => format!("curl exited {}: {}", out.status, out.err().trim()),
            Ok(None) => "curl timed out".to_owned(),
            Err(e) => format!("run curl: {e}"),
        };
        super::write_stderr(&format!("mirror {url}: {cause}\n"));
        stats.failed = stats.failed.saturating_add(1);
    }
    Ok(stats)
}
