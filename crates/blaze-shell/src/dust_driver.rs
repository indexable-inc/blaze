//! Thin OS host driver over the `#![no_std]` sans-IO [`blaze_dust`] progressive directory-size
//! engine: lazily scans visible `ll` / `ls -l` folders on bounded background threads, streaming
//! live byte/file totals back to the Metal UI via [`dust_revision`] without ever blocking a frame.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use core::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, UNIX_EPOCH};

use blaze_dust::{DirEntryMeta, DustLimits, DustMachine, DustNeed, DustProgress, EntryKind};
use blaze_own::Alloc;

static REVISION: AtomicU64 = AtomicU64::new(0);
const MAX_CONCURRENT_SCANS: usize = 4;
const CACHE_TTL: Duration = Duration::from_secs(30);

/// Monotonic revision bumped whenever any background folder scan ticks progress or finishes.
pub fn dust_revision() -> u64 {
    REVISION.load(Ordering::Relaxed)
}

struct CachedDust {
    dir_mtime_ns: u128,
    updated_at: Instant,
    progress: DustProgress,
}

#[derive(Default)]
struct DustCache {
    entries: HashMap<PathBuf, CachedDust>,
    in_flight: HashSet<PathBuf>,
}

static CACHE: OnceLock<Mutex<DustCache>> = OnceLock::new();

/// Non-blocking progressive folder size query for `dir_path`.
///
/// Immediately returns any cached or in-progress [`DustProgress`]. If not yet scanned (or stale
/// after 30s / mtime change), queues a background worker driving [`DustMachine`] up to
/// [`MAX_CONCURRENT_SCANS`] concurrent folders.
pub fn request_dir_size(dir_path: &Path) -> Option<DustProgress> {
    if dir_path.as_os_str().is_empty() || dir_path == Path::new("/") {
        return None;
    }
    let dir_mtime_ns = fs::metadata(dir_path)
        .ok()
        .and_then(|m| m.modified().ok())
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());

    let cache = CACHE.get_or_init(|| Mutex::new(DustCache::default()));
    let root = {
        // Reserve the path and worker slot in the same critical section as the lookup.
        let mut state = cache.lock().unwrap_or_else(|err| err.into_inner());
        let hit = state.entries.get(dir_path);
        if state.in_flight.contains(dir_path) || state.in_flight.len() >= MAX_CONCURRENT_SCANS {
            return hit.map(|entry| entry.progress);
        }
        if let Some(entry) = hit {
            if entry.dir_mtime_ns == dir_mtime_ns && entry.updated_at.elapsed() < CACHE_TTL {
                return Some(entry.progress);
            }
        }
        if state.entries.len() >= 256 {
            state.entries.retain(|_, entry| !entry.progress.done);
        }
        let root = dir_path.to_path_buf();
        state.in_flight.insert(root.clone());
        state.entries.insert(
            root.clone(),
            CachedDust {
                dir_mtime_ns,
                updated_at: Instant::now(),
                progress: DustProgress::default(),
            },
        );
        root
    };

    let spawn_res = std::thread::Builder::new()
        .name("blaze-dust".to_owned())
        .spawn(move || run_dust_scan(cache, &root));
    if let Err(err) = spawn_res {
        let mut state = cache.lock().unwrap_or_else(|err| err.into_inner());
        state.entries.remove(dir_path);
        state.in_flight.remove(dir_path);
        drop(state);
        eprintln!("blaze-dust: cannot start scan for {}: {err}", dir_path.display());
        return None;
    }
    Some(DustProgress::default())
}

fn run_dust_scan(cache: &Mutex<DustCache>, root: &Path) {
    let alloc = Alloc::global();
    let root_str = root.to_string_lossy();
    let mut machine = with alloc = alloc { DustMachine::new_in(&root_str, DustLimits::INTERACTIVE) };
    let mut last_publish = Instant::now();
    let mut dirs_since_publish = 0u32;

    loop {
        let need = with alloc = alloc { machine.next_need() };
        let next_path: Option<PathBuf> = match need {
            DustNeed::ReadDir { path, .. } => Some(PathBuf::from(path)),
            DustNeed::Done(_) => None,
        };
        let Some(dir_path) = next_path else {
            break;
        };

        if let Ok(rd) = fs::read_dir(&dir_path) {
            for entry in rd.flatten() {
                let fname = entry.file_name();
                let name = fname.to_string_lossy();
                let Ok(meta) = fs::symlink_metadata(entry.path()) else {
                    continue;
                };
                let ft = meta.file_type();
                let (kind, bytes, inode, nlink) = if ft.is_symlink() {
                    (EntryKind::Symlink, meta.len(), None, 1)
                } else if ft.is_dir() {
                    (EntryKind::Dir, 0, None, 1)
                } else if ft.is_file() {
                    #[cfg(unix)]
                    let (b, ino, nl) = {
                        use std::os::unix::fs::MetadataExt;
                        let blk_bytes = meta.blocks().saturating_mul(512);
                        let sz = if blk_bytes > 0 { blk_bytes } else { meta.len() };
                        (sz, Some((meta.dev(), meta.ino())), meta.nlink())
                    };
                    #[cfg(not(unix))]
                    let (b, ino, nl) = (meta.len(), None, 1);
                    (EntryKind::File, b, ino, nl)
                } else {
                    (EntryKind::Other, 0, None, 1)
                };
                let mtime_ns = meta
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                    .map_or(0, |d| i64::try_from(d.as_nanos()).unwrap_or(i64::MAX));
                let entry = DirEntryMeta {
                    name: &name,
                    kind,
                    bytes,
                    inode,
                    nlink,
                    mtime_ns,
                };
                let keep_scanning = with alloc = alloc { machine.feed_entry(entry) };
                if !keep_scanning {
                    break;
                }
            }
        }
        with alloc = alloc { machine.finish_dir(); }

        dirs_since_publish += 1;
        if machine.progress().done {
            break;
        }
        if dirs_since_publish >= 24 || last_publish.elapsed() >= Duration::from_millis(25) {
            publish_progress(cache, root, machine.progress());
            dirs_since_publish = 0;
            last_publish = Instant::now();
        }
    }

    publish_progress(cache, root, machine.progress());
}

fn publish_progress(cache: &Mutex<DustCache>, root: &Path, progress: DustProgress) {
    let mut state = cache.lock().unwrap_or_else(|err| err.into_inner());
    if let Some(entry) = state.entries.get_mut(root) {
        entry.updated_at = Instant::now();
        entry.progress = progress;
    }
    if progress.done {
        state.in_flight.remove(root);
    }
    REVISION.fetch_add(1, Ordering::Relaxed);
}

/// Format a byte count compactly in IEC binary units (`8 B`, `44.9 KiB`, `43.9 MiB`, `2.1 GiB`).
pub fn format_bytes_compact(bytes: u64) -> String {
    with alloc = Alloc::global() { blaze_dust::format_iec_bytes_in(bytes).as_str().to_owned() }
}
