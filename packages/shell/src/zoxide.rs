//! Cross-host Zoxide-style frecency directory store backed by a conflict-free replicated
//! data type (state-based LWW/G-Counter semilattice keyed by `(host, path)`).
//!
//! Each machine only increments visit counts for its own `(host, path)` keys, so merging two
//! stores (`merge`) takes per-key `max(visits)` and `max(last_ns)` — strictly commutative,
//! associative, and idempotent across SSH syncs (`blaze-ssh` `BSH1`) with zero central server.

use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use blaze_own::Alloc;

/// One CRDT frecency record for `(host, path)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrecencyEntry {
    pub host: String,
    pub path: String,
    pub visits: u64,
    pub last_ns: i64,
}

impl FrecencyEntry {
    /// Zoxide-style recency-weighted frecency score at `now_ns`.
    pub fn frecency(&self, now_ns: i64) -> f64 {
        let age_hours = now_ns.saturating_sub(self.last_ns).max(0) / 3_600_000_000_000;
        let recency = if age_hours < 1 {
            4.0
        } else if age_hours < 24 {
            2.0
        } else if age_hours < 168 {
            0.5
        } else {
            0.25
        };
        // Preserve the full counter range. Only the final sum needs rounding.
        let [a, b, c, d, e, f, g, h] = self.visits.max(1).to_le_bytes();
        let lo = u32::from_le_bytes([a, b, c, d]);
        let hi = u32::from_le_bytes([e, f, g, h]);
        (f64::from(hi) * 4_294_967_296.0 + f64::from(lo)) * recency
    }
}

/// Ranked candidate returned by [`FrecencyStore::query`].
#[derive(Clone, Debug, PartialEq)]
pub struct ZoxideMatch {
    pub host: String,
    pub path: String,
    pub is_local: bool,
    pub score: f64,
}

/// Conflict-free replicated cross-host directory frecency table.
#[derive(Clone, Debug, Default)]
pub struct FrecencyStore {
    entries: BTreeMap<(String, String), FrecencyEntry>,
    store_file: Option<PathBuf>,
}

impl FrecencyStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// Load persistent CRDT log from `<home>/.local/share/blaze-shell/zoxide.jsonl`, merging all
    /// rows through the semilattice join, and import any existing system `zoxide` v3 database
    /// (`~/Library/Application Support/zoxide/db.zo` / `~/.local/share/zoxide/db.zo`) directly
    /// with zero subprocesses!
    pub fn load(&mut self, home: &str) {
        if home.is_empty() {
            return;
        }
        let local_host = detect_local_hostname();
        self.import_system_zoxide_db(home, &local_host);

        let dir = PathBuf::from(home).join(".local/share/blaze-shell");
        let path = dir.join("zoxide.jsonl");
        if let Err(error) = fs::create_dir_all(&dir) {
            let _ = writeln!(std::io::stderr(), "blaze-shell: cannot create {}: {error}", dir.display());
        }
        match crate::prompt::read_text_limited(&path, 32 * 1024 * 1024) {
            Ok(raw) => {
                for line in raw.lines() {
                    if let Some(entry) = parse_jsonl(line) {
                        self.join_entry(entry);
                    }
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                let _ = writeln!(std::io::stderr(), "blaze-shell: cannot read {}: {error}", path.display());
            }
        }
        self.store_file = Some(path);
    }

    /// Import existing native `zoxide` v3 binary database (`db.zo`) into our CRDT semilattice.
    pub fn import_system_zoxide_db(&mut self, home: &str, local_host: &str) {
        let candidates = [
            PathBuf::from(home).join("Library/Application Support/zoxide/db.zo"),
            PathBuf::from(home).join(".local/share/zoxide/db.zo"),
        ];
        for path in candidates {
            if let Ok(bytes) = crate::prompt::read_limited(&path, 32 * 1024 * 1024) {
                for entry in parse_zoxide_db_v3(&bytes, local_host) {
                    self.join_entry(entry);
                }
            }
        }
    }

    /// Record a directory visit on `host` at `now_ns` and append to the persistent CRDT log.
    pub fn record_visit(&mut self, host: &str, path: &str, now_ns: i64) {
        let clean = normalize_dir(path);
        if clean.is_empty() || host.is_empty() {
            return;
        }
        let key = (host.to_owned(), clean.clone());
        let entry = self.entries.entry(key).or_insert_with(|| FrecencyEntry {
            host: host.to_owned(),
            path: clean,
            visits: 0,
            last_ns: now_ns,
        });
        entry.visits = entry.visits.saturating_add(1);
        entry.last_ns = entry.last_ns.max(now_ns);
        if let Some(file) = &self.store_file {
            if let Err(error) = append_jsonl(file, entry) {
                eprintln!("cannot append directory visit to {}: {error}", file.display());
            }
        }
    }

    /// Semilattice join of one remote/replayed CRDT entry (commutative, associative, idempotent).
    pub fn join_entry(&mut self, incoming: FrecencyEntry) {
        if incoming.host.is_empty() || incoming.path.is_empty() {
            return;
        }
        let key = (incoming.host.clone(), incoming.path.clone());
        match self.entries.get_mut(&key) {
            Some(cur) => {
                cur.visits = cur.visits.max(incoming.visits);
                cur.last_ns = cur.last_ns.max(incoming.last_ns);
            }
            None => {
                self.entries.insert(key, incoming);
            }
        }
    }

    /// CRDT state merge: joins every `(host, path)` entry from `other` into `self`.
    pub fn merge(&mut self, other: &FrecencyStore) {
        for entry in other.entries.values() {
            self.join_entry(entry.clone());
        }
    }

    pub fn entries(&self) -> impl Iterator<Item = &FrecencyEntry> {
        self.entries.values()
    }

    /// Query cross-host directories matching all whitespace-separated tokens in `query`.
    /// Local existing directories rank ahead of remote hosts on ties; remote hosts remain
    /// directly discoverable (e.g. `cd blaze-vm` or `cd app`).
    pub fn query(
        &self,
        query: &str,
        local_host: &str,
        now_ns: i64,
        limit: usize,
    ) -> Vec<ZoxideMatch> {
        let tokens: Vec<String> = query
            .split_whitespace()
            .filter(|t| !t.is_empty())
            .map(|t| t.to_ascii_lowercase())
            .collect();

        let mut candidates: BTreeMap<(String, String), FrecencyEntry> = self.entries.clone();

        // Synthesize existing ancestor directories of visited local paths (e.g. `/Volumes/Projects`
        // when the user visited `/Volumes/Projects/blaze` 50 times) so `cd Proj` can jump directly
        // to `/Volumes/Projects` even if it wasn't explicitly visited before!
        if let Some(last_tok) = tokens.last() {
            let mut ancestors: Vec<FrecencyEntry> = Vec::new();
            for entry in self.entries.values() {
                if entry.host != local_host {
                    continue;
                }
                let mut cur = Path::new(&entry.path).parent();
                while let Some(anc) = cur {
                    let anc_str = anc.to_string_lossy();
                    if anc_str.is_empty() || anc_str == "/" {
                        break;
                    }
                    if anc.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|name| name.to_ascii_lowercase().contains(last_tok.as_str()))
                        && anc.is_dir()
                    {
                        ancestors.push(FrecencyEntry {
                            host: entry.host.clone(),
                            path: anc_str.into_owned(),
                            visits: (entry.visits / 4).max(1),
                            last_ns: entry.last_ns,
                        });
                    }
                    cur = anc.parent();
                }
            }
            for anc in ancestors {
                let key = (anc.host.clone(), anc.path.clone());
                candidates
                    .entry(key)
                    .and_modify(|e| {
                        e.visits = e.visits.max(anc.visits);
                        e.last_ns = e.last_ns.max(anc.last_ns);
                    })
                    .or_insert(anc);
            }
        }

        let mut scored: Vec<(u8, ZoxideMatch)> = Vec::new();
        for entry in candidates.values() {
            let is_local = entry.host == local_host;
            let hay_path = entry.path.to_ascii_lowercase();
            let hay_full = format!("{}:{}", entry.host.to_ascii_lowercase(), hay_path);
            let leaf = hay_path.rsplit('/').next().unwrap_or(&hay_path);

            let mut tier = 1u8;
            let mut match_bonus = 1.0f64;
            if !tokens.is_empty() {
                let mut cursor = 0usize;
                let mut all_ok = true;
                for (ti, tok) in tokens.iter().enumerate() {
                    if let Some(pos) = hay_full.get(cursor..).and_then(|tail| tail.find(tok.as_str())) {
                        cursor += pos + tok.len();
                        if ti + 1 == tokens.len() {
                            if leaf == tok.as_str() {
                                tier = 4;
                                match_bonus += 8.0;
                            } else if leaf.starts_with(tok.as_str()) {
                                tier = 3;
                                match_bonus += 5.0;
                            } else if leaf.contains(tok.as_str()) {
                                tier = 2;
                                match_bonus += 3.0;
                            }
                        }
                    } else if let Some(pos) = hay_full.find(tok.as_str()) {
                        cursor = pos + tok.len();
                        match_bonus += 0.5;
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if !all_ok {
                    continue;
                }
            }
            if is_local && !Path::new(&entry.path).is_dir() {
                continue;
            }
            let local_boost = if is_local { 1.35 } else { 1.0 };
            let score = (entry.frecency(now_ns) + 1.0) * match_bonus * local_boost;
            scored.push((
                tier,
                ZoxideMatch {
                    host: entry.host.clone(),
                    path: entry.path.clone(),
                    is_local,
                    score,
                },
            ));
        }
        // Strict leaf-match tiering (exact leaf > leaf prefix > leaf substring > ancestor-only),
        // then frecency score, then shorter path — mirrors upstream zoxide so `cd Proj` always
        // jumps to `/Volumes/Projects` instead of `/Volumes/Projects/blaze`!
        scored.sort_by(|(ta, a), (tb, b)| {
            tb.cmp(ta)
                .then_with(|| b.score.total_cmp(&a.score))
                .then_with(|| a.path.len().cmp(&b.path.len()))
                .then_with(|| a.path.cmp(&b.path))
        });
        scored.truncate(limit);
        scored.into_iter().map(|(_, m)| m).collect()
    }
}

/// Decode zoxide's native bincode v3 database (`db.zo`) directly with zero subprocesses:
/// `[u32 version == 3][u64 count]([u64 path_len][utf8 path][f64 rank][i64 last_accessed_secs])*`.
pub fn parse_zoxide_db_v3(bytes: &[u8], host: &str) -> Vec<FrecencyEntry> {
    use std::io::Read;

    let mut out = Vec::new();
    let mut input = bytes;
    let mut version = [0; 4];
    let mut word = [0; 8];
    if host.is_empty()
        || input.read_exact(&mut version).is_err()
        || u32::from_le_bytes(version) != 3
        || input.read_exact(&mut word).is_err()
    {
        return out;
    }
    let count = u64::from_le_bytes(word).min(20_000);
    for _ in 0..count {
        if input.read_exact(&mut word).is_err() {
            break;
        }
        let Ok(len) = usize::try_from(u64::from_le_bytes(word)) else { break };
        if len > 4096 {
            break;
        }
        let Some(path_bytes) = input.get(..len) else { break };
        let Some(tail) = input.get(len..) else { break };
        input = tail;
        let mut rank_bytes = [0; 8];
        if input.read_exact(&mut rank_bytes).is_err() || input.read_exact(&mut word).is_err() {
            break;
        }
        let rank = f64::from_le_bytes(rank_bytes);
        let last_secs = i64::from_le_bytes(word);
        if let Ok(path_str) = core::str::from_utf8(path_bytes) {
            let clean = normalize_dir(path_str);
            if !clean.is_empty() {
                let visits = if rank.is_finite() && rank > 0.0 {
                    u64::try_from(crate::pixel_count(rank.ceil().min(1_000_000.0))).unwrap_or(1_000_000)
                } else {
                    1
                };
                out.push(FrecencyEntry {
                    host: host.to_owned(),
                    path: clean,
                    visits,
                    last_ns: last_secs.saturating_mul(1_000_000_000),
                });
            }
        }
    }
    out
}

/// Bounded shallow breadth-first directory lookup (depth ≤ 2, max 200 dirs) when `cd <query>`
/// matches neither a direct child nor any recorded zoxide entry yet.
pub fn shallow_find_dir(root: &Path, query: &str) -> Option<PathBuf> {
    let needle = query.trim().to_ascii_lowercase();
    if needle.is_empty() {
        return None;
    }
    let mut queue = std::collections::VecDeque::new();
    queue.push_back((root.to_path_buf(), 0u8));
    let mut visited = 0usize;
    let mut partial: Option<PathBuf> = None;

    while let Some((dir, depth)) = queue.pop_front() {
        if depth >= 2 || visited >= 200 {
            continue;
        }
        let Ok(rd) = fs::read_dir(&dir) else { continue };
        for ent in rd.flatten() {
            visited += 1;
            if visited >= 200 {
                break;
            }
            let Ok(ft) = ent.file_type() else { continue };
            if !ft.is_dir() {
                continue;
            }
            let name = ent.file_name().to_string_lossy().into_owned();
            if name.starts_with('.') || matches!(name.as_str(), "target" | "node_modules" | "vendor") {
                continue;
            }
            let lower = name.to_ascii_lowercase();
            let p = ent.path();
            if lower == needle {
                return Some(p);
            }
            if partial.is_none() && lower.contains(&needle) {
                partial = Some(p.clone());
            }
            if depth + 1 < 2 {
                queue.push_back((p, depth + 1));
            }
        }
    }
    partial
}

/// Detect a concise, human-readable local host name (e.g. `hydra`) without spawning a subprocess.
pub fn detect_local_hostname() -> String {
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    if let Ok(uts) = blaze_sys::posix::thread::system_name() {
        #[cfg(target_os = "macos")]
        let bytes: Vec<u8> = uts
            .nodename
            .iter()
            .take_while(|&&c| c != 0)
            .map(|&c| u8::from_ne_bytes(c.to_ne_bytes()))
            .collect();
        #[cfg(target_os = "linux")]
        let bytes: Vec<u8> = uts
            .nodename
            .iter()
            .take_while(|&&b| b != 0)
            .copied()
            .collect();
        if let Ok(s) = core::str::from_utf8(&bytes) {
            let short = s.split('.').next().unwrap_or(s).trim();
            if !short.is_empty() {
                return short.to_owned();
            }
        }
    }
    std::env::var("HOSTNAME")
        .ok()
        .and_then(|s| s.split('.').next().map(str::to_owned))
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "local".to_owned())
}

fn normalize_dir(path: &str) -> String {
    let clean = path.trim_end_matches('/');
    if clean.is_empty() && !path.is_empty() {
        "/".to_owned()
    } else {
        clean.to_owned()
    }
}

fn append_jsonl(path: &Path, e: &FrecencyEntry) -> std::io::Result<()> {
    let quote = |s: &str| {
        blaze_json::to_string_of_in(s, blaze_json::WriteOptions::COMPACT, Alloc::global())
            .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error.to_string()))
    };
    let line = format!(
        "{{\"host\":{},\"path\":{},\"visits\":{},\"last_ns\":{}}}\n",
        quote(&e.host)?.as_str(),
        quote(&e.path)?.as_str(),
        e.visits,
        e.last_ns,
    );
    OpenOptions::new().create(true).append(true).open(path)?.write_all(line.as_bytes())
}

fn parse_jsonl(line: &str) -> Option<FrecencyEntry> {
    let alloc = Alloc::global();
    let val = blaze_json::read_in(line.as_bytes(), blaze_json::Limits::SHIPPED, alloc).ok()?;
    let host = val.get("host")?.as_str()?.to_owned();
    let path = val.get("path")?.as_str()?.to_owned();
    if host.is_empty() || path.is_empty() {
        return None;
    }
    let visits = val.get("visits").and_then(|n| n.as_u64()).unwrap_or(0);
    let last_ns = val.get("last_ns").and_then(|n| n.as_i64()).unwrap_or(0);
    Some(FrecencyEntry { host, path, visits, last_ns })
}
