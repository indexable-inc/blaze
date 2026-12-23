//! Thin OS host driver over the `#![no_std]` sans-IO [`blaze_cli_spec`] crate:
//! reads system fish completions, persists parsed `--help`/`man` specs under
//! `~/.cache/blaze-shell/cli-specs/`, and runs bounded background probes without ever blocking UI.

use core::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::rc::Rc;
use core::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant, UNIX_EPOCH};

use blaze_cli_spec::codec::{decode_cache_in, encode_cache_in};
use blaze_cli_spec::help_parser::parse_help_output_in;
use blaze_cli_spec::man_parser::{
    parse_fish_completions_in, parse_man_output_in, parse_man_summary_in,
};
use blaze_cli_spec::manual::manual_spec_in;
use blaze_cli_spec::{CliSpec, SpecSource, is_unsafe_to_exec_help};
use blaze_own::{Alloc, DropWith};
use crate::prompt::read_text_limited;
use crate::{CaptureLimit, capture_command};

static REVISION: AtomicU64 = AtomicU64::new(0);

/// Monotonic revision bumped whenever a background `--help`/`man` probe finishes.
pub fn spec_revision() -> u64 {
    REVISION.load(Ordering::Acquire)
}

#[derive(Clone, Hash, PartialEq, Eq)]
struct CacheKey {
    cmd: String,
    subcmd: Option<String>,
}

/// Cross-thread encoded cache entry (pure `Arc<str>` so `Alloc<'static>` never crosses threads).
struct EncodedRecord {
    bin_mtime: u128,
    bin_len: u64,
    encoded: Arc<str>,
}

struct LocalDecoded {
    encoded: Arc<str>,
    spec: Rc<CliSpec<'static>>,
}

static SHARED_CACHE: OnceLock<Mutex<HashMap<CacheKey, EncodedRecord>>> = OnceLock::new();
static IN_FLIGHT: OnceLock<Mutex<HashSet<CacheKey>>> = OnceLock::new();

type ManSummaryKey = (String, Option<String>);
static MAN_SUMMARY_CACHE: OnceLock<Mutex<HashMap<ManSummaryKey, Option<String>>>> = OnceLock::new();
static MAN_SUMMARY_IN_FLIGHT: OnceLock<Mutex<HashSet<ManSummaryKey>>> = OnceLock::new();

// Move the reservation into the closure so a failed spawn releases it too.
struct InFlightGuard<K: Eq + core::hash::Hash + 'static> {
    set: &'static Mutex<HashSet<K>>,
    key: K,
}

impl<K: Eq + core::hash::Hash + 'static> Drop for InFlightGuard<K> {
    fn drop(&mut self) {
        self.set.lock().unwrap_or_else(std::sync::PoisonError::into_inner).remove(&self.key);
    }
}

const MAX_CONCURRENT_MAN_SUMMARY_PROBES: usize = 3;
const MAX_CACHED_MAN_SUMMARIES: usize = 512;
const MAN_SUMMARY_TIMEOUT: Duration = Duration::from_secs(2);
/// Keep the first 64 KiB of the page for its leading `NAME` section while draining the rest.
const MAN_SUMMARY_MAX_BYTES: usize = 64 * 1024;
const MAX_SPEC_FILE_BYTES: u64 = 2 * 1024 * 1024;

fn probe_names<'a>(cmd: &'a str, subcmd: Option<&'a str>) -> Option<(&'a str, Option<&'a str>)> {
    let base = Path::new(cmd).file_name().and_then(|s| s.to_str()).unwrap_or(cmd);
    // Both the full-spec and summary probes may pass this name to man.
    // A topic must be a single command name, never a command-line option.
    if base.is_empty() || base.starts_with('.') || base.starts_with('-') || base.len() > 64
        || !base.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | '+'))
    {
        return None;
    }
    let sub = subcmd.filter(|s| {
        !s.is_empty()
            && !s.starts_with('-')
            && s.len() <= 32
            && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    });
    Some((base, sub))
}

/// Non-blocking lookup of flags and subcommands for `(cmd, subcmd)`.
///
/// Immediately merges curated manual specs, disk cache, and system fish completions. If the
/// installed binary has not been dynamically probed yet for `(mtime, len)`, spawns a single
/// bounded background probe thread that updates the cache and bumps [`spec_revision`].
pub fn lookup_nonblocking(
    cmd: &str,
    subcmd: Option<&str>,
    path_env: &str,
    home: Option<&str>,
) -> Option<Rc<CliSpec<'static>>> {
    thread_local! {
        static LOCAL_CACHE: RefCell<HashMap<CacheKey, LocalDecoded>> = RefCell::new(HashMap::new());
    }

    let (base_cmd, clean_sub) = probe_names(cmd, subcmd)?;

    let key = CacheKey {
        cmd: base_cmd.to_owned(),
        subcmd: clean_sub.map(str::to_owned),
    };

    let resolved = resolve_executable(base_cmd, path_env);
    let (bin_mtime, bin_len) = resolved.as_deref().and_then(file_stamp).unwrap_or((0, 0));

    let shared = SHARED_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let matching = |records: &HashMap<CacheKey, EncodedRecord>| {
        records.get(&key)
            .filter(|e| e.bin_mtime == bin_mtime && e.bin_len == bin_len)
            .map(|e| Arc::clone(&e.encoded))
    };
    let decode = |encoded: Arc<str>| {
        if let Some(hit) = LOCAL_CACHE.with(|c| {
            c.borrow()
                .get(&key)
                .filter(|e| Arc::ptr_eq(&e.encoded, &encoded))
                .map(|e| Rc::clone(&e.spec))
        }) {
            return if hit.is_empty() { None } else { Some(hit) };
        }
        let alloc = Alloc::global();
        let decoded = decode_cache_in(base_cmd, &encoded, bin_mtime, bin_len, alloc)
            .unwrap_or_else(|| CliSpec::empty_in(base_cmd, SpecSource::Help, alloc));
        let rc = Rc::new(decoded);
        LOCAL_CACHE.with(|c| {
            let mut m = c.borrow_mut();
            if m.len() >= 128 {
                m.clear();
            }
            m.insert(
                key.clone(),
                LocalDecoded {
                    encoded,
                    spec: Rc::clone(&rc),
                },
            );
        });
        if rc.is_empty() { None } else { Some(rc) }
    };
    let shared_hit = matching(&shared.lock().unwrap_or_else(std::sync::PoisonError::into_inner));
    if let Some(encoded) = shared_hit {
        return decode(encoded);
    }

    // 1. Assemble instant zero-subprocess base spec: manual + disk cache + fish completion.
    let alloc = Alloc::global();
    let mut base = manual_spec_in(base_cmd, clean_sub, alloc)
        .unwrap_or_else(|| CliSpec::empty_in(base_cmd, SpecSource::Manual, alloc));
    let mut already_probed = false;

    if let Some(disk_spec) = load_disk_cache(home, base_cmd, clean_sub, bin_mtime, bin_len, alloc) {
        base.merge_from(&disk_spec, alloc);
        already_probed = true;
    } else if clean_sub.is_none() {
        if let Some(fish) = load_fish_file(base_cmd, home, alloc) {
            base.merge_from(&fish, alloc);
        }
    }

    let encoded: Arc<str> = encode_cache_in(&base, bin_mtime, bin_len, alloc).as_str().into();
    let rc = Rc::new(base);
    // A concurrent lookup can finish while we read disk. Serialize publication with
    // the worker so the provisional entry cannot overwrite a completed probe.
    let mut records = shared.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(hit) = matching(&records) {
        drop(records);
        return decode(hit);
    }

    // 2. If not yet dynamically probed and binary exists on `$PATH`, spawn bounded background probe.
    if let Some(bin_path) = resolved.filter(|_| !already_probed) {
        let inflight = IN_FLIGHT.get_or_init(|| Mutex::new(HashSet::new()));
        let should_spawn = inflight
            .lock()
            .map(|mut s| {
                if s.len() < 16 && !s.contains(&key) {
                    s.insert(key.clone());
                    true
                } else {
                    false
                }
            })
            .unwrap_or(false);

        if should_spawn {
            let cmd_owned = base_cmd.to_owned();
            let sub_owned = clean_sub.map(str::to_owned);
            let home_owned = home.map(str::to_owned);
            let guard = InFlightGuard { set: inflight, key: key.clone() };
            if let Err(error) = std::thread::Builder::new()
                .name(format!("cli-spec-{cmd_owned}"))
                .spawn(move || {
                    let alloc = Alloc::global();
                    let probed =
                        probe_binary_spec(&cmd_owned, &bin_path, sub_owned.as_deref(), alloc);
                    if let Some(ref pspec) = probed {
                        save_disk_cache(
                            home_owned.as_deref(),
                            &cmd_owned,
                            sub_owned.as_deref(),
                            bin_mtime,
                            bin_len,
                            pspec,
                            alloc,
                        );
                    }
                    let mut merged = manual_spec_in(&cmd_owned, sub_owned.as_deref(), alloc)
                        .unwrap_or_else(|| CliSpec::empty_in(&cmd_owned, SpecSource::Help, alloc));
                    if sub_owned.is_none() {
                        if let Some(fish) = load_fish_file(&cmd_owned, home_owned.as_deref(), alloc) {
                            merged.merge_from(&fish, alloc);
                        }
                    }
                    if let Some(pspec) = probed {
                        merged.merge_from(&pspec, alloc);
                    }
                    let encoded: Arc<str> =
                        encode_cache_in(&merged, bin_mtime, bin_len, alloc).as_str().into();
                    if let Ok(mut g) = shared.lock() {
                        g.insert(
                            guard.key.clone(),
                            EncodedRecord {
                                bin_mtime,
                                bin_len,
                                encoded,
                            },
                        );
                        REVISION.fetch_add(1, Ordering::Release);
                    }
                })
            {
                eprintln!("blaze-shell: starting CLI spec probe for {base_cmd} failed: {error}");
                return if rc.is_empty() { None } else { Some(rc) };
            }
        } else {
            // Leave the key eligible for retry when a slot becomes available.
            return if rc.is_empty() { None } else { Some(rc) };
        }
    }

    if records.len() >= 256 {
        records.clear();
    }
    records.insert(key.clone(), EncodedRecord { bin_mtime, bin_len, encoded: Arc::clone(&encoded) });
    drop(records);
    LOCAL_CACHE.with(|c| {
        let mut m = c.borrow_mut();
        if m.len() >= 128 {
            m.clear();
        }
        m.insert(key, LocalDecoded { encoded, spec: Rc::clone(&rc) });
    });
    if rc.is_empty() { None } else { Some(rc) }
}

/// Non-blocking lookup of the one-line man-page `NAME` summary for `(cmd, subcmd)`.
///
/// - On cache hit in [`MAN_SUMMARY_CACHE`], returns immediately with zero IO.
/// - On cache miss, spawns a bounded background probe thread (at most 3 concurrent probes) that
///   runs `man` (trying `<cmd>-<subcmd>` first when `subcmd` is `Some`, then `<cmd>`) with
///   `MANPAGER=cat`, `PAGER=cat`, `MANWIDTH=100`, `Stdio::null()` stdin, and a 2-second timeout,
///   parses stdout via [`parse_man_summary_in`], caches the result, and bumps [`spec_revision`].
pub fn lookup_man_summary_nonblocking(cmd: &str, subcmd: Option<&str>) -> Option<String> {
    let (base_cmd, clean_sub) = probe_names(cmd, subcmd)?;
    let key: ManSummaryKey = (base_cmd.to_owned(), clean_sub.map(str::to_owned));

    let cache = MAN_SUMMARY_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(cached) = guard.get(&key) {
            return cached.clone();
        }
    }

    let in_flight = MAN_SUMMARY_IN_FLIGHT.get_or_init(|| Mutex::new(HashSet::new()));
    let should_spawn = in_flight
        .lock()
        .map(|mut set| {
            if set.len() < MAX_CONCURRENT_MAN_SUMMARY_PROBES && !set.contains(&key) {
                set.insert(key.clone());
                true
            } else {
                false
            }
        })
        .unwrap_or(false);

    if should_spawn {
        let thread_name = format!("man-summary-{}", key.0);
        let guard = InFlightGuard { set: in_flight, key };
        let spawned = std::thread::Builder::new().name(thread_name).spawn(move || {
            let (summary, base_summary) =
                probe_man_summary(&guard.key.0, guard.key.1.as_deref(), MAN_SUMMARY_TIMEOUT);

            if let Ok(mut map) = cache.lock() {
                if map.len() >= MAX_CACHED_MAN_SUMMARIES {
                    map.clear();
                }
                if let Some(base) = base_summary {
                    let base_key = (guard.key.0.clone(), None);
                    map.entry(base_key).or_insert(base);
                }
                map.insert(guard.key.clone(), summary);
            }
            REVISION.fetch_add(1, Ordering::Release);
        });

        if let Err(error) = spawned {
            eprintln!("blaze-shell: starting man summary probe for {base_cmd} failed: {error}");
        }
    }

    None
}

/// Runs `man` for `(cmd, subcmd)` within `timeout` and extracts its `NAME` summary.
///
/// Returns `(resolved_summary, optional_base_cmd_summary)` so a fallback probe of `cmd` can also
/// populate `(cmd, None)` in [`MAN_SUMMARY_CACHE`].
fn probe_man_summary(
    cmd: &str,
    subcmd: Option<&str>,
    timeout: Duration,
) -> (Option<String>, Option<Option<String>>) {
    let alloc = Alloc::global();
    let deadline = Instant::now() + timeout;
    let summary = |topic: &str| {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let text = run_man_stdout(topic, remaining)?;
        let parsed = parse_man_summary_in(&text, alloc)?;
        let trimmed = parsed.as_str().trim().to_owned();
        parsed.drop_with(alloc);
        if trimmed.is_empty() { None } else { Some(trimmed) }
    };

    if let Some(sub) = subcmd {
        let sub_topic = format!("{cmd}-{sub}");
        if let Some(text) = summary(&sub_topic) {
            return (Some(text), None);
        }

        // Reuse cached base-command summary if already available before spawning another `man`.
        if let Some(cache) = MAN_SUMMARY_CACHE.get() {
            if let Ok(map) = cache.lock() {
                if let Some(cached_base) = map.get(&(cmd.to_owned(), None)) {
                    return (cached_base.clone(), None);
                }
            }
        }
    }

    let base_summary = summary(cmd);

    if subcmd.is_some() {
        (base_summary.clone(), Some(base_summary))
    } else {
        (base_summary, None)
    }
}

fn probe_command(program: &Path) -> Command {
    let mut command = Command::new(program);
    command
        .stdin(Stdio::null())
        .env("NO_COLOR", "1")
        .env("CLICOLOR", "0")
        .env("PAGER", "cat")
        .env("MANPAGER", "cat")
        .env("TERM", "dumb");
    command
}

/// Spawns `/usr/bin/man <topic>` non-interactively with a bounded timeout and capped stdout read,
/// returning `None` on timeout, missing page, or empty output.
fn run_man_stdout(topic: &str, timeout: Duration) -> Option<String> {
    if topic.is_empty() || timeout.is_zero() {
        return None;
    }

    let mut command = probe_command(Path::new("/usr/bin/man"));
    command.arg(topic).env("MANWIDTH", "100");
    let output = capture_command(command, timeout, CaptureLimit::Prefix(MAN_SUMMARY_MAX_BYTES)).ok()?;
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    if text.trim().is_empty() { None } else { Some(text) }
}

fn load_fish_file<'a>(cmd: &str, home: Option<&str>, alloc: Alloc<'a>) -> Option<CliSpec<'a>> {
    let mut dirs: Vec<PathBuf> = vec![
        PathBuf::from("/opt/homebrew/share/fish/vendor_completions.d"),
        PathBuf::from("/opt/homebrew/share/fish/completions"),
        PathBuf::from("/usr/local/share/fish/vendor_completions.d"),
        PathBuf::from("/usr/local/share/fish/completions"),
        PathBuf::from("/usr/share/fish/vendor_completions.d"),
        PathBuf::from("/usr/share/fish/completions"),
    ];
    if let Some(h) = home {
        dirs.insert(0, PathBuf::from(h).join(".config/fish/completions"));
    }
    let filename = format!("{cmd}.fish");
    for dir in dirs {
        if let Ok(src) = read_text_limited(dir.join(&filename), MAX_SPEC_FILE_BYTES) {
            let spec = parse_fish_completions_in(cmd, &src, alloc);
            if !spec.is_empty() {
                return Some(spec);
            }
        }
    }
    None
}

fn probe_binary_spec<'a>(
    cmd: &str,
    bin_path: &Path,
    subcmd: Option<&str>,
    alloc: Alloc<'a>,
) -> Option<CliSpec<'a>> {
    let label = match subcmd {
        Some(s) => format!("{cmd} {s}"),
        None => cmd.to_owned(),
    };
    if !is_unsafe_to_exec_help(cmd) {
        for help_flag in ["--help", "-h"] {
            let mut args: Vec<&str> = Vec::new();
            if let Some(s) = subcmd {
                args.push(s);
            }
            args.push(help_flag);
            if let Some(out) = run_bounded(bin_path, &args, Duration::from_millis(1500)) {
                let spec = parse_help_output_in(&label, &out, alloc);
                if !spec.is_empty() {
                    return Some(spec);
                }
            }
        }
    }
    let man_topic = match subcmd {
        Some(s) => format!("{cmd}-{s}"),
        None => cmd.to_owned(),
    };
    if let Some(out) =
        run_bounded(Path::new("/usr/bin/man"), &[&man_topic], Duration::from_millis(1200))
    {
        let spec = parse_man_output_in(&label, &out, alloc);
        if !spec.is_empty() {
            return Some(spec);
        }
    }
    None
}

fn run_bounded(program: &Path, args: &[&str], timeout: Duration) -> Option<String> {
    const LIMIT: usize = 256 * 1024;
    let mut command = probe_command(program);
    command.args(args).env("COLUMNS", "120").env("CLAUDE_CODE_SIMPLE", "1");
    // Keep enough lookahead to decode a scalar crossing the byte limit.
    let out = capture_command(command, timeout, CaptureLimit::Prefix(LIMIT + 3)).ok()?;
    let mut combined = String::from_utf8_lossy(&out.stdout).into_owned();
    if !out.stderr.is_empty() {
        if !combined.is_empty() {
            combined.push('\n');
        }
        combined.push_str(&String::from_utf8_lossy(&out.stderr));
    }
    combined.truncate(crate::editor::clamp_char_boundary(&combined, LIMIT));
    if combined.trim().is_empty() { None } else { Some(combined) }
}

fn resolve_executable(cmd: &str, path_env: &str) -> Option<PathBuf> {
    for dir in path_env.split(':') {
        if dir.is_empty() {
            continue;
        }
        let cand = Path::new(dir).join(cmd);
        if let Ok(meta) = fs::metadata(&cand) {
            if !meta.is_file() {
                continue;
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if meta.permissions().mode() & 0o111 != 0 {
                    return Some(cand);
                }
            }
            #[cfg(not(unix))]
            return Some(cand);
        }
    }
    None
}

fn file_stamp(p: &Path) -> Option<(u128, u64)> {
    let m = fs::metadata(p).ok()?;
    let mt = m
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());
    Some((mt, m.len()))
}

fn cache_file_path(home: Option<&str>, cmd: &str, subcmd: Option<&str>) -> Option<PathBuf> {
    let base = match std::env::var("XDG_CACHE_HOME") {
        Ok(xdg) if !xdg.trim().is_empty() => PathBuf::from(xdg).join("blaze-shell/cli-specs"),
        Ok(_) | Err(_) => PathBuf::from(home?).join(".cache/blaze-shell/cli-specs"),
    };
    let name = match subcmd {
        Some(s) => format!("{cmd}__{s}.spec"),
        None => format!("{cmd}.spec"),
    };
    Some(base.join(name))
}

fn load_disk_cache<'a>(
    home: Option<&str>,
    cmd: &str,
    subcmd: Option<&str>,
    bin_mtime: u128,
    bin_len: u64,
    alloc: Alloc<'a>,
) -> Option<CliSpec<'a>> {
    let path = cache_file_path(home, cmd, subcmd)?;
    let raw = read_text_limited(&path, MAX_SPEC_FILE_BYTES).ok()?;
    decode_cache_in(cmd, &raw, bin_mtime, bin_len, alloc)
}

fn save_disk_cache(
    home: Option<&str>,
    cmd: &str,
    subcmd: Option<&str>,
    bin_mtime: u128,
    bin_len: u64,
    spec: &CliSpec<'_>,
    alloc: Alloc<'_>,
) {
    let Some(path) = cache_file_path(home, cmd, subcmd) else {
        return;
    };
    let encoded = encode_cache_in(spec, bin_mtime, bin_len, alloc);
    if let Err(e) = crate::config::replace_cache(&path, encoded.as_str().as_bytes()) {
        eprintln!("blaze-shell: cannot write {}: {e}", path.display());
    }
}

#[cfg(test)]
mod tests {
    use super::{Duration, Path, lookup_man_summary_nonblocking, probe_names, run_bounded};
    #[cfg(target_os = "macos")]
    use super::{Instant, spec_revision};

    #[test]
    fn help_drains_both_streams_and_keeps_a_utf8_prefix() {
        let script = "printf '%262143s界' x; printf '%1048576s' y >&2";
        let Some(output) = run_bounded(Path::new("/bin/sh"), &["-c", script], Duration::from_secs(3)) else {
            panic!("help probe must drain before waiting");
        };
        assert_eq!(output.len(), 262143);
        assert!(output.ends_with('x'));
    }

    #[test]
    fn both_probe_paths_reject_option_like_or_malformed_topics() {
        for cmd in ["-rf", "/bin/--help", "bad cmd", "x\0y"] {
            assert!(probe_names(cmd, None).is_none());
        }
        assert_eq!(probe_names("/usr/bin/c++", Some("build")), Some(("c++", Some("build"))));
    }

    #[test]
    fn lookup_man_summary_rejects_invalid_command_names() {
        assert_eq!(lookup_man_summary_nonblocking("", None), None);
        assert_eq!(lookup_man_summary_nonblocking("-rf", None), None);
        assert_eq!(lookup_man_summary_nonblocking(".hidden", None), None);
        assert_eq!(lookup_man_summary_nonblocking("bad cmd", None), None);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn lookup_man_summary_populates_cache_and_bumps_revision() {
        let rev_before = spec_revision();
        let initial = lookup_man_summary_nonblocking("ls", None);
        if initial.is_some() {
            return;
        }
        let deadline = Instant::now() + Duration::from_secs(3);
        let mut resolved = None;
        while Instant::now() < deadline {
            if let Some(summary) = lookup_man_summary_nonblocking("ls", None) {
                resolved = Some(summary);
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(
            spec_revision() > rev_before,
            "expected spec_revision() to advance after background man probe"
        );
        assert!(
            resolved.as_deref().is_some_and(|s| !s.is_empty()),
            "expected non-empty man NAME summary for `ls`"
        );
    }
}
