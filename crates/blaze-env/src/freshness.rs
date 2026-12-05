//! Non-blocking 0-ms-RTT loud outdated-Blaze detector (`check_blaze_freshness`, Rule 100).
//!
//! Reads ONLY locally cached `latest-stable.json` + local repo/global lockfiles — NEVER blocks
//! a user command on network RTT. Emits a loud, unmistakable warning banner naming the exact
//! one-command fix (`blaze update` or `blaze env update`) whenever the running binary is behind
//! or mismatches the active repo pin.

#![blaze::sans_io]

use blaze_text::{Put, Writes};

/// Default local cache freshness TTL for `~/.blaze/latest-stable.json` (6 hours).
pub const DEFAULT_STABLE_TTL_SECS: u64 = 6 * 3600;

/// Parsed Blaze release/calver version (`0.20261203.0`, `v0.20261203.0`, `0.2-dev`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BlazeVersion {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
    /// Stable releases (`is_release = true`) order strictly after `-dev` of the same `(major, minor, patch)`.
    pub is_release: bool,
}

impl BlazeVersion {
    /// Parses a Blaze version string (`0.20261203.0`, `v0.20261203.0`, `0.2-dev`, `0.2`).
    pub fn parse(raw: &str) -> Option<BlazeVersion> {
        let s = raw.trim();
        let s = s.strip_prefix('v').unwrap_or(s);
        let (core, is_release) = match s.split_once('-') {
            Some((prefix, _pre)) => (prefix, false),
            None => (s, true),
        };
        let mut parts = core.split('.');
        let major = parse_u64_dec(parts.next()?)?;
        let minor = parse_u64_dec(parts.next()?)?;
        let patch = match parts.next() {
            Some(p) => parse_u64_dec(p)?,
            None => 0,
        };
        if parts.next().is_some() {
            return None;
        }
        Some(BlazeVersion { major, minor, patch, is_release })
    }
}

fn parse_u64_dec(raw: &str) -> Option<u64> {
    let mut val: u64 = 0;
    let mut saw = false;
    for &b in raw.as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        saw = true;
        val = val.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    if saw { Some(val) } else { None }
}

/// Locally cached latest stable Blaze release metadata (`~/.blaze/latest-stable.json`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CachedLatestStable<'a> {
    pub version: &'a str,
    pub fetched_unix_secs: u64,
    pub ttl_secs: u64,
}

impl<'a> CachedLatestStable<'a> {
    /// Returns `true` when `now_unix_secs` is within `ttl_secs` of `fetched_unix_secs`.
    #[inline]
    pub const fn is_fresh(&self, now_unix_secs: u64) -> bool {
        now_unix_secs.saturating_sub(self.fetched_unix_secs) <= self.ttl_secs
    }
}

/// Outcome of comparing the running `blaze` binary against repo pin, global pin, and cached latest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FreshnessStatus<'a> {
    /// Running binary matches active pins and is not behind cached latest stable.
    Current,
    /// Running binary does not match the active repository's pinned `blaze.lock` version!
    RepoVersionMismatch { running: &'a str, pinned: &'a str },
    /// Running binary is older than the user's global `~/.blaze/env.lock` pin.
    BehindGlobal { running: &'a str, pinned: &'a str },
    /// Running binary is older than the locally cached latest stable release.
    OutdatedVsStable { running: &'a str, latest: &'a str },
}

/// Compares `(running_version, repo_pinned, global_pinned, cached_latest)` with 0 ms blocking IO.
///
/// Precedence:
/// 1. `RepoVersionMismatch`: active repo pins a specific `blaze` version that differs from `running`.
/// 2. `BehindGlobal`: `running < global_pinned`.
/// 3. `OutdatedVsStable`: cached latest stable is fresh (within TTL) and `running < latest`.
/// 4. `Current`: otherwise silent.
pub fn check_blaze_freshness<'a>(
    running_version: &'a str,
    repo_pinned_version: Option<&'a str>,
    global_pinned_version: Option<&'a str>,
    cached_latest_stable: Option<&CachedLatestStable<'a>>,
    now_unix_secs: u64,
) -> FreshnessStatus<'a> {
    let running_clean = running_version.trim();
    let running_parsed = BlazeVersion::parse(running_clean);

    if let Some(pinned) = repo_pinned_version.map(str::trim).filter(|s| !s.is_empty()) {
        let same = match (running_parsed, BlazeVersion::parse(pinned)) {
            (Some(r), Some(p)) => r == p,
            _ => running_clean == pinned,
        };
        if !same {
            return FreshnessStatus::RepoVersionMismatch { running: running_clean, pinned };
        }
    }

    if let Some(pinned) = global_pinned_version.map(str::trim).filter(|s| !s.is_empty()) {
        let behind = match (running_parsed, BlazeVersion::parse(pinned)) {
            (Some(r), Some(p)) => r < p,
            _ => running_clean != pinned,
        };
        if behind {
            return FreshnessStatus::BehindGlobal { running: running_clean, pinned };
        }
    }

    if let Some(cached) = cached_latest_stable {
        let latest = cached.version.trim();
        if !latest.is_empty() && cached.is_fresh(now_unix_secs) {
            let outdated = match (running_parsed, BlazeVersion::parse(latest)) {
                (Some(r), Some(l)) => r < l,
                _ => false,
            };
            if outdated {
                return FreshnessStatus::OutdatedVsStable { running: running_clean, latest };
            }
        }
    }

    FreshnessStatus::Current
}

/// Renders a LOUD, unmistakable warning banner naming the exact 1-command fix.
/// Returns `false` and writes nothing when `status` is [`FreshnessStatus::Current`].
pub fn render_freshness_banner<P: Put + ?Sized>(
    status: &FreshnessStatus<'_>,
    color: bool,
    out: &mut P,
) -> bool {
    let (headline, detail_label, target_ver, running_ver, fix_cmd) = match *status {
        FreshnessStatus::Current => return false,
        FreshnessStatus::RepoVersionMismatch { running, pinned } => (
            "WARNING: BLAZE VERSION MISMATCH WITH REPO LOCKFILE",
            "repo pinned",
            pinned,
            running,
            "blaze env update",
        ),
        FreshnessStatus::BehindGlobal { running, pinned } => (
            "WARNING: BLAZE IS BEHIND YOUR GLOBAL PIN",
            "global pin ",
            pinned,
            running,
            "blaze update",
        ),
        FreshnessStatus::OutdatedVsStable { running, latest } => (
            "WARNING: OUTDATED BLAZE BINARY DETECTED",
            "latest     ",
            latest,
            running,
            "blaze update",
        ),
    };

    if color {
        out.str("\x1b[1;33m");
    }
    out.str("========================================================================\n");
    out.str("  ").str(headline).byte(b'\n');
    out.str("  running    : ").str(running_ver).byte(b'\n');
    out.str("  ").str(detail_label).str(": ").str(target_ver).byte(b'\n');
    out.str("  fix now    : ").str(fix_cmd).byte(b'\n');
    out.str("========================================================================\n");
    if color {
        out.str("\x1b[0m");
    }
    true
}

/// Encodes [`CachedLatestStable`] into canonical deterministic JSON (`~/.blaze/latest-stable.json`).
pub fn encode_latest_stable_json<P: Put + ?Sized>(cached: &CachedLatestStable<'_>, out: &mut P) {
    out.str("{\"version\":\"")
        .str(cached.version)
        .str("\",\"fetched_unix_secs\":")
        .int(cached.fetched_unix_secs)
        .str(",\"ttl_secs\":")
        .int(cached.ttl_secs)
        .str("}\n");
}

/// Zero-alloc parser for `~/.blaze/latest-stable.json`.
pub fn parse_latest_stable_json(raw: &str) -> Option<CachedLatestStable<'_>> {
    let version = extract_json_str_field(raw, "\"version\"")?;
    let fetched_unix_secs = extract_json_u64_field(raw, "\"fetched_unix_secs\"")?;
    let ttl_secs =
        extract_json_u64_field(raw, "\"ttl_secs\"").unwrap_or(DEFAULT_STABLE_TTL_SECS);
    Some(CachedLatestStable { version, fetched_unix_secs, ttl_secs })
}

fn extract_json_str_field<'a>(raw: &'a str, key: &str) -> Option<&'a str> {
    let start = raw.find(key)? + key.len();
    let rest = raw.get(start..)?.trim_start();
    let rest = rest.strip_prefix(':')?.trim_start();
    let rest = rest.strip_prefix('"')?;
    let end = rest.find('"')?;
    rest.get(..end)
}

fn extract_json_u64_field(raw: &str, key: &str) -> Option<u64> {
    let start = raw.find(key)? + key.len();
    let rest = raw.get(start..)?.trim_start();
    let rest = rest.strip_prefix(':')?.trim_start();
    let end = rest
        .bytes()
        .position(|b| !b.is_ascii_digit())
        .unwrap_or(rest.len());
    parse_u64_dec(rest.get(..end)?)
}
