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
            Some((prefix, pre)) => {
                if pre.is_empty() || !pre.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'+')) {
                    return None;
                }
                (prefix, false)
            }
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
        val = val.checked_mul(10)?.checked_add(u64::from(b.checked_sub(b'0')?))?;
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
        now_unix_secs >= self.fetched_unix_secs
            && now_unix_secs - self.fetched_unix_secs <= self.ttl_secs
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
            (Some(r), Some(p)) => r == p && running_clean.split_once('-').map(|(_, s)| s)
                == pinned.split_once('-').map(|(_, s)| s),
            (None, Some(_)) | (Some(_), None) | (None, None) => running_clean == pinned,
        };
        if !same {
            return FreshnessStatus::RepoVersionMismatch { running: running_clean, pinned };
        }
    }

    if let Some(pinned) = global_pinned_version.map(str::trim).filter(|s| !s.is_empty()) {
        let behind = match (running_parsed, BlazeVersion::parse(pinned)) {
            (Some(r), Some(p)) => r < p,
            (None, Some(_)) | (Some(_), None) | (None, None) => running_clean != pinned,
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
                (None, Some(_)) | (Some(_), None) | (None, None) => false,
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
    out.str("  running    : ");
    write_version(running_ver, out);
    out.str("  ").str(detail_label).str(": ");
    write_version(target_ver, out);
    out.str("  fix now    : ").str(fix_cmd).byte(b'\n');
    out.str("========================================================================\n");
    if color {
        out.str("\x1b[0m");
    }
    true
}

fn write_version<P: Put + ?Sized>(version: &str, out: &mut P) {
    for ch in version.chars() {
        out.char(if ch.is_control() { '\u{fffd}' } else { ch });
    }
    out.byte(b'\n');
}

/// Encodes [`CachedLatestStable`] into canonical deterministic JSON (`~/.blaze/latest-stable.json`).
pub fn encode_latest_stable_json<P: Put + ?Sized>(cached: &CachedLatestStable<'_>, out: &mut P) {
    out.str("{\"version\":")
        .json_str(cached.version)
        .str(",\"fetched_unix_secs\":")
        .int(cached.fetched_unix_secs)
        .str(",\"ttl_secs\":")
        .int(cached.ttl_secs)
        .str("}\n");
}

/// Zero-alloc decoder for the flat cache schema. A borrowed version cannot
/// represent JSON escapes, so require the plain version spelling emitted for
/// valid releases. Only an absent TTL receives the schema default.
pub fn parse_latest_stable_json(raw: &str) -> Option<CachedLatestStable<'_>> {
    let mut rest = json_ws(raw).strip_prefix('{')?;
    let mut version = None;
    let mut fetched = None;
    let mut ttl = None;
    loop {
        let (key, tail) = json_ws(rest).strip_prefix('"')?.split_once('"')?;
        rest = json_ws(json_ws(tail).strip_prefix(':')?);
        match key {
            "version" if version.is_none() => {
                let (value, tail) = rest.strip_prefix('"')?.split_once('"')?;
                if value != value.trim() || !BlazeVersion::parse(value)?.is_release {
                    return None;
                }
                version = Some(value);
                rest = tail;
            }
            "fetched_unix_secs" if fetched.is_none() => {
                let (value, tail) = json_uint(rest)?;
                fetched = Some(value);
                rest = tail;
            }
            "ttl_secs" if ttl.is_none() => {
                let (value, tail) = json_uint(rest)?;
                ttl = Some(value);
                rest = tail;
            }
            _ => return None,
        }
        rest = json_ws(rest);
        if let Some(tail) = rest.strip_prefix('}') {
            if !json_ws(tail).is_empty() {
                return None;
            }
            break;
        }
        rest = rest.strip_prefix(',')?;
    }
    Some(CachedLatestStable {
        version: version?,
        fetched_unix_secs: fetched?,
        ttl_secs: ttl.unwrap_or(DEFAULT_STABLE_TTL_SECS),
    })
}

fn json_ws(raw: &str) -> &str {
    raw.trim_start_matches([' ', '\t', '\r', '\n'])
}

fn json_uint(raw: &str) -> Option<(u64, &str)> {
    let end = raw.bytes().take_while(u8::is_ascii_digit).count();
    let digits = raw.get(..end)?;
    let tail = raw.get(end..)?;
    if digits.len() > 1 && digits.starts_with('0') {
        return None;
    }
    Some((parse_u64_dec(digits)?, tail))
}
