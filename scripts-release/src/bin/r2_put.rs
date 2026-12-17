#![forbid(unsafe_code)]

//! Plan release, native, sysroot, or channel objects for R2. Upload only with `run: true`.

use std::{
    collections::BTreeMap,
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{SystemTime, UNIX_EPOCH},
};

use blaze_fetch::digest::{Algo, Hashed, Hashing};
use blaze_hex::Hex;
use blaze_mem::{Kept, Tag};
use blaze_remote::store_bundle::{BUNDLE_HEADER_LEN, StoreBundleLimits, StreamBundleDecoder};
use blaze_script::{
    TempDir, expect, fail, fan_out,
    input::{self, Fields, Input, InputError},
};
use blaze_sha256::{digest, hmac};

// https://developers.cloudflare.com/r2/platform/limits/ (single PUT, footnote 4).
const MAX_PUT: u64 = (5_u64 << 30) - (5_u64 << 20);
const MAX_KEY: usize = 1024;
const SCRIPT: &str = "r2_put";
const BUCKET: &str = "blaze-releases";
const IMMUTABLE: &str = "public,max-age=31536000,immutable";
const FRESH: &str = "public,max-age=60";
const B3SUMS_SINCE: u32 = 20_261_031;
const SIGNED_HEADERS: &str = "cache-control;content-type;host;x-amz-content-sha256;x-amz-date";

struct Args {
    kind: String,
    dir: String,
    tag: String,
    pin: String,
    run: bool,
    canary_only: bool,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["kind", "dir", "tag", "pin", "run", "canary_only"];

    fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
        Ok(Self {
            kind: f.one_of("kind", &["release", "native", "channels", "sysroot"], None)?,
            dir: f.str("dir", None)?,
            tag: f.str("tag", Some(""))?,
            pin: f.str("pin", Some(""))?,
            run: f.bool("run", Some(false))?,
            canary_only: f.bool("canary_only", Some(false))?,
        })
    }
}

struct Put {
    key: String,
    path: PathBuf,
    cache: &'static str,
    content_type: &'static str,
    hashes: Hashed,
}

fn content_type(name: &str) -> &'static str {
    if name.ends_with(".gz") {
        "application/gzip"
    } else if name.ends_with(".bzex01") {
        "application/octet-stream"
    } else if name.ends_with(".tar.xz") {
        "application/x-xz"
    } else {
        "text/plain"
    }
}

fn digits(part: &str) -> bool {
    !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit())
}

fn version(text: &str) -> bool {
    let mut parts = text.split('.');
    parts.next().is_some_and(digits)
        && parts.next().is_some_and(digits)
        && parts.next().is_none_or(digits)
        && parts.next().is_none()
}

fn tag(text: &str) -> bool {
    text.strip_prefix('v').is_some_and(version)
}

fn requires_b3sums(tag: &str) -> bool {
    // Keep the numeric version grammar. Only real dated canaries get the legacy exception.
    let Some((date, _)) = tag.strip_prefix("v0.").and_then(|rest| rest.split_once('.')) else {
        return true;
    };
    if date.len() != 8 || !digits(date) {
        return true;
    }
    let Ok(date) = date.parse::<u32>() else { return true };
    let year = date / 10_000;
    let leap = year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400));
    let days = match date / 100 % 100 {
        2 if leap => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        _ => return true,
    };
    date >= B3SUMS_SINCE || year == 0 || !(1..=days).contains(&(date % 100))
}

fn lower_hex(text: &str, len: usize) -> bool {
    text.len() == len && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn valid_triple(triple: &str) -> bool {
    let Some((arch, platform)) = triple.split_once('-') else {
        return false;
    };
    let part_byte = |b: u8| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_';
    !arch.is_empty()
        && arch.bytes().all(part_byte)
        && platform.split('-').all(|part| !part.is_empty() && part.bytes().all(part_byte))
}

/// Splits a versioned release asset filename into `(prefix, tag, triple)` when it matches one of
/// Blaze's canonical release binary/sysroot asset forms.
fn split_tagged_asset(name: &str) -> Option<(&'static str, &str, &str)> {
    let without_sha = name.strip_suffix(".sha256");
    let base = without_sha.unwrap_or(name);
    let (prefix, rest) = if let Some(r) = base.strip_prefix("blaze-launcher-") {
        ("blaze-launcher-", r)
    } else if let Some(r) = base.strip_prefix("blaze-fact-shim-") {
        ("blaze-fact-shim-", r)
    } else if let Some(r) = base.strip_prefix("blaze-") {
        ("blaze-", r)
    } else if let Some(r) = base.strip_prefix("sysroot-") {
        ("sysroot-", r)
    } else {
        return None;
    };

    let stem = if prefix == "sysroot-" {
        rest.strip_suffix(".bzex01")?
    } else if let Some(s) = rest
        .strip_suffix(".tar.gz")
        .or_else(|| rest.strip_suffix(".tar.xz"))
        .or_else(|| rest.strip_suffix(".exe.gz"))
        .or_else(|| rest.strip_suffix(".gz"))
    {
        s
    } else if without_sha.is_some() {
        // Uncompressed binary `.sha256` sidecar (e.g. `blaze-v0.3-aarch64-apple-darwin.sha256`
        // or `blaze-v0.3-x86_64-pc-windows-msvc.exe.sha256`).
        rest.strip_suffix(".exe").unwrap_or(rest)
    } else {
        return None;
    };

    let (asset_tag, triple) = stem.split_once('-')?;
    (tag(asset_tag) && valid_triple(triple)).then_some((prefix, asset_tag, triple))
}

fn release_asset(name: &str) -> bool {
    if matches!(name, "SHA256SUMS" | "B3SUMS") {
        return true;
    }
    if let Some(hex) = name.strip_prefix("library-").and_then(|s| s.strip_suffix(".tar.xz")) {
        return lower_hex(hex, 64);
    }
    split_tagged_asset(name).is_some()
}

fn native_digest(name: &str) -> Option<&str> {
    let (stem, hex) = name.strip_suffix(".tar.xz")?.rsplit_once('-')?;
    (!stem.is_empty()
        && stem.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
        && lower_hex(hex, 16))
        .then_some(hex)
}

fn files(root: &Path, recursive: bool) -> io::Result<Vec<PathBuf>> {
    let mut dirs = vec![root.to_path_buf()];
    let mut found = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            if entry.file_name().to_str().is_none() || (!kind.is_file() && !kind.is_dir()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("expected a regular file or directory with UTF-8 name: {:?}", entry.path()),
                ));
            }
            if kind.is_file() {
                found.push(entry.path());
            } else if recursive && kind.is_dir() {
                dirs.push(entry.path());
            }
        }
    }
    found.sort_unstable();
    Ok(found)
}

fn upload_size(path: &Path) -> Result<u64, String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("reading metadata for {path:?}: {e}"))?;
    if !meta.is_file() || !(1..=MAX_PUT).contains(&meta.len()) {
        return Err(format!("{path:?}: expected a nonempty regular file of at most {MAX_PUT} bytes"));
    }
    Ok(meta.len())
}

fn verify_bzex01(
    path: &Path,
    expected_pin: Option<&str>,
    expected_target: &str,
) -> Result<(Hashed, String), String> {
    // Authenticate the directory, each compressed segment and executable page accounting
    // while hashing the same bytes. Kept frees decode scratch at each segment boundary.
    let mut decoder = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, Kept(Tag::Store));
    let hashes = hash_file(path, |chunk| {
        decoder.feed_with(chunk, |_| Ok(()))
            .map_err(|e| format!("{path:?}: invalid BZEX01: {e}"))?;
        Ok(())
    })?;
    let header = decoder.finish().map_err(|e| format!("{path:?}: incomplete BZEX01: {e}"))?;
    let tc = header.toolchain.as_str();
    let target = header.target.as_str();
    if header.namespace != blaze_remote::read::Namespace::PUBLIC
        || header.cfg.as_str() != "release" || !lower_hex(tc, 64)
    {
        return Err(format!("{path:?}: expected a public release BZEX01 with a 64-hex toolchain pin"));
    }
    if let Some(pin) = expected_pin {
        if tc != pin {
            return Err(format!("{path:?}: BZEX01 header toolchain {tc} disagrees with requested pin {pin}"));
        }
    }
    if target != expected_target {
        return Err(format!(
            "{}: BZEX01 header target {target} disagrees with filename triple {expected_target}",
            path.display()
        ));
    }
    Ok((hashes, tc.to_owned()))
}

fn planned(args: &Args) -> Result<Vec<Put>, String> {
    let root = fs::canonicalize(&args.dir)
        .map_err(|e| format!("resolving upload directory {:?}: {e}", args.dir))?;
    let root = root.as_path();
    if !fs::symlink_metadata(root).map_err(|e| format!("reading {root:?}: {e}"))?.is_dir() {
        return Err(format!("{root:?} is not a regular directory"));
    }
    let (prefix, cache, paths) = match args.kind.as_str() {
        "release" => {
            if !tag(&args.tag) {
                return Err(format!("a release's tag is vMAJOR.MINOR[.PATCH], got {:?}", args.tag));
            }
            let assets =
                files(root, false).map_err(|e| format!("reading {}: {e}", root.display()))?;
            let assets: Vec<_> = assets
                .into_iter()
                .filter(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(release_asset))
                .collect();
            for sum in ["SHA256SUMS", "B3SUMS"] {
                if (sum == "SHA256SUMS" || requires_b3sums(&args.tag))
                    && !assets.iter().any(|p| p.file_name().is_some_and(|n| n == sum))
                {
                    return Err(format!("{} has no {sum} for {}", root.display(), args.tag));
                }
            }
            for path in &assets {
                let name = path.file_name().and_then(|n| n.to_str())
                    .ok_or_else(|| format!("invalid filename: {path:?}"))?;
                if split_tagged_asset(name).is_some_and(|(_, asset_tag, _)| asset_tag != args.tag) {
                    return Err(format!(
                        "{} contains {name}, which is not an asset of {}",
                        root.display(),
                        args.tag
                    ));
                }
            }
            (args.tag.as_str(), IMMUTABLE, assets)
        }
        "native" => {
            let archives =
                files(root, true).map_err(|e| format!("reading {}: {e}", root.display()))?;
            let archives: Vec<_> = archives
                .into_iter()
                .filter(|p| {
                    p.file_name().is_some_and(|n| n.as_encoded_bytes().ends_with(b".tar.xz"))
                })
                .collect();
            if archives.is_empty() {
                return Err(format!("{} has no native archive (*.tar.xz)", root.display()));
            }
            ("native", IMMUTABLE, archives)
        }
        "channels" => {
            let channels: &[&str] =
                if args.canary_only { &["canary"] } else { &["stable", "canary"] };
            let paths = channels.iter().map(|channel| root.join(channel)).collect();
            ("channels", FRESH, paths)
        }
        "sysroot" => {
            if !lower_hex(&args.pin, 64) {
                return Err(format!(
                    "sysroot upload requires a 64-hex toolchain pin, got {:?}",
                    args.pin
                ));
            }
            if !tag(&args.tag) {
                return Err(format!("sysroot upload requires tag vMAJOR.MINOR[.PATCH], got {:?}", args.tag));
            }
            let found = files(root, false).map_err(|e| format!("reading {}: {e}", root.display()))?;
            let mut puts = Vec::new();
            for path in found {
                let name = path.file_name().and_then(|n| n.to_str())
                    .ok_or_else(|| format!("invalid filename: {path:?}"))?;
                if name.ends_with(".sha256") {
                    continue;
                }
                let Some((prefix, asset_tag, triple)) = split_tagged_asset(name) else {
                    continue;
                };
                if prefix != "sysroot-" || asset_tag != args.tag {
                    continue;
                }
                let (hashes, _) = verify_bzex01(&path, Some(&args.pin), triple)?;
                let key = format!("sysroot/{}/sysroot-{triple}.bzex01", args.pin);
                puts.push(Put {
                    key,
                    path,
                    // Alias keyed by toolchain pin (not release tag) uses short CDN TTL so newer
                    // releases on the same pin never collide under `immutable`.
                    cache: FRESH,
                    content_type: "application/octet-stream",
                    hashes,
                });
            }
            if puts.is_empty() {
                return Err(format!(
                    "{} has no sysroot-{}-<target>.bzex01 bundles",
                    root.display(),
                    args.tag
                ));
            }
            return sorted_puts(puts);
        }
        other => return Err(format!("unknown upload kind {other:?}")),
    };

    let mut pin = (!args.pin.is_empty()).then(|| args.pin.clone());
    let mut puts = Vec::with_capacity(paths.len().min(4096));
    for path in paths {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| format!("invalid filename: {}", path.display()))?;
        let key = format!("{prefix}/{name}");
        let content_type = content_type(name);
        let hashes = if prefix == "channels" {
            let text = read_text(&path, 1024)?;
            if !text.strip_suffix('\n').is_some_and(version) {
                return Err(format!("{path:?} must contain a version and a newline"));
            }
            Hashed::of(Algo::Sha256, text.as_bytes())
        } else if name.ends_with(".bzex01") {
            let (_, _, triple) = split_tagged_asset(name)
                .ok_or_else(|| format!("invalid sysroot filename: {path:?}"))?;
            // One pin across all targets, even when the caller omitted it.
            let (hashes, toolchain) = verify_bzex01(&path, pin.as_deref(), triple)?;
            pin = Some(toolchain);
            hashes
        } else if prefix == "native" {
            let short = native_digest(name)
                .ok_or_else(|| format!("{name}: expected a native archive ending in 16 lowercase hex digits and .tar.xz"))?;
            let hashes = hash_file(&path, |_| Ok(()))?;
            if !hashes.digest.hex().as_str().starts_with(short) {
                return Err(format!("{name}: native archive SHA-256 prefix mismatch"));
            }
            hashes
        } else {
            hash_file(&path, |_| Ok(()))?
        };
        puts.push(Put { key, path, cache, content_type, hashes });
    }
    if args.kind == "release" {
        verify_inventory(root, &puts, &args.tag, pin.as_deref())?;
    }
    sorted_puts(puts)
}

fn sorted_puts(mut puts: Vec<Put>) -> Result<Vec<Put>, String> {
    if let Some(put) = puts.iter().find(|put| put.key.len() > MAX_KEY) {
        return Err(format!("R2 key for {:?} exceeds {MAX_KEY} bytes", put.path));
    }
    puts.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    for (left, right) in puts.iter().zip(puts.iter().skip(1)) {
        if left.key == right.key {
            return Err(format!("two files for one key: {}", left.key));
        }
    }
    Ok(puts)
}

struct Config {
    endpoint: String,
    host: String,
    access_key_id: String,
    secret_access_key: String,
}

impl Config {
    fn from_env() -> Result<Self, String> {
        let read = |name: &str| {
            let value = std::env::var(name).map_err(|e| match e {
                std::env::VarError::NotPresent => format!("missing environment variable {name}"),
                std::env::VarError::NotUnicode(_) => format!("{name} is not UTF-8"),
            })?;
            if value.is_empty() || !value.bytes().all(|b| b.is_ascii_graphic()) {
                return Err(format!("{name} must contain only visible ASCII without spaces"));
            }
            Ok(value)
        };
        let endpoint = read("R2_ENDPOINT")?;
        let access_key_id = read("R2_ACCESS_KEY_ID")?;
        let secret_access_key = read("R2_SECRET_ACCESS_KEY")?;
        if access_key_id.len() > 128
            || !access_key_id.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
        {
            return Err("invalid R2_ACCESS_KEY_ID".to_owned());
        }
        let endpoint = endpoint.trim_end_matches('/').to_owned();
        let host = endpoint
            .strip_prefix("https://")
            .filter(|host| valid_host(host))
            .ok_or_else(|| "R2_ENDPOINT must be https://host[:port]".to_owned())?
            .to_owned();
        Ok(Self { endpoint, host, access_key_id, secret_access_key })
    }
}

fn valid_host(host: &str) -> bool {
    let valid_port = |p: &str| digits(p) && p.parse::<u16>().is_ok_and(|n| n != 0);
    if let Some(ip) = host.strip_prefix('[') {
        let Some((address, suffix)) = ip.split_once(']') else { return false };
        return address.parse::<std::net::Ipv6Addr>().is_ok()
            && (suffix.is_empty() || suffix.strip_prefix(':').is_some_and(valid_port));
    }
    let (name, port) = host.split_once(':').map_or((host, None), |(n, p)| (n, Some(p)));
    port.is_none_or(valid_port)
        && name.len() <= 253
        && name.split('.').all(|label| {
            !label.is_empty() && label.len() <= 63 && !label.starts_with('-')
                && !label.ends_with('-')
                && label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
        })
}

fn read_text(path: &Path, limit: u64) -> Result<String, String> {
    let size = upload_size(path)?;
    if size > limit {
        return Err(format!("{path:?}: metadata exceeds {limit} bytes"));
    }
    let mut text = String::new();
    let limit = size.checked_add(1).ok_or_else(|| format!("{path:?}: read limit overflow"))?;
    fs::File::open(path).and_then(|file| file.take(limit).read_to_string(&mut text))
        .map_err(|e| format!("reading {path:?}: {e}"))?;
    let actual = u64::try_from(text.len()).map_err(|e| format!("{path:?}: metadata length: {e}"))?;
    if actual != size {
        return Err(format!("{path:?}: size changed while reading"));
    }
    Ok(text)
}

fn hash_file(path: &Path, mut consume: impl FnMut(&[u8]) -> Result<(), String>) -> Result<Hashed, String> {
    let size = upload_size(path)?;
    let limit = size.checked_add(1).ok_or_else(|| format!("{path:?}: read limit overflow"))?;
    let mut file = fs::File::open(path).map_err(|e| format!("opening {path:?}: {e}"))?.take(limit);
    let mut hash = Hashing::new(Algo::Sha256);
    let mut buf = [0; 64 * 1024];
    loop {
        let count = file.read(&mut buf).map_err(|e| format!("reading {path:?}: {e}"))?;
        if count == 0 {
            break;
        }
        let chunk = buf.get(..count).ok_or_else(|| format!("{path:?}: invalid read length"))?;
        hash.update(chunk);
        consume(chunk)?;
    }
    let hashes = hash.finish();
    if hashes.len != size {
        return Err(format!("{path:?}: size changed while hashing"));
    }
    Ok(hashes)
}

fn checksums(put: &Put) -> Result<BTreeMap<String, String>, String> {
    let text = read_text(&put.path, 4 << 20)?;
    if Hashed::of(Algo::Sha256, text.as_bytes()) != put.hashes {
        return Err(format!("{} changed while checking sums", put.key));
    }
    let mut rows = BTreeMap::new();
    for line in text.lines() {
        // Match the two-space checksum format emitted by library_archive.
        let (hash, name) = line.split_once("  ")
            .ok_or_else(|| format!("{}: invalid checksum separator", put.key))?;
        if !lower_hex(hash, 64) || name.is_empty() || name.chars().any(char::is_whitespace)
            || rows.insert(name.to_owned(), hash.to_owned()).is_some()
        {
            return Err(format!("{}: invalid or duplicate checksum row", put.key));
        }
    }
    Ok(rows)
}

// Never open paths supplied by a checksum file. Compare only against independently planned names.
fn verify_inventory(root: &Path, puts: &[Put], tag: &str, pin: Option<&str>) -> Result<(), String> {
    let mut files = BTreeMap::new();
    for put in puts {
        let name = put.path.file_name().and_then(|s| s.to_str())
            .ok_or_else(|| format!("invalid asset name: {:?}", put.path))?;
        files.insert(name, put);
    }
    let mut sha = checksums(files.get("SHA256SUMS").ok_or_else(|| "missing SHA256SUMS".to_owned())?)?;
    let mut b3 = files.get("B3SUMS").map(|put| checksums(put)).transpose()?;
    // The signed CI inventory includes the provenance, library and sidecar files. The
    // standalone sums generator covers binaries, sysroots and raw executable digests.
    let signed_inventory = sha.contains_key("source-closure.tsv") || root.join("source-closure.tsv")
        .try_exists().map_err(|e| format!("checking source-closure.tsv under {root:?}: {e}"))?;
    if signed_inventory {
        let closure = read_text(&root.join("source-closure.tsv"), 4 << 20)?;
        let hash = Hex(&digest(closure.as_bytes())).to_string();
        if sha.remove("source-closure.tsv") != Some(hash) {
            return Err("source-closure.tsv: SHA256SUMS mismatch".to_owned());
        }
        let mut releases = closure.lines().filter_map(|line| line.strip_prefix("release\t"));
        let mut pins = closure.lines().filter_map(|line| line.strip_prefix("toolchain-pin\t"));
        if releases.next() != Some(tag) || releases.next().is_some() {
            return Err(format!("source-closure.tsv: expected one release entry for {tag}"));
        }
        let declared = pins.next().ok_or_else(|| "source-closure.tsv: missing toolchain-pin".to_owned())?;
        if !lower_hex(declared, 64) || pins.next().is_some() || pin.is_some_and(|p| p != declared) {
            return Err("source-closure.tsv: duplicate, malformed or mismatched toolchain-pin".to_owned());
        }
    }
    let mut payload = false;
    for (&name, put) in &files {
        if matches!(name, "SHA256SUMS" | "B3SUMS") {
            continue;
        }
        let sidecar = name.strip_suffix(".sha256");
        let binary = sidecar.is_none() && !name.starts_with("library-");
        if signed_inventory || binary || sha.contains_key(name) {
            if sha.remove(name).as_deref() != Some(put.hashes.digest.hex().as_str()) {
                return Err(format!("{name}: missing or incorrect SHA256SUMS entry"));
            }
        }
        if binary {
            payload = true;
            if let Some(rows) = &mut b3 {
                if rows.remove(name).as_deref() != Some(put.hashes.blake3.hex().as_str()) {
                    return Err(format!("{name}: missing or incorrect B3SUMS entry"));
                }
            }
        }
        if let Some(stem) = sidecar {
            let rows = checksums(put)?;
            let expected = if let Some(asset) = files.get(stem) {
                asset.hashes.digest.hex().as_str().to_owned()
            } else {
                if !files.contains_key(format!("{stem}.gz").as_str()) {
                    return Err(format!("{name}: no corresponding release asset"));
                }
                sha.remove(stem).ok_or_else(|| format!("{stem}: missing uncompressed SHA256SUMS entry"))?
            };
            if rows.len() != 1 || rows.get(stem) != Some(&expected) {
                return Err(format!("{name}: invalid SHA-256 sidecar for {stem}"));
            }
        }
    }
    if !payload || !sha.is_empty() || b3.as_ref().is_some_and(|rows| !rows.is_empty()) {
        return Err(format!("{root:?}: missing release payload or unmatched checksum rows"));
    }
    Ok(())
}

fn amz_timestamp(seconds: u64) -> Result<String, String> {
    if seconds > 253_402_300_799 {
        return Err("UTC clock exceeds SigV4 year 9999".to_owned());
    }
    // utc_of uses Howard Hinnant's civil_from_days.
    Ok(blaze_script::utc_of(seconds).replace(['-', ':'], ""))
}

fn encode_key(key: &str) -> String {
    let mut encoded = String::new();
    for byte in key.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'~' | b'-' | b'/') {
            encoded.push(char::from(byte));
        } else {
            encoded.push_str(&format!("%{byte:02X}"));
        }
    }
    encoded
}

fn canonical_put(uri: &str, headers: &str, signed_headers: &str, payload_hash: &str) -> String {
    format!("PUT\n{uri}\n\n{headers}\n{signed_headers}\n{payload_hash}")
}

fn sign(
    secret: &str,
    amz_date: &str,
    date_stamp: &str,
    region: &str,
    canonical: &str,
) -> (String, String) {
    let scope = format!("{date_stamp}/{region}/s3/aws4_request");
    let canonical_hash = Hex(&digest(canonical.as_bytes())).to_string();
    let string_to_sign = format!("AWS4-HMAC-SHA256\n{amz_date}\n{scope}\n{canonical_hash}");
    let date_key = hmac(format!("AWS4{secret}").as_bytes(), date_stamp.as_bytes());
    let region_key = hmac(&date_key, region.as_bytes());
    let service_key = hmac(&region_key, b"s3");
    let signing_key = hmac(&service_key, b"aws4_request");
    let signature = Hex(&hmac(&signing_key, string_to_sign.as_bytes())).to_string();
    (scope, signature)
}

fn authorization(access_key: &str, scope: &str, signed_headers: &str, signature: &str) -> String {
    format!(
        "AWS4-HMAC-SHA256 Credential={access_key}/{scope}, SignedHeaders={signed_headers}, Signature={signature}"
    )
}

fn header_line(config: &mut String, name: &str, value: &str) -> Result<(), String> {
    if value.chars().any(char::is_control) {
        return Err(format!("control character in {name} header"));
    }
    let escaped = value.replace('\\', "\\\\").replace('"', "\\\"");
    config.push_str(&format!("header = \"{name}: {escaped}\"\n"));
    Ok(())
}

// Only curl's numeric write-out fields are safe to report. A server can echo signed headers.
fn upload_result(bytes: &[u8], expected: u64) -> Result<(), String> {
    let fields = std::str::from_utf8(bytes).map_err(|e| format!("invalid curl status: {e}"))?;
    let (status, size) = fields.split_once(' ')
        .filter(|(code, size)| code.len() == 3 && digits(code) && digits(size))
        .ok_or_else(|| "invalid curl status".to_owned())?;
    let uploaded = size.parse::<u64>().map_err(|e| format!("HTTP {status}, invalid upload size: {e}"))?;
    if status != "200" || uploaded != expected {
        return Err(format!("HTTP {status}, uploaded {size} of {expected} bytes"));
    }
    Ok(())
}

// Curl reopens the path on retries. Stage only the bytes checked against the plan in
// a private directory, so a replacement of the input can never change what gets sent.
fn upload_hash(put: &Put, mut snapshot: impl Write) -> Result<String, String> {
    let hashes = hash_file(&put.path, |chunk| {
        snapshot.write_all(chunk).map_err(|e| format!("staging {}: {e}", put.key))
    })?;
    snapshot.flush().map_err(|e| format!("flushing staged {}: {e}", put.key))?;
    if hashes != put.hashes {
        return Err(format!("file changed since validation: {:?}", put.path));
    }
    Ok(put.hashes.digest.hex().as_str().to_owned())
}

fn upload(put: &Put, cfg: &Config) -> Result<(), String> {
    writeln!(io::stdout(), "{SCRIPT}: {} ({} bytes)", put.key, put.hashes.len)
        .map_err(|e| format!("reporting upload: {e}"))?;
    let staging = TempDir::new("bz-r2-").map_err(|e| format!("creating upload directory: {e}"))?;
    let path = std::path::absolute(staging.path().join("payload"))
        .map_err(|e| format!("resolving staged upload: {e}"))?;
    let snapshot = fs::File::create_new(&path).map_err(|e| format!("creating {path:?}: {e}"))?;
    let payload_hash = upload_hash(put, snapshot)?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| format!("reading UTC clock: {e}"))?;
    let amz_date = amz_timestamp(now.as_secs())?;
    let date_stamp = amz_date.get(..8).ok_or_else(|| "invalid SigV4 timestamp".to_owned())?;
    let uri = format!("/{BUCKET}/{}", encode_key(&put.key));
    let headers = format!(
        "cache-control:{}\ncontent-type:{}\nhost:{}\nx-amz-content-sha256:{payload_hash}\nx-amz-date:{amz_date}\n",
        put.cache, put.content_type, cfg.host,
    );
    let canonical = canonical_put(&uri, &headers, SIGNED_HEADERS, &payload_hash);
    let (scope, signature) =
        sign(&cfg.secret_access_key, &amz_date, date_stamp, "auto", &canonical);
    let authorization = authorization(&cfg.access_key_id, &scope, SIGNED_HEADERS, &signature);
    let mut config = String::new();
    for (name, value) in [
        ("Cache-Control", put.cache),
        ("Content-Type", put.content_type),
        ("Host", cfg.host.as_str()),
        ("x-amz-content-sha256", payload_hash.as_str()),
        ("x-amz-date", amz_date.as_str()),
        ("Authorization", authorization.as_str()),
    ] {
        header_line(&mut config, name, value)?;
    }
    let url = format!("{}{uri}", cfg.endpoint);
    // Disable curlrc before processing any other flags. The only copy of Authorization passed to
    // curl travels through its stdin pipe.
    let mut child = Command::new("curl")
        .args([
            "--disable",
            "--globoff",
            "--path-as-is",
            "--proto",
            "=https",
            "--tlsv1.2",
            "--silent",
            "--fail",
            "--output",
            if cfg!(windows) { "NUL" } else { "/dev/null" },
            "--write-out",
            "%{http_code} %{size_upload}",
            "--retry",
            "3",
            "--retry-delay",
            "2",
            "--connect-timeout",
            "15",
            "--max-time",
            "1800",
            "--request",
            "PUT",
            "--upload-file",
        ])
        .arg(path)
        .args(["--config", "-", "--", url.as_str()])
        .env_remove("SSLKEYLOGFILE")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("R2_ENDPOINT")
        .env_remove("R2_ACCESS_KEY_ID")
        .env_remove("R2_SECRET_ACCESS_KEY")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("starting curl: {e}"))?;
    let written = child.stdin.take().ok_or_else(|| "curl has no config pipe".to_owned()).and_then(
        |mut pipe| {
            pipe.write_all(config.as_bytes()).map_err(|e| format!("writing curl config: {e}"))
        },
    );
    let output = child.wait_with_output().map_err(|e| format!("waiting for curl: {e}"))?;
    written?;
    let result = upload_result(&output.stdout, put.hashes.len);
    if !output.status.success() {
        let code = blaze_script::exit_code(output.status);
        return Err(match result {
            Err(reason) => format!("curl exited {code}: {reason}"),
            Ok(()) => format!("curl exited {code} after upload"),
        });
    }
    result
}

fn run(args: &Args) -> Result<(), String> {
    let puts = planned(args)?;
    if !args.run {
        for put in &puts {
            writeln!(
                io::stdout(),
                "PUT {BUCKET}/{} <- {} ({} bytes, {}, {})",
                put.key,
                put.path.display(),
                put.hashes.len,
                put.content_type,
                put.cache,
            ).map_err(|e| format!("reporting plan: {e}"))?;
        }
        return Ok(());
    }
    let cfg = Config::from_env()?;
    let send = |put: &Put| upload(put, &cfg).map_err(|e| format!("putting {}: {e}", put.key));
    if args.kind == "channels" {
        // release-publish.sh waits for release and sysroot first. R2 commits one key at a
        // time, so finish canary successfully before allowing stable to move.
        for put in &puts {
            send(put)?;
        }
    } else {
        // The inventories advertise a complete release. Keep them behind every payload.
        let (sums, assets): (Vec<_>, Vec<_>) = puts.iter().partition(|put| {
            put.key.ends_with("/SHA256SUMS") || put.key.ends_with("/B3SUMS")
        });
        let mut errors = Vec::new();
        fan_out(4, &assets, |put| send(put), |result| {
            if let Err(e) = result {
                errors.push(e);
            }
        });
        if !errors.is_empty() {
            return Err(errors.join("\n"));
        }
        for put in sums {
            send(put)?;
        }
    }
    writeln!(io::stdout(), "{SCRIPT}: put {} objects into {BUCKET}", puts.len())
        .map_err(|e| format!("reporting completed uploads: {e}"))
}

fn selftest() -> Result<(), String> {
    for (seconds, want) in [
        (0, "19700101T000000Z"),
        (1_709_251_199, "20240229T235959Z"),
        (1_796_646_896, "20261207T123456Z"),
    ] {
        expect(SCRIPT, amz_timestamp(seconds)? == want, want);
    }
    expect(SCRIPT, amz_timestamp(253_402_300_800).is_err(), "reject a five-digit year");
    expect(
        SCRIPT,
        !requires_b3sums("v0.20000229.0") && requires_b3sums("v0.19000229.0"),
        "legacy checksum exception only for real leap days",
    );
    expect(SCRIPT, !version("1.2/..") && !version("1.2.3.4"), "reject malformed versions");

    // AWS S3 Developer Guide, sig-v4-header-based-auth, "Example: PUT Object".
    let payload = b"Welcome to Amazon S3.";
    let payload_hash = Hex(&digest(payload)).to_string();
    let headers = format!(
        "date:Fri, 24 May 2013 00:00:00 GMT\nhost:examplebucket.s3.amazonaws.com\n\
         x-amz-content-sha256:{payload_hash}\nx-amz-date:20130524T000000Z\n\
         x-amz-storage-class:REDUCED_REDUNDANCY\n"
    );
    let signed = "date;host;x-amz-content-sha256;x-amz-date;x-amz-storage-class";
    let canonical = canonical_put(&encode_key("/test$file.text"), &headers, signed, &payload_hash);
    let (scope, signature) = sign(
        "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY",
        "20130524T000000Z",
        "20130524",
        "us-east-1",
        &canonical,
    );
    expect(
        SCRIPT,
        scope == "20130524/us-east-1/s3/aws4_request"
            && signature == "98ad721746da40c64f1a55b78f14c238d841ea1380cd77a1b5971af0ece108bd",
        "AWS S3 PUT Object signature vector",
    );
    expect(
        SCRIPT,
        authorization("AKIAIOSFODNN7EXAMPLE", &scope, signed, &signature)
            == concat!(
                "AWS4-HMAC-SHA256 Credential=AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/aws4_request, ",
                "SignedHeaders=date;host;x-amz-content-sha256;x-amz-date;x-amz-storage-class, ",
                "Signature=98ad721746da40c64f1a55b78f14c238d841ea1380cd77a1b5971af0ece108bd",
            ),
        "AWS S3 PUT Object authorization value",
    );
    expect(
        SCRIPT,
        encode_key("native/a b/é+~") == "native/a%20b/%C3%A9%2B~",
        "S3 URI encoding preserves slashes and uses uppercase percent escapes",
    );

    let tmp = TempDir::new("bz-r2-put-").map_err(|e| e.to_string())?;
    let path = tmp.path();
    let write =
        |name: &str, bytes: &[u8]| fs::write(path.join(name), bytes).map_err(|e| e.to_string());
    let keys = |puts: &[Put]| puts.iter().map(|put| put.key.clone()).collect::<Vec<_>>();
    let mut args = Args {
        kind: "release".to_owned(),
        dir: path.display().to_string(),
        tag: "v0.2".to_owned(),
        pin: String::new(),
        run: false,
        canary_only: false,
    };
    write("SHA256SUMS", b"")?;
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("B3SUMS")),
        "a semantic release requires B3SUMS",
    );
    args.tag = "v0.20261030.0".to_owned();
    expect(SCRIPT, planned(&args).is_err(), "refuse an empty release inventory");
    let legacy = "blaze-v0.20261030.0-aarch64-apple-darwin.tar.gz";
    write(legacy, payload)?;
    write("SHA256SUMS", format!("{payload_hash} {legacy}\n").as_bytes())?;
    expect(SCRIPT, planned(&args).is_err(), "reject a missing checksum mode marker");
    write("SHA256SUMS", format!("{payload_hash}  {legacy}\n").as_bytes())?;
    expect(SCRIPT, planned(&args)?.len() == 2, "pre-cutoff dated release");
    fs::remove_file(path.join(legacy)).map_err(|e| e.to_string())?;
    args.tag = "v0.20261031.0".to_owned();
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("B3SUMS")),
        "cutoff date requires B3SUMS",
    );
    args.tag = "v0.2.1-dev".to_owned();
    expect(SCRIPT, planned(&args).is_err_and(|e| e.contains("vMAJOR.MINOR")), "refuse a bad tag");
    args.tag = "v0.2".to_owned();
    let digest = "a".repeat(64);
    let library = format!("library-{digest}.tar.xz");
    write(&library, payload)?;
    let mut sha = String::new();
    let mut b3 = String::new();
    for name in [
        "blaze-v0.2-x86_64-unknown-linux.tar.gz",
        "blaze-v0.2-aarch64-apple-darwin.gz",
        "blaze-v0.2-x86_64-pc-windows-msvc.exe.gz",
    ] {
        let hashes = Hashed::of(Algo::Sha256, payload);
        let row = format!("{payload_hash}  {name}\n");
        sha.push_str(&row);
        b3.push_str(&format!("{}  {name}\n", hashes.blake3.hex().as_str()));
        write(name, payload)?;
        if !name.contains("darwin") {
            write(&format!("{name}.sha256"), row.as_bytes())?;
        }
        if !name.ends_with(".tar.gz") {
            let stem = name.trim_end_matches(".gz");
            let raw_row = format!("{payload_hash}  {stem}\n");
            sha.push_str(&raw_row);
            write(&format!("{stem}.sha256"), raw_row.as_bytes())?;
        }
    }
    let sysroot = "sysroot-v0.2-aarch64-apple-darwin.bzex01";
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other)
        .map_err(|e| format!("allocating selftest frame: {e:?}"))?;
    let mut bundle = blaze_own::Vec::new_in(&frame);
    let meta = blaze_remote::StoreBundleMeta {
        namespace: blaze_remote::read::Namespace::PUBLIC,
        toolchain: &digest,
        target: "aarch64-apple-darwin",
        cfg: "release",
    };
    blaze_remote::pack_store_bundle(meta, &[], &mut bundle, &frame)
        .map_err(|e| format!("packing selftest sysroot: {e}"))?;
    write(sysroot, bundle.as_slice())?;
    let hashes = Hashed::of(Algo::Sha256, bundle.as_slice());
    sha.push_str(&format!("{}  {sysroot}\n", hashes.digest.hex().as_str()));
    b3.push_str(&format!("{}  {sysroot}\n", hashes.blake3.hex().as_str()));
    write("SHA256SUMS", sha.as_bytes())?;
    write("B3SUMS", b3.replace(hashes.blake3.hex().as_str(), &digest).as_bytes())?;
    expect(SCRIPT, planned(&args).is_err(), "reject corrupt B3SUMS");
    write("B3SUMS", b3.as_bytes())?;
    write("unrelated.tar.gz", b"")?;
    let release = planned(&args)?;
    let [_, _, darwin, darwin_sha, windows, windows_gz_sha, windows_sha, linux, _, archive, release_sysroot] =
        release.as_slice()
    else {
        return Err(format!("expected 11 release uploads, got {}", release.len()));
    };
    expect(
        SCRIPT,
        keys(&release)
            == [
                "v0.2/B3SUMS",
                "v0.2/SHA256SUMS",
                "v0.2/blaze-v0.2-aarch64-apple-darwin.gz",
                "v0.2/blaze-v0.2-aarch64-apple-darwin.sha256",
                "v0.2/blaze-v0.2-x86_64-pc-windows-msvc.exe.gz",
                "v0.2/blaze-v0.2-x86_64-pc-windows-msvc.exe.gz.sha256",
                "v0.2/blaze-v0.2-x86_64-pc-windows-msvc.exe.sha256",
                "v0.2/blaze-v0.2-x86_64-unknown-linux.tar.gz",
                "v0.2/blaze-v0.2-x86_64-unknown-linux.tar.gz.sha256",
                &format!("v0.2/{library}"),
                "v0.2/sysroot-v0.2-aarch64-apple-darwin.bzex01",
            ]
            && release.iter().all(|put| put.cache == IMMUTABLE)
            && darwin.content_type == "application/gzip"
            && darwin_sha.content_type == "text/plain"
            && windows.content_type == "application/gzip"
            && windows_gz_sha.content_type == "text/plain"
            && windows_sha.content_type == "text/plain"
            && linux.content_type == "application/gzip"
            && archive.content_type == "application/x-xz"
            && release_sysroot.content_type == "application/octet-stream",
        "release keys, cache policy, and media types",
    );
    expect(
        SCRIPT,
        upload_hash(darwin, io::sink())? == payload_hash,
        "streaming file digest matches the AWS example payload",
    );
    // The signed CI manifest also covers the provenance, library and sidecars.
    let mut inventory = sha;
    for put in &release {
        let name = put.path.file_name().and_then(|s| s.to_str())
            .ok_or_else(|| "invalid fixture name".to_owned())?;
        if name.ends_with(".sha256") || name == library.as_str() {
            inventory.push_str(&format!("{}  {name}\n", put.hashes.digest.hex().as_str()));
        }
    }
    let write_inventory = |pin: &str, tag: &str| -> Result<(), String> {
        let closure = format!("toolchain-pin\t{pin}\nrelease\t{tag}\n");
        write("source-closure.tsv", closure.as_bytes())?;
        let hash = Hex(&blaze_sha256::digest(closure.as_bytes())).to_string();
        write("SHA256SUMS", format!("{inventory}{hash}  source-closure.tsv\n").as_bytes())
    };
    write_inventory(&"b".repeat(64), &args.tag)?;
    expect(SCRIPT, planned(&args).is_err_and(|e| e.contains("toolchain-pin")), "reject wrong CI pin");
    write_inventory(&digest, "v0.3")?;
    expect(SCRIPT, planned(&args).is_err_and(|e| e.contains("release entry")), "reject wrong CI tag");
    write_inventory(&digest, &args.tag)?;
    expect(SCRIPT, planned(&args)?.len() == release.len(), "signed CI inventory");
    write(&library, b"modified")?;
    expect(SCRIPT, planned(&args).is_err(), "reject modified signed library");
    write(&library, payload)?;
    // Verify `kind: "sysroot"` publishes the short-lived alias under the pin.
    let sysroot_args = Args {
        kind: "sysroot".to_owned(),
        dir: path.display().to_string(),
        tag: "v0.2".to_owned(),
        pin: digest.clone(),
        run: false,
        canary_only: false,
    };
    let sysroot_puts = planned(&sysroot_args)?;
    let [pinned_sysroot] = sysroot_puts.as_slice() else {
        return Err(format!("expected one pinned sysroot upload, got {}", sysroot_puts.len()));
    };
    expect(
        SCRIPT,
        keys(&sysroot_puts) == [format!("sysroot/{digest}/sysroot-aarch64-apple-darwin.bzex01")]
            && pinned_sysroot.cache == FRESH
            && pinned_sysroot.content_type == "application/octet-stream",
        "pinned sysroot R2 object key, header verification, and cache policy",
    );
    expect(
        SCRIPT,
        upload_hash(release_sysroot, io::sink())? == upload_hash(pinned_sysroot, io::sink())?,
        "both sysroot keys sign the validated file",
    );
    let mut fake_bzex01 = bundle.as_slice().to_vec();
    // Corrupt the manifest root without changing the file size.
    *fake_bzex01.get_mut(24).ok_or("missing selftest manifest root")? ^= 1;
    write(sysroot, &fake_bzex01)?;
    for put in [release_sysroot, pinned_sysroot] {
        expect(SCRIPT, upload_hash(put, io::sink()).is_err(), "reject a same-size sysroot replacement");
    }
    for mode in [&args, &sysroot_args] {
        expect(
            SCRIPT,
            planned(mode).is_err_and(|e| e.contains("invalid BZEX01")),
            "reject a corrupt manifest root",
        );
    }
    *fake_bzex01.get_mut(24).ok_or("missing selftest manifest root")? ^= 1;
    fake_bzex01.push(0);
    write(sysroot, &fake_bzex01)?;
    for mode in [&args, &sysroot_args] {
        expect(
            SCRIPT,
            planned(mode).is_err_and(|e| e.contains("invalid BZEX01")),
            "reject a sysroot with trailing bytes",
        );
    }
    write(sysroot, bundle.as_slice())?;
    let wrong_pin_args = Args { pin: "b".repeat(64), ..sysroot_args };
    expect(
        SCRIPT,
        planned(&wrong_pin_args).is_err_and(|e| e.contains("disagrees with requested pin")),
        "refuse uploading sysroot bundle whose BZEX01 header pin disagrees",
    );
    let header = fake_bzex01.get_mut(..BUNDLE_HEADER_LEN).ok_or("short selftest BZEX01 header")?;
    header.get_mut(8..12).ok_or("missing segment count")?.copy_from_slice(&1u32.to_le_bytes());
    // Fixed contract plus one row.
    header.get_mut(16..24).ok_or("missing bundle length")?.copy_from_slice(&264u64.to_le_bytes());
    write(sysroot, header)?;
    expect(
        SCRIPT,
        planned(&Args { pin: digest, ..wrong_pin_args }).is_err_and(|e| e.contains("BZEX01")),
        "refuse a sysroot missing its segment directory",
    );
    write("blaze-v1.0-aarch64-apple-darwin.tar.xz", b"")?;
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("blaze-v1.0-aarch64-apple-darwin.tar.xz")),
        "refuse another release's asset",
    );

    let native = path.join("native");
    fs::create_dir_all(native.join("nested")).map_err(|e| e.to_string())?;
    args.kind = "native".to_owned();
    args.dir = native.display().to_string();
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("no native archive")),
        "require a native archive",
    );
    let short = payload_hash.get(..16).ok_or_else(|| "short selftest digest".to_owned())?;
    let archive_name = format!("SDK_1.2-{short}.tar.xz");
    write(&format!("native/nested/{archive_name}"), b"wrong")?;
    expect(SCRIPT, planned(&args).is_err(), "reject incorrect native digest");
    write(&format!("native/nested/{archive_name}"), payload)?;
    let puts = planned(&args)?;
    expect(
        SCRIPT,
        keys(&puts) == [format!("native/{archive_name}")]
            && puts.first().is_some_and(|put| put.cache == IMMUTABLE),
        "recursive native lookup and immutable key",
    );
    args.dir = native.join("nested/..").display().to_string();
    expect(SCRIPT, keys(&planned(&args)?) == keys(&puts), "allow parent components in root");
    #[cfg(unix)]
    {
        let alias = path.join("alias");
        std::os::unix::fs::symlink("native", &alias).map_err(|e| e.to_string())?;
        args.dir = alias.display().to_string();
        expect(SCRIPT, keys(&planned(&args)?) == keys(&puts), "allow symlinked root");
        let inner = native.join("link");
        std::os::unix::fs::symlink("nested", &inner).map_err(|e| e.to_string())?;
        expect(SCRIPT, planned(&args).is_err(), "refuse symlink inside root");
        fs::remove_file(inner).map_err(|e| e.to_string())?;
    }
    args.dir = native.display().to_string();
    write(&format!("native/{archive_name}"), payload)?;
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("two files for one key")),
        "refuse a duplicate native key",
    );
    fs::remove_file(native.join(archive_name)).map_err(|e| e.to_string())?;
    write("native/bad.tar.xz", b"")?;
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("bad.tar.xz")),
        "refuse an invalid native archive name",
    );

    args.kind = "channels".to_owned();
    args.dir = path.display().to_string();
    write("stable", b"0.2\n")?;
    write("canary", b"0.20261207.1\n")?;
    let channels = planned(&args)?;
    let [_, stable] = channels.as_slice() else {
        return Err(format!("expected two channel uploads, got {}", channels.len()));
    };
    expect(
        SCRIPT,
        keys(&channels) == ["channels/canary", "channels/stable"]
            && channels.iter().all(|put| put.cache == FRESH && put.content_type == "text/plain"),
        "sorted channel keys with a short cache lifetime",
    );
    write("stable", b"0.3\n")?;
    expect(SCRIPT, upload_hash(stable, io::sink()).is_err(), "reject a same-size channel replacement");
    fs::remove_file(path.join("stable")).map_err(|e| e.to_string())?;
    args.canary_only = true;
    expect(SCRIPT, keys(&planned(&args)?) == ["channels/canary"], "canary-only without stable");
    for invalid in [b"0.2".as_slice(), b"v0.2\n", b"0.2\r\n", b"0.2\n0.3\n"] {
        write("canary", invalid)?;
        expect(
            SCRIPT,
            planned(&args).is_err_and(|e| e.contains("version and a newline")),
            "refuse a bad channel",
        );
    }

    let bad = input::read(r#"{"kind":"channels","dir":".","s3":true}"#)
        .and_then(|v| input::of::<Args>(&v, ""));
    expect(SCRIPT, bad.is_err_and(|e| e.0.starts_with("no field s3")), "refuse an unknown field");
    expect(
        SCRIPT,
        valid_host("bucket.example:443") && valid_host("[::1]")
            && !valid_host("user@host") && !valid_host("host:65536")
            && !valid_host("host\r\nheader"),
        "validate HTTPS authority",
    );
    let mut config = String::new();
    header_line(&mut config, "Test", "a\"b\\c")?;
    expect(
        SCRIPT,
        config == "header = \"Test: a\\\"b\\\\c\"\n"
            && header_line(&mut config, "Test", "a\r\nb").is_err(),
        "escape curl headers and refuse control characters",
    );
    expect(
        SCRIPT,
        upload_result(b"200 42", 42).is_ok()
            && upload_result(b"301 42", 42).is_err()
            && upload_result(b"200 41", 42).is_err()
            && upload_result(b"403 secret", 42).is_err_and(|e| !e.contains("secret")),
        "reject redirects, incomplete PUTs and untrusted diagnostics",
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args_os().skip(1).map(|arg| {
        arg.into_string().unwrap_or_else(|_| fail(SCRIPT, "argument is not UTF-8"))
    }).collect();
    match args.as_slice() {
        [one] if one == "selftest" => {
            selftest().unwrap_or_else(|e| fail(SCRIPT, &e));
            writeln!(io::stdout(), "{SCRIPT} selftest: ok")
                .unwrap_or_else(|e| fail(SCRIPT, &format!("reporting selftest: {e}")));
        }
        [one] => run(&input::parse(one, SCRIPT)).unwrap_or_else(|e| fail(SCRIPT, &e)),
        _ => fail(SCRIPT, "usage: r2_put '<json>' | selftest"),
    }
}
