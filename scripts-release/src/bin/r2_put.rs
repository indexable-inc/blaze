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

use blaze_fetch::{PackView, digest::{Algo, Hashed, Hashing}, pack::Kind as PackKind};
use blaze_hex::Hex;
use blaze_mem::{Kept, Tag};
use blaze_remote::store_bundle::{
    BUNDLE_HEADER_LEN, StoreBundleLimits, StreamBundleDecoder, for_each_shelf_record,
    seal_shelf_records,
};
use blaze_script::{
    TempDir, fail, fan_out,
    input::{self, Fields, Input, InputError},
};
use blaze_sha256::{digest, hmac};
use blaze_toolchain::{
    ToolchainId, ToolchainView,
    record::source_pack_kind,
    shelf::{MOST_MANIFEST, MOST_PACK},
};

#[path = "../regular.rs"]
mod regular;
#[path = "../release_io.rs"]
mod release_io;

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
    if matches!(name, "SHA256SUMS" | "B3SUMS" | "source-closure.tsv") {
        return true;
    }
    let asset = name.strip_suffix(".sha256").unwrap_or(name);
    if let Some(hex) = asset.strip_prefix("library-").and_then(|s| s.strip_suffix(".tar.xz")) {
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

fn upload_input(path: &Path) -> Result<(fs::File, u64), String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("reading metadata for {path:?}: {e}"))?;
    if !meta.is_file() || !(1..=MAX_PUT).contains(&meta.len()) {
        return Err(format!("{path:?}: expected a nonempty regular file of at most {MAX_PUT} bytes"));
    }
    Ok((regular::open_regular(path, &meta)?, meta.len()))
}

fn verify_bzex01(
    path: &Path,
    expected_pin: Option<&str>,
    expected_target: &str,
) -> Result<(Hashed, String), String> {
    // Authenticate the directory, each compressed segment, executable page accounting, and
    // embedded BZSH01 shelf manifest/pack closure while hashing the same bytes.
    // Kept frees decode scratch at each segment boundary.
    let mut decoder = StreamBundleDecoder::new(StoreBundleLimits::DEFAULT, Kept(Tag::Store));
    let mut saw_manifest: Option<([u8; 32], BTreeMap<[u8; 32], (u64, PackKind)>)> = None;
    let mut seen_packs: BTreeMap<[u8; 32], (u64, PackKind)> = BTreeMap::new();
    let hashes = hash_file(path, |chunk| {
        decoder
            .feed_with(chunk, |segment| {
                for_each_shelf_record(segment, |file_id, body| {
                    let Ok(len) = u64::try_from(body.len()) else {
                        return Err("BZSH01 shelf record length exceeds u64");
                    };
                    if let Ok(view) = ToolchainView::open(body, ToolchainId(file_id)) {
                        if len > MOST_MANIFEST {
                            return Err("BZSH01 toolchain manifest exceeds size limit");
                        }
                        if saw_manifest.is_some() {
                            return Err("duplicate BZSH01 toolchain manifest in bundle");
                        }
                        let mut required_packs = BTreeMap::new();
                        for krate in view.crates() {
                            let Some(expected_kind) = source_pack_kind(krate.pack_kind) else {
                                return Err("invalid source pack kind in BZSH01 toolchain manifest");
                            };
                            if let Some(&(prev_len, prev_kind)) = required_packs.get(&krate.pack) {
                                if prev_len != krate.pack_len || prev_kind != expected_kind {
                                    return Err("conflicting pack metadata in BZSH01 toolchain manifest");
                                }
                            } else {
                                required_packs.insert(krate.pack, (krate.pack_len, expected_kind));
                            }
                        }
                        saw_manifest = Some((file_id, required_packs));
                    } else if blaze_toolchain::shelf::pack_digest(body) == Some(file_id) {
                        if len > MOST_PACK {
                            return Err("BZSH01 shelf pack exceeds size limit");
                        }
                        let Ok(pack) = PackView::open_verified(body) else {
                            return Err("malformed BZSH01 shelf pack in bundle");
                        };
                        seen_packs.insert(file_id, (len, pack.kind()));
                    } else {
                        return Err("invalid BZSH01 shelf record in bundle");
                    }
                    Ok(())
                })
            })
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
    if header.segment_count == 0 {
        return Err(format!("{path:?}: BZEX01 bundle contains zero segments"));
    }
    let tc_id: [u8; 32] = blaze_hex::decode_lower_array(tc.as_bytes())
        .map_err(|e| format!("{path:?}: invalid BZEX01 toolchain pin {tc}: {e}"))?;
    let Some((manifest_id, required_packs)) = saw_manifest else {
        return Err(format!(
            "{path:?}: BZEX01 bundle is missing required BZSH01 toolchain manifest for {tc}"
        ));
    };
    if manifest_id != tc_id {
        return Err(format!(
            "{path:?}: BZEX01 embedded BZSH01 manifest {} disagrees with header toolchain {tc}",
            Hex(&manifest_id)
        ));
    }
    for (pack_id, (expected_len, expected_kind)) in required_packs {
        match seen_packs.get(&pack_id).copied() {
            None => {
                return Err(format!(
                    "{path:?}: BZEX01 bundle is missing required BZSH01 source pack {}",
                    Hex(&pack_id)
                ));
            }
            Some((actual_len, _)) if actual_len != expected_len => {
                return Err(format!(
                    "{path:?}: BZEX01 source pack {} length {actual_len} disagrees with manifest length {expected_len}",
                    Hex(&pack_id)
                ));
            }
            Some((_, actual_kind)) if actual_kind != expected_kind => {
                return Err(format!(
                    "{path:?}: BZEX01 source pack {} kind {actual_kind:?} disagrees with manifest kind {expected_kind:?}",
                    Hex(&pack_id)
                ));
            }
            Some(_) => {}
        }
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
            let manifest = |key: &str| {
                found.iter().find(|path| path.file_name().is_some_and(|n| n == key))
                    .map(|path| parse_checksums(key, &read_text(path, 4 << 20)?)).transpose()
            };
            let sums = manifest("SHA256SUMS")?;
            let b3 = manifest("B3SUMS")?;
            let mut puts = Vec::new();
            for path in &found {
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
                let (hashes, _) = verify_bzex01(path, Some(&args.pin), triple)?;
                let sha = hashes.digest.hex();
                if sums.as_ref().is_some_and(|rows| rows.get(name).map(String::as_str) != Some(sha.as_str())) {
                    return Err(format!("{name}: missing or incorrect SHA256SUMS entry for sysroot alias"));
                }
                if b3.as_ref().is_some_and(|rows| {
                    rows.get(name).map(String::as_str) != Some(hashes.blake3.hex().as_str())
                }) {
                    return Err(format!("{name}: missing or incorrect B3SUMS entry for sysroot alias"));
                }
                let sidecar = root.join(format!("{name}.sha256"));
                if found.binary_search(&sidecar).is_ok() {
                    let rows = parse_checksums(name, &read_text(&sidecar, 4 << 20)?)?;
                    if rows.len() != 1 || rows.get(name).map(String::as_str) != Some(sha.as_str()) {
                        return Err(format!("{name}: incorrect SHA-256 sidecar for sysroot alias"));
                    }
                }
                let key = format!("sysroot/{}/sysroot-{triple}.bzex01", args.pin);
                puts.push(Put {
                    key,
                    path: path.clone(),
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
    let (file, size) = upload_input(path)?;
    if size > limit {
        return Err(format!("{path:?}: metadata exceeds {limit} bytes"));
    }
    let mut text = String::new();
    let limit = size.checked_add(1).ok_or_else(|| format!("{path:?}: read limit overflow"))?;
    file.take(limit).read_to_string(&mut text)
        .map_err(|e| format!("reading {path:?}: {e}"))?;
    let actual = u64::try_from(text.len()).map_err(|e| format!("{path:?}: metadata length: {e}"))?;
    if actual != size {
        return Err(format!("{path:?}: size changed while reading"));
    }
    Ok(text)
}

fn hash_file(path: &Path, mut consume: impl FnMut(&[u8]) -> Result<(), String>) -> Result<Hashed, String> {
    let (file, size) = upload_input(path)?;
    let limit = size.checked_add(1).ok_or_else(|| format!("{path:?}: read limit overflow"))?;
    let mut file = file.take(limit);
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
    parse_checksums(&put.key, &text)
}

fn parse_checksums(key: &str, text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut rows = BTreeMap::new();
    for line in text.lines() {
        // Match the two-space checksum format emitted by library_archive.
        let (hash, name) = line.split_once("  ")
            .ok_or_else(|| format!("{key}: invalid checksum separator"))?;
        if !lower_hex(hash, 64) || name.is_empty() || name.chars().any(char::is_whitespace)
            || rows.insert(name.to_owned(), hash.to_owned()).is_some()
        {
            return Err(format!("{key}: invalid or duplicate checksum row"));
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
    // standalone sums generator covers binaries, libraries, sysroots and raw executable digests.
    let signed_inventory = files.contains_key("source-closure.tsv");
    if let Some(source) = files.get("source-closure.tsv") {
        let closure = read_text(&source.path, 4 << 20)?;
        if source.hashes != Hashed::of(Algo::Sha256, closure.as_bytes())
            || sha.remove("source-closure.tsv").as_deref() != Some(source.hashes.digest.hex().as_str())
        {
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
        let mut outputs = BTreeMap::new();
        for row in closure.lines().filter_map(|line| line.strip_prefix("output\t")) {
            let (name, hash) = row.split_once('\t')
                .ok_or_else(|| "source-closure.tsv: malformed output".to_owned())?;
            if outputs.insert(name, hash).is_some() {
                return Err(format!("source-closure.tsv: duplicate output {name}"));
            }
        }
        for (&name, asset) in &files {
            if !matches!(name, "SHA256SUMS" | "B3SUMS" | "source-closure.tsv")
                && outputs.remove(name) != Some(asset.hashes.digest.hex().as_str())
            {
                return Err(format!("source-closure.tsv: missing or incorrect output {name}"));
            }
        }
        if !outputs.is_empty() {
            return Err("source-closure.tsv: unexpected output".to_owned());
        }
    }
    let mut payload = false;
    for (&name, put) in &files {
        if matches!(name, "SHA256SUMS" | "B3SUMS" | "source-closure.tsv") {
            continue;
        }
        let sidecar = name.strip_suffix(".sha256");
        let binary = sidecar.is_none() && !name.starts_with("library-");
        if signed_inventory || sidecar.is_none() || sha.contains_key(name) {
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
                let gzip = files.get(format!("{stem}.gz").as_str())
                    .ok_or_else(|| format!("{name}: no corresponding release asset"))?;
                let raw = sha.remove(stem)
                    .ok_or_else(|| format!("{stem}: missing uncompressed SHA256SUMS entry"))?;
                let (file, _) = upload_input(&gzip.path)?;
                if release_io::verify_raw_sha256(&gzip.key, file, &raw)? != gzip.hashes {
                    return Err(format!("{} changed during gzip verification", gzip.key));
                }
                raw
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

fn stage_upload(put: &Put, path: &Path) -> Result<String, String> {
    let snapshot = fs::File::create_new(path).map_err(|e| format!("creating {path:?}: {e}"))?;
    let payload_hash = upload_hash(put, &snapshot)?;
    snapshot.sync_all().map_err(|e| format!("syncing {path:?}: {e}"))?;
    let meta = snapshot.metadata().map_err(|e| format!("stat {path:?}: {e}"))?;
    let input = regular::open_regular(path, &meta)?;
    let stored = release_io::hash_stream(input, io::sink(), Algo::Sha256)
        .map_err(|e| format!("verifying {path:?}: {e}"))?;
    if stored != put.hashes {
        return Err(format!("{}: staged upload differs from verified input", put.key));
    }
    Ok(payload_hash)
}

fn upload(put: &Put, cfg: &Config) -> Result<(), String> {
    writeln!(io::stdout(), "{SCRIPT}: {} ({} bytes)", put.key, put.hashes.len)
        .map_err(|e| format!("reporting upload: {e}"))?;
    let staging = TempDir::new("bz-r2-").map_err(|e| format!("creating upload directory: {e}"))?;
    let path = std::path::absolute(staging.path().join("payload"))
        .map_err(|e| format!("resolving staged upload: {e}"))?;
    let payload_hash = stage_upload(put, &path)?;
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
    // Retain the child until wait even if either pipe fails.
    let mut status_line = Vec::new();
    let read = child.stdout.take().ok_or_else(|| "curl has no status pipe".to_owned())
        .and_then(|pipe| pipe.take(64).read_to_end(&mut status_line)
            .map_err(|e| format!("reading curl status: {e}")));
    let status = child.wait().map_err(|e| format!("waiting for curl: {e}"))?;
    written?;
    if read? > 24 {
        return Err("invalid curl status length".to_owned());
    }
    let result = upload_result(&status_line, put.hashes.len);
    if !status.success() {
        let code = blaze_script::exit_code(status);
        return Err(match result {
            Err(reason) => format!("curl exited {code}: {reason}"),
            Ok(()) => format!("curl exited {code} after upload"),
        });
    }
    result
}

fn publish_objects(puts: &[Put], send: impl Fn(&Put) -> Result<(), String> + Sync) -> Result<(), String> {
    // The closure names payloads and sidecars. SHA256SUMS also names the closure.
    let order = [".sha256", "/source-closure.tsv", "/B3SUMS", "/SHA256SUMS"];
    let (metadata, assets): (Vec<&Put>, Vec<&Put>) = puts.iter()
        .partition(|put| order.iter().any(|suffix| put.key.ends_with(*suffix)));
    let mut errors = Vec::new();
    fan_out(4, &assets, |put| send(put), |result| {
        if let Err(e) = result {
            errors.push(e);
        }
    });
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    for suffix in order {
        for put in metadata.iter().filter(|put| put.key.ends_with(suffix)) {
            send(put)?;
        }
    }
    Ok(())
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
        publish_objects(&puts, send)?;
    }
    writeln!(io::stdout(), "{SCRIPT}: put {} objects into {BUCKET}", puts.len())
        .map_err(|e| format!("reporting completed uploads: {e}"))
}

const GZIP_HELLO: &[u8] = b"\x1f\x8b\x08\0\0\0\0\0\0\x03\xcb\x48\xcd\xc9\xc9\x07\0\x86\xa6\x10\x36\x05\0\0\0";

fn selftest() -> Result<(), String> {
    // Return through the temporary directory guard before main exits on failure.
    fn require(holds: bool, what: &str) -> Result<(), String> {
        if holds { Ok(()) } else { Err(format!("selftest: {what}")) }
    }

    for (seconds, want) in [
        (0, "19700101T000000Z"),
        (1_709_251_199, "20240229T235959Z"),
        (1_796_646_896, "20261207T123456Z"),
    ] {
        require(amz_timestamp(seconds)? == want, want)?;
    }
    require(amz_timestamp(253_402_300_800).is_err(), "reject a five-digit year")?;
    require(
        !requires_b3sums("v0.20000229.0") && requires_b3sums("v0.19000229.0"),
        "legacy checksum exception only for real leap days",
    )?;
    require(!version("1.2/..") && !version("1.2.3.4"), "reject malformed versions")?;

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
    require(
        scope == "20130524/us-east-1/s3/aws4_request"
            && signature == "98ad721746da40c64f1a55b78f14c238d841ea1380cd77a1b5971af0ece108bd",
        "AWS S3 PUT Object signature vector",
    )?;
    require(
        authorization("AKIAIOSFODNN7EXAMPLE", &scope, signed, &signature)
            == concat!(
                "AWS4-HMAC-SHA256 Credential=AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/aws4_request, ",
                "SignedHeaders=date;host;x-amz-content-sha256;x-amz-date;x-amz-storage-class, ",
                "Signature=98ad721746da40c64f1a55b78f14c238d841ea1380cd77a1b5971af0ece108bd",
            ),
        "AWS S3 PUT Object authorization value",
    )?;
    require(
        encode_key("native/a b/é+~") == "native/a%20b/%C3%A9%2B~",
        "S3 URI encoding preserves slashes and uses uppercase percent escapes",
    )?;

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
    require(
        planned(&args).is_err_and(|e| e.contains("B3SUMS")),
        "a semantic release requires B3SUMS",
    )?;
    args.tag = "v0.20261030.0".to_owned();
    require(planned(&args).is_err(), "refuse an empty release inventory")?;
    let legacy = "blaze-v0.20261030.0-aarch64-apple-darwin.tar.gz";
    write(legacy, payload)?;
    write("SHA256SUMS", format!("{payload_hash} {legacy}\n").as_bytes())?;
    require(planned(&args).is_err(), "reject a missing checksum mode marker")?;
    write("SHA256SUMS", format!("{payload_hash}  {legacy}\n").as_bytes())?;
    require(planned(&args)?.len() == 2, "pre-cutoff dated release")?;
    fs::remove_file(path.join(legacy)).map_err(|e| e.to_string())?;
    args.tag = "v0.20261031.0".to_owned();
    require(
        planned(&args).is_err_and(|e| e.contains("B3SUMS")),
        "cutoff date requires B3SUMS",
    )?;
    args.tag = "v0.2.1-dev".to_owned();
    require(planned(&args).is_err_and(|e| e.contains("vMAJOR.MINOR")), "refuse a bad tag")?;
    args.tag = "v0.2".to_owned();
    let digest = "a".repeat(64);
    let library = format!("library-{digest}.tar.xz");
    write(&library, payload)?;
    let mut sha = format!("{payload_hash}  {library}\n");
    let mut b3 = String::new();
    let gzip_hash = Hashed::of(Algo::Sha256, GZIP_HELLO);
    let raw_hash = Hex(&blaze_sha256::digest(b"hello")).to_string();
    for name in [
        "blaze-v0.2-x86_64-unknown-linux.tar.gz",
        "blaze-v0.2-aarch64-apple-darwin.gz",
        "blaze-v0.2-x86_64-pc-windows-msvc.exe.gz",
    ] {
        let row = format!("{}  {name}\n", gzip_hash.digest.hex().as_str());
        sha.push_str(&row);
        b3.push_str(&format!("{}  {name}\n", gzip_hash.blake3.hex().as_str()));
        write(name, GZIP_HELLO)?;
        if !name.contains("darwin") {
            write(&format!("{name}.sha256"), row.as_bytes())?;
        }
        if !name.ends_with(".tar.gz") {
            let stem = name.trim_end_matches(".gz");
            let raw_row = format!("{raw_hash}  {stem}\n");
            sha.push_str(&raw_row);
            write(&format!("{stem}.sha256"), raw_row.as_bytes())?;
        }
    }
    let sysroot = "sysroot-v0.2-aarch64-apple-darwin.bzex01";
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other)
        .map_err(|e| format!("allocating selftest frame: {e:?}"))?;
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let pack_limits = blaze_fetch::pack::Limits { most_files: 8, most_bytes: 1 << 16, most_path: 128 };
    let mut pack_builder = blaze_fetch::pack::Builder::new(
        blaze_fetch::pack::Kind::Tree,
        [7; 32],
        pack_limits,
        0,
        alloc,
    )
    .map_err(|e| format!("creating selftest pack builder: {}", blaze_text::Shown(&e)))?;
    pack_builder
        .file("core/src/lib.rs", blaze_fetch::Mode::File, b"pub fn f() {}")
        .map_err(|e| format!("adding selftest source file: {}", blaze_text::Shown(&e)))?;
    let pack = pack_builder
        .finish()
        .map_err(|e| format!("finishing selftest pack: {}", blaze_text::Shown(&e)))?;
    let pack_id = blaze_toolchain::shelf::pack_digest(&pack)
        .ok_or_else(|| "selftest source pack missing digest".to_owned())?;
    let pack_len = u64::try_from(pack.len()).map_err(|e| format!("selftest pack len: {e}"))?;
    let tc_crates = [blaze_toolchain::record::CrateIn {
        name: "core",
        version: "0.0.0",
        edition: "2024",
        lib: "core",
        root: "src/lib.rs",
        dir: "core",
        role: blaze_toolchain::record::Role::Core,
        pack_kind: 3,
        pack_len,
        pack: pack_id,
    }];
    let manifest_raw = blaze_toolchain::record::write(&tc_crates, &[], alloc)
        .map_err(|e| format!("writing selftest toolchain manifest: {e}"))?;
    let manifest = blaze_own::LinearGuard::new(manifest_raw, move |v| {
        blaze_own::DropWith::drop_with(v, alloc);
    });
    let manifest_bytes = manifest.as_slice();
    let tc_id = ToolchainView::id_of_bytes(manifest_bytes);
    let tc_pin = tc_id.hex().as_str().to_owned();

    let meta = blaze_remote::StoreBundleMeta {
        namespace: blaze_remote::read::Namespace::PUBLIC,
        toolchain: &tc_pin,
        target: "aarch64-apple-darwin",
        cfg: "release",
    };

    let mut empty_bundle = blaze_own::Vec::new_in(&frame);
    blaze_remote::pack_store_bundle(meta, &[], &mut empty_bundle, &frame)
        .map_err(|e| format!("packing empty selftest sysroot: {e}"))?;
    let empty_path = path.join("bad-empty.bzex01");
    write("bad-empty.bzex01", empty_bundle.as_slice())?;
    require(
        verify_bzex01(&empty_path, Some(&tc_pin), "aarch64-apple-darwin")
            .is_err_and(|e| e.contains("zero segments")),
        "reject 0-segment BZEX01 bundle",
    )?;
    fs::remove_file(&empty_path).map_err(|e| e.to_string())?;

    let no_manifest_seg = seal_shelf_records(&[], alloc)
        .map_err(|e| format!("sealing empty-record segment: {e}"))?;
    let mut no_manifest_bundle = blaze_own::Vec::new_in(&frame);
    blaze_remote::pack_store_bundle(meta, &[no_manifest_seg.as_slice()], &mut no_manifest_bundle, &frame)
        .map_err(|e| format!("packing no-manifest selftest sysroot: {e}"))?;
    let no_manifest_path = path.join("bad-no-manifest.bzex01");
    write("bad-no-manifest.bzex01", no_manifest_bundle.as_slice())?;
    require(
        verify_bzex01(&no_manifest_path, Some(&tc_pin), "aarch64-apple-darwin")
            .is_err_and(|e| e.contains("missing required BZSH01 toolchain manifest")),
        "reject non-empty BZEX01 bundle missing shelf manifest",
    )?;
    fs::remove_file(&no_manifest_path).map_err(|e| e.to_string())?;

    let missing_pack_seg = seal_shelf_records(&[(tc_id.0, manifest_bytes)], alloc)
        .map_err(|e| format!("sealing manifest-only segment: {e}"))?;
    let mut missing_pack_bundle = blaze_own::Vec::new_in(&frame);
    blaze_remote::pack_store_bundle(meta, &[missing_pack_seg.as_slice()], &mut missing_pack_bundle, &frame)
        .map_err(|e| format!("packing missing-pack selftest sysroot: {e}"))?;
    let missing_pack_path = path.join("bad-missing-pack.bzex01");
    write("bad-missing-pack.bzex01", missing_pack_bundle.as_slice())?;
    require(
        verify_bzex01(&missing_pack_path, Some(&tc_pin), "aarch64-apple-darwin")
            .is_err_and(|e| e.contains("missing required BZSH01 source pack")),
        "reject BZEX01 bundle missing a manifest-referenced pack",
    )?;
    fs::remove_file(&missing_pack_path).map_err(|e| e.to_string())?;

    let mut corrupt_pack = b"not a valid BLZFPK05 pack payload".to_vec();
    let corrupt_id = Hashed::of(Algo::Sha256, &corrupt_pack).blake3.0;
    corrupt_pack.extend_from_slice(&corrupt_id);
    let corrupt_pack_seg = seal_shelf_records(
        &[(tc_id.0, manifest_bytes), (pack_id, pack.as_slice()), (corrupt_id, corrupt_pack.as_slice())],
        alloc,
    )
    .map_err(|e| format!("sealing corrupt-pack segment: {e}"))?;
    let mut corrupt_pack_bundle = blaze_own::Vec::new_in(&frame);
    blaze_remote::pack_store_bundle(meta, &[corrupt_pack_seg.as_slice()], &mut corrupt_pack_bundle, &frame)
        .map_err(|e| format!("packing corrupt-pack selftest sysroot: {e}"))?;
    let corrupt_pack_path = path.join("bad-corrupt-pack.bzex01");
    write("bad-corrupt-pack.bzex01", corrupt_pack_bundle.as_slice())?;
    require(
        verify_bzex01(&corrupt_pack_path, Some(&tc_pin), "aarch64-apple-darwin")
            .is_err_and(|e| e.contains("malformed BZSH01 shelf pack")),
        "reject corrupt non-pack blob with valid BLAKE3 footer",
    )?;
    fs::remove_file(&corrupt_pack_path).map_err(|e| e.to_string())?;

    let valid_seg = seal_shelf_records(&[(tc_id.0, manifest_bytes), (pack_id, pack.as_slice())], alloc)
        .map_err(|e| format!("sealing valid selftest segment: {e}"))?;
    let mut bundle = blaze_own::Vec::new_in(&frame);
    blaze_remote::pack_store_bundle(meta, &[valid_seg.as_slice()], &mut bundle, &frame)
        .map_err(|e| format!("packing selftest sysroot: {e}"))?;
    write(sysroot, bundle.as_slice())?;
    let hashes = Hashed::of(Algo::Sha256, bundle.as_slice());
    sha.push_str(&format!("{}  {sysroot}\n", hashes.digest.hex().as_str()));
    b3.push_str(&format!("{}  {sysroot}\n", hashes.blake3.hex().as_str()));
    write("SHA256SUMS", sha.as_bytes())?;
    write("B3SUMS", b3.replace(hashes.blake3.hex().as_str(), &digest).as_bytes())?;
    require(planned(&args).is_err(), "reject corrupt B3SUMS")?;
    write("B3SUMS", b3.as_bytes())?;
    write("unrelated.tar.gz", b"")?;
    let release = planned(&args)?;
    let [_, _, darwin, darwin_sha, windows, windows_gz_sha, windows_sha, linux, _, archive, release_sysroot] =
        release.as_slice()
    else {
        return Err(format!("expected 11 release uploads, got {}", release.len()));
    };
    require(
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
    )?;
    require(
        upload_hash(darwin, io::sink())? == gzip_hash.digest.hex().as_str(),
        "streaming file digest matches the gzip payload",
    )?;
    // The signed CI manifest also covers the provenance, library and sidecars.
    let mut inventory = sha;
    let mut outputs = String::new();
    for put in &release {
        let name = put.path.file_name().and_then(|s| s.to_str())
            .ok_or_else(|| "invalid fixture name".to_owned())?;
        if !matches!(name, "SHA256SUMS" | "B3SUMS") {
            outputs.push_str(&format!("output\t{name}\t{}\n", put.hashes.digest.hex().as_str()));
        }
        if name.ends_with(".sha256") {
            inventory.push_str(&format!("{}  {name}\n", put.hashes.digest.hex().as_str()));
        }
    }
    let write_inventory = |pin: &str, tag: &str| -> Result<(), String> {
        let closure = format!("toolchain-pin\t{pin}\nrelease\t{tag}\n{outputs}");
        write("source-closure.tsv", closure.as_bytes())?;
        let hash = Hex(&blaze_sha256::digest(closure.as_bytes())).to_string();
        write("SHA256SUMS", format!("{inventory}{hash}  source-closure.tsv\n").as_bytes())
    };
    write_inventory(&"b".repeat(64), &args.tag)?;
    require(planned(&args).is_err_and(|e| e.contains("toolchain-pin")), "reject wrong CI pin")?;
    write_inventory(&tc_pin, "v0.3")?;
    require(planned(&args).is_err_and(|e| e.contains("release entry")), "reject wrong CI tag")?;
    write_inventory(&tc_pin, &args.tag)?;
    require(planned(&args)?.len() == release.len() + 1, "signed CI inventory includes provenance")?;
    write(&library, b"modified")?;
    require(planned(&args).is_err(), "reject modified signed library")?;
    write(&library, payload)?;
    // Verify `kind: "sysroot"` publishes the short-lived alias under the pin.
    let sysroot_args = Args {
        kind: "sysroot".to_owned(),
        dir: path.display().to_string(),
        tag: "v0.2".to_owned(),
        pin: tc_pin.clone(),
        run: false,
        canary_only: false,
    };
    let sysroot_puts = planned(&sysroot_args)?;
    write("SHA256SUMS", format!("{digest}  {sysroot}\n").as_bytes())?;
    require(planned(&sysroot_args).is_err(), "reject a stale sysroot inventory")?;
    write_inventory(&tc_pin, &args.tag)?;
    write("B3SUMS", format!("{digest}  {sysroot}\n").as_bytes())?;
    require(
        planned(&sysroot_args).is_err_and(|e| e.contains("B3SUMS")),
        "reject a stale BLAKE3 inventory for sysroot aliases",
    )?;
    write("B3SUMS", b3.as_bytes())?;
    let [pinned_sysroot] = sysroot_puts.as_slice() else {
        return Err(format!("expected one pinned sysroot upload, got {}", sysroot_puts.len()));
    };
    require(
        keys(&sysroot_puts) == [format!("sysroot/{tc_pin}/sysroot-aarch64-apple-darwin.bzex01")]
            && pinned_sysroot.cache == FRESH
            && pinned_sysroot.content_type == "application/octet-stream",
        "pinned sysroot R2 object key, header verification, and cache policy",
    )?;
    require(
        upload_hash(release_sysroot, io::sink())? == upload_hash(pinned_sysroot, io::sink())?,
        "both sysroot keys sign the validated file",
    )?;
    let mut fake_bzex01 = bundle.as_slice().to_vec();
    // Corrupt the manifest root without changing the file size.
    *fake_bzex01.get_mut(24).ok_or("missing selftest manifest root")? ^= 1;
    write(sysroot, &fake_bzex01)?;
    for put in [release_sysroot, pinned_sysroot] {
        require(upload_hash(put, io::sink()).is_err(), "reject a same-size sysroot replacement")?;
    }
    for mode in [&args, &sysroot_args] {
        require(
            planned(mode).is_err_and(|e| e.contains("invalid BZEX01")),
            "reject a corrupt manifest root",
        )?;
    }
    *fake_bzex01.get_mut(24).ok_or("missing selftest manifest root")? ^= 1;
    fake_bzex01.push(0);
    write(sysroot, &fake_bzex01)?;
    for mode in [&args, &sysroot_args] {
        require(
            planned(mode).is_err_and(|e| e.contains("invalid BZEX01")),
            "reject a sysroot with trailing bytes",
        )?;
    }
    write(sysroot, bundle.as_slice())?;
    let wrong_pin_args = Args { pin: "b".repeat(64), ..sysroot_args };
    require(
        planned(&wrong_pin_args).is_err_and(|e| e.contains("disagrees with requested pin")),
        "refuse uploading sysroot bundle whose BZEX01 header pin disagrees",
    )?;
    let header = fake_bzex01.get_mut(..BUNDLE_HEADER_LEN).ok_or("short selftest BZEX01 header")?;
    header.get_mut(8..12).ok_or("missing segment count")?.copy_from_slice(&1u32.to_le_bytes());
    // Fixed contract plus one row.
    header.get_mut(16..24).ok_or("missing bundle length")?.copy_from_slice(&264u64.to_le_bytes());
    write(sysroot, header)?;
    require(
        planned(&Args { pin: tc_pin, ..wrong_pin_args }).is_err_and(|e| e.contains("BZEX01")),
        "refuse a sysroot missing its segment directory",
    )?;
    write("blaze-v1.0-aarch64-apple-darwin.tar.xz", b"")?;
    require(
        planned(&args).is_err_and(|e| e.contains("blaze-v1.0-aarch64-apple-darwin.tar.xz")),
        "refuse another release's asset",
    )?;

    let native = path.join("native");
    fs::create_dir_all(native.join("nested")).map_err(|e| e.to_string())?;
    args.kind = "native".to_owned();
    args.dir = native.display().to_string();
    require(
        planned(&args).is_err_and(|e| e.contains("no native archive")),
        "require a native archive",
    )?;
    let short = payload_hash.get(..16).ok_or_else(|| "short selftest digest".to_owned())?;
    let archive_name = format!("SDK_1.2-{short}.tar.xz");
    write(&format!("native/nested/{archive_name}"), b"wrong")?;
    require(planned(&args).is_err(), "reject incorrect native digest")?;
    write(&format!("native/nested/{archive_name}"), payload)?;
    let puts = planned(&args)?;
    require(
        keys(&puts) == [format!("native/{archive_name}")]
            && puts.first().is_some_and(|put| put.cache == IMMUTABLE),
        "recursive native lookup and immutable key",
    )?;
    args.dir = native.join("nested/..").display().to_string();
    require(keys(&planned(&args)?) == keys(&puts), "allow parent components in root")?;
    #[cfg(unix)]
    {
        let alias = path.join("alias");
        std::os::unix::fs::symlink("native", &alias).map_err(|e| e.to_string())?;
        args.dir = alias.display().to_string();
        require(keys(&planned(&args)?) == keys(&puts), "allow symlinked root")?;
        let inner = native.join("link");
        std::os::unix::fs::symlink("nested", &inner).map_err(|e| e.to_string())?;
        require(planned(&args).is_err(), "refuse symlink inside root")?;
        fs::remove_file(inner).map_err(|e| e.to_string())?;
    }
    args.dir = native.display().to_string();
    write(&format!("native/{archive_name}"), payload)?;
    require(
        planned(&args).is_err_and(|e| e.contains("two files for one key")),
        "refuse a duplicate native key",
    )?;
    fs::remove_file(native.join(archive_name)).map_err(|e| e.to_string())?;
    write("native/bad.tar.xz", b"")?;
    require(
        planned(&args).is_err_and(|e| e.contains("bad.tar.xz")),
        "refuse an invalid native archive name",
    )?;

    args.kind = "channels".to_owned();
    args.dir = path.display().to_string();
    write("stable", b"0.2\n")?;
    write("canary", b"0.20261207.1\n")?;
    let channels = planned(&args)?;
    let [_, stable] = channels.as_slice() else {
        return Err(format!("expected two channel uploads, got {}", channels.len()));
    };
    require(
        keys(&channels) == ["channels/canary", "channels/stable"]
            && channels.iter().all(|put| put.cache == FRESH && put.content_type == "text/plain"),
        "sorted channel keys with a short cache lifetime",
    )?;
    write("stable", b"0.3\n")?;
    require(upload_hash(stable, io::sink()).is_err(), "reject a same-size channel replacement")?;
    fs::remove_file(path.join("stable")).map_err(|e| e.to_string())?;
    args.canary_only = true;
    require(keys(&planned(&args)?) == ["channels/canary"], "canary-only without stable")?;
    for invalid in [b"0.2".as_slice(), b"v0.2\n", b"0.2\r\n", b"0.2\n0.3\n"] {
        write("canary", invalid)?;
        require(
            planned(&args).is_err_and(|e| e.contains("version and a newline")),
            "refuse a bad channel",
        )?;
    }

    let bad = input::read(r#"{"kind":"channels","dir":".","s3":true}"#)
        .and_then(|v| input::of::<Args>(&v, ""));
    require(bad.is_err_and(|e| e.0.starts_with("no field s3")), "refuse an unknown field")?;
    require(
        valid_host("bucket.example:443") && valid_host("[::1]")
            && !valid_host("user@host") && !valid_host("host:65536")
            && !valid_host("host\r\nheader"),
        "validate HTTPS authority",
    )?;
    let mut config = String::new();
    header_line(&mut config, "Test", "a\"b\\c")?;
    require(
        config == "header = \"Test: a\\\"b\\\\c\"\n"
            && header_line(&mut config, "Test", "a\r\nb").is_err(),
        "escape curl headers and refuse control characters",
    )?;
    require(
        upload_result(b"200 42", 42).is_ok()
            && upload_result(b"301 42", 42).is_err()
            && upload_result(b"200 41", 42).is_err()
            && upload_result(b"403 secret", 42).is_err_and(|e| !e.contains("secret")),
        "reject redirects, incomplete PUTs and untrusted diagnostics",
    )?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    #[test]
    fn library_sidecars_are_included_in_inventory_validation() {
        let name = format!("library-{}.tar.xz.sha256", "a".repeat(64));
        assert!(release_asset(&name));
        assert!(!release_asset(&format!("{name}.sha256")));
        assert!(!release_asset("library-short.tar.xz.sha256"));
    }

    #[test]
    fn staged_upload_is_exclusive_and_bound_to_planned_bytes() -> Result<(), String> {
        let dir = TempDir::new("bz-r2-stage-").map_err(|e| e.to_string())?;
        let put = Put {
            key: "channels/canary".to_owned(),
            path: dir.join("input"),
            cache: FRESH,
            content_type: "text/plain",
            hashes: Hashed::of(Algo::Sha256, b"1.0\n"),
        };
        let path = dir.join("payload");
        fs::write(&put.path, b"1.0\n").map_err(|e| e.to_string())?;
        assert_eq!(stage_upload(&put, &path)?, put.hashes.digest.hex().as_str());
        fs::write(&put.path, b"1.1\n").map_err(|e| e.to_string())?;
        assert!(stage_upload(&put, &path).is_err());
        assert!(stage_upload(&put, &dir.join("other")).is_err());
        assert_eq!(fs::read(path).map_err(|e| e.to_string())?, b"1.0\n");
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn same_length_replacement_or_symlink_cannot_reuse_input_metadata() -> io::Result<()> {
        let tmp = TempDir::new("bz-r2-replaced-")?;
        let path = tmp.join("asset");
        let moved = tmp.join("old");
        fs::write(&path, b"abc")?;
        let original = fs::symlink_metadata(&path)?;
        fs::rename(&path, &moved)?;
        fs::write(&path, b"def")?;
        assert!(regular::open_regular(&path, &original).is_err());
        fs::remove_file(&path)?;
        std::os::unix::fs::symlink(&moved, &path)?;
        let target = fs::metadata(&moved)?;
        assert!(regular::open_regular(&path, &target).is_err());
        Ok(())
    }

    #[test]
    fn metadata_waits_for_dependencies_and_stops_on_failure() -> Result<(), String> {
        let keys = ["v1.0/a.gz", "v1.0/a.sha256", "v1.0/source-closure.tsv", "v1.0/B3SUMS", "v1.0/SHA256SUMS"];
        let puts = keys.into_iter().rev().map(|key| Put {
            key: key.to_owned(),
            path: PathBuf::from(key),
            cache: IMMUTABLE,
            content_type: content_type(key),
            hashes: Hashed::of(Algo::Sha256, b"fixture"),
        }).collect::<Vec<_>>();
        for (index, failed) in keys.iter().enumerate() {
            let sent = Mutex::new(Vec::<String>::new());
            let result = publish_objects(&puts, |put| {
                sent.lock().map_err(|e| e.to_string())?.push(put.key.clone());
                if put.key == *failed { Err(put.key.clone()) } else { Ok(()) }
            });
            assert_eq!(result, Err((*failed).to_owned()));
            let sent = sent.into_inner().map_err(|e| e.to_string())?;
            assert!(sent.iter().map(String::as_str).eq(keys.iter().copied().take(index + 1)));
        }
        Ok(())
    }

    #[test]
    fn matching_wrong_sidecar_and_inventory_cannot_authorize_raw_binary() -> Result<(), String> {
        let tmp = TempDir::new("bz-r2-gzip-").map_err(|e| e.to_string())?;
        let stem = "blaze-v0.20261030.0-aarch64-apple-darwin";
        let compressed = Hex(&digest(GZIP_HELLO)).to_string();
        fs::write(tmp.join(format!("{stem}.gz")), GZIP_HELLO).map_err(|e| e.to_string())?;
        let args = Args {
            kind: "release".to_owned(), dir: tmp.path().display().to_string(),
            tag: "v0.20261030.0".to_owned(), pin: String::new(), run: false, canary_only: false,
        };
        for raw in [b"wrong", b"hello"] {
            let row = format!("{}  {stem}\n", Hex(&digest(raw)));
            fs::write(tmp.join(format!("{stem}.sha256")), &row).map_err(|e| e.to_string())?;
            fs::write(tmp.join("SHA256SUMS"), format!("{row}{compressed}  {stem}.gz\n"))
                .map_err(|e| e.to_string())?;
            if raw == b"hello" {
                assert_eq!(planned(&args)?.len(), 3);
            } else {
                assert!(planned(&args).is_err_and(|e| e.contains("uncompressed SHA-256")));
            }
        }
        Ok(())
    }
}
