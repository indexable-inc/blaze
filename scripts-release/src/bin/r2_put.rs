//! Plan release, native, or channel objects for R2. Upload only with `run: true`.

#![allow(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "the script reports its plan and upload progress"
)]

use std::{
    fmt::Write as _,
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{SystemTime, UNIX_EPOCH},
};

use blaze_hex::Hex;
use blaze_script::{
    TempDir, expect, fail, fan_out,
    input::{self, Fields, Input, InputError},
};
use blaze_sha256::{Sha256, digest, hmac};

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
    run: bool,
    canary_only: bool,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["kind", "dir", "tag", "run", "canary_only"];

    fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
        Ok(Self {
            kind: f.one_of("kind", &["release", "native", "channels"], None)?,
            dir: f.str("dir", None)?,
            tag: f.str("tag", Some(""))?,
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
    size: u64,
}

fn content_type(name: &str) -> &'static str {
    if name.ends_with(".tar.gz") {
        "application/gzip"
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
    if let Some((date, _)) = tag.strip_prefix("v0.").and_then(|rest| rest.split_once('.'))
        && date.len() == 8
    {
        return date.parse::<u32>().is_ok_and(|date| date >= B3SUMS_SINCE);
    }
    true
}

fn lower_hex(text: &str, len: usize) -> bool {
    text.len() == len && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn release_asset(name: &str) -> bool {
    if matches!(name, "SHA256SUMS" | "B3SUMS") {
        return true;
    }
    if let Some(hex) = name.strip_prefix("library-").and_then(|s| s.strip_suffix(".tar.xz")) {
        return lower_hex(hex, 64);
    }
    let archive = name.strip_suffix(".sha256").unwrap_or(name);
    let Some(stem) = archive.strip_suffix(".tar.gz").or_else(|| archive.strip_suffix(".tar.xz"))
    else {
        return false;
    };
    let Some((asset_tag, triple)) = stem.strip_prefix("blaze-").and_then(|s| s.split_once('-'))
    else {
        return false;
    };
    let Some((arch, platform)) = triple.split_once('-') else {
        return false;
    };
    let part_byte = |b: u8| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_';
    tag(asset_tag)
        && !arch.is_empty()
        && arch.bytes().all(part_byte)
        && !platform.is_empty()
        && platform.bytes().all(|b| part_byte(b) || b == b'-')
}

fn native_asset(name: &str) -> bool {
    name.strip_suffix(".tar.xz").and_then(|stem| stem.rsplit_once('-')).is_some_and(
        |(stem, hex)| {
            !stem.is_empty()
                && stem
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
                && lower_hex(hex, 16)
        },
    )
}

fn files(root: &Path, recursive: bool) -> io::Result<Vec<PathBuf>> {
    let mut dirs = vec![root.to_path_buf()];
    let mut found = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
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

fn planned(args: &Args) -> Result<Vec<Put>, String> {
    let root = Path::new(&args.dir);
    if !root.is_dir() {
        return Err(format!("{} is no directory", root.display()));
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
            let version_prefix = format!("blaze-{}-", args.tag);
            for path in &assets {
                let name = path.file_name().unwrap_or_default().to_string_lossy();
                if name.starts_with("blaze-") && !name.starts_with(&version_prefix) {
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
            for path in &archives {
                if !path.file_name().and_then(|n| n.to_str()).is_some_and(native_asset) {
                    return Err(format!(
                        "{} is not a native archive name ending in 16 lowercase hex digits",
                        path.display()
                    ));
                }
            }
            ("native", IMMUTABLE, archives)
        }
        "channels" => {
            let channels: &[&str] =
                if args.canary_only { &["canary"] } else { &["stable", "canary"] };
            let mut paths = Vec::new();
            for channel in channels {
                let path = root.join(channel);
                let meta = fs::symlink_metadata(&path)
                    .map_err(|e| format!("reading {}: {e}", path.display()))?;
                if !meta.is_file() {
                    return Err(format!("{} is no regular file", path.display()));
                }
                let text = fs::read_to_string(&path)
                    .map_err(|e| format!("reading {}: {e}", path.display()))?;
                if !text.strip_suffix('\n').is_some_and(version) {
                    return Err(format!("{} must contain a version and a newline", path.display()));
                }
                paths.push(path);
            }
            ("channels", FRESH, paths)
        }
        other => return Err(format!("unknown upload kind {other:?}")),
    };

    let mut puts = Vec::with_capacity(paths.len());
    for path in paths {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| format!("invalid filename: {}", path.display()))?;
        let key = format!("{prefix}/{name}");
        let content_type = content_type(name);
        let size = fs::metadata(&path)
            .map_err(|e| format!("reading metadata for {}: {e}", path.display()))?
            .len();
        puts.push(Put { key, path, cache, content_type, size });
    }
    puts.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    if let Some(pair) = puts.windows(2).find(|pair| pair[0].key == pair[1].key) {
        return Err(format!("two files for one key: {}", pair[0].key));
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
        let [endpoint, access_key_id, secret_access_key] =
            ["R2_ENDPOINT", "R2_ACCESS_KEY_ID", "R2_SECRET_ACCESS_KEY"].map(|name| {
                std::env::var(name).map_or_else(|_| String::new(), |value| value.trim().to_owned())
            });
        for (name, value) in [
            ("R2_ENDPOINT", &endpoint),
            ("R2_ACCESS_KEY_ID", &access_key_id),
            ("R2_SECRET_ACCESS_KEY", &secret_access_key),
        ] {
            if value.is_empty() {
                return Err(format!("missing environment variable {name}"));
            }
            if value.chars().any(char::is_control) {
                return Err(format!("{name} contains a control character"));
            }
        }
        let endpoint = endpoint.trim_end_matches('/').to_owned();
        let host = endpoint
            .strip_prefix("https://")
            .filter(|host| {
                !host.is_empty()
                    && host.bytes().all(|b| {
                        b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b':' | b'[' | b']')
                    })
            })
            .ok_or_else(|| "R2_ENDPOINT must be https://host[:port]".to_owned())?
            .to_owned();
        Ok(Self { endpoint, host, access_key_id, secret_access_key })
    }
}

fn file_sha256_hex(path: &Path) -> io::Result<String> {
    let mut file = fs::File::open(path)?;
    let mut hash = Sha256::new();
    let mut buf = [0; 64 * 1024];
    loop {
        let count = file.read(&mut buf)?;
        if count == 0 {
            return Ok(Hex(&hash.finish()).to_string());
        }
        hash.update(&buf[..count]);
    }
}

fn amz_timestamp(seconds: u64) -> String {
    // utc_of uses Howard Hinnant's civil_from_days.
    blaze_script::utc_of(seconds).replace(['-', ':'], "")
}

fn encode_key(key: &str) -> String {
    let mut encoded = String::new();
    for byte in key.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'~' | b'-' | b'/') {
            encoded.push(char::from(byte));
        } else {
            let _ = write!(encoded, "%{byte:02X}");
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

fn header_line(config: &mut String, name: &str, value: &str) {
    let escaped = value.replace('\\', "\\\\").replace('"', "\\\"");
    let _ = writeln!(config, "header = \"{name}: {escaped}\"");
}

fn error_tail(bytes: &[u8], cfg: &Config, signature: &str) -> String {
    let text = String::from_utf8_lossy(bytes);
    let mut clean = String::new();
    for line in text.lines() {
        let lower = line.to_ascii_lowercase();
        if [
            "authorization",
            "aws4-hmac-sha256",
            "credential=",
            "signature=",
            "canonicalrequestbytes",
            "stringtosignbytes",
        ]
        .into_iter()
        .any(|token| lower.contains(token))
        {
            continue;
        }
        clean.extend(line.chars().filter(|ch| !ch.is_control()));
        // Keep remote diagnostics on the script's error line in Actions logs.
        clean.push(' ');
    }
    let clean = clean
        .replace(cfg.secret_access_key.as_str(), "[redacted]")
        .replace(cfg.access_key_id.as_str(), "[redacted]")
        .replace(signature, "[redacted]");
    let tail = clean.trim_end();
    let start = tail.char_indices().rev().nth(1999).map_or(0, |(at, _)| at);
    tail[start..].to_owned()
}

fn upload(put: &Put, cfg: &Config) -> Result<(), String> {
    println!("{SCRIPT}: {} ({} bytes)", put.key, put.size);
    let payload_hash =
        file_sha256_hex(&put.path).map_err(|e| format!("hashing {}: {e}", put.path.display()))?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| format!("reading UTC clock: {e}"))?;
    let amz_date = amz_timestamp(now.as_secs());
    let date_stamp = &amz_date[..8];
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
        header_line(&mut config, name, value);
    }
    let url = format!("{}{uri}", cfg.endpoint);
    let path = std::path::absolute(&put.path)
        .map_err(|e| format!("resolving {}: {e}", put.path.display()))?;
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
            "-sS",
            "--fail-with-body",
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
        .args(["--config", "-", url.as_str()])
        .env_remove("R2_ACCESS_KEY_ID")
        .env_remove("R2_SECRET_ACCESS_KEY")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("starting curl: {e}"))?;
    let written = child.stdin.take().ok_or_else(|| "curl has no config pipe".to_owned()).and_then(
        |mut pipe| {
            pipe.write_all(config.as_bytes()).map_err(|e| format!("writing curl config: {e}"))
        },
    );
    let output = child.wait_with_output().map_err(|e| format!("waiting for curl: {e}"))?;
    if !output.status.success() {
        let mut diagnostics = output.stderr;
        diagnostics.push(b'\n');
        diagnostics.extend_from_slice(&output.stdout);
        let tail = error_tail(&diagnostics, cfg, &signature);
        let code = blaze_script::exit_code(output.status);
        return Err(format!("curl exited {code}: {tail}"));
    }
    written
}

fn run(args: &Args) -> Result<(), String> {
    let puts = planned(args)?;
    if !args.run {
        for put in &puts {
            println!(
                "PUT {BUCKET}/{} <- {} ({} bytes, {}, {})",
                put.key,
                put.path.display(),
                put.size,
                put.content_type,
                put.cache,
            );
        }
        return Ok(());
    }
    let cfg = Config::from_env()?;
    let mut errors = Vec::new();
    fan_out(
        4,
        &puts,
        |put| upload(put, &cfg).map_err(|e| format!("putting {}: {e}", put.key)),
        |result| {
            if let Err(e) = result {
                errors.push(e);
            }
        },
    );
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    println!("{SCRIPT}: put {} objects into {BUCKET}", puts.len());
    Ok(())
}

fn selftest() -> Result<(), String> {
    for (seconds, want) in [
        (0, "19700101T000000Z"),
        (1_709_251_199, "20240229T235959Z"),
        (1_796_646_896, "20261207T123456Z"),
    ] {
        expect(SCRIPT, amz_timestamp(seconds) == want, want);
    }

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
    expect(
        SCRIPT,
        keys(&planned(&args)?) == ["v0.20261030.0/SHA256SUMS"],
        "pre-cutoff dated release",
    );
    args.tag = "v0.20261031.0".to_owned();
    expect(
        SCRIPT,
        planned(&args).is_err_and(|e| e.contains("B3SUMS")),
        "cutoff date requires B3SUMS",
    );
    args.tag = "v0.2.1-dev".to_owned();
    expect(SCRIPT, planned(&args).is_err_and(|e| e.contains("vMAJOR.MINOR")), "refuse a bad tag");
    args.tag = "v0.2".to_owned();
    write("B3SUMS", b"")?;
    let digest = "a".repeat(64);
    let library = format!("library-{digest}.tar.xz");
    write(&library, b"")?;
    write("blaze-v0.2-x86_64-unknown-linux.tar.gz", payload)?;
    write("blaze-v0.2-x86_64-unknown-linux.tar.gz.sha256", b"")?;
    write("unrelated.tar.gz", b"")?;
    let release = planned(&args)?;
    expect(
        SCRIPT,
        keys(&release)
            == [
                "v0.2/B3SUMS",
                "v0.2/SHA256SUMS",
                "v0.2/blaze-v0.2-x86_64-unknown-linux.tar.gz",
                "v0.2/blaze-v0.2-x86_64-unknown-linux.tar.gz.sha256",
                &format!("v0.2/{library}"),
            ]
            && release.iter().all(|put| put.cache == IMMUTABLE)
            && release[2].content_type == "application/gzip"
            && release[3].content_type == "text/plain"
            && release[4].content_type == "application/x-xz",
        "release keys, cache policy, and media types",
    );
    expect(
        SCRIPT,
        file_sha256_hex(&release[2].path).map_err(|e| e.to_string())? == payload_hash,
        "streaming file digest matches the AWS example payload",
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
    let archive_name = "SDK_1.2-0123456789abcdef.tar.xz";
    write(&format!("native/nested/{archive_name}"), b"")?;
    let puts = planned(&args)?;
    expect(
        SCRIPT,
        keys(&puts) == ["native/SDK_1.2-0123456789abcdef.tar.xz"] && puts[0].cache == IMMUTABLE,
        "recursive native lookup and immutable key",
    );
    write(&format!("native/{archive_name}"), b"")?;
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
    expect(
        SCRIPT,
        keys(&channels) == ["channels/canary", "channels/stable"]
            && channels.iter().all(|put| put.cache == FRESH && put.content_type == "text/plain"),
        "sorted channel keys with a short cache lifetime",
    );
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
    let cfg = Config {
        endpoint: String::new(),
        host: String::new(),
        access_key_id: "example-access".to_owned(),
        secret_access_key: "example-secret".to_owned(),
    };
    expect(
        SCRIPT,
        error_tail(
            b"Authorization: AWS4-HMAC-SHA256 Credential=example-access\nexample-access example-secret example-signature\n",
            &cfg,
            "example-signature",
        ) == "[redacted] [redacted] [redacted]",
        "strip authorization and credentials from curl errors",
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [one] if one == "selftest" => {
            selftest().unwrap_or_else(|e| fail(SCRIPT, &e));
            println!("{SCRIPT} selftest: ok");
        }
        [one] => run(&input::parse(one, SCRIPT)).unwrap_or_else(|e| fail(SCRIPT, &e)),
        _ => fail(SCRIPT, "usage: r2_put '<json>' | selftest"),
    }
}
