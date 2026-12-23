//! toolchain_pins: check or regenerate `tools/pins/rust.txt` from the Rust nightly channel manifest
//! named by `tools/pins/toolchain` (`nightly-YYYY-MM-DD`).
//!
//! Pure Blaze Rust replacement for `harness/toolchain_pins.py`.
//!
//!     blaze run -q -p scripts --bin toolchain_pins -- '{}'
//!     blaze run -q -p scripts --bin toolchain_pins -- '{"write": true}'
//!     blaze run -q -p scripts --bin toolchain_pins -- selftest

#![forbid(unsafe_code)]

const DOC: &str = r#"toolchain_pins: check or write `tools/pins/rust.txt` from the nightly channel manifest.

    blaze run -q -p scripts --bin toolchain_pins -- '{}'
    blaze run -q -p scripts --bin toolchain_pins -- '{"write": true}'
    blaze run -q -p scripts --bin toolchain_pins -- selftest

The input is one JSON object:

    write   when true, write `tools/pins/rust.txt` after `tools/pins/toolchain` moves (default: false)
    root    repository root (default: ".")
"#;

use std::{
    collections::BTreeSet,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_script::{
    expect, fail,
    input::{self, Fields, Input, InputError},
    run_within, toml,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;

const SCRIPT: &str = "toolchain_pins";
const DIST: &str = "https://static.rust-lang.org/dist";

const HOSTS: [&str; 4] = [
    "aarch64-apple-darwin",
    "x86_64-unknown-linux-gnu",
    "aarch64-unknown-linux-gnu",
    "x86_64-pc-windows-msvc",
];

const COMPONENTS: [(&str, Option<&str>); 4] = [
    ("rustc", None),
    ("cargo", None),
    ("rust-std", None),
    ("rust-std", Some("wasm32-wasip1")),
];

const HTTP_GET_TIMEOUT: Duration = Duration::from_secs(75);
const HTTP_HEAD_TIMEOUT: Duration = Duration::from_secs(45);

struct Args {
    write: bool,
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["write", "root"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            write: f.bool("write", Some(false))?,
            root: f.str("root", Some("."))?,
        })
    }
}

fn write_stdout_line(line: &str) {
    let mut out = std::io::stdout().lock();
    if out.write_all(line.as_bytes()).is_ok() && out.write_all(b"\n").is_ok() {
        match out.flush() {
            Ok(()) | Err(_) => {}
        }
    }
}

fn write_stderr_line(line: &str) {
    let mut err = std::io::stderr().lock();
    if err.write_all(line.as_bytes()).is_ok() && err.write_all(b"\n").is_ok() {
        match err.flush() {
            Ok(()) | Err(_) => {}
        }
    }
}

fn push_line(buf: &mut String, line: &str) {
    buf.push_str(line);
    buf.push('\n');
}

fn sha256_hex(bytes: &[u8]) -> String {
    blaze_hex::Hex(&blaze_sha256::digest(bytes)).to_string()
}

/// Validates and returns the `nightly-YYYY-MM-DD` name from `tools/pins/toolchain` text.
fn parse_toolchain_text(text: &str) -> Result<(String, String, String), String> {
    let name = text.trim();
    let Some((channel, date)) = name.split_once('-') else {
        return Err(format!("tools/pins/toolchain:1: is `{text:?}`, not one `nightly-YYYY-MM-DD` line"));
    };
    let valid_date = date.len() == 10
        && date
            .bytes()
            .enumerate()
            .all(|(i, b)| if i == 4 || i == 7 { b == b'-' } else { b.is_ascii_digit() });
    if text != format!("{name}\n") || channel != "nightly" || !valid_date {
        return Err(format!("tools/pins/toolchain:1: is `{text:?}`, not one `nightly-YYYY-MM-DD` line"));
    }
    Ok((name.to_owned(), channel.to_owned(), date.to_owned()))
}

/// Extracts `Content-Length` strictly from the final HTTP response block of a `curl -fsSIL` reply.
fn parse_content_length(headers: &str) -> Result<u64, String> {
    let mut found: Option<u64> = None;
    for raw_line in headers.lines().rev() {
        let line = raw_line.trim_end_matches('\r');
        if line.starts_with("HTTP/") {
            // A redirect's headers are unrelated to the final resource.
            break;
        }
        let Some((key, val)) = line.split_once(':') else { continue };
        if key.trim().eq_ignore_ascii_case("content-length") {
            let trimmed = val.trim();
            let parsed = trimmed
                .parse::<u64>()
                .map_err(|e| format!("invalid Content-Length `{trimmed}`: {e}"))?;
            if found.is_some_and(|prior| prior != parsed) {
                return Err("conflicting Content-Length headers".to_owned());
            }
            found = Some(parsed);
        }
    }
    found.ok_or_else(|| "final HEAD response had no Content-Length header".to_owned())
}

fn http_get_bytes(url: &str, cwd: &Path) -> Result<Vec<u8>, String> {
    let ran = run_within(&["curl", "-q", "--globoff", "-fsSL", "--max-time", "60", "--", url], cwd, HTTP_GET_TIMEOUT)?
        .ok_or_else(|| format!("curl GET {url}: timed out after {}s", HTTP_GET_TIMEOUT.as_secs()))?;
    if ran.status != 0 {
        return Err(format!("curl GET {url} exited {}: {}", ran.status, ran.err().trim()));
    }
    Ok(ran.stdout)
}

fn http_head_content_length(url: &str, cwd: &Path) -> Result<u64, String> {
    let ran = run_within(&["curl", "-q", "--globoff", "-fsSIL", "--max-time", "30", "--", url], cwd, HTTP_HEAD_TIMEOUT)?
        .ok_or_else(|| format!("curl HEAD {url}: timed out after {}s", HTTP_HEAD_TIMEOUT.as_secs()))?;
    if ran.status != 0 {
        return Err(format!("curl HEAD {url} exited {}: {}", ran.status, ran.err().trim()));
    }
    parse_content_length(&ran.out()).map_err(|e| format!("{url}: {e}"))
}

fn render_rust_txt(
    release: &str,
    channel_name: &str,
    wanted_date: &str,
    manifest_bytes: &[u8],
    published_sha256: &str,
    mut fetch_size: impl FnMut(&str) -> Result<u64, String>,
) -> Result<String, String> {
    let digest = sha256_hex(manifest_bytes);
    if digest != published_sha256 {
        return Err(format!(
            "the channel manifest hashes to {digest}, and its .sha256 says {published_sha256}"
        ));
    }
    let manifest_text = std::str::from_utf8(manifest_bytes)
        .map_err(|e| format!("channel manifest is not UTF-8: {e}"))?;
    let channel = toml::parse(manifest_text)
        .map_err(|e| format!("channel manifest TOML parse failed: {}", e.display(manifest_text)))?;

    let date = channel
        .get("date")
        .and_then(toml::Value::as_str)
        .ok_or_else(|| "channel manifest missing string `date`".to_owned())?;
    if date != wanted_date {
        return Err(format!("the manifest of {release} is dated {date}"));
    }

    let pkg = channel
        .get("pkg")
        .and_then(toml::Value::as_map)
        .ok_or_else(|| "channel manifest missing table `pkg`".to_owned())?;
    let rustc = pkg
        .get("rustc")
        .and_then(toml::Value::as_map)
        .and_then(|t| t.get("version"))
        .and_then(toml::Value::as_str)
        .ok_or_else(|| "channel manifest missing `pkg.rustc.version`".to_owned())?;
    let commit = pkg
        .get("rust")
        .and_then(toml::Value::as_map)
        .and_then(|t| t.get("git_commit_hash"))
        .and_then(toml::Value::as_str)
        .ok_or_else(|| "channel manifest missing `pkg.rust.git_commit_hash`".to_owned())?;
    let cargo_raw = pkg
        .get("cargo")
        .and_then(toml::Value::as_map)
        .and_then(|t| t.get("version"))
        .and_then(toml::Value::as_str)
        .ok_or_else(|| "channel manifest missing `pkg.cargo.version`".to_owned())?;
    let (_, commit_tail) = cargo_raw
        .split_once('(')
        .ok_or_else(|| format!("the manifest's cargo version `{cargo_raw}` names no commit"))?;
    let rustc_head = rustc
        .split_whitespace()
        .next()
        .ok_or_else(|| format!("the manifest's rustc version `{rustc}` is empty"))?;
    let cargo = format!("{rustc_head} ({commit_tail}");

    let mut out = String::new();
    push_line(&mut out, "# The Rust nightly blaze downloads as its own toolchain: written by");
    push_line(
        &mut out,
        &format!(
            "# scripts/src/bin/toolchain_pins.rs '{{\"write\": true}}' from {DIST}/{date}/channel-rust-{channel_name}.toml."
        ),
    );
    push_line(
        &mut out,
        "# release <toolchain> <date> <channel>; rustc <what `rustc -V` says after `rustc `>;",
    );
    push_line(&mut out, "# cargo <what `cargo -V` says after `cargo `>;");
    push_line(
        &mut out,
        "# commit <rust-lang/rust commit>; manifest <sha256> <bytes>; then per host",
    );
    push_line(&mut out, "# <host> <package> <target> <sha256 of the .tar.xz> <bytes>.");
    push_line(&mut out, &format!("release {release} {date} {channel_name}"));
    push_line(&mut out, &format!("rustc {rustc}"));
    push_line(&mut out, &format!("cargo {cargo}"));
    push_line(&mut out, &format!("commit {commit}"));
    push_line(&mut out, &format!("manifest {digest} {}", manifest_bytes.len()));

    for host in HOSTS {
        for (package, target_override) in COMPONENTS {
            let target = target_override.unwrap_or(host);
            let built = pkg
                .get(package)
                .and_then(toml::Value::as_map)
                .and_then(|t| t.get("target"))
                .and_then(toml::Value::as_map)
                .and_then(|t| t.get(target))
                .and_then(toml::Value::as_map)
                .ok_or_else(|| format!("{package} has no target entry for {target} in Rust {release}"))?;
            let available = built
                .get("available")
                .and_then(toml::Value::as_bool)
                .ok_or_else(|| format!("{package} for {target} is missing a boolean `available`"))?;
            if !available {
                return Err(format!("{package} is not built for {target} in Rust {release}"));
            }
            let url = built
                .get("xz_url")
                .and_then(toml::Value::as_str)
                .ok_or_else(|| format!("{package} for {target} is missing `xz_url`"))?;
            let want = format!("{DIST}/{date}/{package}-{channel_name}-{target}.tar.xz");
            if url != want {
                return Err(format!("{package} for {target} is at {url}, where blaze looks for {want}"));
            }
            let xz_hash = built
                .get("xz_hash")
                .and_then(toml::Value::as_str)
                .ok_or_else(|| format!("{package} for {target} is missing `xz_hash`"))?;
            if xz_hash.len() != 64 || !xz_hash.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(format!("{package} for {target} has invalid xz_hash {xz_hash:?}"));
            }
            let bytes = fetch_size(url)?;
            if bytes == 0 {
                return Err(format!("{url} has zero length"));
            }
            push_line(&mut out, &format!("{host} {package} {target} {xz_hash} {bytes}"));
        }
    }
    Ok(out)
}

/// Compare two `tools/pins/rust.txt` contents ignoring `#` comment lines so header prose updates
/// do not falsely flag a pin mismatch.
fn data_lines(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .collect()
}

fn run_main(args: &Args) -> Result<(), String> {
    let root = PathBuf::from(&args.root);
    let toolchain_path = root.join("tools/pins/toolchain");
    let rust_path = root.join("tools/pins/rust.txt");

    let tc_text = fs::read_to_string(&toolchain_path)
        .map_err(|e| format!("tools/pins/toolchain: {e}"))?;
    let (release, channel_name, wanted_date) = parse_toolchain_text(&tc_text)?;

    let manifest_url = format!("{DIST}/{wanted_date}/channel-rust-{channel_name}.toml");
    let sha_url = format!("{manifest_url}.sha256");
    let manifest_bytes = http_get_bytes(&manifest_url, &root)?;
    let published_bytes = http_get_bytes(&sha_url, &root)?;
    let published_text = std::str::from_utf8(&published_bytes)
        .map_err(|e| format!("{sha_url}: invalid UTF-8: {e}"))?;
    let published_sha256 = published_text
        .split_whitespace()
        .next()
        .ok_or_else(|| format!("{sha_url}: empty sha256 file"))?;

    let written = render_rust_txt(
        &release,
        &channel_name,
        &wanted_date,
        &manifest_bytes,
        published_sha256,
        |url| http_head_content_length(url, &root),
    )?;

    if args.write {
        atomic::write(&rust_path, written.as_bytes()).map_err(|e| format!("writing tools/pins/rust.txt: {e}"))?;
        write_stdout_line(&format!("wrote tools/pins/rust.txt for Rust {release}"));
        return Ok(());
    }

    let have = fs::read_to_string(&rust_path).map_err(|e| format!("reading tools/pins/rust.txt: {e}"))?;
    if data_lines(&have) != data_lines(&written) {
        return Err(format!(
            "tools/pins/rust.txt is not what Rust {release}'s manifest says: \
             blaze run -q -p scripts --bin toolchain_pins -- '{{\"write\": true}}' writes it"
        ));
    }
    write_stdout_line(&format!("tools/pins/rust.txt is Rust {release}'s manifest"));
    Ok(())
}

fn selftest() {
    let parsed = parse_toolchain_text("nightly-2026-10-27\n");
    expect(
        SCRIPT,
        parsed == Ok(("nightly-2026-10-27".to_owned(), "nightly".to_owned(), "2026-10-27".to_owned())),
        "valid tools/pins/toolchain line parses",
    );
    expect(
        SCRIPT,
        parse_toolchain_text("stable-2026-10-27\n").is_err(),
        "non-nightly toolchain is refused",
    );
    expect(
        SCRIPT,
        parse_toolchain_text("nightly-2026-10-27").is_err(),
        "missing trailing newline is refused",
    );
    expect(
        SCRIPT,
        parse_content_length("HTTP/2 302\r\ncontent-length: 0\r\n\r\nHTTP/2 200\r\nContent-Length: 4242\r\n")
            == Ok(4242),
        "uses final Content-Length after redirect",
    );
    expect(
        SCRIPT,
        parse_content_length("HTTP/2 302\r\nContent-Length: 100\r\n\r\nHTTP/2 200\r\nContent-Type: text/plain\r\n")
            .is_err(),
        "missing Content-Length in final response does not reuse redirect length",
    );

    let mut manifest = String::from(
        "date = \"2026-10-27\"\n\
         [pkg.rust]\n\
         git_commit_hash = \"deadbeef\"\n\
         [pkg.rustc]\n\
         version = \"1.92.0-nightly (deadbeef 2026-10-26)\"\n\
         [pkg.cargo]\n\
         version = \"0.93.0-nightly (cafebabe 2026-10-25)\"\n",
    );
    let mut emitted = BTreeSet::new();
    for host in HOSTS {
        for (pkg, target_override) in COMPONENTS {
            let target = target_override.unwrap_or(host);
            if emitted.insert((pkg, target)) {
                push_line(
                    &mut manifest,
                    &format!(
                        "[pkg.{pkg}.target.\"{target}\"]\navailable = true\nxz_url = \"{DIST}/2026-10-27/{pkg}-nightly-{target}.tar.xz\"\nxz_hash = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\""
                    ),
                );
            }
        }
    }
    let sha = sha256_hex(manifest.as_bytes());
    let rendered = render_rust_txt(
        "nightly-2026-10-27",
        "nightly",
        "2026-10-27",
        manifest.as_bytes(),
        &sha,
        |_| Ok(1234),
    );
    expect(SCRIPT, rendered.is_ok(), "synthetic manifest renders cleanly");
    if let Ok(text) = rendered {
        expect(
            SCRIPT,
            text.contains("cargo 1.92.0-nightly (cafebabe 2026-10-25)\n"),
            "cargo version combines rustc release with cargo commit",
        );
        expect(
            SCRIPT,
            text.contains("aarch64-apple-darwin rust-std wasm32-wasip1 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1234\n"),
            "wasm32-wasip1 archive row rendered",
        );
    }
    let bad_sha = render_rust_txt(
        "nightly-2026-10-27",
        "nightly",
        "2026-10-27",
        manifest.as_bytes(),
        "0000",
        |_| Ok(1),
    );
    expect(SCRIPT, bad_sha.is_err(), "manifest sha256 mismatch is refused");
    write_stdout_line(&format!("{SCRIPT} selftest: ok"));
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}")))).collect();
    match args.first().map(String::as_str) {
        Some("selftest") if args.len() == 1 => {
            selftest();
            return;
        }
        Some("-h" | "--help") => {
            write_stdout_line(DOC);
            return;
        }
        Some(_) if args.len() > 1 => {
            write_stderr_line(DOC);
            fail(SCRIPT, "expected at most one JSON argument or `selftest`");
        }
        Some(_) | None => {}
    }
    let raw = args.first().map_or("{}", String::as_str);
    let parsed: Args = input::parse(raw, SCRIPT);
    if let Err(err) = run_main(&parsed) {
        fail(SCRIPT, &err);
    }
}

#[cfg(test)]
mod tests {
    use super::selftest;

    #[test]
    fn selftest_passes() {
        selftest();
    }
}
