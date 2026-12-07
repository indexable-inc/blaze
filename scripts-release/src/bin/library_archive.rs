//! library_archive: archive `library/` as a deterministic `.tar.xz`, check/update `library/DIGEST`,
//! generate release `SHA256SUMS` + `B3SUMS` + `manifest.json`, and sign/verify release metadata
//! with pure-Blaze OpenSSH `SSHSIG` v1 Ed25519 signatures.
//!
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "archive", "out": "/tmp/out"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "sums", "dir": "out"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "manifest", "dir": "out", "version": "0.2", "channel": "stable", "commit": "<40-hex>"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "sign", "dir": "out"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "verify", "dir": "out"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "check"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "digest"}'
//!     blaze run -q -p scripts-release --bin library_archive -- selftest

const DOC: &str = r#"library_archive: deterministic library/ archive, library/DIGEST, release checksums, manifest.json, and SSHSIG signing.

    blaze run -q -p scripts-release --bin library_archive -- '{"command": "archive", "out": "<dir>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "sums", "dir": "<dir>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "manifest", "dir": "<dir>", "version": "0.2", "channel": "stable", "commit": "<sha>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "sign", "dir": "<dir>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "verify", "dir": "<dir>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "check"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "digest"}'
    blaze run -q -p scripts-release --bin library_archive -- selftest

The input is one JSON object:

    command      archive   verify library/DIGEST and write <out>/library-<digest>.tar.xz
                 sums      hash every `blaze-*.tar.{gz,xz}` in <dir> into SHA256SUMS and B3SUMS
                 manifest  write deterministic <dir>/manifest.json describing the release & targets
                 sign      sign SHA256SUMS, B3SUMS, and manifest.json in <dir> into *.sig using
                           OpenSSH SSHSIG v1 (Ed25519 key from BLAZE_RELEASE_SIGNING_KEY)
                 verify    verify SHA256SUMS.sig, B3SUMS.sig, and manifest.json.sig in <dir>
                 check     verify library/DIGEST matches the BLAKE3 tree digest of library/
                 digest    recompute and write library/DIGEST
    out          output directory for `archive` (required for `archive`)
    dir          directory containing release archives (required for `sums`, `manifest`, `sign`, `verify`)
    version      release version without leading `v`, e.g. "0.2" (required for `manifest`)
    channel      release channel: "stable" or "canary" (default "canary")
    commit       full git commit SHA for `manifest`
    published_at RFC 3339 UTC timestamp for `manifest` (default current UTC time)
    namespace    OpenSSH SSHSIG namespace for `sign`/`verify`/`manifest` (default "blaze-release")
    pubkey       optional OpenSSH public key line for `verify`/`manifest` (default keys/release-signing.pub)
    key_env      env var name carrying the OpenSSH Ed25519 private key PEM (default "BLAZE_RELEASE_SIGNING_KEY")
    tree         shipped tree name for `archive` ("library")
    root         repository root (".")
"#;

use std::{
    fmt::Write as _,
    fs,
    io::{self, Write},
    os::unix::{ffi::OsStrExt, fs::PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use blaze_base64::STANDARD;
use blaze_fetch::digest::Blake3;
use blaze_git::ssh_sign::{
    Ed25519SigningKey, SshKeyError, openssh_ed25519_public_key_blob, parse_openssh_public_key,
    sign_sshsig_in, verify_sshsig,
};
use blaze_script::{
    TempDir, fail,
    input::{self, Fields, Input, InputError},
};

const SCRIPT: &str = "library_archive";
const DEFAULT_SIGNING_NAMESPACE: &str = "blaze-release";
const DEFAULT_KEY_ENV: &str = "BLAZE_RELEASE_SIGNING_KEY";
const RELEASE_PUBKEY_REL: &str = "keys/release-signing.pub";
const SIGNED_FILES: [&str; 3] = ["SHA256SUMS", "B3SUMS", "manifest.json"];

struct Args {
    command: String,
    out: String,
    dir: String,
    version: String,
    channel: String,
    commit: String,
    published_at: String,
    namespace: String,
    pubkey: String,
    key_env: String,
    tree: String,
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "out",
        "dir",
        "version",
        "channel",
        "commit",
        "published_at",
        "namespace",
        "pubkey",
        "key_env",
        "tree",
        "root",
    ];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of(
                "command",
                &["archive", "sums", "manifest", "sign", "verify", "check", "digest"],
                None,
            )?,
            out: f.str("out", Some(""))?,
            dir: f.str("dir", Some(""))?,
            version: f.str("version", Some(""))?,
            channel: f.one_of("channel", &["stable", "canary"], Some("canary"))?,
            commit: f.str("commit", Some(""))?,
            published_at: f.str("published_at", Some(""))?,
            namespace: f.str("namespace", Some(DEFAULT_SIGNING_NAMESPACE))?,
            pubkey: f.str("pubkey", Some(""))?,
            key_env: f.str("key_env", Some(DEFAULT_KEY_ENV))?,
            tree: f.one_of("tree", &["library"], Some("library"))?,
            root: f.str("root", Some("."))?,
        })
    }
}

/// BLAKE3 hex digest (64 lower-case hex chars) of raw bytes.
fn blake3_hex(bytes: &[u8]) -> String {
    Blake3::of(bytes).hex().as_str().to_owned()
}

/// SHA-256 hex digest (64 lower-case hex chars) of raw bytes.
fn sha256_hex(bytes: &[u8]) -> String {
    let raw = blaze_sha256::digest(bytes);
    format!("{}", blaze_hex::Hex(&raw))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TreeEntryKind {
    File,
    Symlink,
}

/// Collect every regular file and symlink under `dir`, excluding `DIGEST` at the root.
fn walk_for_digest(root: &Path, dir: &Path, out: &mut Vec<(String, PathBuf, TreeEntryKind)>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", dir.display()))?;
        let full = entry.path();
        let meta = fs::symlink_metadata(&full).map_err(|e| format!("stat {}: {e}", full.display()))?;
        let rel = full
            .strip_prefix(root)
            .map_err(|e| format!("relpath {}: {e}", full.display()))?
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        let ft = meta.file_type();
        if ft.is_symlink() {
            if rel != "DIGEST" {
                out.push((rel, full, TreeEntryKind::Symlink));
            }
        } else if ft.is_dir() {
            walk_for_digest(root, &full, out)?;
        } else if ft.is_file() {
            if rel != "DIGEST" {
                out.push((rel, full, TreeEntryKind::File));
            }
        } else {
            return Err(format!("{}: unsupported file type (neither file, symlink, nor directory)", full.display()));
        }
    }
    Ok(())
}

/// Compute the canonical BLAKE3 digest of a tree (matching `crates/blaze-toolchain` and the
/// historical `harness/library.py`): one sorted line per file or symlink (excluding root `DIGEST`),
/// `<kind> <blake3_hex> <rel_path>\n`, then BLAKE3 of the joined lines.
fn digest_of(root: &Path) -> Result<String, String> {
    let mut found = Vec::new();
    walk_for_digest(root, root, &mut found)?;
    found.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let mut lines = String::new();
    for (rel, full, kind) in found {
        match kind {
            TreeEntryKind::Symlink => {
                let target = fs::read_link(&full).map_err(|e| format!("readlink {}: {e}", full.display()))?;
                let hash = blake3_hex(target.as_os_str().as_bytes());
                let _ = writeln!(lines, "link {hash} {rel}");
            }
            TreeEntryKind::File => {
                let data = fs::read(&full).map_err(|e| format!("reading {}: {e}", full.display()))?;
                let hash = blake3_hex(&data);
                let _ = writeln!(lines, "file {hash} {rel}");
            }
        }
    }
    Ok(blake3_hex(lines.as_bytes()))
}

/// Encode a single PAX extended header record: `<len> <key>=<value>\n`.
fn pax_record(key: &str, value: &str) -> String {
    let rest_len = 1 + key.len() + 1 + value.len() + 1;
    let mut total = rest_len + 1;
    loop {
        let digits = total.to_string().len();
        if digits + rest_len == total {
            return format!("{total} {key}={value}\n");
        }
        total = digits + rest_len;
    }
}

fn write_octal(slot: &mut [u8], value: u64) -> Result<(), String> {
    let width = slot.len() - 1;
    let encoded = format!("{value:0width$o}");
    if encoded.len() > width {
        return Err(format!("tar octal overflow: {value} does not fit in {width} octal digits"));
    }
    slot[..width].copy_from_slice(encoded.as_bytes());
    slot[width] = 0;
    Ok(())
}

fn write_tar_header(
    out: &mut impl Write,
    name: &str,
    mode: u32,
    size: u64,
    typeflag: u8,
    linkname: &str,
) -> Result<(), String> {
    let mut pax = String::new();
    if name.len() > 100 || !name.is_ascii() {
        pax.push_str(&pax_record("path", name));
    }
    if linkname.len() > 100 || !linkname.is_ascii() {
        pax.push_str(&pax_record("linkpath", linkname));
    }
    if !pax.is_empty() {
        let pax_bytes = pax.as_bytes();
        let short_base = name.rsplit('/').next().unwrap_or("entry");
        let short_name = format!("PaxHeaders.0/{}", &short_base[..short_base.len().min(80)]);
        write_raw_ustar_header(out, &short_name, 0o644, pax_bytes.len() as u64, b'x', "")?;
        write_padded_payload(out, pax_bytes)?;
    }

    let trunc_name = truncate_utf8_bytes(name, 100);
    let trunc_link = truncate_utf8_bytes(linkname, 100);
    write_raw_ustar_header(out, trunc_name, mode, size, typeflag, trunc_link)
}

fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

fn write_raw_ustar_header(
    out: &mut impl Write,
    name: &str,
    mode: u32,
    size: u64,
    typeflag: u8,
    linkname: &str,
) -> Result<(), String> {
    let mut hdr = [0u8; 512];
    let name_bytes = name.as_bytes();
    hdr[..name_bytes.len().min(100)].copy_from_slice(&name_bytes[..name_bytes.len().min(100)]);
    write_octal(&mut hdr[100..108], u64::from(mode))?;
    write_octal(&mut hdr[108..116], 0)?; // uid = 0
    write_octal(&mut hdr[116..124], 0)?; // gid = 0
    write_octal(&mut hdr[124..136], size)?;
    write_octal(&mut hdr[136..148], 0)?; // mtime = 0
    hdr[148..156].fill(b' '); // checksum placeholder
    hdr[156] = typeflag;
    let link_bytes = linkname.as_bytes();
    hdr[157..157 + link_bytes.len().min(100)].copy_from_slice(&link_bytes[..link_bytes.len().min(100)]);
    hdr[257..263].copy_from_slice(b"ustar\0");
    hdr[263..265].copy_from_slice(b"00");
    write_octal(&mut hdr[329..337], 0)?; // devmajor = 0
    write_octal(&mut hdr[337..345], 0)?; // devminor = 0

    let sum: u32 = hdr.iter().map(|b| u32::from(*b)).sum();
    let chk = format!("{sum:06o}\0 ");
    hdr[148..156].copy_from_slice(chk.as_bytes());
    out.write_all(&hdr).map_err(|e| format!("writing tar header for {name}: {e}"))
}

fn write_padded_payload(out: &mut impl Write, bytes: &[u8]) -> Result<(), String> {
    out.write_all(bytes).map_err(|e| format!("writing tar payload: {e}"))?;
    let rem = bytes.len() % 512;
    if rem != 0 {
        let pad = [0u8; 512];
        out.write_all(&pad[..512 - rem]).map_err(|e| format!("writing tar padding: {e}"))?;
    }
    Ok(())
}

/// Stream a deterministic POSIX USTAR/PAX tar of `dir` under archive prefix `arc_dir`.
fn write_tar_dir(dir: &Path, arc_dir: &str, out: &mut impl Write) -> Result<(), String> {
    write_tar_header(out, arc_dir, 0o755, 0, b'5', "")?;

    let mut entries = Vec::new();
    let mut subdirs = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", dir.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let full = entry.path();
        let meta = fs::symlink_metadata(&full).map_err(|e| format!("stat {}: {e}", full.display()))?;
        let ft = meta.file_type();
        if ft.is_symlink() {
            entries.push((name, full, meta, TreeEntryKind::Symlink));
        } else if ft.is_file() {
            entries.push((name, full, meta, TreeEntryKind::File));
        } else if ft.is_dir() {
            subdirs.push((name, full));
        } else {
            return Err(format!("{}: unsupported file type", full.display()));
        }
    }

    entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for (name, full, meta, kind) in entries {
        let arc_path = format!("{arc_dir}/{name}");
        match kind {
            TreeEntryKind::Symlink => {
                let target = fs::read_link(&full).map_err(|e| format!("readlink {}: {e}", full.display()))?;
                let target_str = target.to_string_lossy();
                write_tar_header(out, &arc_path, 0o777, 0, b'2', &target_str)?;
            }
            TreeEntryKind::File => {
                let mode = if meta.permissions().mode() & 0o100 != 0 { 0o755 } else { 0o644 };
                let data = fs::read(&full).map_err(|e| format!("reading {}: {e}", full.display()))?;
                write_tar_header(out, &arc_path, mode, data.len() as u64, b'0', "")?;
                write_padded_payload(out, &data)?;
            }
        }
    }

    subdirs.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for (name, full) in subdirs {
        let sub_arc = format!("{arc_dir}/{name}");
        write_tar_dir(&full, &sub_arc, out)?;
    }
    Ok(())
}

/// Write a deterministic `<out_dir>/<name>-<digest>.tar.xz` from `tree_root` (whose `DIGEST` file
/// holds `<digest>`). Uses `xz -9 -c` on Linux and macOS's built-in liblzma `/usr/bin/tar` on macOS.
fn archive_tree(tree_root: &Path, name: &str, out_dir: &Path) -> Result<(String, PathBuf), String> {
    let digest_path = tree_root.join("DIGEST");
    let digest = fs::read_to_string(&digest_path)
        .map_err(|e| format!("reading {}: {e}", digest_path.display()))?
        .trim()
        .to_owned();
    fs::create_dir_all(out_dir).map_err(|e| format!("creating {}: {e}", out_dir.display()))?;
    let out_path = out_dir.join(format!("{name}-{digest}.tar.xz"));
    let part_path = out_dir.join(format!("{name}-{digest}.tar.xz.part"));

    let mut child = spawn_xz_writer(&part_path)?;
    let write_res = {
        let stdin = child.stdin.take().ok_or_else(|| "xz writer had no stdin pipe".to_owned())?;
        let mut buf = io::BufWriter::with_capacity(256 * 1024, stdin);
        let dir_res = write_tar_dir(tree_root, name, &mut buf);
        let eof_res = if dir_res.is_ok() {
            buf.write_all(&[0u8; 1024]).and_then(|()| buf.flush()).map_err(|e| format!("flushing tar stream: {e}"))
        } else {
            Ok(())
        };
        dir_res.and(eof_res)
    };
    let output = child.wait_with_output().map_err(|e| format!("waiting for xz compressor: {e}"))?;
    if let Err(err) = write_res {
        let _ = fs::remove_file(&part_path);
        return Err(err);
    }
    if !output.status.success() {
        let _ = fs::remove_file(&part_path);
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("xz compressor exited {}: {}", output.status, stderr.trim()));
    }
    fs::rename(&part_path, &out_path)
        .map_err(|e| format!("renaming {} -> {}: {e}", part_path.display(), out_path.display()))?;
    Ok((digest, out_path))
}

#[cfg(target_os = "macos")]
fn spawn_xz_writer(part_path: &Path) -> Result<std::process::Child, String> {
    Command::new("/usr/bin/tar")
        .arg("-cf")
        .arg(part_path)
        .args(["--options", "xz:compression-level=9", "-J", "@-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawning /usr/bin/tar for xz compression: {e}"))
}

#[cfg(not(target_os = "macos"))]
fn spawn_xz_writer(part_path: &Path) -> Result<std::process::Child, String> {
    let out_file = fs::File::create(part_path).map_err(|e| format!("creating {}: {e}", part_path.display()))?;
    Command::new("xz")
        .args(["-9", "-c"])
        .stdin(Stdio::piped())
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawning xz -9 -c (install xz-utils): {e}"))
}

/// Hash every `blaze-*.tar.gz` and `blaze-*.tar.xz` in `dir`, writing `SHA256SUMS` and `B3SUMS`.
fn write_sums(dir: &Path) -> Result<(PathBuf, PathBuf, usize), String> {
    let mut archives = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let meta = fs::metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
        if !meta.is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with("blaze-") && (name.ends_with(".tar.gz") || name.ends_with(".tar.xz")) {
            archives.push((name, path));
        }
    }
    archives.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    if archives.is_empty() {
        return Err(format!("{}: no blaze-*.tar.{{gz,xz}} archives found to hash", dir.display()));
    }

    let mut sha_lines = String::new();
    let mut b3_lines = String::new();
    for (name, path) in &archives {
        let data = fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
        let _ = writeln!(sha_lines, "{}  {name}", sha256_hex(&data));
        let _ = writeln!(b3_lines, "{}  {name}", blake3_hex(&data));
    }

    let sha_path = dir.join("SHA256SUMS");
    let b3_path = dir.join("B3SUMS");
    fs::write(&sha_path, sha_lines).map_err(|e| format!("writing {}: {e}", sha_path.display()))?;
    fs::write(&b3_path, b3_lines).map_err(|e| format!("writing {}: {e}", b3_path.display()))?;
    Ok((sha_path, b3_path, archives.len()))
}

/// Computes OpenSSH's `SHA256:<unpadded-base64>` fingerprint (identical to `ssh-keygen -lf`)
/// from a raw 32-byte Ed25519 public key.
fn openssh_fingerprint_sha256(public_key: &[u8; 32]) -> String {
    let blob = openssh_ed25519_public_key_blob(public_key);
    let digest = blaze_sha256::digest(&blob);
    let mut b64 = [0u8; 64];
    let len = STANDARD.encode_into(&digest, &mut b64).expect("sha256 base64 fits in 64 bytes");
    let encoded = std::str::from_utf8(&b64[..len]).expect("base64 ascii").trim_end_matches('=');
    format!("SHA256:{encoded}")
}

fn format_ssh_key_error(err: SshKeyError) -> &'static str {
    match err {
        SshKeyError::Malformed => "malformed OpenSSH key or SSHSIG envelope",
        SshKeyError::EncryptedPassphraseRequired => "OpenSSH private key is passphrase-encrypted (unencrypted key required for CI signing)",
        SshKeyError::HardwareKeyRequiresTouch => "hardware FIDO/Touch-ID OpenSSH key is unsupported for CI signing",
        SshKeyError::UnsupportedAlgorithm => "unsupported OpenSSH algorithm or SSHSIG namespace (expected ssh-ed25519 + sha512)",
        SshKeyError::CheckFailed => "Ed25519 key or signature cryptographic verification failed",
    }
}

fn with_scratch_alloc<T>(f: impl FnOnce(blaze_own::Alloc<'_>) -> Result<T, String>) -> Result<T, String> {
    let frame = blaze_mem::Frame::with_reserve(4 << 20, blaze_mem::Tag::Other)
        .map_err(|e| format!("reserving signing scratch frame: {e:?}"))?;
    let erased = blaze_own::Erased::new(&frame);
    f(erased.handle())
}

fn load_expected_pubkey(root: &Path, explicit_pubkey: &str) -> Result<Option<[u8; 32]>, String> {
    let line = if !explicit_pubkey.trim().is_empty() {
        explicit_pubkey.to_owned()
    } else {
        let path = root.join(RELEASE_PUBKEY_REL);
        if !path.is_file() {
            return Ok(None);
        }
        fs::read_to_string(&path).map_err(|e| format!("reading {}: {e}", path.display()))?
    };
    with_scratch_alloc(|alloc| {
        parse_openssh_public_key(line.as_bytes(), alloc)
            .map(Some)
            .map_err(|e| format!("parsing release public key: {}", format_ssh_key_error(e)))
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn utc_now_rfc3339() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let days = (secs / 86_400) as i64;
    let sod = secs % 86_400;
    let hh = sod / 3600;
    let mm = (sod % 3600) / 60;
    let ss = sod % 60;
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    format!("{year:04}-{m:02}-{d:02}T{hh:02}:{mm:02}:{ss:02}Z")
}

fn target_triple_from_archive(version: &str, name: &str) -> Option<String> {
    let prefix = format!("blaze-v{version}-");
    let rest = name.strip_prefix(&prefix)?;
    let triple = rest
        .strip_suffix(".tar.xz")
        .or_else(|| rest.strip_suffix(".tar.gz"))
        .or_else(|| rest.strip_suffix(".zip"))?;
    if triple.is_empty() {
        None
    } else {
        Some(triple.to_owned())
    }
}

fn min_os_for_triple(triple: &str) -> &'static str {
    match triple {
        "aarch64-apple-darwin" => "macOS 13.0+",
        "aarch64-unknown-linux-gnu" | "x86_64-unknown-linux-gnu" => "Linux glibc 2.34+",
        "x86_64-pc-windows-msvc" => "Windows 10+",
        "aarch64-pc-windows-msvc" => "Windows 11+",
        _ => "unknown",
    }
}

struct ManifestOpts<'a> {
    root: &'a Path,
    dir: &'a Path,
    version: &'a str,
    channel: &'a str,
    commit: &'a str,
    published_at: &'a str,
    namespace: &'a str,
    explicit_pubkey: &'a str,
}

/// Generates a deterministic, pretty-printed `<dir>/manifest.json` describing the release,
/// pinned toolchain, compatibility policy, signing identity, and target archives.
fn write_manifest(opts: &ManifestOpts<'_>) -> Result<PathBuf, String> {
    if opts.version.is_empty() {
        return Err("field `version` is required for `manifest`".to_owned());
    }
    let clean_ver = opts.version.trim().trim_start_matches('v');
    let pinned_nightly = fs::read_to_string(opts.root.join("pins/toolchain"))
        .map_err(|e| format!("reading pins/toolchain: {e}"))?
        .trim()
        .to_owned();
    let toolchain_pin_digest = fs::read_to_string(opts.root.join("crates/blaze-toolchain/PINNED"))
        .map_err(|e| format!("reading crates/blaze-toolchain/PINNED: {e}"))?
        .trim()
        .to_owned();
    let library_digest = fs::read_to_string(opts.root.join("library/DIGEST"))
        .map_err(|e| format!("reading library/DIGEST: {e}"))?
        .trim()
        .to_owned();

    let signing_key_fingerprint = match load_expected_pubkey(opts.root, opts.explicit_pubkey)? {
        Some(pk) => openssh_fingerprint_sha256(&pk),
        None => String::new(),
    };
    let published_at = if opts.published_at.trim().is_empty() {
        utc_now_rfc3339()
    } else {
        opts.published_at.trim().to_owned()
    };
    let namespace = if opts.namespace.is_empty() { DEFAULT_SIGNING_NAMESPACE } else { opts.namespace };

    let mut targets = Vec::new();
    for entry in fs::read_dir(opts.dir).map_err(|e| format!("reading {}: {e}", opts.dir.display()))? {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", opts.dir.display()))?;
        let path = entry.path();
        let meta = fs::metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
        if !meta.is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        let Some(triple) = target_triple_from_archive(clean_ver, &name) else {
            continue;
        };
        let data = fs::read(&path).map_err(|e| format!("reading {}: {e}", path.display()))?;
        let per_archive_sig = format!("{name}.sig");
        let signature = if opts.dir.join(&per_archive_sig).is_file() {
            per_archive_sig
        } else {
            "SHA256SUMS.sig".to_owned()
        };
        targets.push((
            name,
            triple,
            sha256_hex(&data),
            blake3_hex(&data),
            data.len() as u64,
            signature,
        ));
    }
    targets.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    if targets.is_empty() {
        return Err(format!(
            "{}: no blaze-v{clean_ver}-<triple>.tar.{{xz,gz}} archives found for manifest.json",
            opts.dir.display()
        ));
    }

    let rustc_version = blaze_pins::RUSTC_VERSION;
    let rustc_release = blaze_pins::RELEASE;
    let (maj, min, patch) = blaze_pins::RUSTC_RELEASE_TRIPLE;
    let msrv_ceiling = format!("{maj}.{min}.{patch}");

    let mut json = String::new();
    let _ = writeln!(json, "{{");
    let _ = writeln!(json, "  \"schema_version\": 1,");
    let _ = writeln!(json, "  \"version\": {},", json_escape(clean_ver));
    let _ = writeln!(json, "  \"channel\": {},", json_escape(opts.channel));
    let _ = writeln!(json, "  \"commit\": {},", json_escape(opts.commit.trim()));
    let _ = writeln!(json, "  \"published_at\": {},", json_escape(&published_at));
    let _ = writeln!(json, "  \"pinned_nightly\": {},", json_escape(&pinned_nightly));
    let _ = writeln!(json, "  \"rustc_version\": {},", json_escape(rustc_version));
    let _ = writeln!(json, "  \"supported_rust_editions\": [\"2015\", \"2018\", \"2021\", \"2024\"],");
    let _ = writeln!(json, "  \"supported_rust_versions\": {{");
    let _ = writeln!(json, "    \"max_supported\": {},", json_escape(&msrv_ceiling));
    let _ = writeln!(json, "    \"rustc_release\": {},", json_escape(rustc_release));
    let _ = writeln!(json, "    \"min_tested\": \"1.56.0\",");
    let _ = writeln!(
        json,
        "    \"msrv_policy\": {}",
        json_escape("Supports Rust editions 2015, 2018, 2021, and 2024 up to the bundled pinned std/rustc release; crates declaring a newer package.rust-version are refused with a diagnostic.")
    );
    let _ = writeln!(json, "  }},");
    let _ = writeln!(json, "  \"toolchain_pin_digest\": {},", json_escape(&toolchain_pin_digest));
    let _ = writeln!(json, "  \"library_digest\": {},", json_escape(&library_digest));
    let _ = writeln!(json, "  \"signing_key_fingerprint\": {},", json_escape(&signing_key_fingerprint));
    let _ = writeln!(json, "  \"signing_namespace\": {},", json_escape(namespace));
    let _ = writeln!(json, "  \"targets\": [");
    for (idx, (archive, triple, sha256, blake3, bytes, signature)) in targets.iter().enumerate() {
        let min_os = min_os_for_triple(triple);
        let _ = writeln!(json, "    {{");
        let _ = writeln!(json, "      \"triple\": {},", json_escape(triple));
        let _ = writeln!(json, "      \"archive\": {},", json_escape(archive));
        let _ = writeln!(json, "      \"sha256\": {},", json_escape(sha256));
        let _ = writeln!(json, "      \"blake3\": {},", json_escape(blake3));
        let _ = writeln!(json, "      \"bytes\": {bytes},");
        let _ = writeln!(json, "      \"signature\": {},", json_escape(signature));
        let _ = writeln!(json, "      \"min_os\": {}", json_escape(min_os));
        if idx + 1 < targets.len() {
            let _ = writeln!(json, "    }},");
        } else {
            let _ = writeln!(json, "    }}");
        }
    }
    let _ = writeln!(json, "  ]");
    let _ = writeln!(json, "}}");

    let manifest_path = opts.dir.join("manifest.json");
    fs::write(&manifest_path, json).map_err(|e| format!("writing {}: {e}", manifest_path.display()))?;
    Ok(manifest_path)
}

/// Signs `SHA256SUMS`, `B3SUMS`, and `manifest.json` in `dir` using an OpenSSH Ed25519 private
/// key PEM, self-verifies every generated `*.sig`, and checks against `keys/release-signing.pub`
/// if present.
fn sign_release_dir(
    root: &Path,
    dir: &Path,
    namespace: &str,
    private_key_pem: &[u8],
    explicit_pubkey: &str,
) -> Result<String, String> {
    let key = with_scratch_alloc(|alloc| {
        Ed25519SigningKey::parse_openssh_private_key(private_key_pem, alloc)
            .map_err(|e| format!("parsing signing private key: {}", format_ssh_key_error(e)))
    })?;
    let fp = openssh_fingerprint_sha256(key.public_key());
    if let Some(expected_pk) = load_expected_pubkey(root, explicit_pubkey)?
        && expected_pk != *key.public_key()
    {
        return Err(format!(
            "signing key fingerprint mismatch: private key is {fp}, expected {}",
            openssh_fingerprint_sha256(&expected_pk)
        ));
    }

    for file_name in SIGNED_FILES {
        let target = dir.join(file_name);
        if !target.is_file() {
            return Err(format!("missing required release metadata file to sign: {}", target.display()));
        }
        let payload = fs::read(&target).map_err(|e| format!("reading {}: {e}", target.display()))?;
        let armored = with_scratch_alloc(|alloc| {
            let sig = sign_sshsig_in(&key, namespace, &payload, alloc);
            let mut text = sig.as_str().to_owned();
            if !text.ends_with('\n') {
                text.push('\n');
            }
            let verified_pk = verify_sshsig(text.as_bytes(), namespace, &payload, alloc)
                .map_err(|e| format!("self-verifying {file_name}.sig: {}", format_ssh_key_error(e)))?;
            if verified_pk != *key.public_key() {
                return Err(format!("self-verification public key mismatch for {file_name}.sig"));
            }
            Ok(text)
        })?;
        let sig_path = dir.join(format!("{file_name}.sig"));
        fs::write(&sig_path, armored.as_bytes())
            .map_err(|e| format!("writing {}: {e}", sig_path.display()))?;
    }
    Ok(fp)
}

/// Verifies `SHA256SUMS.sig`, `B3SUMS.sig`, and `manifest.json.sig` in `dir` against the
/// expected OpenSSH Ed25519 public key.
fn verify_release_dir(
    root: &Path,
    dir: &Path,
    namespace: &str,
    explicit_pubkey: &str,
) -> Result<String, String> {
    let expected_pk = load_expected_pubkey(root, explicit_pubkey)?.ok_or_else(|| {
        format!("no public key given and {} does not exist", root.join(RELEASE_PUBKEY_REL).display())
    })?;
    let expected_fp = openssh_fingerprint_sha256(&expected_pk);
    for file_name in SIGNED_FILES {
        let payload_path = dir.join(file_name);
        let sig_path = dir.join(format!("{file_name}.sig"));
        let payload = fs::read(&payload_path)
            .map_err(|e| format!("reading {}: {e}", payload_path.display()))?;
        let sig_bytes = fs::read(&sig_path)
            .map_err(|e| format!("reading {}: {e}", sig_path.display()))?;
        let got_pk = with_scratch_alloc(|alloc| {
            verify_sshsig(&sig_bytes, namespace, &payload, alloc)
                .map_err(|e| format!("verifying {}: {}", sig_path.display(), format_ssh_key_error(e)))
        })?;
        if got_pk != expected_pk {
            return Err(format!(
                "{}: signed by key {}, expected {}",
                sig_path.display(),
                openssh_fingerprint_sha256(&got_pk),
                expected_fp
            ));
        }
    }
    Ok(expected_fp)
}

fn run_archive(root: &Path, out: &str) -> Result<(), String> {
    if out.is_empty() {
        return Err("field `out` is required for `archive`".to_owned());
    }
    let library_root = root.join("library");
    let digest_path = library_root.join("DIGEST");
    let kept = fs::read_to_string(&digest_path)
        .map_err(|e| format!("reading {}: {e}", digest_path.display()))?
        .trim()
        .to_owned();
    let actual = digest_of(&library_root)?;
    if kept != actual {
        return Err(format!(
            "library/DIGEST is stale: file says {kept}, computed {actual}: run `blaze run -q -p scripts-release --bin library_archive -- '{{\"command\": \"digest\"}}'`"
        ));
    }
    let (digest, out_path) = archive_tree(&library_root, "library", Path::new(out))?;
    println!("digest={digest}");
    println!("archive={}", out_path.display());
    Ok(())
}

fn run_check(root: &Path) -> Result<(), String> {
    let library_root = root.join("library");
    let digest_path = library_root.join("DIGEST");
    let kept = fs::read_to_string(&digest_path).ok().map(|s| s.trim().to_owned());
    let actual = digest_of(&library_root)?;
    if kept.as_deref() != Some(actual.as_str()) {
        return Err(format!(
            "library/DIGEST is stale: file says {:?}, computed {actual}: run `blaze run -q -p scripts-release --bin library_archive -- '{{\"command\": \"digest\"}}'`",
            kept
        ));
    }
    println!("{SCRIPT}: library/DIGEST is the digest of library/ ({actual})");
    Ok(())
}

fn run_digest(root: &Path) -> Result<(), String> {
    let library_root = root.join("library");
    let actual = digest_of(&library_root)?;
    let digest_path = library_root.join("DIGEST");
    fs::write(&digest_path, format!("{actual}\n")).map_err(|e| format!("writing {}: {e}", digest_path.display()))?;
    println!("library/DIGEST: {actual}");
    Ok(())
}

fn verify_selftest() -> Result<(), String> {
    let tmp = TempDir::new("blaze-library-archive-test").map_err(|e| format!("tempdir: {e}"))?;
    let tree = tmp.path().join("library");
    let nested = tree.join("a/b/c");
    fs::create_dir_all(&nested).map_err(|e| e.to_string())?;
    fs::write(tree.join("hello.txt"), b"hello world\n").map_err(|e| e.to_string())?;
    let exe_path = nested.join("tool.sh");
    fs::write(&exe_path, b"#!/bin/sh\necho ok\n").map_err(|e| e.to_string())?;
    fs::set_permissions(&exe_path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;

    // Long path (> 100 chars) to exercise PAX extended header support.
    let long_dir = tree.join("deep/".repeat(22));
    fs::create_dir_all(&long_dir).map_err(|e| e.to_string())?;
    fs::write(long_dir.join("leaf_with_very_long_filename.rs"), b"pub const X: u32 = 42;\n").map_err(|e| e.to_string())?;

    // Symlink entry.
    std::os::unix::fs::symlink("hello.txt", tree.join("link.txt")).map_err(|e| e.to_string())?;

    let d1 = digest_of(&tree)?;
    // Adding DIGEST at the root must not alter digest_of.
    fs::write(tree.join("DIGEST"), format!("{d1}\n")).map_err(|e| e.to_string())?;
    let d2 = digest_of(&tree)?;
    if d1 != d2 {
        return Err(format!("digest_of changed after writing DIGEST: {d1} vs {d2}"));
    }

    // Archive twice into separate directories and verify byte-for-byte determinism.
    let out1 = tmp.path().join("out1");
    let out2 = tmp.path().join("out2");
    let (ad1, p1) = archive_tree(&tree, "library", &out1)?;
    let (ad2, p2) = archive_tree(&tree, "library", &out2)?;
    if ad1 != d1 || ad2 != d1 {
        return Err(format!("archive digest mismatch: {ad1}, {ad2}, want {d1}"));
    }
    let bytes1 = fs::read(&p1).map_err(|e| e.to_string())?;
    let bytes2 = fs::read(&p2).map_err(|e| e.to_string())?;
    if bytes1 != bytes2 {
        return Err(format!("archive is not deterministic: {} bytes vs {} bytes", bytes1.len(), bytes2.len()));
    }

    // Unpack with system `tar -xJf` and verify round-trip digest and executable bit.
    let unpacked = tmp.path().join("unpacked");
    fs::create_dir_all(&unpacked).map_err(|e| e.to_string())?;
    let status = Command::new("tar")
        .arg("-xJf")
        .arg(&p1)
        .arg("-C")
        .arg(&unpacked)
        .status()
        .map_err(|e| format!("spawning tar -xJf: {e}"))?;
    if !status.success() {
        return Err(format!("tar -xJf exited {status}"));
    }
    let unpacked_lib = unpacked.join("library");
    let d_unpacked = digest_of(&unpacked_lib)?;
    if d_unpacked != d1 {
        return Err(format!("unpacked digest mismatch: got {d_unpacked}, want {d1}"));
    }
    let unpacked_mode = fs::metadata(unpacked_lib.join("a/b/c/tool.sh"))
        .map_err(|e| e.to_string())?
        .permissions()
        .mode()
        & 0o777;
    if unpacked_mode != 0o755 {
        return Err(format!("executable mode lost in archive: got {unpacked_mode:o}, want 755"));
    }

    // Verify `sums` produces exact SHA256SUMS and B3SUMS in sorted order.
    let sums_dir = tmp.path().join("sums");
    fs::create_dir_all(&sums_dir).map_err(|e| e.to_string())?;
    fs::write(sums_dir.join("blaze-v0.1-z.tar.xz"), b"abc").map_err(|e| e.to_string())?;
    fs::write(sums_dir.join("blaze-v0.1-a.tar.gz"), b"").map_err(|e| e.to_string())?;
    fs::write(sums_dir.join("library-0000.tar.xz"), b"ignored").map_err(|e| e.to_string())?;
    let (sha_path, b3_path, count) = write_sums(&sums_dir)?;
    if count != 2 {
        return Err(format!("expected 2 release archives hashed, got {count}"));
    }
    let want_sha = concat!(
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  blaze-v0.1-a.tar.gz\n",
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  blaze-v0.1-z.tar.xz\n",
    );
    let want_b3 = concat!(
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262  blaze-v0.1-a.tar.gz\n",
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85  blaze-v0.1-z.tar.xz\n",
    );
    let got_sha = fs::read_to_string(&sha_path).map_err(|e| e.to_string())?;
    let got_b3 = fs::read_to_string(&b3_path).map_err(|e| e.to_string())?;
    if got_sha != want_sha {
        return Err(format!("SHA256SUMS mismatch:\ngot:\n{got_sha}\nwant:\n{want_sha}"));
    }
    if got_b3 != want_b3 {
        return Err(format!("B3SUMS mismatch:\ngot:\n{got_b3}\nwant:\n{want_b3}"));
    }

    // Verify `manifest` + pure-Blaze SSHSIG `sign` + `verify` round-trip.
    let rel_root = tmp.path().join("repo");
    fs::create_dir_all(rel_root.join("pins")).map_err(|e| e.to_string())?;
    fs::create_dir_all(rel_root.join("crates/blaze-toolchain")).map_err(|e| e.to_string())?;
    fs::create_dir_all(rel_root.join("library")).map_err(|e| e.to_string())?;
    fs::create_dir_all(rel_root.join("keys")).map_err(|e| e.to_string())?;
    fs::write(rel_root.join("pins/toolchain"), "nightly-2026-10-27\n").map_err(|e| e.to_string())?;
    fs::write(rel_root.join("crates/blaze-toolchain/PINNED"), "0".repeat(64) + "\n").map_err(|e| e.to_string())?;
    fs::write(rel_root.join("library/DIGEST"), "1".repeat(64) + "\n").map_err(|e| e.to_string())?;

    let test_key = Ed25519SigningKey::from_seed([0x42u8; 32]);
    let (test_priv_pem, test_pub_line) = with_scratch_alloc(|alloc| {
        let priv_pem = test_key.encode_openssh_private_key("test@blaze.ix.dev", 0x1234_5678, alloc);
        let pub_line = test_key.encode_openssh_public_key("test@blaze.ix.dev", alloc);
        Ok((priv_pem.as_str().to_owned(), pub_line.as_str().to_owned()))
    })?;
    fs::write(rel_root.join(RELEASE_PUBKEY_REL), &test_pub_line).map_err(|e| e.to_string())?;

    let rel_dir = tmp.path().join("release_out");
    fs::create_dir_all(&rel_dir).map_err(|e| e.to_string())?;
    fs::write(rel_dir.join("blaze-v0.2-aarch64-apple-darwin.tar.xz"), b"fake-macos-tar").map_err(|e| e.to_string())?;
    fs::write(rel_dir.join("blaze-v0.2-x86_64-unknown-linux-gnu.tar.xz"), b"fake-linux-tar").map_err(|e| e.to_string())?;
    write_sums(&rel_dir)?;
    let manifest_path = write_manifest(&ManifestOpts {
        root: &rel_root,
        dir: &rel_dir,
        version: "0.2",
        channel: "stable",
        commit: "abcdef0123456789abcdef0123456789abcdef01",
        published_at: "2026-12-07T18:00:00Z",
        namespace: DEFAULT_SIGNING_NAMESPACE,
        explicit_pubkey: "",
    })?;
    let manifest_text = fs::read_to_string(&manifest_path).map_err(|e| e.to_string())?;
    for required in [
        "\"version\": \"0.2\"",
        "\"channel\": \"stable\"",
        "\"pinned_nightly\": \"nightly-2026-10-27\"",
        "\"supported_rust_editions\": [\"2015\", \"2018\", \"2021\", \"2024\"]",
        "\"signing_namespace\": \"blaze-release\"",
        "\"triple\": \"aarch64-apple-darwin\"",
        "\"min_os\": \"macOS 13.0+\"",
        "\"triple\": \"x86_64-unknown-linux-gnu\"",
        "\"min_os\": \"Linux glibc 2.34+\"",
    ] {
        if !manifest_text.contains(required) {
            return Err(format!("manifest.json missing expected entry {required}:\n{manifest_text}"));
        }
    }
    let fp = sign_release_dir(&rel_root, &rel_dir, DEFAULT_SIGNING_NAMESPACE, test_priv_pem.as_bytes(), "")?;
    let verified_fp = verify_release_dir(&rel_root, &rel_dir, DEFAULT_SIGNING_NAMESPACE, "")?;
    if fp != verified_fp || !fp.starts_with("SHA256:") {
        return Err(format!("signing fingerprint mismatch: {fp} vs {verified_fp}"));
    }
    fs::write(rel_dir.join("SHA256SUMS"), b"tampered\n").map_err(|e| e.to_string())?;
    if verify_release_dir(&rel_root, &rel_dir, DEFAULT_SIGNING_NAMESPACE, "").is_ok() {
        return Err("tampered SHA256SUMS unexpectedly passed signature verification".to_owned());
    }

    // Strict input parsing refuses unknown fields.
    let bad = input::read(r#"{"command": "check", "extra": true}"#).and_then(|v| input::of::<Args>(&v, ""));
    if bad.is_ok() {
        return Err("strict input parser accepted unknown field `extra`".to_owned());
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 1 {
        eprint!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
        std::process::exit(1);
    }
    if args[0] == "selftest" {
        if let Err(e) = verify_selftest() {
            fail(SCRIPT, &e);
        }
        println!("{SCRIPT} selftest: ok");
        return;
    }
    let given: Args = input::read(&args[0])
        .and_then(|v| input::of(&v, ""))
        .unwrap_or_else(|e| fail(SCRIPT, &e.0));
    let root = Path::new(&given.root);
    let res = match given.command.as_str() {
        "archive" => run_archive(root, &given.out),
        "sums" => {
            if given.dir.is_empty() {
                Err("field `dir` is required for `sums`".to_owned())
            } else {
                write_sums(Path::new(&given.dir)).map(|_| ())
            }
        }
        "manifest" => {
            if given.dir.is_empty() {
                Err("field `dir` is required for `manifest`".to_owned())
            } else {
                write_manifest(&ManifestOpts {
                    root,
                    dir: Path::new(&given.dir),
                    version: &given.version,
                    channel: &given.channel,
                    commit: &given.commit,
                    published_at: &given.published_at,
                    namespace: &given.namespace,
                    explicit_pubkey: &given.pubkey,
                })
                .map(|path| println!("manifest={}", path.display()))
            }
        }
        "sign" => {
            if given.dir.is_empty() {
                Err("field `dir` is required for `sign`".to_owned())
            } else {
                match std::env::var(&given.key_env) {
                    Ok(pem) if !pem.trim().is_empty() => sign_release_dir(
                        root,
                        Path::new(&given.dir),
                        &given.namespace,
                        pem.as_bytes(),
                        &given.pubkey,
                    )
                    .map(|fp| println!("fingerprint={fp}")),
                    _ => Err(format!(
                        "signing key environment variable `{}` is unset or empty",
                        given.key_env
                    )),
                }
            }
        }
        "verify" => {
            if given.dir.is_empty() {
                Err("field `dir` is required for `verify`".to_owned())
            } else {
                verify_release_dir(root, Path::new(&given.dir), &given.namespace, &given.pubkey)
                    .map(|fp| println!("verified={fp}"))
            }
        }
        "check" => run_check(root),
        "digest" => run_digest(root),
        other => Err(format!("unknown command `{other}`")),
    };
    if let Err(e) = res {
        fail(SCRIPT, &e);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn library_archive_deterministic_archive_and_hashes() {
        verify_selftest().expect("library_archive selftest must pass");
    }

    #[test]
    fn library_archive_digest_exact_vector() {
        let tmp = TempDir::new("blaze-library-digest-vec").expect("tempdir");
        let root = tmp.path();
        fs::create_dir_all(root.join("sub")).expect("mkdir");
        fs::write(root.join("b.txt"), b"beta").expect("write b");
        fs::write(root.join("sub/a.txt"), b"alpha").expect("write a");
        std::os::unix::fs::symlink("b.txt", root.join("a_link")).expect("symlink");
        fs::write(root.join("DIGEST"), b"ignored\n").expect("write DIGEST");

        let expected_manifest = format!(
            "link {} a_link\nfile {} b.txt\nfile {} sub/a.txt\n",
            blake3_hex(b"b.txt"),
            blake3_hex(b"beta"),
            blake3_hex(b"alpha"),
        );
        let expected = blake3_hex(expected_manifest.as_bytes());
        let actual = digest_of(root).expect("digest_of");
        assert_eq!(actual, expected);
    }

    #[test]
    fn sshsig_release_signatures_verify_with_system_ssh_keygen() {
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root");
        let committed_pk = load_expected_pubkey(repo_root, "")
            .expect("load keys/release-signing.pub")
            .expect("keys/release-signing.pub must exist");
        assert_eq!(
            openssh_fingerprint_sha256(&committed_pk),
            "SHA256:w0E8nZs7CBtr1AJ7uCyKIsWOsKTNQrfG3ar61sNWncU"
        );

        let tmp = TempDir::new("blaze-sshsig-interop").expect("tempdir");
        let key = Ed25519SigningKey::from_seed([0x99u8; 32]);
        let (priv_pem, pub_line) = with_scratch_alloc(|alloc| {
            Ok((
                key.encode_openssh_private_key("blaze-release@ix.dev", 0xCAFE_BABE, alloc).as_str().to_owned(),
                key.encode_openssh_public_key("blaze-release@ix.dev", alloc).as_str().to_owned(),
            ))
        })
        .expect("encode test key");
        let out_dir = tmp.path().join("out");
        fs::create_dir_all(&out_dir).expect("mkdir out");
        fs::write(out_dir.join("SHA256SUMS"), b"deadbeef  blaze-v0.2-aarch64-apple-darwin.tar.xz\n").expect("sums");
        fs::write(out_dir.join("B3SUMS"), b"cafebabe  blaze-v0.2-aarch64-apple-darwin.tar.xz\n").expect("b3");
        fs::write(out_dir.join("manifest.json"), b"{\"version\":\"0.2\"}\n").expect("manifest");

        sign_release_dir(tmp.path(), &out_dir, DEFAULT_SIGNING_NAMESPACE, priv_pem.as_bytes(), &pub_line)
            .expect("sign_release_dir");
        verify_release_dir(tmp.path(), &out_dir, DEFAULT_SIGNING_NAMESPACE, &pub_line)
            .expect("verify_release_dir");

        if Command::new("ssh-keygen").arg("-V").output().is_ok() {
            let allowed = tmp.path().join("allowed_signers");
            fs::write(&allowed, format!("blaze-release@ix.dev {}", pub_line.trim())).expect("allowed_signers");
            for name in SIGNED_FILES {
                let payload_file = fs::File::open(out_dir.join(name)).expect("open payload");
                let status = Command::new("ssh-keygen")
                    .args([
                        "-Y",
                        "verify",
                        "-f",
                        allowed.to_str().expect("utf8"),
                        "-I",
                        "blaze-release@ix.dev",
                        "-n",
                        DEFAULT_SIGNING_NAMESPACE,
                        "-s",
                        out_dir.join(format!("{name}.sig")).to_str().expect("utf8"),
                    ])
                    .stdin(Stdio::from(payload_file))
                    .output()
                    .expect("run ssh-keygen -Y verify");
                assert!(
                    status.status.success(),
                    "ssh-keygen -Y verify failed for {name}: stdout={} stderr={}",
                    String::from_utf8_lossy(&status.stdout),
                    String::from_utf8_lossy(&status.stderr)
                );
            }
        }
    }
}
