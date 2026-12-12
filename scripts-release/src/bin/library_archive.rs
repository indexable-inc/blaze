//! library_archive: archive `library/` as a deterministic `.tar.xz`, check/update `library/DIGEST`,
//! and generate release `SHA256SUMS` + `B3SUMS` (pure Rust replacement for `harness/library.py`
//! archive/digest/check and the inline `release.yaml` blake3 Python snippet).
//!
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "archive", "out": "/tmp/out"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "sums", "dir": "out"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "check"}'
//!     blaze run -q -p scripts-release --bin library_archive -- '{"command": "digest"}'
//!     blaze run -q -p scripts-release --bin library_archive -- selftest

const DOC: &str = r#"library_archive: deterministic library/ archive, library/DIGEST, and release checksums.

    blaze run -q -p scripts-release --bin library_archive -- '{"command": "archive", "out": "<dir>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "sums", "dir": "<dir>"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "check"}'
    blaze run -q -p scripts-release --bin library_archive -- '{"command": "digest"}'
    blaze run -q -p scripts-release --bin library_archive -- selftest

The input is one JSON object:

    command   archive  verify library/DIGEST and write <out>/library-<digest>.tar.xz, printing
                       `digest=<digest>` and `archive=<path>`
              sums     hash every `blaze-*.gz`, `blaze-launcher-*.gz`, `blaze-fact-shim-*.gz`,
                       `sysroot-*.bzex01` (and historical `blaze-*.tar.{gz,xz}`) in <dir>,
                       merging uncompressed binary `.sha256` sidecars into <dir>/SHA256SUMS
                       and writing <dir>/B3SUMS in sorted filename order
              check    verify library/DIGEST matches the BLAKE3 tree digest of library/
              digest   recompute and write library/DIGEST
    out       output directory for `archive` (required for `archive`)
    dir       directory containing release archives for `sums` (required for `sums`)
    tree      shipped tree name for `archive` ("library")
    root      repository root (".")
"#;

use std::{
    fmt::Write as _,
    fs,
    io::{self, Write},
    os::unix::{ffi::OsStrExt, fs::PermissionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use blaze_fetch::digest::Blake3;
use blaze_script::{
    TempDir, fail,
    input::{self, Fields, Input, InputError},
};

const SCRIPT: &str = "library_archive";

struct Args {
    command: String,
    out: String,
    dir: String,
    tree: String,
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "out", "dir", "tree", "root"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["archive", "sums", "check", "digest"], None)?,
            out: f.str("out", Some(""))?,
            dir: f.str("dir", Some(""))?,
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

fn is_release_hash_asset(name: &str) -> bool {
    if name.starts_with("sysroot-") && name.ends_with(".bzex01") {
        return true;
    }
    let is_bin = name.starts_with("blaze-")
        || name.starts_with("blaze-launcher-")
        || name.starts_with("blaze-fact-shim-");
    is_bin && (name.ends_with(".gz") || name.ends_with(".tar.xz"))
}

fn is_uncompressed_bin_sha256(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".sha256") else {
        return false;
    };
    if stem.ends_with(".gz") || stem.ends_with(".tar.xz") || stem.ends_with(".bzex01") {
        return false;
    }
    stem.starts_with("blaze-")
        || stem.starts_with("blaze-launcher-")
        || stem.starts_with("blaze-fact-shim-")
}

/// Hash every release `.gz` binary, `.bzex01` sysroot bundle (and historical `.tar.{gz,xz}`
/// archive) in `dir`, writing `SHA256SUMS` (including uncompressed binary digests from
/// `<bin>.sha256` sidecars for streaming `curl | gzip -dc` verification) and `B3SUMS`.
fn write_sums(dir: &Path) -> Result<(PathBuf, PathBuf, usize), String> {
    let mut assets = Vec::new();
    let mut sha_entries: Vec<(String, String)> = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let meta = fs::metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
        if !meta.is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if is_release_hash_asset(&name) {
            assets.push((name, path));
        } else if is_uncompressed_bin_sha256(&name) {
            let expected_stem = name.strip_suffix(".sha256").unwrap_or(&name);
            let text = fs::read_to_string(&path).map_err(|e| format!("reading {}: {e}", path.display()))?;
            let mut parts = text.split_whitespace();
            let digest = parts.next().unwrap_or("");
            let file = parts.next().unwrap_or("");
            if digest.len() != 64
                || !digest.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                || file != expected_stem
            {
                return Err(format!("{}: invalid uncompressed binary sha256 sidecar", path.display()));
            }
            sha_entries.push((expected_stem.to_owned(), digest.to_owned()));
        }
    }
    assets.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    if assets.is_empty() {
        return Err(format!("{}: no release assets (*.gz, *.bzex01, *.tar.xz) found to hash", dir.display()));
    }

    let mut b3_lines = String::new();
    for (name, path) in &assets {
        let data = fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
        sha_entries.push((name.clone(), sha256_hex(&data)));
        let _ = writeln!(b3_lines, "{}  {name}", blake3_hex(&data));
    }
    sha_entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let mut sha_lines = String::new();
    for (name, digest) in &sha_entries {
        let _ = writeln!(sha_lines, "{digest}  {name}");
    }

    let sha_path = dir.join("SHA256SUMS");
    let b3_path = dir.join("B3SUMS");
    fs::write(&sha_path, sha_lines).map_err(|e| format!("writing {}: {e}", sha_path.display()))?;
    fs::write(&b3_path, b3_lines).map_err(|e| format!("writing {}: {e}", b3_path.display()))?;
    Ok((sha_path, b3_path, assets.len()))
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

    // Verify `sums` produces exact SHA256SUMS (including uncompressed `.sha256` sidecar) and B3SUMS.
    let sums_dir = tmp.path().join("sums");
    fs::create_dir_all(&sums_dir).map_err(|e| e.to_string())?;
    fs::write(sums_dir.join("blaze-v0.1-z.gz"), b"abc").map_err(|e| e.to_string())?;
    fs::write(
        sums_dir.join("blaze-v0.1-z.sha256"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  blaze-v0.1-z\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(sums_dir.join("sysroot-v0.1-a.bzex01"), b"").map_err(|e| e.to_string())?;
    fs::write(sums_dir.join("library-0000.tar.xz"), b"ignored").map_err(|e| e.to_string())?;
    let (sha_path, b3_path, count) = write_sums(&sums_dir)?;
    if count != 2 {
        return Err(format!("expected 2 release assets hashed, got {count}"));
    }
    let want_sha = concat!(
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  blaze-v0.1-z\n",
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  blaze-v0.1-z.gz\n",
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  sysroot-v0.1-a.bzex01\n",
    );
    let want_b3 = concat!(
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85  blaze-v0.1-z.gz\n",
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262  sysroot-v0.1-a.bzex01\n",
    );
    let got_sha = fs::read_to_string(&sha_path).map_err(|e| e.to_string())?;
    let got_b3 = fs::read_to_string(&b3_path).map_err(|e| e.to_string())?;
    if got_sha != want_sha {
        return Err(format!("SHA256SUMS mismatch:\ngot:\n{got_sha}\nwant:\n{want_sha}"));
    }
    if got_b3 != want_b3 {
        return Err(format!("B3SUMS mismatch:\ngot:\n{got_b3}\nwant:\n{want_b3}"));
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
}
