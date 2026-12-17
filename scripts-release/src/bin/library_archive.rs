#![forbid(unsafe_code)]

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
    fs,
    io::{self, Write},
    os::unix::fs::PermissionsExt,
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
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "out", "dir", "tree", "root"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        f.one_of("tree", &["library"], Some("library"))?;
        Ok(Args {
            command: f.one_of("command", &["archive", "sums", "check", "digest"], None)?,
            out: f.str("out", Some(""))?,
            dir: f.str("dir", Some(""))?,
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

fn require_directory(path: &Path) -> Result<(), String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    if !meta.is_dir() {
        return Err(format!("{}: expected a directory, refusing links", path.display()));
    }
    Ok(())
}

fn entry_name(entry: &fs::DirEntry) -> Result<String, String> {
    let name = entry.file_name().into_string().map_err(|_| format!("non-UTF-8 path: {:?}", entry.path()))?;
    if name.contains(['\\', ':']) || name.chars().any(char::is_control) {
        return Err(format!("unsupported archive or checksum name: {name:?}"));
    }
    Ok(name)
}

/// Compute the canonical BLAKE3 digest of a tree (matching `crates/blaze-toolchain` and the
/// historical `harness/library.py`): one sorted line per file or symlink (excluding root `DIGEST`),
/// `<kind> <blake3_hex> <rel_path>\n`, then BLAKE3 of the joined lines.
fn digest_of(root: &Path) -> Result<String, String> {
    process_tree(root, None::<&mut io::Sink>, "")
}

/// Hash the very same bytes we send to tar, even if files change during compression.
fn process_tree(root: &Path, out: Option<&mut impl Write>, digest: &str) -> Result<String, String> {
    let mut entries = Vec::new();
    walk_tree(root, "", out, digest, &mut entries)?;
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut lines = String::new();
    for (rel, kind, hash) in entries {
        lines.push_str(&format!("{kind} {hash} {rel}\n"));
    }
    Ok(blake3_hex(lines.as_bytes()))
}

/// Encode a single PAX extended header record: `<len> <key>=<value>\n`.
fn pax_record(key: &str, value: &str) -> Result<String, String> {
    let rest_len = key.len().checked_add(value.len()).and_then(|n| n.checked_add(3))
        .ok_or("PAX record too large")?;
    let mut digits = 1;
    loop {
        let total = rest_len.checked_add(digits).ok_or("PAX record too large")?;
        let width = total.to_string().len();
        if width == digits {
            return Ok(format!("{total} {key}={value}\n"));
        }
        digits = width;
    }
}

fn write_octal(slot: &mut [u8], value: u64) -> Result<(), String> {
    let width = slot.len().checked_sub(1).ok_or("empty tar octal field")?;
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
        pax.push_str(&pax_record("path", name)?);
    }
    if linkname.len() > 100 || !linkname.is_ascii() {
        pax.push_str(&pax_record("linkpath", linkname)?);
    }
    if !pax.is_empty() {
        let pax_bytes = pax.as_bytes();
        let base = name.rsplit('/').next().unwrap_or("entry");
        let short_name = format!("PaxHeaders.0/{}", truncate_utf8_bytes(base, 80));
        let length = u64::try_from(pax_bytes.len()).map_err(|_| "PAX header too large")?;
        write_raw_ustar_header(out, &short_name, 0o644, length, b'x', "")?;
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

/// Keep tar ordering independent of the filesystem's directory iteration order.
fn walk_tree(
    dir: &Path,
    prefix: &str,
    mut out: Option<&mut impl Write>,
    digest: &str,
    manifest: &mut Vec<(String, &'static str, String)>,
) -> Result<(), String> {
    require_directory(dir)?;
    if let Some(writer) = out.as_deref_mut() {
        let arc_dir = if prefix.is_empty() { "library".to_owned() } else { format!("library/{prefix}") };
        write_tar_header(writer, &arc_dir, 0o755, 0, b'5', "")?;
    }

    let mut entries = Vec::new();
    let mut subdirs = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", dir.display()))?;
        let name = entry_name(&entry)?;
        let rel = if prefix.is_empty() { name } else { format!("{prefix}/{name}") };
        if prefix.is_empty() && rel.starts_with("DIGEST.") && rel.ends_with(".part") {
            return Err(format!("pending or interrupted library/{rel}; resolve before hashing"));
        }
        let full = entry.path();
        let meta = fs::symlink_metadata(&full).map_err(|e| format!("stat {}: {e}", full.display()))?;
        let ft = meta.file_type();
        if rel == "DIGEST" && !ft.is_file() {
            return Err(format!("{}: DIGEST must be a regular file", full.display()));
        }
        if ft.is_symlink() {
            entries.push((rel, full, meta, TreeEntryKind::Symlink));
        } else if ft.is_file() {
            entries.push((rel, full, meta, TreeEntryKind::File));
        } else if ft.is_dir() {
            subdirs.push((rel, full));
        } else {
            return Err(format!("{}: unsupported file type", full.display()));
        }
    }

    if prefix.is_empty() && out.is_some() && !entries.iter().any(|entry| entry.0 == "DIGEST") {
        return Err("library/DIGEST disappeared during archiving".to_owned());
    }
    entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for (rel, full, meta, kind) in entries {
        let arc_path = format!("library/{rel}");
        match kind {
            TreeEntryKind::Symlink => {
                let target = fs::read_link(&full).map_err(|e| format!("readlink {}: {e}", full.display()))?;
                let link = target.to_str().ok_or_else(|| format!("non-UTF-8 link at {}", full.display()))?;
                // A parent component after a second link can escape even a lexically safe path.
                if target.is_absolute() || link.split('/').any(|part| part == "..")
                    || link.contains(['\\', ':']) || link.chars().any(char::is_control)
                {
                    return Err(format!("{}: unsafe link target {link:?}", full.display()));
                }
                if let Some(writer) = out.as_deref_mut() {
                    write_tar_header(writer, &arc_path, 0o777, 0, b'2', link)?;
                }
                manifest.push((rel, "link", blake3_hex(link.as_bytes())));
            }
            TreeEntryKind::File if rel == "DIGEST" => {
                if let Some(writer) = out.as_deref_mut() {
                    // Never reopen the digest after using it for the output name.
                    let contents = format!("{digest}\n");
                    let size = u64::try_from(contents.len()).map_err(|_| "DIGEST too large")?;
                    write_tar_header(writer, &arc_path, 0o644, size, b'0', "")?;
                    write_padded_payload(writer, contents.as_bytes())?;
                }
            }
            TreeEntryKind::File => {
                let data = fs::read(&full).map_err(|e| format!("reading {}: {e}", full.display()))?;
                if let Some(writer) = out.as_deref_mut() {
                    let mode = if meta.permissions().mode() & 0o100 != 0 { 0o755 } else { 0o644 };
                    let size = u64::try_from(data.len()).map_err(|_| format!("{arc_path}: too large"))?;
                    write_tar_header(writer, &arc_path, mode, size, b'0', "")?;
                    write_padded_payload(writer, &data)?;
                }
                manifest.push((rel, "file", blake3_hex(&data)));
            }
        }
    }

    subdirs.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for (rel, full) in subdirs {
        walk_tree(&full, &rel, out.as_deref_mut(), digest, manifest)?;
    }
    Ok(())
}

fn valid_digest(text: &str) -> bool {
    text.len() == 64 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn read_digest(root: &Path) -> Result<String, String> {
    require_directory(root)?;
    let path = root.join("DIGEST");
    let meta = fs::symlink_metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    if !meta.is_file() || !(64..=65).contains(&meta.len()) {
        return Err(format!("{}: expected a regular file with 64 lowercase hex digits", path.display()));
    }
    let text = fs::read_to_string(&path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let digest = text.strip_suffix('\n').unwrap_or(&text);
    if !valid_digest(digest) {
        return Err(format!("{}: expected 64 lowercase hex digits", path.display()));
    }
    Ok(digest.to_owned())
}

fn verify_digest(kept: &str, actual: &str) -> Result<(), String> {
    if kept != actual {
        return Err(format!(
            "library/DIGEST is stale: file says {kept}, computed {actual}: run library_archive with command digest"
        ));
    }
    Ok(())
}

/// Create exclusively in the destination directory. Neither a previous partial file
/// nor a symlink at the destination will be opened for writing.
fn publish(path: &Path, write: impl FnOnce(&mut fs::File) -> Result<(), String>) -> Result<(), String> {
    let part = path.with_extension(format!("{}.part", std::process::id()));
    let mut file = fs::OpenOptions::new().write(true).create_new(true).open(&part)
        .map_err(|e| format!("creating {}: {e}", part.display()))?;
    let result = write(&mut file).and_then(|()| {
        file.sync_all().map_err(|e| format!("syncing {}: {e}", part.display()))?;
        fs::rename(&part, path).map_err(|e| format!("renaming {} -> {}: {e}", part.display(), path.display()))
    });
    if let Err(error) = result {
        if let Err(cleanup) = fs::remove_file(&part) {
            return Err(format!("{error}; removing {}: {cleanup}", part.display()));
        }
        return Err(error);
    }
    Ok(())
}

fn publish_text(path: &Path, text: &str) -> Result<(), String> {
    publish(path, |file| {
        file.write_all(text.as_bytes()).map_err(|e| format!("writing {}: {e}", path.display()))
    })
}

fn archive_tree(tree_root: &Path, out_dir: &Path) -> Result<(String, PathBuf), String> {
    let digest = read_digest(tree_root)?;
    let tree = tree_root.canonicalize().map_err(|e| format!("resolving {}: {e}", tree_root.display()))?;
    let outside_tree = |dest: &Path| {
        if dest.starts_with(&tree) {
            return Err(format!("{}: output must be outside library/", out_dir.display()));
        }
        Ok(())
    };
    // Resolve existing links before mkdir. Only append plain names to the resolved
    // ancestor, since ".." after a missing component could re-enter the tree.
    let absolute = std::path::absolute(out_dir).map_err(|e| format!("resolving {}: {e}", out_dir.display()))?;
    let mut ancestor = absolute.as_path();
    while let Err(e) = fs::symlink_metadata(ancestor) {
        if e.kind() != io::ErrorKind::NotFound || ancestor.file_name().is_none() {
            return Err(format!("resolving {}: {e}", ancestor.display()));
        }
        ancestor = ancestor.parent().ok_or_else(|| format!("no parent for {}", ancestor.display()))?;
    }
    let base = ancestor.canonicalize().map_err(|e| format!("resolving {}: {e}", ancestor.display()))?;
    let suffix = absolute.strip_prefix(ancestor).map_err(|e| format!("resolving {}: {e}", out_dir.display()))?;
    outside_tree(&base.join(suffix))?;
    fs::create_dir_all(out_dir).map_err(|e| format!("creating {}: {e}", out_dir.display()))?;
    let dest = out_dir.canonicalize().map_err(|e| format!("resolving {}: {e}", out_dir.display()))?;
    outside_tree(&dest)?;
    let out_path = out_dir.join(format!("library-{digest}.tar.xz"));
    publish(&out_path, |file| {
        let mut child = spawn_xz_writer(file.try_clone().map_err(|e| format!("duplicating archive file: {e}"))?)?;
        let written = (|| {
            let stdin = child.stdin.take().ok_or_else(|| "xz writer had no stdin pipe".to_owned())?;
            let mut buf = io::BufWriter::with_capacity(256 * 1024, stdin);
            verify_digest(&digest, &process_tree(tree_root, Some(&mut buf), &digest)?)?;
            buf.write_all(&[0u8; 1024]).and_then(|()| buf.flush()).map_err(|e| format!("flushing tar stream: {e}"))
        })();
        let status = child.wait().map_err(|e| format!("waiting for xz compressor: {e}"))?;
        if !status.success() {
            return Err(match written {
                Ok(()) => format!("xz compressor exited {status}"),
                Err(e) => format!("{e}; xz compressor exited {status}"),
            });
        }
        written
    })?;
    Ok((digest, out_path))
}

fn archive_command(mut command: Command) -> Command {
    // Drop XZ_OPT, XZ_DEFAULTS, TAR_OPTIONS, GZIP and other ambient overrides.
    command.env_clear().env("LC_ALL", "C").env("LANG", "C");
    if let Some(path) = std::env::var_os("PATH") {
        command.env("PATH", path);
    }
    command
}

fn spawn_xz_writer(file: fs::File) -> Result<std::process::Child, String> {
    #[cfg(target_os = "macos")]
    let mut compressor = {
        // The @- archive reader and --options require Apple's bsdtar.
        let mut tar = archive_command(Command::new("/usr/bin/tar"));
        tar.args(["-cf", "-", "--options", "xz:compression-level=9", "-J", "--", "@-"]);
        tar
    };
    #[cfg(not(target_os = "macos"))]
    let mut compressor = {
        let mut xz = archive_command(Command::new("xz"));
        xz.args(["-9", "--threads=1", "-c", "--"]);
        xz
    };
    compressor
        .stdin(Stdio::piped())
        .stdout(Stdio::from(file))
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("spawning {compressor:?}: {e}"))
}

fn is_release_hash_asset(name: &str) -> bool {
    if name.starts_with("sysroot-") && name.ends_with(".bzex01") {
        return true;
    }
    name.starts_with("blaze-") && (name.ends_with(".gz") || name.ends_with(".tar.xz"))
}

fn is_uncompressed_bin_sha256(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".sha256") else {
        return false;
    };
    if stem.ends_with(".gz") || stem.ends_with(".tar.xz") || stem.ends_with(".bzex01") {
        return false;
    }
    stem.starts_with("blaze-")
}

/// Hash every release `.gz` binary, `.bzex01` sysroot bundle (and historical `.tar.{gz,xz}`
/// archive) in `dir`, writing `SHA256SUMS` (including uncompressed binary digests from
/// `<bin>.sha256` sidecars for streaming `curl | gzip -dc` verification) and `B3SUMS`.
fn write_sums(dir: &Path) -> Result<(PathBuf, PathBuf, usize), String> {
    require_directory(dir)?;
    let mut assets = Vec::new();
    let mut sha_entries: Vec<(String, String)> = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("reading entry in {}: {e}", dir.display()))?;
        let path = entry.path();
        let name = entry_name(&entry)?;
        if is_release_hash_asset(&name) || is_uncompressed_bin_sha256(&name) {
            let meta = fs::symlink_metadata(&path).map_err(|e| format!("stat {}: {e}", path.display()))?;
            if !meta.is_file() || name.chars().any(char::is_whitespace) {
                return Err(format!("{}: expected a regular release file without whitespace", path.display()));
            }
        }
        if is_release_hash_asset(&name) {
            assets.push((name, path));
        } else if is_uncompressed_bin_sha256(&name) {
            let expected_stem = name.strip_suffix(".sha256").unwrap_or(&name);
            let text = fs::read_to_string(&path).map_err(|e| format!("reading {}: {e}", path.display()))?;
            let mut parts = text.split_whitespace();
            let digest = parts.next().unwrap_or("");
            let file = parts.next().unwrap_or("");
            if !valid_digest(digest) || file != expected_stem || parts.next().is_some() {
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
        b3_lines.push_str(&format!("{}  {name}\n", blake3_hex(&data)));
    }
    sha_entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let mut sha_lines = String::new();
    for (name, digest) in &sha_entries {
        sha_lines.push_str(&format!("{digest}  {name}\n"));
    }

    let sha_path = dir.join("SHA256SUMS");
    let b3_path = dir.join("B3SUMS");
    publish_text(&sha_path, &sha_lines)?;
    publish_text(&b3_path, &b3_lines)?;
    Ok((sha_path, b3_path, assets.len()))
}

fn run_archive(root: &Path, out: &str) -> Result<(), String> {
    if out.is_empty() {
        return Err("field `out` is required for `archive`".to_owned());
    }
    let (digest, out_path) = archive_tree(&root.join("library"), Path::new(out))?;
    println!("digest={digest}");
    println!("archive={}", out_path.display());
    Ok(())
}

fn run_check(root: &Path) -> Result<(), String> {
    let library_root = root.join("library");
    let kept = read_digest(&library_root)?;
    let actual = digest_of(&library_root)?;
    verify_digest(&kept, &actual)?;
    println!("{SCRIPT}: library/DIGEST is the digest of library/ ({actual})");
    Ok(())
}

fn run_digest(root: &Path) -> Result<(), String> {
    let library_root = root.join("library");
    let actual = digest_of(&library_root)?;
    publish_text(&library_root.join("DIGEST"), &format!("{actual}\n"))?;
    println!("library/DIGEST: {actual}");
    Ok(())
}

fn verify_selftest() -> Result<(), String> {
    let tmp = TempDir::new("blaze-library-archive-test").map_err(|e| format!("tempdir: {e}"))?;
    let tree = tmp.path().join("library");
    let nested = tree.join("a/b/c");
    fs::create_dir_all(&nested).map_err(|e| e.to_string())?;
    fs::write(tree.join("hello.txt"), b"hello world\n").map_err(|e| e.to_string())?;
    let unicode = format!("-{}界.txt", "x".repeat(78));
    fs::write(tree.join(&unicode), b"utf8").map_err(|e| e.to_string())?;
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
    publish_text(&tree.join("DIGEST"), &format!("{d1}\n"))?;
    let d2 = digest_of(&tree)?;
    if d1 != d2 {
        return Err(format!("digest_of changed after writing DIGEST: {d1} vs {d2}"));
    }

    // Archive twice into separate directories and verify byte-for-byte determinism.
    let out1 = tmp.path().join("out1");
    let out2 = tmp.path().join("out2");
    let (ad1, p1) = archive_tree(&tree, &out1)?;
    let (ad2, p2) = archive_tree(&tree, &out2)?;
    if ad1 != d1 || ad2 != d1 {
        return Err(format!("archive digest mismatch: {ad1}, {ad2}, want {d1}"));
    }
    let bytes1 = fs::read(&p1).map_err(|e| e.to_string())?;
    let bytes2 = fs::read(&p2).map_err(|e| e.to_string())?;
    if bytes1 != bytes2 {
        return Err(format!("archive is not deterministic: {} bytes vs {} bytes", bytes1.len(), bytes2.len()));
    }

    // Unpack through stdin so tar never parses the file path.
    let unpacked = tmp.path().join("unpacked");
    fs::create_dir_all(&unpacked).map_err(|e| e.to_string())?;
    let archive = fs::File::open(&p1).map_err(|e| format!("opening {}: {e}", p1.display()))?;
    let status = archive_command(Command::new("tar"))
        .current_dir(&unpacked)
        .stdin(Stdio::from(archive))
        .args(["-xJpf", "-", "--"])
        .status()
        .map_err(|e| format!("spawning tar -xJpf: {e}"))?;
    if !status.success() {
        return Err(format!("tar -xJpf exited {status}"));
    }
    let unpacked_lib = unpacked.join("library");
    verify_digest(&read_digest(&unpacked_lib)?, &d1)?;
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
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() != 1 {
        eprint!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
        std::process::exit(1);
    }
    let arg = args[0].to_str().unwrap_or_else(|| fail(SCRIPT, "expected UTF-8 input"));
    if arg == "selftest" {
        if let Err(e) = verify_selftest() {
            fail(SCRIPT, &e);
        }
        println!("{SCRIPT} selftest: ok");
        return;
    }
    let given: Args = input::read(arg)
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
    fn rejects_nested_output_before_creating_directories() {
        let tmp = TempDir::new("blaze-library-nested").expect("tempdir");
        let tree = tmp.path().join("library");
        fs::create_dir(&tree).expect("mkdir");
        publish_text(&tree.join("DIGEST"), &digest_of(&tree).expect("digest")).expect("write");
        let alias = tmp.path().join("alias");
        std::os::unix::fs::symlink("library", &alias).expect("symlink");
        for base in [&tree, &alias] {
            let error = archive_tree(&tree, &base.join("new/out")).expect_err("nested output");
            assert!(error.contains("outside library/"));
            assert!(!tree.join("new").try_exists().expect("stat"));
        }
    }

    #[test]
    fn refuses_escaping_links_and_interrupted_writes() {
        let tmp = TempDir::new("blaze-library-reject").expect("tempdir");
        let root = tmp.path();
        let link = root.join("bad");
        std::os::unix::fs::symlink("../outside", &link).expect("symlink");
        assert!(digest_of(root).is_err());
        fs::remove_file(link).expect("remove link");

        let path = root.join("DIGEST");
        publish_text(&path, "original").expect("write");
        assert!(read_digest(root).is_err());
        let failed = publish(&path, |file| {
            file.write_all(b"partial").map_err(|e| e.to_string())?;
            Err("interrupted".to_owned())
        });
        assert!(failed.is_err());
        assert_eq!(fs::read_to_string(&path).expect("read"), "original");
        assert!(digest_of(root).is_ok());
        fs::write(root.join("DIGEST.1.part"), b"partial").expect("write");
        assert!(digest_of(root).is_err());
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
