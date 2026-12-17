//! cef: package harness's macOS apps and fetch the pinned Chromium Embedded Framework (CEF).
//!
//!     blaze run -q -p scripts --bin cef -- '{"op": "fetch"}'
//!     blaze run -q -p scripts --bin cef -- '{"op": "bundle", "profile": "release"}'
//!     blaze run -q -p scripts --bin cef -- '{"op": "install"}'
//!     blaze run -q -p scripts --bin cef -- selftest

#![forbid(unsafe_code)]

#[path = "thirdparty/checkout.rs"]
mod checkout;

const DOC: &str = r#"cef: package harness's macOS apps and fetch the pinned CEF.

    blaze run -q -p scripts --bin cef -- '{"op": "fetch"}'
    blaze run -q -p scripts --bin cef -- '{"op": "bundle", "profile": "release"}'
    blaze run -q -p scripts --bin cef -- '{"op": "install"}'
    blaze run -q -p scripts --bin cef -- selftest

The input is one JSON object:

    op           "fetch" | "bundle" | "install"
    profile      build profile under target/ (default: "release")
    target_dir   target directory (default: "<root>/target")
    cache        CEF cache root (default: "~/Library/Caches/inc.indexable.harness/cef")
    destination  install destination .app (default: "/Applications/blaze.app")
    root         repository root (default: ".")

Install uses HARNESS_ROOT for the Bun kernel directory containing src/mcp.ts.
When unset it looks under <root>/crates/harness/mcp, as the harness daemon does.
"#;

use std::{
    collections::BTreeSet,
    fs,
    io::{Read as _, Write as _},
    path::{Component, Path, PathBuf},
    time::Duration,
};

use blaze_script::{
    TempDir, expect, fail,
    input::{self, Fields, Input, InputError},
    json, run_within, toml, which,
};

const SCRIPT: &str = "cef";
const SERVER: &str = "https://cef-builds.spotifycdn.com/";
const FRAMEWORK: &str = "Chromium Embedded Framework.framework";
const APP: &str = "Harness Browser";
const BUNDLE_ID: &str = "inc.indexable.harness.browser";
const NATIVE_APP: &str = "blaze";
const NATIVE_BUNDLE_ID: &str = "inc.indexable.harness";

const PIN_VERSION: &str = "156.0.15+gcf671c0+chromium-156.0.8078.80";
const PIN_ARCHIVE: &str = "cef_binary_156.0.15+gcf671c0+chromium-156.0.8078.80_macosarm64_minimal.tar.bz2";
const PIN_SHA1: &str = "bcdd1877edb300b0fb91d8f71c0b14aae256cd0f";
const PIN_SHA256: &str = "a27f1d856e84047657ed2a14caf355fb04480c4fe1963f04249a8a3184af1c30";

const LOCATION_WHY: &str = "Pages you open in harness, and agents you ask, can use where this Mac is.";
const PRIVACY_WHY: [(&str, &str); 5] = [
    (
        "NSBluetoothAlwaysUsageDescription",
        "Pages you open in harness can sign you in with a passkey on your phone or a security key.",
    ),
    (
        "NSCameraUsageDescription",
        "Pages you open in harness can use the camera when you allow it.",
    ),
    ("NSLocationUsageDescription", LOCATION_WHY),
    ("NSLocationWhenInUseUsageDescription", LOCATION_WHY),
    (
        "NSMicrophoneUsageDescription",
        "Pages you open in harness can use the microphone when you allow it.",
    ),
];

const HELPERS: [(&str, &str); 4] = [
    ("", ""),
    (" (GPU)", ".gpu"),
    (" (Renderer)", ".renderer"),
    (" (Plugin)", ".plugin"),
];

const DEFAULT_CMD_TIMEOUT: Duration = Duration::from_secs(300);
const DOWNLOAD_TIMEOUT: Duration = Duration::from_secs(1800);
const EXTRACT_TIMEOUT: Duration = Duration::from_secs(600);

struct Args {
    op: String,
    profile: String,
    target_dir: Option<String>,
    cache: Option<String>,
    destination: String,
    root: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["op", "profile", "target_dir", "cache", "destination", "root"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        let profile = f.str("profile", Some("release"))?;
        if Path::new(&profile).file_name() != Some(std::ffi::OsStr::new(&profile)) {
            return Err(InputError(format!("{} must be one directory name under target", f.at("profile"))));
        }
        Ok(Args {
            op: f.one_of("op", &["fetch", "bundle", "install"], None)?,
            profile,
            target_dir: f.str_or_null("target_dir")?,
            cache: f.str_or_null("cache")?,
            destination: f.str("destination", Some("/Applications/blaze.app"))?,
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

/// Pure streaming RFC 3174 SHA-1 for verifying Spotify CEF CDN's index digest without buffering
/// the ~135 MB archive in memory.
struct Sha1 {
    state: [u32; 5],
    pending: [u8; 64],
    pending_len: usize,
    bit_len: u64,
}

impl Sha1 {
    const fn new() -> Sha1 {
        Sha1 {
            state: [0x6745_2301, 0xEFCD_AB89, 0x98BA_DCFE, 0x1032_5476, 0xC3D2_E1F0],
            pending: [0; 64],
            pending_len: 0,
            bit_len: 0,
        }
    }

    fn compress(state: &mut [u32; 5], block: &[u8; 64]) -> Result<(), &'static str> {
        let mut w = [0u32; 80];
        for (slot, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
            *slot = u32::from_be_bytes(bytes.try_into().map_err(|_| "invalid SHA-1 word length")?);
        }
        for i in 16..w.len() {
            let word = |index: usize| w.get(index).copied().ok_or("invalid SHA-1 schedule offset");
            let next = (word(i - 3)? ^ word(i - 8)? ^ word(i - 14)? ^ word(i - 16)?).rotate_left(1);
            *w.get_mut(i).ok_or("invalid SHA-1 schedule index")? = next;
        }
        let [mut a, mut b, mut c, mut d, mut e] = *state;
        for (i, &wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | ((!b) & d), 0x5A82_7999u32),
                20..=39 => (b ^ c ^ d, 0x6ED9_EBA1u32),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8F1B_BCDC),
                _ => (b ^ c ^ d, 0xCA62_C1D6u32),
            };
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = temp;
        }
        for (slot, delta) in state.iter_mut().zip([a, b, c, d, e]) {
            *slot = slot.wrapping_add(delta);
        }
        Ok(())
    }

    fn update(&mut self, mut data: &[u8]) -> Result<(), &'static str> {
        let bytes = u64::try_from(data.len()).map_err(|_| "SHA-1 input length exceeds u64")?;
        self.bit_len = bytes.checked_mul(8)
            .and_then(|bits| self.bit_len.checked_add(bits))
            .ok_or("SHA-1 input exceeds the 64-bit bit count")?;
        if self.pending_len > 0 {
            let free = self.pending.get_mut(self.pending_len..).ok_or("invalid SHA-1 pending length")?;
            let take = free.len().min(data.len());
            let (prefix, rest) = data.split_at(take);
            free.get_mut(..take).ok_or("invalid SHA-1 prefix length")?.copy_from_slice(prefix);
            self.pending_len += take;
            if self.pending_len < 64 {
                return Ok(());
            }
            Self::compress(&mut self.state, &self.pending)?;
            data = rest;
        }
        let mut blocks = data.chunks_exact(64);
        for bytes in &mut blocks {
            let block = bytes.try_into().map_err(|_| "invalid SHA-1 block length")?;
            Self::compress(&mut self.state, block)?;
        }
        let rest = blocks.remainder();
        self.pending.get_mut(..rest.len()).ok_or("invalid SHA-1 remainder")?.copy_from_slice(rest);
        self.pending_len = rest.len();
        Ok(())
    }

    fn finish(mut self) -> Result<[u8; 20], &'static str> {
        let (marker, padding) = self.pending.get_mut(self.pending_len..)
            .and_then(|tail| tail.split_first_mut())
            .ok_or("invalid SHA-1 padding offset")?;
        *marker = 0x80;
        padding.fill(0);
        if padding.len() < 8 {
            Self::compress(&mut self.state, &self.pending)?;
            self.pending.fill(0);
        }
        self.pending.get_mut(56..).ok_or("invalid SHA-1 length offset")?
            .copy_from_slice(&self.bit_len.to_be_bytes());
        Self::compress(&mut self.state, &self.pending)?;
        let mut digest = [0u8; 20];
        for (bytes, word) in digest.chunks_exact_mut(4).zip(self.state) {
            bytes.copy_from_slice(&word.to_be_bytes());
        }
        Ok(digest)
    }
}

fn sha1_hex(data: &[u8]) -> String {
    let mut hasher = Sha1::new();
    hasher.update(data).unwrap_or_else(|why| fail(SCRIPT, why));
    blaze_hex::Hex(&hasher.finish().unwrap_or_else(|why| fail(SCRIPT, why))).to_string()
}

fn hash_file_sha1_sha256(path: &Path) -> Result<(String, String), String> {
    let mut file = fs::File::open(path).map_err(|e| format!("opening {}: {e}", path.display()))?;
    let mut sha1 = Sha1::new();
    let mut sha256 = blaze_sha256::Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = match file.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("reading {}: {e}", path.display())),
        };
        let chunk = buf.get(..n).ok_or_else(|| format!("reading {}: invalid byte count {n}", path.display()))?;
        sha1.update(chunk).map_err(|why| format!("hashing {}: {why}", path.display()))?;
        sha256.update(chunk);
    }
    Ok((
        blaze_hex::Hex(&sha1.finish().map_err(|why| format!("hashing {}: {why}", path.display()))?).to_string(),
        blaze_hex::Hex(&sha256.finish()).to_string(),
    ))
}

fn percent_encode_path_segment(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(char::from(b));
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn home_dir() -> Result<PathBuf, String> {
    std::env::var_os("HOME")
        .filter(|h| !h.is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| "HOME is not set".to_owned())
}

fn expand_tilde(raw: &str) -> Result<PathBuf, String> {
    if raw == "~" {
        return home_dir();
    }
    if let Some(rest) = raw.strip_prefix("~/") {
        return Ok(home_dir()?.join(rest.trim_start_matches('/')));
    }
    Ok(PathBuf::from(raw))
}

fn absolutize(path: PathBuf) -> Result<PathBuf, String> {
    if path.is_absolute() {
        Ok(path)
    } else {
        Ok(std::env::current_dir()
            .map_err(|e| format!("cwd: {e}"))?
            .join(path))
    }
}

fn cache_root(given: Option<&str>) -> Result<PathBuf, String> {
    match given {
        Some(path) => absolutize(expand_tilde(path)?),
        None => Ok(home_dir()?.join("Library/Caches/inc.indexable.harness/cef")),
    }
}

fn resolve_target_dir(given: Option<&str>, root: &Path) -> Result<PathBuf, String> {
    match given {
        Some(dir) => absolutize(expand_tilde(dir)?),
        None => Ok(root.join("target")),
    }
}

fn verified_line() -> String {
    format!("sha256 {PIN_SHA256}")
}

fn is_verified(dist: &Path) -> Result<bool, String> {
    let marker = dist.join(".verified");
    let text = match fs::read_to_string(&marker) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("reading {}: {e}", marker.display())),
    };
    let want = verified_line();
    Ok(text.lines().any(|line| line == want))
}

fn run_step(step: &str, cmd: &[&str], cwd: &Path, timeout: Duration) -> Result<String, String> {
    let ran = run_within(cmd, cwd, timeout)?
        .ok_or_else(|| format!("{step}: `{}` still running after {} s", cmd.join(" "), timeout.as_secs()))?;
    if ran.status != 0 {
        let stderr = ran.err();
        let mut lines: Vec<&str> = stderr.trim().lines().rev().take(15).collect();
        lines.reverse();
        let tail = lines.join("\n");
        return Err(format!("{step}: `{}` exited {}:\n{tail}", cmd.join(" "), ran.status));
    }
    Ok(ran.out())
}

fn inspect_archive_top(listing: &str, archive: &Path) -> Result<String, String> {
    let mut tops = BTreeSet::new();
    for raw in listing.lines() {
        let entry = raw.trim();
        if entry.is_empty() {
            continue;
        }
        let p = Path::new(entry);
        let mut first: Option<String> = None;
        for comp in p.components() {
            match comp {
                Component::RootDir | Component::Prefix(_) | Component::ParentDir => {
                    return Err(format!("extract {}: unsafe archive path `{entry}`", archive.display()));
                }
                Component::CurDir => {}
                Component::Normal(part) => {
                    if first.is_none() {
                        first = Some(part.to_string_lossy().into_owned());
                    }
                }
            }
        }
        if let Some(top) = first {
            tops.insert(top);
        }
    }
    if tops.len() != 1 {
        let sorted: Vec<String> = tops.into_iter().collect();
        return Err(format!(
            "extract {}: expected one top directory, found {sorted:?}",
            archive.display()
        ));
    }
    tops.into_iter()
        .next()
        .ok_or_else(|| format!("extract {}: empty archive", archive.display()))
}

enum PlistVal<'a> {
    Str(&'a str),
    Bool(bool),
}

fn xml_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            other => out.push(other),
        }
    }
    out
}

fn render_plist(entries: &[(&str, PlistVal<'_>)]) -> String {
    let mut sorted: Vec<(&str, &PlistVal<'_>)> = entries.iter().map(|(k, v)| (*k, v)).collect();
    sorted.sort_by_key(|(k, _)| *k);
    let mut out = String::from(
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
         <!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n\
         <plist version=\"1.0\">\n\
         <dict>\n",
    );
    for (key, val) in sorted {
        push_line(&mut out, &format!("\t<key>{}</key>", xml_escape(key)));
        match val {
            PlistVal::Str(s) => push_line(&mut out, &format!("\t<string>{}</string>", xml_escape(s))),
            PlistVal::Bool(true) => out.push_str("\t<true/>\n"),
            PlistVal::Bool(false) => out.push_str("\t<false/>\n"),
        }
    }
    out.push_str("</dict>\n</plist>\n");
    out
}

fn browser_info_plist(name: &str, ident: &str) -> String {
    let short_ver = PIN_VERSION.split('+').next().unwrap_or(PIN_VERSION);
    let mut entries = Vec::with_capacity(18);
    entries.extend([
        ("CFBundleDevelopmentRegion", PlistVal::Str("en")),
        ("CFBundleDisplayName", PlistVal::Str(name)),
        ("CFBundleExecutable", PlistVal::Str(name)),
        ("CFBundleIdentifier", PlistVal::Str(ident)),
        ("CFBundleInfoDictionaryVersion", PlistVal::Str("6.0")),
        ("CFBundleName", PlistVal::Str(name)),
        ("CFBundlePackageType", PlistVal::Str("APPL")),
        ("CFBundleShortVersionString", PlistVal::Str(short_ver)),
        ("CFBundleVersion", PlistVal::Str(short_ver)),
        ("LSMinimumSystemVersion", PlistVal::Str("13.0")),
        ("LSUIElement", PlistVal::Bool(true)),
        ("NSPrincipalClass", PlistVal::Str("NSApplication")),
        ("NSSupportsAutomaticGraphicsSwitching", PlistVal::Bool(true)),
    ]);
    for (k, v) in PRIVACY_WHY {
        entries.push((k, PlistVal::Str(v)));
    }
    render_plist(&entries)
}

fn native_info_plist(version: &str, icon_file: &str) -> String {
    let mut entries = Vec::with_capacity(20);
    entries.extend([
        ("CFBundleDevelopmentRegion", PlistVal::Str("en")),
        ("CFBundleDisplayName", PlistVal::Str(NATIVE_APP)),
        ("CFBundleExecutable", PlistVal::Str(NATIVE_APP)),
        ("CFBundleIconFile", PlistVal::Str(icon_file)),
        ("CFBundleIdentifier", PlistVal::Str(NATIVE_BUNDLE_ID)),
        ("CFBundleInfoDictionaryVersion", PlistVal::Str("6.0")),
        ("CFBundleName", PlistVal::Str(NATIVE_APP)),
        ("CFBundlePackageType", PlistVal::Str("APPL")),
        ("CFBundleShortVersionString", PlistVal::Str(version)),
        ("CFBundleVersion", PlistVal::Str(version)),
        ("LSApplicationCategoryType", PlistVal::Str("public.app-category.developer-tools")),
        ("LSMinimumSystemVersion", PlistVal::Str("13.0")),
        ("NSHighResolutionCapable", PlistVal::Bool(true)),
        ("NSPrincipalClass", PlistVal::Str("NSApplication")),
        ("NSSupportsAutomaticGraphicsSwitching", PlistVal::Bool(true)),
    ]);
    for (k, v) in PRIVACY_WHY {
        entries.push((k, PlistVal::Str(v)));
    }
    render_plist(&entries)
}

fn plist_has_bundle_id(plist_text: &str, expected_id: &str) -> bool {
    let key_tag = "<key>CFBundleIdentifier</key>";
    let Some((_, rest)) = plist_text.split_once(key_tag) else {
        return false;
    };
    let expected_tag = format!("<string>{}</string>", xml_escape(expected_id));
    rest.trim_start().starts_with(&expected_tag)
}

fn read_toml_package_version(path: &Path) -> Result<Option<String>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let doc = toml::parse(&text).map_err(|e| format!("parsing {}: {}", path.display(), e.display(&text)))?;
    if let Some(ver) = doc
        .get("package")
        .and_then(toml::Value::as_map)
        .and_then(|p| p.get("version"))
        .and_then(toml::Value::as_str)
    {
        return Ok(Some(ver.to_owned()));
    }
    if let Some(ver) = doc
        .get("workspace")
        .and_then(toml::Value::as_map)
        .and_then(|w| w.get("package"))
        .and_then(toml::Value::as_map)
        .and_then(|p| p.get("version"))
        .and_then(toml::Value::as_str)
    {
        return Ok(Some(ver.to_owned()));
    }
    Ok(None)
}

fn resolve_native_version(harness: &Path, root: &Path) -> Result<String, String> {
    let native = harness.join("harness-native/Cargo.toml");
    if let Some(ver) = read_toml_package_version(&native)? {
        return Ok(ver);
    }
    let workspace = root.join("apps/Cargo.toml");
    read_toml_package_version(&workspace)?.ok_or_else(|| format!("missing workspace.package.version in {}", workspace.display()))
}

#[cfg(unix)]
fn set_executable(path: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt as _;
    fs::set_permissions(path, fs::Permissions::from_mode(0o755))
        .map_err(|e| format!("chmod {}: {e}", path.display()))
}

#[cfg(not(unix))]
fn set_executable(_path: &Path) -> Result<(), String> {
    Err("setting executable permissions requires Unix".to_owned())
}

#[cfg(unix)]
fn make_symlink(original: &str, link: &Path) -> Result<(), String> {
    std::os::unix::fs::symlink(original, link)
        .map_err(|e| format!("symlink {} -> {original}: {e}", link.display()))
}

#[cfg(not(unix))]
fn make_symlink(_original: &str, _link: &Path) -> Result<(), String> {
    Err("creating symlinks requires Unix".to_owned())
}

fn make_app(app: &Path, name: &str, ident: &str, binary: &Path) -> Result<(), String> {
    let macos = app.join("Contents/MacOS");
    fs::create_dir_all(&macos).map_err(|e| format!("mkdir {}: {e}", macos.display()))?;
    let plist_path = app.join("Contents/Info.plist");
    fs::write(&plist_path, browser_info_plist(name, ident))
        .map_err(|e| format!("writing {}: {e}", plist_path.display()))?;
    let exe = macos.join(name);
    fs::copy(binary, &exe).map_err(|e| format!("copying {} to {}: {e}", binary.display(), exe.display()))?;
    set_executable(&exe)?;
    Ok(())
}

fn remove_dir_if_exists(path: &Path) -> Result<(), String> {
    match fs::remove_dir_all(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("removing {}: {e}", path.display())),
    }
}

fn finish_staging(result: Result<(), String>, work: &Path, backup: &Path) -> Result<(), String> {
    if let Err(why) = &result {
        match fs::symlink_metadata(backup) {
            Ok(_) => return result,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("{why}; inspecting {}: {e}", backup.display())),
        }
    }
    if let Err(cleanup) = remove_dir_if_exists(work) {
        return Err(match result {
            Ok(()) => cleanup,
            Err(why) => format!("{why}; {cleanup}"),
        });
    }
    result
}

/// Back up the destination before replacement. Preserve the backup on failed rollback.
fn swap_bundle(staging: &Path, dest: &Path, backup: &Path) -> Result<(), String> {
    let had_existing = dest.try_exists().map_err(|e| format!("inspecting {}: {e}", dest.display()))?;
    if had_existing {
        fs::rename(dest, backup)
            .map_err(|e| format!("backup {} -> {}: {e}", dest.display(), backup.display()))?;
    }
    if let Err(err) = fs::rename(staging, dest) {
        if had_existing {
            if let Err(restore_err) = fs::rename(backup, dest) {
                return Err(format!(
                    "swap {} -> {} failed ({err}); rollback from {} also failed ({restore_err}); previous app preserved at {}",
                    staging.display(),
                    dest.display(),
                    backup.display(),
                    backup.display()
                ));
            }
        }
        return Err(format!("swap {} -> {}: {err}", staging.display(), dest.display()));
    }
    Ok(())
}

fn fetch(args: &Args, root: &Path) -> Result<(), String> {
    let version_dir = cache_root(args.cache.as_deref())?.join(PIN_VERSION);
    let dist = version_dir.join("cef_macos_aarch64");
    if is_verified(&dist)? {
        write_stdout_line(&format!("cef: {PIN_VERSION} already at {}", dist.display()));
        return Ok(());
    }
    fs::create_dir_all(&version_dir).map_err(|e| format!("mkdir {}: {e}", version_dir.display()))?;
    let work = version_dir.join(format!(".fetch-{}", std::process::id()));
    fs::create_dir(&work).map_err(|e| format!("mkdir {}: {e}", work.display()))?;

    let result = (|| -> Result<(), String> {
        let url = format!("{SERVER}{}", percent_encode_path_segment(PIN_ARCHIVE));
        let archive = work.join(PIN_ARCHIVE);
        let archive_s = archive.to_string_lossy().into_owned();
        write_stdout_line(&format!("cef: downloading {url}"));
        run_step(
            &format!("download {url}"),
            &["curl", "-fsSL", "--max-time", "1800", "-o", &archive_s, &url],
            root,
            DOWNLOAD_TIMEOUT,
        )?;

        let (sha1, sha256) = hash_file_sha1_sha256(&archive)?;
        if sha1 != PIN_SHA1 {
            return Err(format!("download {url}: sha1 {sha1}, the pin says {PIN_SHA1}"));
        }
        if sha256 != PIN_SHA256 {
            return Err(format!("download {url}: sha256 {sha256}, the pin says {PIN_SHA256}"));
        }

        let listing = run_step(
            &format!("list {}", archive.display()),
            &["/usr/bin/tar", "-tjf", &archive_s],
            &work,
            EXTRACT_TIMEOUT,
        )?;
        let top_name = inspect_archive_top(&listing, &archive)?;
        let work_s = work.to_string_lossy().into_owned();
        run_step(
            &format!("extract {}", archive.display()),
            &["/usr/bin/tar", "-xjf", &archive_s, "-C", &work_s],
            &work,
            EXTRACT_TIMEOUT,
        )?;

        let top = work.join(&top_name);
        let framework = top.join("Release").join(FRAMEWORK);
        if !framework.metadata().map_err(|e| format!("inspecting {}: {e}", framework.display()))?.is_dir() {
            return Err(format!("extract {}: no Release/{FRAMEWORK} in {}", archive.display(), top.display()));
        }
        fs::write(
            top.join(".verified"),
            format!("{}\nsha1 {PIN_SHA1}\nversion {PIN_VERSION}\n", verified_line()),
        )
        .map_err(|e| format!("writing .verified: {e}"))?;
        swap_bundle(&top, &dist, &work.join("previous-dist"))
    })();

    finish_staging(result, &work, &work.join("previous-dist"))?;
    write_stdout_line(&format!("cef: {PIN_VERSION} verified at {}", dist.display()));
    Ok(())
}

fn bundle(args: &Args, root: &Path) -> Result<(), String> {
    let target = resolve_target_dir(args.target_dir.as_deref(), root)?;
    let out = target.join(&args.profile);
    let binary = out.join("harness-browser");
    if !binary.metadata().map_err(|e| format!("bundle: inspecting {}: {e}", binary.display()))?.is_file() {
        return Err(format!(
            "bundle: no {}; build it first, from the repository root: blaze build --profile {} -p harness-browser",
            binary.display(),
            args.profile
        ));
    }
    let dist = cache_root(args.cache.as_deref())?
        .join(PIN_VERSION)
        .join("cef_macos_aarch64");
    if !is_verified(&dist)? {
        return Err(format!(
            "bundle: CEF {PIN_VERSION} is not fetched at {}; run `blaze run -q -p scripts --bin cef -- '{{\"op\": \"fetch\"}}'`",
            dist.display()
        ));
    }
    let app = out.join(format!("{APP}.app"));
    let work = out.join(format!(".{APP}.bundle-{}", std::process::id()));
    fs::create_dir(&work).map_err(|e| format!("mkdir {}: {e}", work.display()))?;
    let staging = work.join(format!("{APP}.app"));
    let backup = work.join("previous");
    let result = stage_browser(root, &staging, &binary, &dist).and_then(|()| swap_bundle(&staging, &app, &backup));
    finish_staging(result, &work, &backup)?;
    write_stdout_line(&format!("cef: bundled {}", app.display()));
    Ok(())
}

fn stage_browser(root: &Path, staging: &Path, binary: &Path, dist: &Path) -> Result<(), String> {
    make_app(staging, APP, BUNDLE_ID, binary)?;

    let frameworks = staging.join("Contents/Frameworks");
    fs::create_dir(&frameworks).map_err(|e| format!("mkdir {}: {e}", frameworks.display()))?;
    let src_fw = dist.join("Release").join(FRAMEWORK);
    let dst_fw = frameworks.join(FRAMEWORK);
    let src_fw_s = src_fw.to_string_lossy().into_owned();
    let dst_fw_s = dst_fw.to_string_lossy().into_owned();
    run_step("clone framework", &["/bin/cp", "-cR", &src_fw_s, &dst_fw_s], root, DEFAULT_CMD_TIMEOUT)?;

    let mut helpers = Vec::with_capacity(HELPERS.len());
    for (suffix, ident) in HELPERS {
        let name = format!("{APP} Helper{suffix}");
        let helper = frameworks.join(format!("{name}.app"));
        make_app(&helper, &name, &format!("{BUNDLE_ID}.helper{ident}"), binary)?;
        helpers.push(helper);
    }

    run_step(
        "sign framework",
        &["/usr/bin/codesign", "--force", "--sign", "-", "--timestamp=none", &dst_fw_s],
        root,
        DEFAULT_CMD_TIMEOUT,
    )?;

    let sign_errors: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = helpers
            .iter()
            .map(|helper| {
                let path_s = helper.to_string_lossy().into_owned();
                let label = format!("sign {}", helper.file_name().unwrap_or_default().to_string_lossy());
                std::thread::Builder::new().spawn_scoped(s, move || {
                    run_step(
                        &label,
                        &["/usr/bin/codesign", "--force", "--sign", "-", "--timestamp=none", &path_s],
                        root,
                        DEFAULT_CMD_TIMEOUT,
                    )
                    .err()
                })
                .map_err(|why| format!("starting signing thread for {}: {why}", helper.display()))
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|spawned| match spawned {
                Err(why) => Some(why),
                Ok(handle) => match handle.join() {
                    Ok(err) => err,
                    Err(_) => Some("helper signing thread panicked".to_owned()),
                },
            })
            .collect()
    });
    if !sign_errors.is_empty() {
        return Err(sign_errors.join("\n"));
    }

    let staging_s = staging.to_string_lossy().into_owned();
    run_step(
        &format!("sign {APP}.app"),
        &["/usr/bin/codesign", "--force", "--sign", "-", "--timestamp=none", &staging_s],
        root,
        DEFAULT_CMD_TIMEOUT,
    )?;
    run_step(
        &format!("verify {APP}.app"),
        &["/usr/bin/codesign", "--verify", "--deep", "--strict", &staging_s],
        root,
        DEFAULT_CMD_TIMEOUT,
    )?;

    Ok(())
}

fn install(args: &Args, root: &Path) -> Result<(), String> {
    let harness = root.join("crates/harness");
    let target = resolve_target_dir(args.target_dir.as_deref(), root)?;
    let out = target.join(&args.profile);
    let app = absolutize(expand_tilde(&args.destination)?)?;
    if app.extension().and_then(|s| s.to_str()) != Some("app") {
        return Err(format!("install: destination {} must end in .app", app.display()));
    }
    if app.try_exists().map_err(|e| format!("inspecting {}: {e}", app.display()))? {
        let plist = app.join("Contents/Info.plist");
        let plist_s = plist.to_str().ok_or_else(|| format!("non-UTF-8 plist path {plist:?}"))?;
        let ident = run_step(
            "read installed bundle ID",
            &["plutil", "-extract", "CFBundleIdentifier", "raw", "-o", "-", plist_s],
            root,
            Duration::from_secs(10),
        )?;
        if ident.trim() != NATIVE_BUNDLE_ID {
            return Err(format!("install: {} is not a harness app; refusing to replace it", app.display()));
        }
    }

    let bun = which("bun")
        .ok_or_else(|| "install: bun is not on PATH; install Bun before packaging harness".to_owned())?;
    let kernel_src = match std::env::var_os("HARNESS_ROOT") {
        Some(path) if path.is_empty() => return Err("install: HARNESS_ROOT is empty".to_owned()),
        Some(path) => absolutize(PathBuf::from(path))?,
        None => harness.join("mcp"),
    };
    let required = [
        out.join("harness-native"),
        out.join("harness"),
        out.join(format!("{APP}.app")),
        kernel_src.join("src/mcp.ts"),
        kernel_src.join("node_modules"),
    ];
    for path in &required {
        if !path.try_exists().map_err(|e| format!("inspecting {}: {e}", path.display()))? {
            return Err(format!(
                "install: missing {}; build the release binaries, bundle the browser, set HARNESS_ROOT to the kernel directory and run bun install there",
                path.display()
            ));
        }
    }

    let parent = app
        .parent()
        .ok_or_else(|| format!("install: {} has no parent directory", app.display()))?;
    fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;

    let version = resolve_native_version(&harness, root)?;
    let work = parent.join(format!(".harness-install-{}", std::process::id()));
    fs::create_dir(&work).map_err(|e| format!("mkdir {}: {e}", work.display()))?;

    let backup = work.join("previous");
    let install_result = (|| -> Result<(), String> {
        let app_name = app
            .file_name()
            .ok_or_else(|| format!("install: {} has no filename", app.display()))?;
        let staging = work.join(app_name);
        let contents = staging.join("Contents");
        let macos = contents.join("MacOS");
        let resources = contents.join("Resources");
        fs::create_dir_all(&macos).map_err(|e| format!("mkdir {}: {e}", macos.display()))?;
        fs::create_dir_all(&resources).map_err(|e| format!("mkdir {}: {e}", resources.display()))?;

        let icon_file = format!("{NATIVE_APP}.icns");
        fs::write(contents.join("Info.plist"), native_info_plist(&version, &icon_file))
            .map_err(|e| format!("writing Info.plist: {e}"))?;
        fs::write(contents.join("PkgInfo"), b"APPL????")
            .map_err(|e| format!("writing PkgInfo: {e}"))?;
        let path_env = std::env::var("PATH").map_err(|e| format!("reading PATH: {e}"))?;
        fs::write(resources.join("tool-path"), &path_env)
            .map_err(|e| format!("writing tool-path: {e}"))?;

        let bun_resolved = fs::canonicalize(&bun).map_err(|e| format!("resolving {}: {e}", bun.display()))?;
        let binaries = [
            ("harness-native", out.join("harness-native")),
            ("harness", out.join("harness")),
            ("bun", bun_resolved),
        ];
        let mut provenance = Vec::with_capacity(binaries.len());
        for (name, source) in &binaries {
            let src_s = source.to_string_lossy().into_owned();
            let dst_s = macos.join(name).to_string_lossy().into_owned();
            run_step(&format!("copy {name}"), &["/bin/cp", "-c", &src_s, &dst_s], root, Duration::from_secs(30))?;
            let bytes = fs::read(source).map_err(|e| format!("reading {}: {e}", source.display()))?;
            provenance.push((*name, json::text(&sha256_hex(&bytes))));
        }
        make_symlink("bun", &macos.join("bunx"))?;

        let browser_src = out.join(format!("{APP}.app")).to_string_lossy().into_owned();
        let browser_dst = macos.join(format!("{APP}.app")).to_string_lossy().into_owned();
        run_step("copy browser", &["/bin/cp", "-cR", &browser_src, &browser_dst], root, Duration::from_secs(60))?;

        let kernel = resources.join("mcp");
        fs::create_dir(&kernel).map_err(|e| format!("mkdir {}: {e}", kernel.display()))?;
        for name in ["src", "skills", "node_modules", "package.json", "bun.lock", "bunfig.toml"] {
            let src = kernel_src.join(name);
            let src_s = src.to_str().ok_or_else(|| format!("non-UTF-8 kernel path {src:?}"))?;
            let dst_s = kernel.join(name).to_string_lossy().into_owned();
            run_step(&format!("copy kernel {name}"), &["/bin/cp", "-cR", src_s, &dst_s], root, Duration::from_secs(60))?;
        }
        let prov_json = format!("{}\n", json::to_string_pretty(&json::object(provenance)));
        fs::write(resources.join("binaries.json"), prov_json)
            .map_err(|e| format!("writing binaries.json: {e}"))?;

        let launcher_src = harness.join("harness-native/macos/launcher.c").to_string_lossy().into_owned();
        let launcher_dst = macos.join(NATIVE_APP).to_string_lossy().into_owned();
        run_step(
            "compile app launcher",
            &["/usr/bin/clang", "-Os", "-Wall", "-Wextra", "-Werror", &launcher_src, "-o", &launcher_dst],
            root,
            Duration::from_secs(60),
        )?;

        let iconset = work.join(format!("{NATIVE_APP}.iconset"));
        fs::create_dir(&iconset).map_err(|e| format!("mkdir {}: {e}", iconset.display()))?;
        let icon = root.join("docs/brand/icon-1024.png").to_string_lossy().into_owned();
        for size in [16u32, 32, 128, 256, 512] {
            for scale in [1u32, 2] {
                let pixels = (size * scale).to_string();
                let suffix = if scale == 2 { "@2x" } else { "" };
                let out_png = iconset
                    .join(format!("icon_{size}x{size}{suffix}.png"))
                    .to_string_lossy()
                    .into_owned();
                run_step(
                    "size blaze app icon",
                    &["/usr/bin/sips", "-z", &pixels, &pixels, &icon, "--out", &out_png],
                    root,
                    Duration::from_secs(10),
                )?;
            }
        }
        let iconset_s = iconset.to_string_lossy().into_owned();
        let icns_s = resources.join(&icon_file).to_string_lossy().into_owned();
        run_step(
            "package app icon",
            &["/usr/bin/iconutil", "-c", "icns", &iconset_s, "-o", &icns_s],
            root,
            Duration::from_secs(30),
        )?;

        for name in ["harness", "harness-native", "bun"] {
            let p = macos.join(name).to_string_lossy().into_owned();
            run_step(
                &format!("sign {name}"),
                &["/usr/bin/codesign", "--force", "--sign", "-", "--timestamp=none", &p],
                root,
                Duration::from_secs(30),
            )?;
        }
        let staging_s = staging.to_string_lossy().into_owned();
        run_step(
            &format!("sign {NATIVE_APP}.app"),
            &["/usr/bin/codesign", "--force", "--sign", "-", "--timestamp=none", &staging_s],
            root,
            Duration::from_secs(60),
        )?;
        run_step(
            &format!("verify {NATIVE_APP}.app"),
            &["/usr/bin/codesign", "--verify", "--deep", "--strict", &staging_s],
            root,
            Duration::from_secs(60),
        )?;

        swap_bundle(&staging, &app, &backup)
    })();

    finish_staging(install_result, &work, &backup)?;

    let app_s = app.to_string_lossy().into_owned();
    run_step(
        &format!("register {NATIVE_APP}.app"),
        &[
            "/System/Library/Frameworks/CoreServices.framework/Frameworks/LaunchServices.framework/Support/lsregister",
            "-f",
            &app_s,
        ],
        root,
        Duration::from_secs(30),
    )?;
    write_stdout_line(&format!("harness: installed {}", app.display()));
    Ok(())
}

fn selftest() {
    expect(
        SCRIPT,
        sha1_hex(b"abc") == "a9993e364706816aba3e25717850c26c9cd0d89d",
        "SHA-1 matches RFC 3174 vector for \"abc\"",
    );
    expect(
        SCRIPT,
        sha1_hex(b"") == "da39a3ee5e6b4b0d3255bfef95601890afd80709",
        "SHA-1 matches empty-input vector",
    );
    let mut streamed = Sha1::new();
    for chunk in b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".chunks(7) {
        streamed.update(chunk).unwrap_or_else(|why| fail(SCRIPT, why));
    }
    expect(
        SCRIPT,
        blaze_hex::Hex(&streamed.finish().unwrap_or_else(|why| fail(SCRIPT, why))).to_string() == "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
        "streaming SHA-1 matches RFC 3174 multi-block vector across chunk boundaries",
    );
    expect(
        SCRIPT,
        percent_encode_path_segment("cef_156+gcf.tar.bz2") == "cef_156%2Bgcf.tar.bz2",
        "percent-encoding escapes + in CEF archive names",
    );
    let plist = browser_info_plist(APP, BUNDLE_ID);
    expect(
        SCRIPT,
        plist_has_bundle_id(&plist, BUNDLE_ID) && plist.contains("<key>LSUIElement</key>\n\t<true/>"),
        "browser Info.plist encodes bundle id and LSUIElement",
    );
    let native = native_info_plist("0.1.0", "blaze.icns");
    expect(
        SCRIPT,
        plist_has_bundle_id(&native, NATIVE_BUNDLE_ID) && !plist_has_bundle_id(&native, "other.id"),
        "native Info.plist encodes and verifies inc.indexable.harness",
    );
    expect(
        SCRIPT,
        inspect_archive_top("cef_top/\ncef_top/Release/foo\n", Path::new("a.tar.bz2"))
            == Ok("cef_top".to_owned()),
        "single top directory archive passes",
    );
    expect(
        SCRIPT,
        inspect_archive_top("../escape\n", Path::new("a.tar.bz2")).is_err(),
        "path traversal entry in tar archive is refused",
    );
    expect(
        SCRIPT,
        inspect_archive_top("a/x\nb/y\n", Path::new("a.tar.bz2")).is_err(),
        "multiple top directories in tar archive are refused",
    );
    let tmp = TempDir::new("blaze-cef-selftest-")
        .unwrap_or_else(|e| fail(SCRIPT, &format!("tempdir failed: {e}")));
    let dist = tmp.path().join("dist");
    if let Err(e) = fs::create_dir(&dist) {
        fail(SCRIPT, &format!("mkdir failed: {e}"));
    }
    expect(SCRIPT, is_verified(&dist) == Ok(false), "missing .verified is unverified");
    if let Err(e) = fs::write(dist.join(".verified"), format!("{}\n", verified_line())) {
        fail(SCRIPT, &format!("write .verified failed: {e}"));
    }
    expect(SCRIPT, is_verified(&dist) == Ok(true), "matching .verified marker is verified");
    if let Err(e) = fs::write(dist.join(".verified"), [0xff_u8]) {
        fail(SCRIPT, &format!("write .verified failed: {e}"));
    }
    expect(SCRIPT, is_verified(&dist).is_err(), "an unreadable marker cannot authorize cache replacement");
    let pkg_toml = tmp.path().join("Cargo.toml");
    if let Err(e) = fs::write(&pkg_toml, "[workspace.package]\nversion = \"0.9.1\"\n") {
        fail(SCRIPT, &format!("write Cargo.toml failed: {e}"));
    }
    expect(
        SCRIPT,
        read_toml_package_version(&pkg_toml) == Ok(Some("0.9.1".to_owned())),
        "workspace.package.version fallback parses",
    );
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
    if !(cfg!(target_os = "macos") && cfg!(target_arch = "aarch64")) {
        fail(
            SCRIPT,
            &format!(
                "the pinned CEF is the macOS arm64 build; this is {} {}",
                std::env::consts::OS,
                std::env::consts::ARCH
            ),
        );
    }
    let (root, _) = checkout::resolve(SCRIPT, &parsed.root, None);
    let res = match parsed.op.as_str() {
        "fetch" => fetch(&parsed, &root),
        "bundle" => bundle(&parsed, &root),
        "install" => install(&parsed, &root),
        other => Err(format!("unknown op `{other}`")),
    };
    if let Err(err) = res {
        fail(SCRIPT, &err);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selftest_passes() {
        selftest();
    }
}
