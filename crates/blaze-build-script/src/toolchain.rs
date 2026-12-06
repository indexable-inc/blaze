//! D69: the pinned C toolchain native build scripts run with, the C headers they compile
//! against, the environment that makes the `cc` and `bindgen` crates find only those, the
//! headers a compile read (from clang's `-MD` files), and where a script runs in each mode.
//!
//! The pin's one home is `pins/clang.json`, beside llvm.json (read by blaze-pins): per host target
//! the LLVM project's release archive (23.1.4, the LLVM the pinned nightly reports), its size
//! and SHA-256. The archive is fetched once to `<home>/.blaze/toolchain/clang/` (by
//! blaze-proc-macro's `clang_shelf` example: blaze-http, the digest checked before anything is
//! unpacked) and the part a script needs is unpacked into the folder named by that digest.
//! Sans-IO: text in, text and lists out.
#![blaze::sans_io]

use blaze_expand::seen::SeenRoot;
use blaze_ids::{ContentId, Hasher};
use blaze_own::{AString, AVec, Alloc, CloneIn as _, String, Vec};

use crate::native::Runner;

#[cfg(test)]
mod tests;

// The pin table's text and path are blaze-pins's: `CLANG_JSON` and `CLANG_PATH`.
use blaze_pins::CLANG_PATH;

/// One target's pinned archive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ClangPin<'t> {
    pub target: &'t str,
    /// The URL folder the archive is under (`release` + `/` + `name`).
    pub release: &'t str,
    pub name: &'t str,
    pub size: u64,
    pub sha256: [u8; 32],
}

/// A pin table that does not say what is asked of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PinError<'t> {
    /// No row for the target.
    NoRow { target: &'t str },
    /// The row is there but `field` is missing or not of its form.
    Malformed { target: &'t str, field: &'static str },
    /// The target's C library headers are not pinned (`null`): no native script runs there.
    NoSysroot { target: &'t str },
    /// The table's top-level `version` is missing or not `<major>.<rest>` with a numeric major:
    /// libclang's resource dir (`lib/clang/<major>`) cannot be named.
    NoVersion,
}

impl core::fmt::Display for PinError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            PinError::NoRow { target } => write!(f, "{CLANG_PATH}: no pinned C toolchain for {target} (D69): its native build scripts cannot run"),
            PinError::Malformed { target, field } => write!(f, "{CLANG_PATH}: {target}'s row has no `{field}` of its form (D69)"),
            PinError::NoSysroot { target } => write!(
                f,
                "{CLANG_PATH}: no sysroot pinned for {target}: its C library headers (a glibc sysroot by digest, D69) are not fetched yet, so no native build script runs there"
            ),
            PinError::NoVersion => write!(
                f,
                "{CLANG_PATH}: no top-level `version` of the form `<major>.<minor>.<patch>`: libclang's resource dir `lib/clang/<major>` on the shelf cannot be named (D112 N5)"
            ),
        }
    }
}

/// The text of the object that follows `"key":` at or after `from`, up to its matching close,
/// with braces counted by a loop (no recursion); `None` when absent.
pub(crate) fn object<'t>(text: &'t str, key: &str, from: usize) -> Option<(&'t str, usize)> {
    let mut at = from;
    loop {
        let found = text.get(at..)?.find('"')? + at;
        let rest = text.get(found + 1..)?;
        if rest.starts_with(key) && rest[key.len()..].starts_with('"') {
            let after = found + 2 + key.len();
            let colon = text.get(after..)?.trim_start();
            let colon = colon.strip_prefix(':')?.trim_start();
            let start = text.len() - colon.len();
            if !colon.starts_with('{') {
                return Some((&text[start..start + colon.find([',', '}', '\n']).unwrap_or(colon.len())], start));
            }
            let mut depth = 0usize;
            for (i, c) in colon.char_indices() {
                match c {
                    '{' => depth += 1,
                    '}' => {
                        depth -= 1;
                        if depth == 0 {
                            return Some((&colon[..=i], start));
                        }
                    }
                    _ => {}
                }
            }
            return None;
        }
        at = found + 1;
    }
}

/// The string or number value of `"key":` in `body`, quotes removed.
pub(crate) fn scalar<'t>(body: &'t str, key: &str) -> Option<&'t str> {
    let (value, _) = object(body, key, 0)?;
    let value = value.trim();
    Some(value.strip_prefix('"').and_then(|v| v.strip_suffix('"')).unwrap_or(value))
}


/// `target`'s pinned archive in the table `text` ([`blaze_pins::CLANG_JSON`]).
pub fn clang_pin<'t>(text: &'t str, target: &'t str) -> Result<ClangPin<'t>, PinError<'t>> {
    let malformed = |field| PinError::Malformed { target, field };
    let release = scalar(text, "release").ok_or(malformed("release"))?;
    let (targets, _) = object(text, "targets", 0).ok_or(PinError::NoRow { target })?;
    let (row, _) = object(targets, target, 0).ok_or(PinError::NoRow { target })?;
    let name = scalar(row, "name").ok_or(malformed("name"))?;
    let size = scalar(row, "size").and_then(|s| s.parse().ok()).ok_or(malformed("size"))?;
    let sha256 = scalar(row, "sha256")
        .and_then(|s| blaze_hex::decode_array::<32>(s.as_bytes()).ok())
        .ok_or(malformed("sha256"))?;
    if !release.starts_with("https://") {
        return Err(malformed("release"));
    }
    Ok(ClangPin { target, release, name, size, sha256 })
}

/// The Linux host sysroot root directory when `pins/clang.json` specifies `"linux-host"`.
pub const LINUX_HOST_SYSROOT_DIR: &str = "/usr";

/// Marker header under a Linux host sysroot whose bytes identify the host C library headers.
pub const LINUX_HOST_SYSROOT_MARKER: &str = "include/features.h";

/// Yields each candidate Linux host sysroot root directory named by `-isystem` or `-idirafter`
/// flags in `flags` (e.g. `NIX_CFLAGS_COMPILE` or a Nix wrapper's `nix-support/libc-cflags`).
///
/// Recognizes separated (`-idirafter /nix/store/.../include`, `-isystem "/nix/store/.../include"`)
/// and joined (`-isystem/nix/store/.../include`, `-idirafter/nix/store/.../include`) forms.
/// Only absolute include directories ending in `/include` (after trimming trailing slashes) with
/// a non-empty parent root are yielded, as that parent root (e.g. `/nix/store/...-glibc-dev`).
/// Sans-IO: no filesystem access; callers check `<candidate>/include/features.h`.
pub fn for_each_nix_sysroot_candidate<'a>(flags: &'a str, mut each: impl FnMut(&'a str)) {
    let bytes = flags.as_bytes();
    let mut at = 0usize;
    let mut expect_dir = false;
    let next_token = |at: &mut usize| -> Option<&'a str> {
        while let Some(&b) = bytes.get(*at) {
            if !b.is_ascii_whitespace() {
                break;
            }
            *at += 1;
        }
        let &quote = bytes.get(*at)?;
        if quote == b'"' || quote == b'\'' {
            *at += 1;
            let start = *at;
            while let Some(&b) = bytes.get(*at) {
                if b == quote {
                    break;
                }
                *at += 1;
            }
            let token = flags.get(start..*at)?;
            if bytes.get(*at) == Some(&quote) {
                *at += 1;
            }
            Some(token)
        } else {
            let start = *at;
            while let Some(&b) = bytes.get(*at) {
                if b.is_ascii_whitespace() {
                    break;
                }
                *at += 1;
            }
            flags.get(start..*at)
        }
    };
    let mut emit_dir = |raw: &'a str| {
        let trimmed = raw.trim_end_matches('/');
        if trimmed.starts_with('/')
            && let Some(root) = trimmed.strip_suffix("/include")
            && !root.is_empty()
        {
            each(root);
        }
    };
    while let Some(token) = next_token(&mut at) {
        if expect_dir {
            expect_dir = false;
            emit_dir(token);
            continue;
        }
        if token == "-isystem" || token == "-idirafter" {
            expect_dir = true;
            continue;
        }
        if let Some(dir) = token.strip_prefix("-isystem").or_else(|| token.strip_prefix("-idirafter"))
            && !dir.is_empty()
        {
            let unquoted = dir
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .or_else(|| dir.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
                .unwrap_or(dir);
            emit_dir(unquoted);
        }
    }
}

/// Yields each candidate Linux libc library/CRT directory named by `-B` or `-L` flags in `flags`
/// (e.g. a Nix wrapper's `nix-support/libc-crt1-cflags`, `nix-support/libc-ldflags`, or
/// `NIX_LDFLAGS`).
///
/// Recognizes separated (`-L /nix/store/.../lib`, `-B "/nix/store/.../lib/"`) and joined
/// (`-B/nix/store/.../lib/`, `-L/nix/store/.../lib`) forms. Yields normalized absolute paths with
/// trailing slashes removed. Sans-IO: callers check for link artifacts such as `crt1.o`/`libc.so`.
pub fn for_each_nix_lib_candidate<'a>(flags: &'a str, mut each: impl FnMut(&'a str)) {
    let bytes = flags.as_bytes();
    let mut at = 0usize;
    let mut expect_dir = false;
    let next_token = |at: &mut usize| -> Option<&'a str> {
        while let Some(&b) = bytes.get(*at) {
            if !b.is_ascii_whitespace() {
                break;
            }
            *at += 1;
        }
        let &quote = bytes.get(*at)?;
        if quote == b'"' || quote == b'\'' {
            *at += 1;
            let start = *at;
            while let Some(&b) = bytes.get(*at) {
                if b == quote {
                    break;
                }
                *at += 1;
            }
            let token = flags.get(start..*at)?;
            if bytes.get(*at) == Some(&quote) {
                *at += 1;
            }
            Some(token)
        } else {
            let start = *at;
            while let Some(&b) = bytes.get(*at) {
                if b.is_ascii_whitespace() {
                    break;
                }
                *at += 1;
            }
            flags.get(start..*at)
        }
    };
    let mut emit_dir = |raw: &'a str| {
        let trimmed = raw.trim_end_matches('/');
        if trimmed.starts_with('/') && trimmed.len() > 1 {
            each(trimmed);
        }
    };
    while let Some(token) = next_token(&mut at) {
        if expect_dir {
            expect_dir = false;
            emit_dir(token);
            continue;
        }
        if token == "-B" || token == "-L" {
            expect_dir = true;
            continue;
        }
        if let Some(dir) = token.strip_prefix("-B").or_else(|| token.strip_prefix("-L"))
            && !dir.is_empty()
        {
            let unquoted = dir
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .or_else(|| dir.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
                .unwrap_or(dir);
            emit_dir(unquoted);
        }
    }
}

/// Yields whitespace-delimited shell-like tokens from `flags` (stripping outer `"` / `'`),
/// using only checked slicing (sans-IO, zero panics, zero allocations).
fn for_each_shell_token<'a>(flags: &'a str, mut each: impl FnMut(&'a str)) {
    let bytes = flags.as_bytes();
    let mut at = 0usize;
    while let Some(&b) = bytes.get(at) {
        if b.is_ascii_whitespace() {
            at += 1;
            continue;
        }
        if b == b'"' || b == b'\'' {
            at += 1;
            let start = at;
            while let Some(&c) = bytes.get(at) {
                if c == b {
                    break;
                }
                at += 1;
            }
            if let Some(tok) = flags.get(start..at) {
                each(tok);
            }
            if bytes.get(at) == Some(&b) {
                at += 1;
            }
        } else {
            let start = at;
            while let Some(&c) = bytes.get(at) {
                if c.is_ascii_whitespace() {
                    break;
                }
                at += 1;
            }
            if let Some(tok) = flags.get(start..at) {
                each(tok);
            }
        }
    }
}

/// Extracts the first absolute ELF dynamic-linker path named in `flags` (e.g. Nix wrapper's
/// `nix-support/libc-ldflags` or `NIX_LDFLAGS`): recognizes `-dynamic-linker <p>`,
/// `--dynamic-linker <p>`, `-dynamic-linker=<p>`, `--dynamic-linker=<p>`, and `-Wl,...` forms.
/// Sans-IO.
pub fn nix_dynamic_linker_in_flags(flags: &str) -> Option<&str> {
    fn take_abs<'a>(found: &mut Option<&'a str>, raw: &'a str) {
        if found.is_none() && raw.starts_with('/') && raw.len() > 1 {
            *found = Some(raw);
        }
    }
    let mut found: Option<&str> = None;
    let mut expect_path = false;
    for_each_shell_token(flags, |token| {
        if found.is_some() {
            return;
        }
        if expect_path {
            expect_path = false;
            take_abs(&mut found, token);
            return;
        }
        if matches!(token, "-dynamic-linker" | "--dynamic-linker") {
            expect_path = true;
            return;
        }
        if let Some(path) = token.strip_prefix("--dynamic-linker=").or_else(|| token.strip_prefix("-dynamic-linker=")) {
            take_abs(&mut found, path);
            return;
        }
        if let Some(wl) = token.strip_prefix("-Wl,") {
            let mut wl_expect = false;
            for part in wl.split(',') {
                if wl_expect {
                    take_abs(&mut found, part);
                    break;
                }
                if matches!(part, "-dynamic-linker" | "--dynamic-linker") {
                    wl_expect = true;
                } else if let Some(path) = part.strip_prefix("--dynamic-linker=").or_else(|| part.strip_prefix("-dynamic-linker=")) {
                    take_abs(&mut found, path);
                    break;
                }
            }
        }
    });
    found
}

/// Yields each absolute runtime library search directory (`rpath`) named in `flags` (e.g.
/// `nix-support/libc-ldflags` or `NIX_LDFLAGS`): recognizes `-rpath <dir>`, `--rpath <dir>`,
/// `-rpath=<dir>`, `--rpath=<dir>`, `-R <dir>`, `-R<dir>`, and `-Wl,...` forms. Sans-IO.
pub fn for_each_nix_rpath_in_flags<'a>(flags: &'a str, mut each: impl FnMut(&'a str)) {
    let mut expect_dir = false;
    let mut emit = |raw: &'a str| {
        for piece in raw.split(':') {
            let trimmed = piece.trim_end_matches('/');
            if trimmed.starts_with('/') && trimmed.len() > 1 {
                each(trimmed);
            }
        }
    };
    for_each_shell_token(flags, |token| {
        if expect_dir {
            expect_dir = false;
            emit(token);
            return;
        }
        if matches!(token, "-rpath" | "--rpath" | "-R") {
            expect_dir = true;
            return;
        }
        if let Some(dir) = token
            .strip_prefix("--rpath=")
            .or_else(|| token.strip_prefix("-rpath="))
            .or_else(|| token.strip_prefix("-R").filter(|d| d.starts_with('/')))
        {
            emit(dir);
            return;
        }
        if let Some(wl) = token.strip_prefix("-Wl,") {
            let mut wl_expect = false;
            for part in wl.split(',') {
                if wl_expect {
                    wl_expect = false;
                    emit(part);
                    continue;
                }
                if matches!(part, "-rpath" | "--rpath" | "-R") {
                    wl_expect = true;
                } else if let Some(dir) = part
                    .strip_prefix("--rpath=")
                    .or_else(|| part.strip_prefix("-rpath="))
                    .or_else(|| part.strip_prefix("-R").filter(|d| d.starts_with('/')))
                {
                    emit(dir);
                }
            }
        }
    });
}

/// Where a target's C library headers come from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sysroot {
    /// The machine's installed macOS SDK, granted read-only, keyed by its version and the
    /// headers read (Apple's SDK cannot be redistributed).
    MacosSdk,
    /// The Linux host's `/usr` sysroot (`/usr/include` and `/usr/include/<multiarch>`), granted
    /// read-only and keyed by [`LINUX_HOST_SYSROOT_MARKER`] until a standalone glibc sysroot
    /// archive is pinned.
    LinuxHost,
    /// A sysroot fetched by its SHA-256 (the pinned Linux row's shape; none is pinned yet).
    Pinned { sha256: [u8; 32] },
}

/// `target`'s sysroot row: `"macos-sdk"`, `"linux-host"`, a 64-hex digest, or `null`
/// ([`PinError::NoSysroot`]).
pub fn sysroot<'t>(text: &'t str, target: &'t str) -> Result<Sysroot, PinError<'t>> {
    let (rows, _) = object(text, "sysroots", 0).ok_or(PinError::NoSysroot { target })?;
    match scalar(rows, target) {
        None | Some("null") => Err(PinError::NoSysroot { target }),
        Some("macos-sdk") => Ok(Sysroot::MacosSdk),
        Some("linux-host") => Ok(Sysroot::LinuxHost),
        Some(hex) => blaze_hex::decode_array::<32>(hex.as_bytes()).ok().map(|sha256| Sysroot::Pinned { sha256 }).ok_or(PinError::Malformed { target, field: "sysroots" }),
    }
}

/// Environment variable prefix for explicit pinned cross-sysroot overrides:
/// `BLAZE_SYSROOT_<UPPER_TRIPLE>` (with `-` replaced by `_`).
pub const PINNED_SYSROOT_ENV_PREFIX: &str = "BLAZE_SYSROOT_";

/// Default home-relative folder holding installed pinned cross-sysroots (`~/.blaze/sysroots/<triple>`).
pub const PINNED_SYSROOT_HOME_SUBDIR: &str = ".blaze/sysroots";

/// One target's cross-compilation sysroot schema entry in `pins/clang.json` (`"cross_sysroots"`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CrossSysrootPin<'t> {
    pub target: &'t str,
    pub env_var: &'t str,
    pub rel_dir: &'t str,
    pub format: &'t str,
    pub marker: &'t str,
    /// Public HTTPS URL of the redistributable `.tar.xz` sysroot archive, when pinned.
    pub url: Option<&'t str>,
    /// Exact byte size of the `.tar.xz` sysroot archive, when pinned.
    pub size: Option<u64>,
    /// SHA-256 digest of the pinned sysroot archive, when pinned.
    pub sha256: Option<[u8; 32]>,
}

/// Reads `target`'s `"cross_sysroots"` row from `text` ([`blaze_pins::CLANG_JSON`]).
pub fn cross_sysroot_pin<'t>(text: &'t str, target: &'t str) -> Result<CrossSysrootPin<'t>, PinError<'t>> {
    let malformed = |field| PinError::Malformed { target, field };
    let (rows, _) = object(text, "cross_sysroots", 0).ok_or(PinError::NoSysroot { target })?;
    let (row, _) = object(rows, target, 0).ok_or(PinError::NoSysroot { target })?;
    if !row.starts_with('{') {
        return Err(PinError::NoSysroot { target });
    }
    let env_var = scalar(row, "env_var").ok_or(malformed("env_var"))?;
    let rel_dir = scalar(row, "rel_dir").ok_or(malformed("rel_dir"))?;
    let format = scalar(row, "format").ok_or(malformed("format"))?;
    let marker = scalar(row, "marker").ok_or(malformed("marker"))?;
    let url = match scalar(row, "url") {
        None | Some("null") => None,
        Some(u) if u.starts_with("https://") => Some(u),
        Some(_) => return Err(malformed("url")),
    };
    let size = match scalar(row, "size") {
        None | Some("null") => None,
        Some(s) => Some(s.parse::<u64>().map_err(|_| malformed("size"))?),
    };
    let sha256 = match scalar(row, "sha256") {
        None | Some("null") => None,
        Some(hex) => Some(
            blaze_hex::decode_array::<32>(hex.as_bytes())
                .map_err(|_| malformed("sha256"))?,
        ),
    };
    Ok(CrossSysrootPin { target, env_var, rel_dir, format, marker, url, size, sha256 })
}

/// Computes the canonical environment variable name `BLAZE_SYSROOT_<TRIPLE>` for `target`
/// (ASCII upper-cased with `-` mapped to `_`). Sans-IO.
pub fn pinned_sysroot_env_var<'a>(target: &str, alloc: Alloc<'a>) -> AString<'a> {
    let mut out: AString<'a> = String::with_capacity_in(
        PINNED_SYSROOT_ENV_PREFIX.len().saturating_add(target.len()),
        alloc,
    );
    out.push_str(PINNED_SYSROOT_ENV_PREFIX);
    for ch in target.chars() {
        if ch == '-' {
            out.push('_');
        } else {
            out.push(ch.to_ascii_uppercase());
        }
    }
    out
}

/// Computes the default pinned sysroot path `<home>/.blaze/sysroots/<target>`. Sans-IO.
pub fn default_pinned_sysroot_dir<'a>(home: &str, target: &str, alloc: Alloc<'a>) -> AString<'a> {
    let base = home.trim_end_matches('/');
    let mut out: AString<'a> = String::with_capacity_in(
        base.len()
            .saturating_add(PINNED_SYSROOT_HOME_SUBDIR.len())
            .saturating_add(target.len())
            .saturating_add(2),
        alloc,
    );
    out.push_str(base);
    out.push('/');
    out.push_str(PINNED_SYSROOT_HOME_SUBDIR);
    out.push('/');
    out.push_str(target);
    out
}

/// Where a [`Sysroot::Pinned`] directory candidate was resolved from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PinnedSysrootSource {
    /// Explicit `BLAZE_SYSROOT_<TRIPLE>` environment override.
    EnvVar,
    /// Default `~/.blaze/sysroots/<triple>` location.
    HomeDefault,
}

impl PinnedSysrootSource {
    /// Short human-readable description of the lookup source.
    pub const fn as_str(self) -> &'static str {
        match self {
            PinnedSysrootSource::EnvVar => "from BLAZE_SYSROOT_<TRIPLE>",
            PinnedSysrootSource::HomeDefault => "default ~/.blaze/sysroots/<triple>",
        }
    }
}

/// Proof (Rule 74) that a [`Sysroot::Pinned`] directory exists and matches its pinned SHA-256.
/// Constructed ONLY by [`verify_pinned_sysroot`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPinnedSysroot<'a> {
    target: &'a str,
    path: &'a str,
    source: PinnedSysrootSource,
    sha256: [u8; 32],
}

impl<'a> VerifiedPinnedSysroot<'a> {
    pub const fn target(&self) -> &'a str {
        self.target
    }

    pub const fn path(&self) -> &'a str {
        self.path
    }

    pub const fn source(&self) -> PinnedSysrootSource {
        self.source
    }

    pub const fn sha256(&self) -> [u8; 32] {
        self.sha256
    }

    pub const fn as_sysroot(&self) -> Sysroot {
        Sysroot::Pinned { sha256: self.sha256 }
    }
}

/// Typed refusal when resolving or verifying a [`Sysroot::Pinned`] (Rule 3: never fall back silently).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PinnedSysrootError<'a> {
    /// Neither `BLAZE_SYSROOT_<TRIPLE>` nor `HOME` was set.
    NoLocation { target: &'a str },
    /// The resolved sysroot path does not exist or lacks its expected marker.
    Missing { target: &'a str, path: &'a str, source: PinnedSysrootSource },
    /// The sysroot exists at `path`, but its computed SHA-256 differs from the pinned digest.
    DigestMismatch { target: &'a str, path: &'a str, want: [u8; 32], got: [u8; 32] },
    /// `pins/clang.json` has no pinned SHA-256 digest yet for `target`.
    Unpinned { target: &'a str },
}

impl PinnedSysrootError<'_> {
    /// Formats an exact, actionable error message naming the missing/mismatched sysroot,
    /// `BLAZE_SYSROOT_<TRIPLE>`, and `~/.blaze/sysroots/<triple>` without `core::fmt` (Rule 3, Rule 19).
    pub fn format_message<'a>(&self, alloc: Alloc<'a>) -> AString<'a> {
        let mut out: AString<'a> = String::new_in(alloc);
        match *self {
            PinnedSysrootError::NoLocation { target } => {
                let env_name = pinned_sysroot_env_var(target, alloc);
                out.push_str("missing pinned sysroot for `");
                out.push_str(target);
                out.push_str("`: neither `");
                out.push_str(env_name.as_str());
                out.push_str("` nor `HOME` is set; install the verified sysroot at `~/.blaze/sysroots/");
                out.push_str(target);
                out.push_str("` or set `");
                out.push_str(env_name.as_str());
                out.push_str("` (");
                out.push_str(CLANG_PATH);
                out.push(')');
            }
            PinnedSysrootError::Missing { target, path, source } => {
                let env_name = pinned_sysroot_env_var(target, alloc);
                out.push_str("missing pinned sysroot for `");
                out.push_str(target);
                out.push_str("` at `");
                out.push_str(path);
                out.push_str("` (");
                out.push_str(source.as_str());
                out.push_str("): install the verified sysroot at `~/.blaze/sysroots/");
                out.push_str(target);
                out.push_str("` or set `");
                out.push_str(env_name.as_str());
                out.push_str("` (");
                out.push_str(CLANG_PATH);
                out.push(')');
            }
            PinnedSysrootError::DigestMismatch { target, path, want, got } => {
                let mut got_buf = [0u8; 64];
                let mut want_buf = [0u8; 64];
                let got_hex = blaze_hex::encode_array_str::<32, 64>(&got, &mut got_buf);
                let want_hex = blaze_hex::encode_array_str::<32, 64>(&want, &mut want_buf);
                out.push_str("pinned sysroot SHA-256 mismatch for `");
                out.push_str(target);
                out.push_str("` at `");
                out.push_str(path);
                out.push_str("`: got ");
                out.push_str(got_hex);
                out.push_str(", expected ");
                out.push_str(want_hex);
                out.push_str(" (");
                out.push_str(CLANG_PATH);
                out.push_str("); reinstall the verified sysroot");
            }
            PinnedSysrootError::Unpinned { target } => {
                let env_name = pinned_sysroot_env_var(target, alloc);
                out.push_str("no pinned sysroot SHA-256 in ");
                out.push_str(CLANG_PATH);
                out.push_str(" for `");
                out.push_str(target);
                out.push_str("`: pin its `sha256` under `cross_sysroots` and install the sysroot at `~/.blaze/sysroots/");
                out.push_str(target);
                out.push_str("` (or point `");
                out.push_str(env_name.as_str());
                out.push_str("` at it)");
            }
        }
        out
    }
}

/// Resolves the candidate path for a [`Sysroot::Pinned`] target without performing IO:
/// prefers a non-empty `env_override` (`BLAZE_SYSROOT_<TRIPLE>`), otherwise
/// `<home>/.blaze/sysroots/<target>`. Refuses loudly with [`PinnedSysrootError::NoLocation`] when
/// neither is provided.
pub fn resolve_pinned_sysroot_path<'t, 'a>(
    target: &'t str,
    env_override: Option<&str>,
    home: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<(AString<'a>, PinnedSysrootSource), PinnedSysrootError<'t>> {
    if let Some(dir) = env_override {
        let trimmed = dir.trim_end_matches('/');
        if !trimmed.is_empty() {
            return Ok((String::from_str_in(trimmed, alloc), PinnedSysrootSource::EnvVar));
        }
    }
    let Some(home) = home else {
        return Err(PinnedSysrootError::NoLocation { target });
    };
    let trimmed_home = home.trim_end_matches('/');
    if trimmed_home.is_empty() {
        return Err(PinnedSysrootError::NoLocation { target });
    }
    Ok((default_pinned_sysroot_dir(trimmed_home, target, alloc), PinnedSysrootSource::HomeDefault))
}

/// Verifies a resolved [`Sysroot::Pinned`] directory once against `expected_sha256` (Rule 74),
/// returning a [`VerifiedPinnedSysroot`] proof token or a loud [`PinnedSysrootError`].
///
/// Sans-IO: `probe_sha256(path)` returns `Some([u8; 32])` when the directory exists and has been
/// digested by the caller, or `None` when absent.
pub fn verify_pinned_sysroot<'a>(
    target: &'a str,
    path: &'a str,
    source: PinnedSysrootSource,
    expected_sha256: [u8; 32],
    mut probe_sha256: impl FnMut(&str) -> Option<[u8; 32]>,
) -> Result<VerifiedPinnedSysroot<'a>, PinnedSysrootError<'a>> {
    let Some(got) = probe_sha256(path) else {
        return Err(PinnedSysrootError::Missing { target, path, source });
    };
    if got != expected_sha256 {
        return Err(PinnedSysrootError::DigestMismatch { target, path, want: expected_sha256, got });
    }
    Ok(VerifiedPinnedSysroot { target, path, source, sha256: expected_sha256 })
}

/// Minimum macOS deployment version passed to `clang-23` when cross-compiling for Darwin targets
/// via [`Sysroot::Pinned`].
pub const DARWIN_CROSS_MIN: &str = "13.0";

/// Formats a Clang `--config=<path>` file for cross-compilation using a verified
/// [`VerifiedPinnedSysroot`] proof token (Rule 74: cannot emit cross-compile flags without prior
/// SHA-256 verification). Sans-IO.
pub fn format_pinned_cross_clang_cfg<'a>(
    verified: &VerifiedPinnedSysroot<'_>,
    shown: &[(&str, &str)],
    shelf: Shelf<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut cfg: AString<'a> = String::new_in(alloc);

    let mut target_arg = String::from_str_in("--target=", alloc);
    target_arg.push_str(verified.target());
    push_cfg_quoted(&mut cfg, target_arg.as_str());

    if verified.target().contains("-apple-darwin") {
        let mut min_ver = String::from_str_in("-mmacosx-version-min=", alloc);
        min_ver.push_str(DARWIN_CROSS_MIN);
        push_cfg_quoted(&mut cfg, min_ver.as_str());
    }

    cfg.push_str("-resource-dir\n");
    let resource_dir = shelf.resource_dir(alloc);
    push_cfg_quoted(&mut cfg, resource_dir.as_str());

    let mut sysroot_arg = String::from_str_in("--sysroot=", alloc);
    sysroot_arg.push_str(linux_sysroot_prefix(verified.path()));
    push_cfg_quoted(&mut cfg, sysroot_arg.as_str());

    if verified.target().contains("-linux-") {
        cfg.push_str("-idirafter\n");
        let mut inc = String::from_str_in(verified.path().trim_end_matches('/'), alloc);
        inc.push_str("/include");
        push_cfg_quoted(&mut cfg, inc.as_str());
    }

    for (guest, host) in shown.iter() {
        let mut map = String::from_str_in("-ffile-prefix-map=", alloc);
        map.push_str(host);
        map.push('=');
        map.push_str(guest);
        push_cfg_quoted(&mut cfg, map.as_str());
    }

    cfg.push_str("-Wno-unused-command-line-argument\n");
    cfg
}

/// The major of the pinned clang (`version` in the table `text`, [`blaze_pins::CLANG_JSON`]): the name of its
/// resource dir under the shelf's `lib/clang/`. Refused by name when absent or not numeric.
pub fn clang_major<'t>(text: &'t str) -> Result<&'t str, PinError<'t>> {
    let version = scalar(text, "version").ok_or(PinError::NoVersion)?;
    let (major, _) = version.split_once('.').ok_or(PinError::NoVersion)?;
    if major.is_empty() || !major.bytes().all(|b| b.is_ascii_digit()) {
        return Err(PinError::NoVersion);
    }
    Ok(major)
}

/// The unpacked toolchain on the shelf: `<home>/.blaze/toolchain/clang/<sha256 hex>`.
#[derive(Clone, Copy, Debug)]
pub struct Shelf<'s> {
    pub dir: &'s str,
    /// The pinned clang's major ([`clang_major`]): its builtin headers are under
    /// `<dir>/lib/clang/<clang_major>`.
    pub clang_major: &'s str,
}

impl<'s> Shelf<'s> {
    fn path<'a>(&self, rest: &str, alloc: Alloc<'a>) -> AString<'a> {
        let mut out: AString<'a> = String::new_in(alloc);
        out.push_str(self.dir);
        out.push('/');
        out.push_str(rest);
        out
    }
    /// The programs a native script may start: `clang` (also as `clang++`) and `llvm-ar`.
    pub fn programs<'a>(&self, alloc: Alloc<'a>) -> [AString<'a>; 3] {
        [self.path("bin/clang", alloc), self.path("bin/clang++", alloc), self.path("bin/llvm-ar", alloc)]
    }
    /// clang's resource dir (builtin headers such as `stdarg.h`): `<dir>/lib/clang/<major>`,
    /// what the shelf's `clang -print-resource-dir` prints. The shelf's clang binary finds it
    /// itself; libclang loaded in a script's process (bindgen) does not, so it is named.
    pub fn resource_dir<'a>(&self, alloc: Alloc<'a>) -> AString<'a> {
        let mut out = self.path("lib/clang/", alloc);
        out.push_str(self.clang_major);
        out
    }
}

/// What the shelf holds of the pinned archive, each under the archive's top folder
/// (`LLVM-23.1.4-macOS-ARM64/`), sorted: the unpack list's one home. The compilers, the linker
/// (`ld64.lld`, a link to `lld`), `llvm-ar` (`AR`), `llvm-nm` (nm-row: `NM`, the host-tool row
/// `nm` in the pin table: tikv-jemalloc-sys's configure dumps symbols with it), libclang and its
/// resource folder. `bin/clang.cfg` and `bin/clang++.cfg` are written on the shelf, not unpacked.
pub const SHELF_MEMBERS: [&str; 9] =
    ["bin/clang", "bin/clang++", "bin/clang-23", "bin/ld64.lld", "bin/lld", "bin/llvm-ar", "bin/llvm-nm", "lib/clang", "lib/libclang.dylib"];

/// What a Linux shelf holds of the pinned archive (`LLVM-23.1.4-Linux-ARM64/`), sorted: the
/// compilers, `lld`, `llvm-ar`, `llvm-nm`, clang's builtin headers (`lib/clang`), and
/// `lib/libclang.so` (required by `bindgen` / `clang-sys` via `LIBCLANG_PATH`). Linux shelves
/// carry no macOS-only `bin/ld64.lld` or `lib/libclang.dylib`.
pub const SHELF_MEMBERS_LINUX: [&str; 8] =
    ["bin/clang", "bin/clang++", "bin/clang-23", "bin/lld", "bin/llvm-ar", "bin/llvm-nm", "lib/clang", "lib/libclang.so"];

/// The shelf members required for `sysroot`.
pub const fn shelf_members_for(sysroot: Sysroot) -> &'static [&'static str] {
    match sysroot {
        Sysroot::MacosSdk => &SHELF_MEMBERS,
        Sysroot::LinuxHost | Sysroot::Pinned { .. } => &SHELF_MEMBERS_LINUX,
    }
}

/// The first of [`SHELF_MEMBERS`] that `present` (the caller's look at `<shelf>/<member>`) says
/// the shelf lacks, by name: a shelf unpacked before a member was added is refused naming it,
/// never run without it. `None` when every member is there. Sans-IO.
pub fn shelf_missing(mut present: impl FnMut(&str) -> bool) -> Option<&'static str> {
    SHELF_MEMBERS.into_iter().find(|member| !present(*member))
}

/// The first shelf member required for `sysroot` that `present` says the shelf lacks. Sans-IO.
pub fn shelf_missing_for(sysroot: Sysroot, mut present: impl FnMut(&str) -> bool) -> Option<&'static str> {
    shelf_members_for(sysroot).iter().copied().find(|member| !present(*member))
}

/// Link inputs written into a Linux Clang config file (`--config=<path>`) by
/// [`format_linux_clang_cfg`] for Linux native scripts and process trees.
#[derive(Clone, Copy, Default)]
pub struct LinuxClangLink<'s> {
    pub lib_dir: Option<&'s str>,
    /// Optional host-architecture GCC runtime directory on FHS Linux (e.g.
    /// `/usr/lib/gcc/aarch64-linux-gnu/13`, holding `crtbeginS.o`, `libgcc.a`, `libstdc++.so`).
    /// Passed via `--gcc-install-dir`, `-B`, and `-L` so `clang++` finds the host C++ runtime
    /// without probing ungranted parent directories under Landlock.
    pub gcc_lib_dir: Option<&'s str>,
    pub dynamic_linker: Option<&'s str>,
    pub rpaths: &'s [&'s str],
    pub ld_lld: Option<&'s str>,
    /// When `true` (e.g. a granted host tool with `runs_out_dir = true` executing temporary
    /// `configure` probes under Landlock on NixOS), emits `-Wl,-rpath,...` and
    /// `-Wl,--dynamic-linker=...` so temporary probe executables can execute against split Nix
    /// glibc; callers MUST reject any kept output file containing those host paths (Rule 25).
    /// When `false`, omits `-Wl,-rpath` and `-Wl,--dynamic-linker` so linked outputs keep the
    /// path-independent ELF interpreter and embed zero host store paths.
    pub embed_runtime_paths: bool,
}

/// The `--sysroot=` prefix for a `Sysroot::LinuxHost` header root: strips trailing `/usr` for
/// FHS roots so `/usr` -> `/` and `/some/root/usr` -> `/some/root`, while keeping flat NixOS
/// roots (`/nix/store/...-glibc-dev`) intact so Clang searches `<sdk>/include`.
pub fn linux_sysroot_prefix(sdk: &str) -> &str {
    match sdk.strip_suffix("/usr") {
        Some("") => "/",
        Some(parent) => parent,
        None => sdk,
    }
}

/// Appends `text` as a double-quoted Clang config-file token (escaping `\` and `"`), followed by
/// a newline.
fn push_cfg_quoted<'a>(out: &mut AString<'a>, text: &str) {
    out.push('"');
    for ch in text.chars() {
        if ch == '\\' || ch == '"' {
            out.push('\\');
        }
        out.push(ch);
    }
    out.push('"');
    out.push('\n');
}

/// Formats a Clang config file (`--config=<path>`) for `Sysroot::LinuxHost` (shared by both
/// native build scripts and deferred C process trees, Rule 30):
/// - `-resource-dir <shelf>/lib/clang/<major>` (required under Linux Landlock where
///   `/proc/self/exe` is outside the roots);
/// - `--sysroot=<prefix>` (via [`linux_sysroot_prefix`]);
/// - `-ffile-prefix-map=<host>=<guest>` for every `(guest, host)` pair in `shown` so debug info
///   stays free of host folders (rule 25, rule 54);
/// - When `link.gcc_lib_dir` is `Some(gcc_dir)`, `--gcc-install-dir`, `-B`, `-L`;
/// - When `link.lib_dir` is `Some(lib_dir)`, link flags (`-B`, `-L`, optional `-Wl,-rpath` and
///   `-Wl,--dynamic-linker` when `embed_runtime_paths` is set, `-rtlib=compiler-rt` /
///   `--unwindlib=none` when no GCC runtime is present);
/// - When `link.ld_lld` is `Some(ld_lld)`, `-fuse-ld=<ld_lld>`;
/// - `-Wno-unused-command-line-argument` so link-only options in the config never warn on `-c`.
pub fn format_linux_clang_cfg<'a>(
    sdk: &str,
    link: LinuxClangLink<'_>,
    shown: &[(&str, &str)],
    shelf: Shelf<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut cfg: AString<'a> = String::new_in(alloc);

    cfg.push_str("-resource-dir\n");
    let resource_dir = shelf.resource_dir(alloc);
    push_cfg_quoted(&mut cfg, resource_dir.as_str());

    let mut sysroot_arg = String::from_str_in("--sysroot=", alloc);
    sysroot_arg.push_str(linux_sysroot_prefix(sdk));
    push_cfg_quoted(&mut cfg, sysroot_arg.as_str());

    for (guest, host) in shown.iter() {
        let mut map = String::from_str_in("-ffile-prefix-map=", alloc);
        map.push_str(host);
        map.push('=');
        map.push_str(guest);
        push_cfg_quoted(&mut cfg, map.as_str());
    }

    if let Some(gcc_dir) = link.gcc_lib_dir {
        let mut gcc_flag = String::from_str_in("--gcc-install-dir=", alloc);
        gcc_flag.push_str(gcc_dir);
        push_cfg_quoted(&mut cfg, gcc_flag.as_str());

        let mut b_flag = String::from_str_in("-B", alloc);
        b_flag.push_str(gcc_dir);
        push_cfg_quoted(&mut cfg, b_flag.as_str());

        let mut l_flag = String::from_str_in("-L", alloc);
        l_flag.push_str(gcc_dir);
        push_cfg_quoted(&mut cfg, l_flag.as_str());
    }

    if let Some(lib_dir) = link.lib_dir {
        let mut b_flag = String::from_str_in("-B", alloc);
        b_flag.push_str(lib_dir);
        push_cfg_quoted(&mut cfg, b_flag.as_str());

        let mut l_flag = String::from_str_in("-L", alloc);
        l_flag.push_str(lib_dir);
        push_cfg_quoted(&mut cfg, l_flag.as_str());

        if link.embed_runtime_paths {
            let mut rpath_flag = String::from_str_in("-Wl,-rpath,", alloc);
            rpath_flag.push_str(lib_dir);
            push_cfg_quoted(&mut cfg, rpath_flag.as_str());

            for extra_rpath in link.rpaths {
                if *extra_rpath != lib_dir {
                    let mut extra_flag = String::from_str_in("-Wl,-rpath,", alloc);
                    extra_flag.push_str(extra_rpath);
                    push_cfg_quoted(&mut cfg, extra_flag.as_str());
                }
            }
            if let Some(dyn_linker) = link.dynamic_linker {
                let mut dyn_flag = String::from_str_in("-Wl,--dynamic-linker=", alloc);
                dyn_flag.push_str(dyn_linker);
                push_cfg_quoted(&mut cfg, dyn_flag.as_str());
            }
        }
        if link.gcc_lib_dir.is_none() {
            cfg.push_str("-rtlib=compiler-rt\n");
            cfg.push_str("--unwindlib=none\n");
        }
    }

    if let Some(ld_lld) = link.ld_lld {
        let mut ld_flag = String::from_str_in("-fuse-ld=", alloc);
        ld_flag.push_str(ld_lld);
        push_cfg_quoted(&mut cfg, ld_flag.as_str());
    }

    cfg.push_str("-Wno-unused-command-line-argument\n");
    cfg
}

/// Formats the base `CCC_OVERRIDE_OPTIONS` value for loading a staged Linux Clang config file
/// (`--config=<cfg_path>`) before per-invocation flags and rewriting any per-invocation
/// `-isysroot` to `--sysroot` (Rule 30: shared by native scripts and process trees).
pub fn linux_clang_override_options<'a>(cfg_path: &str, alloc: Alloc<'a>) -> AString<'a> {
    let mut override_val = String::from_str_in("#^--config=", alloc);
    override_val.push_str(cfg_path);
    override_val.push_str(" s/^-isysroot$/--sysroot/ s/^-isysroot(.+)/--sysroot=\\1/");
    override_val
}

/// What a native script's C environment is made from.
#[derive(Clone, Copy, Debug)]
pub struct CInputs<'c> {
    pub shelf: Shelf<'c>,
    /// Which sysroot model clang uses (`MacosSdk` vs `LinuxHost`).
    pub sysroot_kind: Sysroot,
    /// The macOS SDK folder (resolved once outside the sandbox), or a Linux host/pinned sysroot.
    pub sysroot: &'c str,
    /// Optional extra read-only Linux sysroot roots (`sdk_extra`, `sdk_lib`, `sdk_rpaths`,
    /// dynamic-linker parent dir) mounted read-only alongside `sysroot` under Landlock.
    pub sysroot_extra_reads: &'c [&'c str],
    /// Optional Linux Clang config file (`--config=<path>`) staged outside `OUT_DIR` and applied
    /// via `CCC_OVERRIDE_OPTIONS` when `sysroot_kind == Sysroot::LinuxHost`.
    pub linux_clang_cfg: Option<&'c str>,
    /// The script's `OUT_DIR` and package folder, as the process sees them.
    pub out_dir: &'c str,
    pub package: &'c str,
    /// What the script sees as its root: `package` (the served tree's real folder) is mapped to
    /// its `mount()`, the same path the script was told (D96).
    pub seen: SeenRoot<'c>,
    /// The deployment target the record is keyed by (macOS only).
    pub macos_min: &'c str,
}

/// The macOS deployment target every script is given (`MACOSX_DEPLOYMENT_TARGET`, crate::env
/// `env` for an `-apple-darwin` target) and every native C compile is made for: a constant, so
/// the keyed environment covers it. Without it `cc` asks `xcrun --show-sdk-version`, a deferred
/// tool in a wasm run, and compiles with an empty `-mmacosx-version-min=`.
pub const MACOS_MIN: &str = "11.0";

/// Step-A build-script determinism variables, sorted by name (Rule 25, Rule 30):
/// - `LANG=C` and `LC_ALL=C`: locale-independent collation, diagnostics, and tool output;
/// - `SOURCE_DATE_EPOCH=0`: deterministic clock for clang (`__DATE__`/`__TIME__`) and tools;
/// - `TZ=UTC0`: unambiguous POSIX UTC timezone (matches `blaze-spawn`'s fixed environment);
/// - `ZERO_AR_DATE=1`: zero timestamps in Apple `ar`/`ranlib` archives.
pub const DETERMINISTIC_SCRIPT_ENV: [(&str, &str); 5] = [
    ("LANG", "C"),
    ("LC_ALL", "C"),
    ("SOURCE_DATE_EPOCH", "0"),
    ("TZ", "UTC0"),
    ("ZERO_AR_DATE", "1"),
];

/// The variables a native script runs with so that `cc` and `bindgen` find only the pinned
/// toolchain and the granted headers, never by searching the machine's `PATH` (which is empty):
/// - On [`Sysroot::MacosSdk`]: `AR`, `BINDGEN_EXTRA_CLANG_ARGS`, `CC`, `CFLAGS`, `CXX`,
///   `CXXFLAGS`, `LIBCLANG_PATH`, `MACOSX_DEPLOYMENT_TARGET`, `SDKROOT` (so `cc` asks no `xcrun`),
///   plus [`DETERMINISTIC_SCRIPT_ENV`] (`LANG`, `LC_ALL`, `SOURCE_DATE_EPOCH`, `TZ`, `ZERO_AR_DATE`).
/// - On [`Sysroot::LinuxHost`] / [`Sysroot::Pinned`]: omits macOS-only `SDKROOT`,
///   `MACOSX_DEPLOYMENT_TARGET`, and `-isysroot`; sets `CCC_OVERRIDE_OPTIONS` when
///   `c.linux_clang_cfg` is provided so `CFLAGS`/`CXXFLAGS`/`LDFLAGS` stay free of host paths;
///   plus [`DETERMINISTIC_SCRIPT_ENV`].
/// The flags make the outputs the same bytes from any folder (rule 25): `OUT_DIR` and the
/// package are mapped, the debug folder is `.`; `-MD` leaves each object's header list beside
/// it ([`depfile_reads`]), which the runner reads into the read list and removes. Sorted by name.
pub fn c_env<'a>(c: &CInputs<'_>, alloc: Alloc<'a>) -> AVec<'a, (AString<'a>, AString<'a>)> {
    let text = |parts: &[&str]| {
        let mut out: AString<'a> = String::new_in(alloc);
        for part in parts {
            out.push_str(part);
        }
        out
    };
    let [clang, clangxx, ar] = c.shelf.programs(alloc);
    let resource_dir = c.shelf.resource_dir(alloc);
    let mut env: AVec<'a, (AString<'a>, AString<'a>)> = Vec::new_in(alloc);
    let mut put = |k: &str, v: AString<'a>| env.push((text(&[k]), v));
    match c.sysroot_kind {
        Sysroot::MacosSdk => {
            let flags = text(&[
                "-isysroot ",
                c.sysroot,
                " -ffile-prefix-map=",
                c.out_dir,
                "=/out -ffile-prefix-map=",
                c.package,
                "=",
                c.seen.mount(),
                " -fdebug-compilation-dir=. -MD -Wno-unused-command-line-argument",
            ]);
            put("AR", ar);
            // D112 N5: libclang in the script's process finds no builtin headers by itself.
            put("BINDGEN_EXTRA_CLANG_ARGS", text(&["-isysroot ", c.sysroot, " -resource-dir ", resource_dir.as_str()]));
            put("CC", clang);
            put("CFLAGS", flags.clone_in(alloc));
            put("CXX", clangxx);
            put("CXXFLAGS", flags);
            put("LIBCLANG_PATH", text(&[c.shelf.dir, "/lib"]));
            put("MACOSX_DEPLOYMENT_TARGET", text(&[c.macos_min]));
            put("SDKROOT", text(&[c.sysroot]));
        }
        Sysroot::LinuxHost | Sysroot::Pinned { .. } => {
            // Keep `CFLAGS`/`CXXFLAGS` 100% host-path-free on Linux: sysroot, `-resource-dir`,
            // `-ffile-prefix-map`, and split NixOS link flags live in `c.linux_clang_cfg` applied
            // via `CCC_OVERRIDE_OPTIONS` (Rule 25, Rule 30).
            let flags = text(&["-fdebug-compilation-dir=. -MD -Wno-unused-command-line-argument"]);
            let sysroot_prefix = linux_sysroot_prefix(c.sysroot);
            put("AR", ar);
            put("BINDGEN_EXTRA_CLANG_ARGS", text(&["--sysroot=", sysroot_prefix, " -resource-dir ", resource_dir.as_str()]));
            put("CC", clang);
            if let Some(cfg_path) = c.linux_clang_cfg {
                put("CCC_OVERRIDE_OPTIONS", linux_clang_override_options(cfg_path, alloc));
            }
            put("CFLAGS", flags.clone_in(alloc));
            put("CXX", clangxx);
            put("CXXFLAGS", flags);
            put("LIBCLANG_PATH", text(&[c.shelf.dir, "/lib"]));
        }
    }
    for (k, v) in DETERMINISTIC_SCRIPT_ENV {
        put(k, text(&[v]));
    }
    env.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    env
}

/// The files a Makefile-form dependency file (clang's `-MD`) names as read, in order, into
/// `out`: every word after the first `:`, line continuations joined, `\ ` an escaped space.
/// What it misses: module maps and the SDK's `.tbd` stubs a link reads, and anything libclang
/// read inside the script's own process (bindgen); those are covered by the SDK's version in
/// the key.
pub fn depfile_reads<'a>(text: &str, out: &mut AVec<'a, AString<'a>>, alloc: Alloc<'a>) {
    let Some(colon) = text.find(": ") else { return };
    let mut word: AString<'a> = String::new_in(alloc);
    let mut chars = text[colon + 1..].chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some('\n') => {}
                Some('\r') => {
                    chars.next_if_eq(&'\n');
                }
                Some(other) => word.push(other),
                None => {}
            },
            ' ' | '\t' | '\n' | '\r' => {
                if !word.is_empty() {
                    out.push(core::mem::replace(&mut word, String::new_in(alloc)));
                }
            }
            other => word.push(other),
        }
    }
    if !word.is_empty() {
        out.push(word);
    }
}

/// `text` with every occurrence of each `(real, shown)` pair's `real` written as `shown`, the
/// first pair that matches at a position taken: a native script prints its real `OUT_DIR` and
/// package folder, and its record holds the names every run of its key gives (rule 25), as the
/// compiler's `-ffile-prefix-map` does for the objects.
pub fn map_paths<'a>(text: &[u8], pairs: &[(&str, &str)], alloc: Alloc<'a>) -> AVec<'a, u8> {
    let mut out: AVec<'a, u8> = Vec::with_capacity_in(text.len(), alloc);
    let mut at = 0;
    'scan: while at < text.len() {
        for (real, shown) in pairs {
            if !real.is_empty() && text[at..].starts_with(real.as_bytes()) {
                out.extend_from_slice(shown.as_bytes());
                at += real.len();
                continue 'scan;
            }
        }
        out.push(text[at]);
        at += 1;
    }
    out
}

/// The domain of [`headers_digest`].
pub const HEADERS_DOMAIN: &str = "blaze v2 build-script headers read 1";

/// The digest of the sysroot headers a run read: each `(path under the sysroot, its bytes'
/// SHA-256)`, sorted and deduplicated here, so the order the compiles finished in is not in it.
pub fn headers_digest(reads: &mut [(&str, [u8; 32])]) -> ContentId {
    reads.sort_unstable_by(|a, b| a.0.cmp(b.0));
    let mut hasher = Hasher::new(HEADERS_DOMAIN);
    let mut last: Option<&str> = None;
    for (path, digest) in reads.iter() {
        if last == Some(*path) {
            continue;
        }
        last = Some(path);
        hasher.part(path.as_bytes()).part(digest);
    }
    hasher.finish()
}

/// What a command asked for, as the run's placement sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Check,
    Build,
    Run,
}

/// The scripts of the toolchain class whose output is a program they start (sha3-asm 0.1.9's
/// build.rs runs `perl` and `patch`): native in every mode, by name, since their closure does
/// not say so. Sorted; from tempo's census (D69). libproc, librocksdb-sys and reth-mdbx-sys
/// were here for bindgen: their closures hold [`crate::native::NO_WASM_CLASS`], which places
/// them native in every mode. libusb1-sys is not here (N7): as wasm its build.rs asks no
/// `sw_vers`, pkg-config is answered from the pins, and its cc compile defers, so check gives
/// its outputs (census 2, 19:29); build and run place it native for that compile, where the
/// fact shim answers `sw_vers`.
pub const NATIVE_EVERY_MODE: [&str; 1] = ["sha3-asm"];

/// Execution policy for build-script placement:
/// - `Hybrid`: D69 default (pure scripts on Wasm for `check`, native for `build`/`run` and
///   `NO_WASM_CLASS`/`NATIVE_EVERY_MODE`).
/// - `NativeOnly`: D175 zero-Wasm long-term path — every build script runs natively under
///   `bstd::procs::hermetic` (macOS Seatbelt / Linux Landlock + seccomp), eliminating
///   `wasm32-wasip1` and `-Zbuild-std` completely.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ComptimePolicy {
    Hybrid,
    NativeOnly,
}

/// Where a script runs in `mode` under `policy`: every build script runs natively
/// (`Runner::Native`) under `bstd::procs::hermetic`.
pub fn placement_with_policy(
    closure: crate::native::Closure,
    mode: Mode,
    package: &str,
    _script: blaze_unit_graph::UnitId,
    _policy: ComptimePolicy,
) -> Runner {
    placement(closure, mode, package)
}

/// Where a script runs in `mode`: every build script runs natively (`Runner::Native`).
pub fn placement(closure: crate::native::Closure, _mode: Mode, _package: &str) -> Runner {
    closure.runner
}
