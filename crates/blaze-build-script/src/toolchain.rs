//! D69: the pinned C toolchain native build scripts run with, the C headers they compile
//! against, the environment that makes the `cc` and `bindgen` crates find only those, the
//! headers a compile read (from clang's `-MD` files), and where a script runs in each mode.
//!
//! The pin's one home is `tools/pins/clang.json`, beside llvm.json (read by blaze-pins): per host target
//! the LLVM project's release archive (23.1.4, the LLVM the pinned nightly reports), its size
//! and SHA-256. The archive is fetched once to `<home>/.blaze/toolchain/clang/` (by
//! blaze-proc-macro's `clang_shelf` example: blaze-http, the digest checked before anything is
//! unpacked) and the part a script needs is unpacked into the folder named by that digest.
//! Sans-IO: text in, text and lists out.
#![blaze::sans_io]

use blaze_expand::seen::SeenRoot;
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;

use crate::guarded::{GuardedString, GuardedVec};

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

/// The specific reason a pin field could not be used.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PinWhy {
    Shape,
    Duplicate { at: usize },
    Json(blaze_json::Error),
    Digest(blaze_hex::DecodeError),
    SizeOverflow,
}

impl PinWhy {
    fn size(error: core::num::ParseIntError) -> Self {
        if error.kind() == &core::num::IntErrorKind::PosOverflow {
            Self::SizeOverflow
        } else {
            Self::Shape
        }
    }
}

impl core::fmt::Display for PinWhy {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Shape => f.write_str("missing or invalid value"),
            Self::Duplicate { at } => write!(f, "duplicate field at byte {at}"),
            Self::Json(error) => write!(f, "{error}"),
            Self::Digest(error) => write!(f, "{error}"),
            Self::SizeOverflow => f.write_str("size exceeds u64"),
        }
    }
}

/// A pin table that does not say what is asked of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PinError<'t> {
    /// No row for the target.
    NoRow { target: &'t str },
    /// The row is there but `field` is missing or not of its form.
    Malformed { target: &'t str, field: &'static str, why: PinWhy },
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
            PinError::Malformed { target, field, why } => write!(f, "{CLANG_PATH}: {target} field {field}: {why} (D69)"),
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

/// One direct field of a pin table. Scan through EOF so a duplicate or a
/// malformed suffix cannot turn an incomplete lookup into a grant. Key and
/// scalar strings must be borrowable verbatim (no JSON escapes).
fn pin_field<'t>(text: &'t str, key: &str, from: usize) -> Result<Option<(&'t str, usize)>, PinWhy> {
    use blaze_json::{Event, Limits, Reader};

    // The reader's inline stack holds 1024 levels. Pin tables use fewer than ten.
    let scratch = blaze_own::Inline::<0>::new();
    let limits = Limits { most_depth: 64, ..Limits::SHIPPED };
    let mut reader = Reader::new_in(text.as_bytes(), limits, &scratch).map_err(PinWhy::Json)?;
    let mut found = None;
    while let Some(item) = reader.next().map_err(PinWhy::Json)? {
        if let Event::Key(field) = item.event {
            if reader.depth() != 1 || field.as_plain().ok_or(PinWhy::Shape)? != key || item.at < from {
                continue;
            }
            if found.is_some() {
                return Err(PinWhy::Duplicate { at: item.at });
            }
            let value = reader.next().map_err(PinWhy::Json)?.ok_or(PinWhy::Shape)?;
            let start = value.at;
            let end = match value.event {
                Event::StartMap => loop {
                    let next = reader.next().map_err(PinWhy::Json)?.ok_or(PinWhy::Shape)?;
                    if reader.depth() == 1 {
                        break next.at + 1;
                    }
                },
                Event::Text(s) => start + s.as_plain().ok_or(PinWhy::Shape)?.len() + 2,
                Event::Int(_) if text.as_bytes().get(start).is_some_and(u8::is_ascii_digit) => {
                    start + text.get(start..).ok_or(PinWhy::Shape)?.bytes().take_while(u8::is_ascii_digit).count()
                }
                Event::Null => start + 4,
                Event::Int(_) | Event::Bool(_) | Event::Float(_) | Event::StartList | Event::EndList | Event::EndMap | Event::Key(_) => return Err(PinWhy::Shape),
            };
            found = Some((text.get(start..end).ok_or(PinWhy::Shape)?, start));
        }
    }
    Ok(found)
}

pub(crate) fn object<'t>(text: &'t str, key: &str, from: usize) -> Option<(&'t str, usize)> {
    match pin_object(text, key, from) {
        Ok(value) => value,
        Err(_) => None,
    }
}

fn pin_object<'t>(text: &'t str, key: &str, from: usize) -> Result<Option<(&'t str, usize)>, PinWhy> {
    match pin_field(text, key, from)? {
        Some((body, at)) if body.starts_with('{') => Ok(Some((body, at))),
        Some(_) => Err(PinWhy::Shape),
        None => Ok(None),
    }
}

/// Optional grants must distinguish an absent field from a malformed field.
pub(crate) fn optional_string<'t>(body: &'t str, key: &str) -> Result<Option<&'t str>, PinWhy> {
    pin_field(body, key, 0)?.map(|(raw, _)| raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')).ok_or(PinWhy::Shape)).transpose()
}

/// Required plain string. Callers report the missing or malformed field.
pub(crate) fn scalar<'t>(body: &'t str, key: &str) -> Option<&'t str> {
    match optional_string(body, key) {
        Ok(value) => value,
        Err(_) => None,
    }
}

/// `target`'s pinned archive in the table `text` ([`blaze_pins::CLANG_JSON`]).
pub fn clang_pin<'t>(text: &'t str, target: &'t str) -> Result<ClangPin<'t>, PinError<'t>> {
    let invalid = |field, why| PinError::Malformed { target, field, why };
    let malformed = |field| invalid(field, PinWhy::Shape);
    let release = optional_string(text, "release").map_err(|why| invalid("release", why))?.ok_or(malformed("release"))?;
    let (targets, _) = pin_object(text, "targets", 0).map_err(|why| invalid("targets", why))?.ok_or(PinError::NoRow { target })?;
    let (row, _) = pin_object(targets, target, 0).map_err(|why| invalid("targets", why))?.ok_or(PinError::NoRow { target })?;
    let name = optional_string(row, "name").map_err(|why| invalid("name", why))?.ok_or(malformed("name"))?;
    if matches!(name, "" | "." | "..") || name.contains(['/', '\\', ':']) || name.chars().any(char::is_control) {
        return Err(malformed("name"));
    }
    let (size, _) = pin_field(row, "size", 0).map_err(|why| invalid("size", why))?.ok_or(malformed("size"))?;
    let size = size.parse::<u64>().map_err(|error| invalid("size", PinWhy::size(error)))?;
    if size == 0 {
        return Err(malformed("size"));
    }
    let hex = optional_string(row, "sha256").map_err(|why| invalid("sha256", why))?.ok_or(malformed("sha256"))?;
    let sha256 = blaze_hex::decode_array::<32>(hex.as_bytes()).map_err(|error| invalid("sha256", PinWhy::Digest(error)))?;
    if !release.starts_with("https://") {
        return Err(malformed("release"));
    }
    Ok(ClangPin { target, release, name, size, sha256 })
}

/// The Linux host sysroot root directory when `tools/pins/clang.json` specifies `"linux-host"`.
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
    for_each_flag_dir(flags, ["-isystem", "-idirafter"], |dir| {
        if let Some(root) = dir.strip_suffix("/include").filter(|root| root.starts_with('/')) {
            each(root);
        }
    });
}

/// Yields each candidate Linux libc library/CRT directory named by `-B` or `-L` flags in `flags`
/// (e.g. a Nix wrapper's `nix-support/libc-crt1-cflags`, `nix-support/libc-ldflags`, or
/// `NIX_LDFLAGS`).
///
/// Recognizes separated (`-L /nix/store/.../lib`, `-B "/nix/store/.../lib/"`) and joined
/// (`-B/nix/store/.../lib/`, `-L/nix/store/.../lib`) forms. Yields normalized absolute paths with
/// trailing slashes removed. Sans-IO: callers check for link artifacts such as `crt1.o`/`libc.so`.
pub fn for_each_nix_lib_candidate<'a>(flags: &'a str, each: impl FnMut(&'a str)) {
    for_each_flag_dir(flags, ["-B", "-L"], each);
}

fn for_each_flag_dir<'a>(flags: &'a str, names: [&str; 2], mut each: impl FnMut(&'a str)) {
    let mut expect_dir = false;
    for_each_shell_token(flags, |token| {
        let Some(token) = token else {
            expect_dir = false;
            return;
        };
        let raw = if expect_dir {
            expect_dir = false;
            token
        } else if names.contains(&token) {
            expect_dir = true;
            return;
        } else if let Some(dir) = names.iter().find_map(|name| token.strip_prefix(*name)) {
            unquote(dir)
        } else {
            return;
        };
        let dir = raw.trim_end_matches('/');
        if dir.starts_with('/') && dir.len() > 1 {
            each(dir);
        }
    });
}

fn unquote(word: &str) -> &str {
    word.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        .or_else(|| word.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
        .unwrap_or(word)
}

/// Borrow whole Nix words, including joined quoted paths. An unterminated
/// quote or escape requiring a rewritten token cannot yield a partial path.
/// Report that word as None so it still consumes a pending option's value.
fn for_each_shell_token<'a>(flags: &'a str, mut each: impl FnMut(Option<&'a str>)) {
    let mut start = 0;
    let mut quote = None;
    let mut borrowed = true;
    let mut chars = flags.char_indices();
    while let Some((at, ch)) = chars.next() {
        if quote == Some(ch) {
            quote = None;
        } else if ch == '\\' && quote != Some('\'') {
            borrowed = false;
            if chars.next().is_none() {
                break;
            }
        } else if quote.is_none() {
            if matches!(ch, '"' | '\'') {
                quote = Some(ch);
            } else if ch.is_ascii_whitespace() {
                if start < at {
                    each(if borrowed { flags.get(start..at).map(unquote) } else { None });
                }
                start = at + 1;
                borrowed = true;
            }
        }
    }
    if start < flags.len() {
        each(if borrowed && quote.is_none() { flags.get(start..).map(unquote) } else { None });
    }
}

/// Extracts the first absolute ELF dynamic-linker path named in `flags` (e.g. Nix wrapper's
/// `nix-support/libc-ldflags` or `NIX_LDFLAGS`): recognizes `-dynamic-linker <p>`,
/// `--dynamic-linker <p>`, `-dynamic-linker=<p>`, `--dynamic-linker=<p>`, and `-Wl,...` forms.
/// Sans-IO.
pub fn nix_dynamic_linker_in_flags(flags: &str) -> Option<&str> {
    fn take_abs<'a>(found: &mut Option<&'a str>, raw: &'a str) {
        let raw = unquote(raw);
        if found.is_none() && raw.starts_with('/') && raw.len() > 1 {
            *found = Some(raw);
        }
    }
    let mut found: Option<&str> = None;
    let mut expect_path = false;
    for_each_shell_token(flags, |token| {
        let Some(token) = token else {
            expect_path = false;
            return;
        };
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
        for piece in unquote(raw).split(':') {
            let trimmed = piece.trim_end_matches('/');
            if trimmed.starts_with('/') && trimmed.len() > 1 {
                each(trimmed);
            }
        }
    };
    for_each_shell_token(flags, |token| {
        let Some(token) = token else {
            expect_dir = false;
            return;
        };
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
            .or_else(|| token.strip_prefix("-R").filter(|d| unquote(d).starts_with('/')))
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
                    .or_else(|| part.strip_prefix("-R").filter(|d| unquote(d).starts_with('/')))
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
    let invalid = |why| PinError::Malformed { target, field: "sysroots", why };
    let (rows, _) = pin_object(text, "sysroots", 0).map_err(invalid)?.ok_or(PinError::NoSysroot { target })?;
    let malformed = invalid(PinWhy::Shape);
    match pin_field(rows, target, 0).map_err(invalid)? {
        None | Some(("null", _)) => Err(PinError::NoSysroot { target }),
        Some(("\"macos-sdk\"", _)) => Ok(Sysroot::MacosSdk),
        Some(("\"linux-host\"", _)) => Ok(Sysroot::LinuxHost),
        Some((raw, _)) => {
            let hex = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')).ok_or(malformed)?;
            let sha256 = blaze_hex::decode_array::<32>(hex.as_bytes()).map_err(|error| invalid(PinWhy::Digest(error)))?;
            Ok(Sysroot::Pinned { sha256 })
        }
    }
}

/// Environment variable prefix for explicit pinned cross-sysroot overrides:
/// `BLAZE_SYSROOT_<UPPER_TRIPLE>` (with `-` replaced by `_`).
pub const PINNED_SYSROOT_ENV_PREFIX: &str = "BLAZE_SYSROOT_";

/// Default home-relative folder holding installed pinned cross-sysroots (`~/.blaze/sysroots/<triple>`).
pub const PINNED_SYSROOT_HOME_SUBDIR: &str = ".blaze/sysroots";

/// One target's cross-compilation sysroot schema entry in `tools/pins/clang.json` (`"cross_sysroots"`).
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
    let invalid = |field, why| PinError::Malformed { target, field, why };
    let malformed = |field| invalid(field, PinWhy::Shape);
    let (rows, _) = pin_object(text, "cross_sysroots", 0).map_err(|why| invalid("cross_sysroots", why))?.ok_or(PinError::NoSysroot { target })?;
    let (row, _) = pin_object(rows, target, 0).map_err(|why| invalid("cross_sysroots", why))?.ok_or(PinError::NoSysroot { target })?;
    let env_var = optional_string(row, "env_var").map_err(|why| invalid("env_var", why))?.ok_or(malformed("env_var"))?;
    let rel_dir = optional_string(row, "rel_dir").map_err(|why| invalid("rel_dir", why))?.ok_or(malformed("rel_dir"))?;
    let format = optional_string(row, "format").map_err(|why| invalid("format", why))?.ok_or(malformed("format"))?;
    let marker = optional_string(row, "marker").map_err(|why| invalid("marker", why))?.ok_or(malformed("marker"))?;
    if !env_var.chars().eq(pinned_sysroot_env_chars(target)) {
        return Err(malformed("env_var"));
    }
    if !crate::outputs::valid_output_name(rel_dir) || target.contains(['/', ':']) || rel_dir.strip_prefix(".blaze/sysroots/") != Some(target) {
        return Err(malformed("rel_dir"));
    }
    if !crate::outputs::valid_output_name(marker) || marker.contains(':') || marker.chars().any(char::is_control) {
        return Err(malformed("marker"));
    }
    let raw = |field| pin_field(row, field, 0).map(|value| value.map(|(text, _)| text)).map_err(|why| invalid(field, why));
    let string = |field| match raw(field)? {
        None | Some("null") => Ok(None),
        Some(value) => value.strip_prefix('"').and_then(|s| s.strip_suffix('"')).map(Some).ok_or(malformed(field)),
    };
    let url = match string("url")? {
        None => None,
        Some(u) if u.starts_with("https://") => Some(u),
        Some(_) => return Err(malformed("url")),
    };
    let size = match raw("size")? {
        None | Some("null") => None,
        Some(s) => Some(s.parse::<u64>().map_err(|error| invalid("size", PinWhy::size(error)))?),
    };
    let sha256 = match string("sha256")? {
        None => None,
        Some(hex) => Some(
            blaze_hex::decode_array::<32>(hex.as_bytes())
                .map_err(|error| invalid("sha256", PinWhy::Digest(error)))?,
        ),
    };
    if url.is_some() != size.is_some() || size == Some(0) {
        return Err(malformed("size"));
    }
    if url.is_some() && sha256.is_none() {
        return Err(malformed("sha256"));
    }
    Ok(CrossSysrootPin { target, env_var, rel_dir, format, marker, url, size, sha256 })
}

/// Computes the canonical environment variable name `BLAZE_SYSROOT_<TRIPLE>` for `target`
/// (ASCII upper-cased with `-` mapped to `_`). Sans-IO.
pub fn pinned_sysroot_env_var<'a>(target: &str) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::with_capacity(
        PINNED_SYSROOT_ENV_PREFIX.len().saturating_add(target.len()),
    );
    out.extend(pinned_sysroot_env_chars(target));
    out
}

fn pinned_sysroot_env_chars(target: &str) -> impl Iterator<Item = char> + '_ {
    PINNED_SYSROOT_ENV_PREFIX.chars().chain(target.chars().map(|ch| if ch == '-' { '_' } else { ch.to_ascii_uppercase() }))
}

/// Computes the default pinned sysroot path `<home>/.blaze/sysroots/<target>`. Sans-IO.
pub fn default_pinned_sysroot_dir<'a>(home: &str, target: &str, alloc: Alloc<'a>) -> GuardedString<'a> {
    let base = home.trim_end_matches('/');
    let mut out = GuardedString::with_capacity_in(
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
    /// No valid location for the requested target.
    NoLocation { target: &'a str },
    /// The resolved sysroot path does not exist or lacks its expected marker.
    Missing { target: &'a str, path: &'a str, source: PinnedSysrootSource },
    /// The sysroot exists at `path`, but its computed SHA-256 differs from the pinned digest.
    DigestMismatch { target: &'a str, path: &'a str, want: [u8; 32], got: [u8; 32] },
    /// `tools/pins/clang.json` has no pinned SHA-256 digest yet for `target`.
    Unpinned { target: &'a str },
}

impl PinnedSysrootError<'_> {
    /// Formats an exact, actionable error message naming the missing/mismatched sysroot,
    /// `BLAZE_SYSROOT_<TRIPLE>`, and `~/.blaze/sysroots/<triple>` without `core::fmt` (Rule 3, Rule 19).
    pub fn format_message<'a>(&self) -> GuardedString<'a> using alloc: Alloc<'a> {
        let mut out = GuardedString::new();
        match *self {
            PinnedSysrootError::NoLocation { target } => {
                out.push_str("missing pinned sysroot for `");
                out.push_str(target);
                out.push_str("`: check the target, `");
                out.extend(pinned_sysroot_env_chars(target));
                out.push_str("` and `HOME`. Install the verified sysroot at `~/.blaze/sysroots/");
                out.push_str(target);
                out.push_str("` or set `");
                out.extend(pinned_sysroot_env_chars(target));
                out.push_str("` (");
                out.push_str(CLANG_PATH);
                out.push(')');
            }
            PinnedSysrootError::Missing { target, path, source } => {
                out.push_str("missing pinned sysroot for `");
                out.push_str(target);
                out.push_str("` at `");
                out.push_str(path);
                out.push_str("` (");
                out.push_str(source.as_str());
                out.push_str("): install the verified sysroot at `~/.blaze/sysroots/");
                out.push_str(target);
                out.push_str("` or set `");
                out.extend(pinned_sysroot_env_chars(target));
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
                out.push_str("no pinned sysroot SHA-256 in ");
                out.push_str(CLANG_PATH);
                out.push_str(" for `");
                out.push_str(target);
                out.push_str("`: pin its `sha256` under `cross_sysroots` and install the sysroot at `~/.blaze/sysroots/");
                out.push_str(target);
                out.push_str("` (or point `");
                out.extend(pinned_sysroot_env_chars(target));
                out.push_str("` at it)");
            }
        }
        out
    }
}

/// Resolves the candidate path for a [`Sysroot::Pinned`] target without performing IO:
/// prefers a non-empty `env_override` (`BLAZE_SYSROOT_<TRIPLE>`), otherwise
/// `<home>/.blaze/sysroots/<target>`. Refuses loudly with [`PinnedSysrootError::NoLocation`] when
/// neither is provided or the target or selected path is invalid.
pub fn resolve_pinned_sysroot_path<'t, 'a>(
    target: &'t str,
    env_override: Option<&str>,
    home: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<(GuardedString<'a>, PinnedSysrootSource), PinnedSysrootError<'t>> {
    if !crate::outputs::valid_output_name(target) || target.contains(['/', ':']) || target.chars().any(char::is_control) {
        return Err(PinnedSysrootError::NoLocation { target });
    }
    if let Some(dir) = env_override {
        let trimmed = dir.trim_end_matches('/');
        if !dir.is_empty() {
            if !trimmed.strip_prefix('/').is_some_and(crate::outputs::valid_output_name) {
                return Err(PinnedSysrootError::NoLocation { target });
            }
            return Ok((GuardedString::from_str_in(trimmed, alloc), PinnedSysrootSource::EnvVar));
        }
    }
    let Some(home) = home else {
        return Err(PinnedSysrootError::NoLocation { target });
    };
    let trimmed_home = home.trim_end_matches('/');
    if !trimmed_home.strip_prefix('/').is_some_and(crate::outputs::valid_output_name) {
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
    if !path.trim_end_matches('/').strip_prefix('/').is_some_and(crate::outputs::valid_output_name)
        || !crate::outputs::valid_output_name(target) || target.contains(['/', ':']) || target.chars().any(char::is_control)
    {
        return Err(PinnedSysrootError::NoLocation { target });
    }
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
) -> GuardedString<'a> {
    with alloc = alloc { pinned_cross_clang_cfg(verified, shown, shelf) }
}

fn pinned_cross_clang_cfg<'a>(
    verified: &VerifiedPinnedSysroot<'_>,
    shown: &[(&str, &str)],
    shelf: Shelf<'_>,
) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut cfg = GuardedString::new();

    push_cfg_quoted(&mut cfg, &["--target=", verified.target()]);

    if verified.target().contains("-apple-darwin") {
        push_cfg_quoted(&mut cfg, &["-mmacosx-version-min=", DARWIN_CROSS_MIN]);
    }

    cfg.push_str("-resource-dir\n");
    push_cfg_quoted(&mut cfg, &[shelf.dir, "/lib/clang/", shelf.clang_major]);

    push_cfg_quoted(&mut cfg, &["--sysroot=", linux_sysroot_prefix(verified.path())]);

    if verified.target().contains("-linux-") {
        cfg.push_str("-idirafter\n");
        push_cfg_quoted(&mut cfg, &[verified.path().trim_end_matches('/'), "/include"]);
    }

    for (guest, host) in shown.iter() {
        push_cfg_quoted(&mut cfg, &["-ffile-prefix-map=", host, "=", guest]);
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
    /// The programs a native script may start: `clang` (also as `clang++`) and `llvm-ar`.
    pub fn programs<'a>(&self, alloc: Alloc<'a>) -> [GuardedString<'a>; 3] {
        ["bin/clang", "bin/clang++", "bin/llvm-ar"].map(|program| with alloc = alloc { join_output(&[self.dir, "/", program]) })
    }
    /// clang's resource dir (builtin headers such as `stdarg.h`): `<dir>/lib/clang/<major>`,
    /// what the shelf's `clang -print-resource-dir` prints. The shelf's clang binary finds it
    /// itself; libclang loaded in a script's process (bindgen) does not, so it is named.
    pub fn resource_dir<'a>(&self, alloc: Alloc<'a>) -> GuardedString<'a> {
        with alloc = alloc { join_output(&[self.dir, "/lib/clang/", self.clang_major]) }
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
fn push_cfg_quoted(out: &mut GuardedString<'_>, parts: &[&str]) {
    out.push('"');
    for ch in parts.iter().flat_map(|part| part.chars()) {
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
) -> GuardedString<'a> {
    with alloc = alloc { linux_clang_cfg(sdk, link, shown, shelf) }
}

fn linux_clang_cfg<'a>(
    sdk: &str,
    link: LinuxClangLink<'_>,
    shown: &[(&str, &str)],
    shelf: Shelf<'_>,
) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut cfg = GuardedString::new();

    cfg.push_str("-resource-dir\n");
    push_cfg_quoted(&mut cfg, &[shelf.dir, "/lib/clang/", shelf.clang_major]);

    push_cfg_quoted(&mut cfg, &["--sysroot=", linux_sysroot_prefix(sdk)]);

    for (guest, host) in shown.iter() {
        push_cfg_quoted(&mut cfg, &["-ffile-prefix-map=", host, "=", guest]);
    }

    if let Some(gcc_dir) = link.gcc_lib_dir {
        push_cfg_quoted(&mut cfg, &["--gcc-install-dir=", gcc_dir]);
        push_cfg_quoted(&mut cfg, &["-B", gcc_dir]);
        push_cfg_quoted(&mut cfg, &["-L", gcc_dir]);
    }

    if let Some(lib_dir) = link.lib_dir {
        push_cfg_quoted(&mut cfg, &["-B", lib_dir]);
        push_cfg_quoted(&mut cfg, &["-L", lib_dir]);

        if link.embed_runtime_paths {
            push_cfg_quoted(&mut cfg, &["-Wl,-rpath,", lib_dir]);

            for extra_rpath in link.rpaths {
                if *extra_rpath != lib_dir {
                    push_cfg_quoted(&mut cfg, &["-Wl,-rpath,", extra_rpath]);
                }
            }
            if let Some(dyn_linker) = link.dynamic_linker {
                push_cfg_quoted(&mut cfg, &["-Wl,--dynamic-linker=", dyn_linker]);
            }
        }
        if link.gcc_lib_dir.is_none() {
            cfg.push_str("-rtlib=compiler-rt\n");
            cfg.push_str("--unwindlib=none\n");
        }
    }

    if let Some(ld_lld) = link.ld_lld {
        push_cfg_quoted(&mut cfg, &["-fuse-ld=", ld_lld]);
    }

    cfg.push_str("-Wno-unused-command-line-argument\n");
    cfg
}

/// Formats the base `CCC_OVERRIDE_OPTIONS` value for loading a staged Linux Clang config file
/// (`--config=<cfg_path>`) before per-invocation flags and rewriting any per-invocation
/// `-isysroot` to `--sysroot` (Rule 30: shared by native scripts and process trees).
pub fn linux_clang_override_options<'a>(cfg_path: &str, alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut override_val = GuardedString::from_str_in("#^--config=", alloc);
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
pub fn c_env<'a>(c: &CInputs<'_>, alloc: Alloc<'a>) -> GuardedVec<'a, (GuardedString<'a>, GuardedString<'a>)> {
    let text = |parts: &[&str]| with alloc = alloc { join_output(parts) };
    // bindgen reads shlex words. cc reads them only with CC_SHELL_ESCAPED_FLAGS.
    // Leave ordinary paths verbatim, including for consumers of the raw env.
    let word = |path: &str| {
        let mut out = GuardedString::new_in(alloc);
        if !path.is_empty() && path.bytes().all(|b| b.is_ascii_alphanumeric() || b"_./-+:".contains(&b)) {
            out.push_str(path);
        } else {
            out.push('\'');
            for ch in path.chars() {
                if ch == '\'' {
                    out.push_str("'\\''");
                } else {
                    out.push(ch);
                }
            }
            out.push('\'');
        }
        out
    };
    let mut env = GuardedVec::new_in(alloc);
    let mut put = |k: &str, v: GuardedString<'a>| env.push((text(&[k]), v));
    if !c.shelf.dir.is_empty() {
        let [clang, clangxx, ar] = c.shelf.programs(alloc);
        let resource = word(c.shelf.resource_dir(alloc).as_str());
        match c.sysroot_kind {
            Sysroot::MacosSdk => {
                let sdk = word(c.sysroot);
                let out_dir = word(c.out_dir);
                let package = word(c.package);
                let mount = word(c.seen.mount());
                if sdk.as_str() != c.sysroot || out_dir.as_str() != c.out_dir || package.as_str() != c.package || mount.as_str() != c.seen.mount() {
                    put("CC_SHELL_ESCAPED_FLAGS", text(&["1"]));
                }
                let flags = text(&[
                    "-isysroot ",
                    sdk.as_str(),
                    " -ffile-prefix-map=",
                    out_dir.as_str(),
                    "=/out -ffile-prefix-map=",
                    package.as_str(),
                    "=",
                    mount.as_str(),
                    " -fdebug-compilation-dir=. -MD -Wno-unused-command-line-argument",
                ]);
                put("AR", ar);
                // D112 N5: libclang in the script's process finds no builtin headers by itself.
                put("BINDGEN_EXTRA_CLANG_ARGS", text(&["-isysroot ", sdk.as_str(), " -resource-dir ", resource.as_str()]));
                put("CC", clang);
                put("CFLAGS", flags.clone());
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
                let sysroot_prefix = word(linux_sysroot_prefix(c.sysroot));
                put("AR", ar);
                put("BINDGEN_EXTRA_CLANG_ARGS", text(&["--sysroot=", sysroot_prefix.as_str(), " -resource-dir ", resource.as_str()]));
                put("CC", clang);
                if let Some(cfg_path) = c.linux_clang_cfg {
                    put("CCC_OVERRIDE_OPTIONS", linux_clang_override_options(cfg_path, alloc));
                }
                put("CFLAGS", flags.clone());
                put("CXX", clangxx);
                put("CXXFLAGS", flags);
                put("LIBCLANG_PATH", text(&[c.shelf.dir, "/lib"]));
            }
        }
    } else if matches!(c.sysroot_kind, Sysroot::MacosSdk) {
        put("MACOSX_DEPLOYMENT_TARGET", text(&[c.macos_min]));
        if !c.sysroot.is_empty() {
            put("SDKROOT", text(&[c.sysroot]));
        }
    }
    for (k, v) in DETERMINISTIC_SCRIPT_ENV {
        put(k, text(&[v]));
    }
    env.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    env
}

// Assemble strings directly in the representation the public toolchain APIs return.
fn join_output<'a>(parts: &[&str]) -> GuardedString<'a> using alloc: Alloc<'a> {
    let capacity = parts.iter().fold(0usize, |size, part| size.saturating_add(part.len()));
    let mut out = GuardedString::with_capacity(capacity);
    for part in parts {
        out.push_str(part);
    }
    out
}

/// The files a Makefile-form dependency file (clang's `-MD`) names as read, in order, into
/// `out`: every word after the first `:`, line continuations joined, `\ ` an escaped space.
/// What it misses: module maps and the SDK's `.tbd` stubs a link reads, and anything libclang
/// read inside the script's own process (bindgen); those are covered by the SDK's version in
/// the key.
/// Skip invalid guest paths individually and leave prior reads intact.
pub fn depfile_reads<'a>(text: &str, out: &mut GuardedVec<'a, GuardedString<'a>>, alloc: Alloc<'a>) {
    let Some(deps) = text.match_indices(':').find_map(|(at, _)| {
        text.get(at + 1..).filter(|rest| rest.as_bytes().first().is_some_and(u8::is_ascii_whitespace))
    }) else { return };
    let mut word = GuardedString::new_in(alloc);
    with alloc = alloc {
        let mut chars = deps.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '$' if chars.next_if_eq(&'$').is_some() => word.push('$'),
                '\\' => match chars.peek().copied() {
                    Some('\n' | '\r') => {
                        chars.next();
                        chars.next_if_eq(&'\n');
                        if !word.is_empty() {
                            if crate::instr::valid_guest_path(word.as_str()) {
                                out.push(word);
                            }
                            word = GuardedString::new();
                        }
                    }
                    Some(other @ (' ' | '\t' | '#' | ':')) => {
                        chars.next();
                        word.push(other);
                    }
                    Some(_) | None => word.push('\\'),
                },
                ' ' | '\t' | '\n' | '\r' => {
                    if !word.is_empty() {
                        if crate::instr::valid_guest_path(word.as_str()) {
                            out.push(word);
                        }
                        word = GuardedString::new();
                    }
                }
                other => word.push(other),
            }
        }
    }
    if crate::instr::valid_guest_path(word.as_str()) {
        out.push(word);
    }
}

/// `text` with every occurrence of each `(real, shown)` pair's `real` written as `shown`, the
/// first pair that matches at a position taken: a native script prints its real `OUT_DIR` and
/// package folder, and its record holds the names every run of its key gives (rule 25), as the
/// compiler's `-ffile-prefix-map` does for the objects.
pub fn map_paths<'a>(text: &[u8], pairs: &[(&str, &str)], alloc: Alloc<'a>) -> GuardedVec<'a, u8> {
    let mut out = GuardedVec::with_capacity_in(text.len(), alloc);
    let mut remaining = text;
    'scan: while let Some((&byte, tail)) = remaining.split_first() {
        for (real, shown) in pairs {
            if !real.is_empty() {
                if let Some(rest) = remaining.strip_prefix(real.as_bytes()) {
                    out.extend_from_slice(shown.as_bytes());
                    remaining = rest;
                    continue 'scan;
                }
            }
        }
        out.push(byte);
        remaining = tail;
    }
    out
}

/// The domain of [`headers_digest`].
pub const HEADERS_DOMAIN: &str = "blaze v2 build-script headers read 1";

/// The digest of the sysroot headers a run read: each `(path under the sysroot, its bytes'
/// SHA-256)`, sorted and deduplicated here, so the order the compiles finished in is not in it.
pub fn headers_digest(reads: &mut [(&str, [u8; 32])]) -> ContentId {
    reads.sort_unstable();
    let mut hasher = Hasher::new(HEADERS_DOMAIN);
    let mut last = None;
    for (path, digest) in reads.iter() {
        if last == Some((*path, digest)) {
            continue;
        }
        last = Some((*path, digest));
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
