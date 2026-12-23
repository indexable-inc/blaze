//! Single canonical home for every Blaze checkout-state and home-shelf path under `.blaze/`.
//!
//! Built on [`ConstPath`]: a compile-time validated, zero-dependency, zero-`unsafe` relative path
//! with `const fn join`, `const fn parent`, `const fn file_name`, and `const fn as_str`.
//! The root segment `".blaze"` appears **once** in the entire repository (`ROOT_PATH`); every
//! checkout and home shelf path is constructed from it via `const fn join` (`compiler/tools/dev/homes.txt`,
//! rule 30 `one-concept-one-home`, rule 73 `type-then-lint-then-rule`).

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

use core::fmt;

/// Maximum byte length of a compile-time [`ConstPath`]. Nonempty components
/// separated by one slash bound the depth to 48 without a second counter.
pub const MAX_LEN: usize = 96;

/// Compile-time validated relative path (POSIX `/` separators, no leading `/`, no trailing `/`,
/// no empty `//` segments, no `.` or `..` traversal, no control characters,
/// colons or Windows trailing-dot/space aliases).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConstPath {
    buf: [u8; MAX_LEN],
    len: usize,
}

impl ConstPath {
    /// Constructs a validated single-segment or multi-segment relative [`ConstPath`] at compile time.
    ///
    /// Panics at compile time if `raw` is empty, exceeds [`MAX_LEN`], starts/ends with `/`,
    /// contains `//`, a control character, `\`, `:`, or a segment ending in a dot or space.
    /// Use [`Self::try_new`] for runtime input.
    pub const fn new(raw: &str) -> Self {
        match Self::try_new(raw) {
            Ok(path) => path,
            Err(why) => panic!("{}", why.message()),
        }
    }

    /// Validates a relative path and reports why it cannot be represented.
    pub const fn try_new(raw: &str) -> Result<Self, ConstPathError> {
        let bytes = raw.as_bytes();
        if bytes.is_empty() {
            return Err(ConstPathError::Empty);
        }
        if bytes.len() > MAX_LEN {
            return Err(ConstPathError::TooLong);
        }
        match validate_relative_bytes(bytes) {
            Ok(()) => Ok(Self::from_valid(bytes)),
            Err(why) => Err(why),
        }
    }

    // Constructors bound the byte length. A parent is a prefix of the same bytes.
    const fn from_valid(bytes: &[u8]) -> Self {
        let mut buf = [0u8; MAX_LEN];
        Self::copy_prefix(&mut buf, bytes);
        Self { buf, len: bytes.len() }
    }

    const fn copy_prefix(mut out: &mut [u8], mut bytes: &[u8]) {
        while let ([slot, rest @ ..], [byte, tail @ ..]) = (out, bytes) {
            *slot = *byte;
            out = rest;
            bytes = tail;
        }
    }

    /// Joins a validated relative sub-path `seg` onto `self` with `/` at compile time.
    ///
    /// Panics for an invalid segment or if the joined path exceeds [`MAX_LEN`].
    /// Use [`Self::try_join`] for runtime input.
    pub const fn join(&self, seg: &str) -> Self {
        match self.try_join(seg) {
            Ok(path) => path,
            Err(why) => {
                let message = if matches!(why, ConstPathError::Empty) {
                    "ConstPath::join segment cannot be empty"
                } else if matches!(why, ConstPathError::TooLong) {
                    "ConstPath::join exceeds MAX_LEN"
                } else {
                    why.message()
                };
                panic!("{}", message)
            }
        }
    }

    /// Appends a relative sub-path if it is valid and the result fits.
    pub const fn try_join(&self, seg: &str) -> Result<Self, ConstPathError> {
        let rhs = seg.as_bytes();
        if rhs.is_empty() {
            return Err(ConstPathError::Empty);
        }
        // Reserve one byte for the separator before scanning or adding the suffix.
        if rhs.len() >= MAX_LEN - self.len {
            return Err(ConstPathError::TooLong);
        }
        if let Err(why) = validate_relative_bytes(rhs) {
            return Err(why);
        }
        let new_len = self.len + 1 + rhs.len();
        let mut buf = self.buf;
        let Some((separator, tail)) = buf.split_at_mut(self.len).1.split_first_mut() else {
            return Err(ConstPathError::TooLong);
        };
        *separator = b'/';
        Self::copy_prefix(tail, rhs);
        Ok(Self { buf, len: new_len })
    }

    /// Returns the parent [`ConstPath`], or `None` if `self` has a single segment.
    pub const fn parent(&self) -> Option<Self> {
        let mut bytes = self.as_bytes();
        while let Some((&last, prefix)) = bytes.split_last() {
            if last == b'/' {
                return Some(Self::from_valid(prefix));
            }
            bytes = prefix;
        }
        None
    }

    /// Returns the final path segment (file or directory name) as `&str`.
    pub const fn file_name(&self) -> &str {
        let bytes = self.as_bytes();
        let mut rest = bytes;
        while let Some((&last, prefix)) = rest.split_last() {
            if last == b'/' {
                return Self::text(bytes.split_at(rest.len()).1);
            }
            rest = prefix;
        }
        self.as_str()
    }

    /// Returns the path bytes.
    pub const fn as_bytes(&self) -> &[u8] {
        self.buf.split_at(self.len).0
    }

    /// Returns the path as `&str`. Works in `const` contexts via `&'static ConstPath`.
    pub const fn as_str(&self) -> &str {
        Self::text(self.as_bytes())
    }

    const fn text(bytes: &[u8]) -> &str {
        match core::str::from_utf8(bytes) {
            Ok(s) => s,
            // Only whole UTF-8 strings and ASCII separators enter the private buffer.
            Err(_) => "",
        }
    }

    /// Length in bytes.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Always `false` for a valid [`ConstPath`].
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// Reason a relative path cannot be stored in [`ConstPath`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstPathError {
    Empty,
    TooLong,
    Absolute,
    TrailingSlash,
    Nul,
    Backslash,
    EmptySegment,
    Current,
    Parent,
    Drive,
    Control,
    Colon,
    TrailingDotOrSpace,
}

impl ConstPathError {
    pub const fn message(self) -> &'static str {
        match self {
            Self::Empty => "ConstPath cannot be empty",
            Self::TooLong => "ConstPath exceeds MAX_LEN",
            Self::Absolute => "ConstPath must be relative (no leading `/`)",
            Self::TrailingSlash => "ConstPath must not end with `/`",
            Self::Nul => "ConstPath cannot contain NUL",
            Self::Backslash => "ConstPath must use POSIX `/` separators",
            Self::EmptySegment => "ConstPath cannot contain empty `//` segment",
            Self::Current => "ConstPath cannot contain `.` segment",
            Self::Parent => "ConstPath cannot contain `..` segment",
            Self::Drive => "ConstPath cannot contain a drive prefix",
            Self::Control => "ConstPath cannot contain a control character",
            Self::Colon => "ConstPath cannot contain a colon",
            Self::TrailingDotOrSpace => "ConstPath component cannot end with a dot or space",
        }
    }
}

impl fmt::Display for ConstPathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message())
    }
}

impl core::error::Error for ConstPathError {}

const fn validate_relative_bytes(bytes: &[u8]) -> Result<(), ConstPathError> {
    if matches!(bytes, [b'/', ..]) {
        return Err(ConstPathError::Absolute);
    }
    if matches!(bytes, [.., b'/']) {
        return Err(ConstPathError::TrailingSlash);
    }
    let mut segment = bytes;
    let mut rest = bytes;
    loop {
        if let Some((&byte, tail)) = rest.split_first() {
            if byte == 0 {
                return Err(ConstPathError::Nul);
            }
            // In UTF-8, C1 controls are exactly C2 80..9F.
            if byte.is_ascii_control() || matches!(rest, [0xc2, 0x80..=0x9f, ..]) {
                return Err(ConstPathError::Control);
            }
            if byte == b'\\' {
                return Err(ConstPathError::Backslash);
            }
            if byte == b':' {
                return Err(if matches!(segment, [drive, b':', ..] if drive.is_ascii_alphabetic()) {
                    ConstPathError::Drive
                } else {
                    ConstPathError::Colon
                });
            }
            if byte != b'/' {
                rest = tail;
                continue;
            }
        }
        let part = segment.split_at(segment.len() - rest.len()).0;
        match part {
            [] => return Err(ConstPathError::EmptySegment),
            [b'.'] => return Err(ConstPathError::Current),
            [b'.', b'.'] => return Err(ConstPathError::Parent),
            [.., b'.' | b' '] => return Err(ConstPathError::TrailingDotOrSpace),
            _ => {}
        }
        let Some((_, tail)) = rest.split_first() else { break };
        segment = tail;
        rest = tail;
    }
    Ok(())
}

impl AsRef<str> for ConstPath {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for ConstPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for ConstPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

/// The single literal root directory name for Blaze derived state in both a user home
/// (`$HOME/.blaze`) and a checkout (`<checkout>/.blaze`). Every path below is derived via
/// [`ConstPath::join`].
pub const ROOT_PATH: &ConstPath = &ConstPath::new(".blaze");

/// String view of [`ROOT_PATH`].
pub const ROOT: &str = ROOT_PATH.as_str();

/// Checkout-relative state paths (`<checkout>/.blaze/...`).
pub mod checkout {
    use super::{ConstPath, ROOT_PATH};

    /// Relative entry names inside `<checkout>/.blaze`.
    pub mod names {
        pub const AT: &str = "at";
        pub const ANSWER: &str = "answer";
        pub const CAUSAL: &str = "causal.parquet";
        pub const FSEVENTS: &str = "fsevents";
        pub const GITIGNORE: &str = ".gitignore";
        pub const LAST: &str = "last";
        pub const LEAVES: &str = "leaves";
        pub const PACKS: &str = "packs";
        pub const PROFILE: &str = "profile.txt";
        pub const RECORDS: &str = "records";
        pub const START: &str = "start.txt";
    }

    /// Typed [`ConstPath`] values derived from [`ROOT_PATH`] via `const fn join`.
    pub mod paths {
        use super::{ConstPath, ROOT_PATH, names};

        pub const STATE: &ConstPath = ROOT_PATH;
        pub const AT: &ConstPath = &STATE.join(names::AT);
        pub const ANSWER: &ConstPath = &STATE.join(names::ANSWER);
        pub const CAUSAL: &ConstPath = &STATE.join(names::CAUSAL);
        pub const FSEVENTS: &ConstPath = &STATE.join(names::FSEVENTS);
        pub const GITIGNORE: &ConstPath = &STATE.join(names::GITIGNORE);
        pub const LAST: &ConstPath = &STATE.join(names::LAST);
        pub const LEAVES: &ConstPath = &STATE.join(names::LEAVES);
        pub const PACKS: &ConstPath = &STATE.join(names::PACKS);
        pub const PROFILE: &ConstPath = &STATE.join(names::PROFILE);
        pub const RECORDS: &ConstPath = &STATE.join(names::RECORDS);
        pub const START: &ConstPath = &STATE.join(names::START);
    }

    pub const STATE: &str = paths::STATE.as_str();
    pub const AT: &str = paths::AT.as_str();
    pub const ANSWER: &str = paths::ANSWER.as_str();
    pub const CAUSAL: &str = paths::CAUSAL.as_str();
    pub const FSEVENTS: &str = paths::FSEVENTS.as_str();
    pub const GITIGNORE: &str = paths::GITIGNORE.as_str();
    pub const LAST: &str = paths::LAST.as_str();
    pub const LEAVES: &str = paths::LEAVES.as_str();
    pub const PACKS: &str = paths::PACKS.as_str();
    pub const PROFILE: &str = paths::PROFILE.as_str();
    pub const RECORDS: &str = paths::RECORDS.as_str();
    pub const START: &str = paths::START.as_str();
}

/// Home-relative shelf paths (`$HOME/.blaze/...`).
pub mod home {
    use super::{ConstPath, ROOT_PATH};

    /// Relative entry names inside `$HOME/.blaze`.
    pub mod names {
        pub const BIN: &str = "bin";
        pub const BINS: &str = "bins";
        pub const BINS_CURRENT: &str = "current";
        pub const BINS_GENERATIONS: &str = "generations.jsonl";
        pub const BINS_META: &str = "meta.json";
        pub const BINS_PREVIOUS: &str = "previous";
        pub const BUILD_SCRIPT: &str = "build-script";
        pub const BUILD_SCRIPT_MODULES: &str = "modules";
        pub const BUNDLE_NATIVE: &str = "bundle-native";
        pub const C_CACHE: &str = "c-cache";
        pub const CACHE: &str = "cache";
        pub const COMPLETIONS: &str = "completions";
        pub const ENV_SECRET: &str = "env-secret";
        pub const AUTH_JSON: &str = "auth.json";
        pub const JOURNAL: &str = "journal";
        pub const NATIVE_SYSROOT: &str = "native-sysroot-v1";
        pub const NATIVE_WORK: &str = "native-work";
        pub const PROC_MACRO: &str = "proc-macro";
        pub const PROFILES: &str = "profiles";
        pub const PROFILES_LIVE: &str = "live";
        pub const REMOTE_CHECKOUTS: &str = "remote-checkouts";
        pub const RUN: &str = "run";
        pub const RUN_RECORDS: &str = "records";
        pub const SDK_ANSWERS: &str = "sdk-answers";
        pub const SLOTS: &str = "slots";
        pub const INFLIGHT: &str = "inflight";
        pub const SOURCES: &str = "sources";
        pub const STORE: &str = "store";
        pub const EXTENTS: &str = "extents";
        pub const TOOLCHAIN: &str = "toolchain";
        pub const V2: &str = "v2";
        pub const V2_LIVE: &str = "live";
    }

    /// Typed [`ConstPath`] values derived from [`ROOT_PATH`] via `const fn join`.
    pub mod paths {
        use super::{ConstPath, ROOT_PATH, names};

        pub const ROOT: &ConstPath = ROOT_PATH;
        pub const STORE: &ConstPath = &ROOT.join(names::STORE);
        pub const EXTENTS: &ConstPath = &STORE.join(names::EXTENTS);
        pub const TOOLCHAIN: &ConstPath = &ROOT.join(names::TOOLCHAIN);
        pub const SOURCES: &ConstPath = &ROOT.join(names::SOURCES);
        pub const BIN: &ConstPath = &ROOT.join(names::BIN);
        pub const BINS: &ConstPath = &ROOT.join(names::BINS);
        pub const BINS_CURRENT: &ConstPath = &BINS.join(names::BINS_CURRENT);
        pub const BINS_GENERATIONS: &ConstPath = &BINS.join(names::BINS_GENERATIONS);
        pub const BINS_PREVIOUS: &ConstPath = &BINS.join(names::BINS_PREVIOUS);
        pub const JOURNAL: &ConstPath = &ROOT.join(names::JOURNAL);
        pub const BUILD_SCRIPT: &ConstPath = &ROOT.join(names::BUILD_SCRIPT);
        pub const BUILD_SCRIPT_MODULES: &ConstPath = &BUILD_SCRIPT.join(names::BUILD_SCRIPT_MODULES);
        pub const PROC_MACRO: &ConstPath = &ROOT.join(names::PROC_MACRO);
        pub const PROFILES: &ConstPath = &ROOT.join(names::PROFILES);
        pub const PROFILES_LIVE: &ConstPath = &PROFILES.join(names::PROFILES_LIVE);
        pub const NATIVE_SYSROOT: &ConstPath = &ROOT.join(names::NATIVE_SYSROOT);
        pub const NATIVE_WORK: &ConstPath = &ROOT.join(names::NATIVE_WORK);
        pub const SDK_ANSWERS: &ConstPath = &ROOT.join(names::SDK_ANSWERS);
        pub const REMOTE_CHECKOUTS: &ConstPath = &ROOT.join(names::REMOTE_CHECKOUTS);
        pub const RUN: &ConstPath = &ROOT.join(names::RUN);
        pub const RUN_RECORDS: &ConstPath = &RUN.join(names::RUN_RECORDS);
        pub const SLOTS: &ConstPath = &ROOT.join(names::SLOTS);
        pub const INFLIGHT: &ConstPath = &ROOT.join(names::INFLIGHT);
        pub const CACHE: &ConstPath = &ROOT.join(names::CACHE);
        pub const CACHE_BUNDLE_NATIVE: &ConstPath = &CACHE.join(names::BUNDLE_NATIVE);
        pub const C_CACHE: &ConstPath = &ROOT.join(names::C_CACHE);
        pub const COMPLETIONS: &ConstPath = &ROOT.join(names::COMPLETIONS);
        pub const ENV_SECRET: &ConstPath = &ROOT.join(names::ENV_SECRET);
        pub const AUTH_JSON: &ConstPath = &ROOT.join(names::AUTH_JSON);
        pub const V2: &ConstPath = &ROOT.join(names::V2);
        pub const V2_LIVE: &ConstPath = &V2.join(names::V2_LIVE);
    }

    pub const ROOT: &str = paths::ROOT.as_str();
    pub const STORE: &str = paths::STORE.as_str();
    pub const EXTENTS: &str = paths::EXTENTS.as_str();
    pub const TOOLCHAIN: &str = paths::TOOLCHAIN.as_str();
    pub const SOURCES: &str = paths::SOURCES.as_str();
    pub const BIN: &str = paths::BIN.as_str();
    pub const BINS: &str = paths::BINS.as_str();
    pub const BINS_CURRENT: &str = paths::BINS_CURRENT.as_str();
    pub const BINS_GENERATIONS: &str = paths::BINS_GENERATIONS.as_str();
    pub const BINS_PREVIOUS: &str = paths::BINS_PREVIOUS.as_str();
    pub const JOURNAL: &str = paths::JOURNAL.as_str();
    pub const BUILD_SCRIPT: &str = paths::BUILD_SCRIPT.as_str();
    pub const BUILD_SCRIPT_MODULES: &str = paths::BUILD_SCRIPT_MODULES.as_str();
    pub const PROC_MACRO: &str = paths::PROC_MACRO.as_str();
    pub const PROFILES: &str = paths::PROFILES.as_str();
    pub const PROFILES_LIVE: &str = paths::PROFILES_LIVE.as_str();
    pub const NATIVE_SYSROOT: &str = paths::NATIVE_SYSROOT.as_str();
    pub const NATIVE_WORK: &str = paths::NATIVE_WORK.as_str();
    pub const SDK_ANSWERS: &str = paths::SDK_ANSWERS.as_str();
    pub const REMOTE_CHECKOUTS: &str = paths::REMOTE_CHECKOUTS.as_str();
    pub const RUN: &str = paths::RUN.as_str();
    pub const RUN_RECORDS: &str = paths::RUN_RECORDS.as_str();
    pub const SLOTS: &str = paths::SLOTS.as_str();
    pub const INFLIGHT: &str = paths::INFLIGHT.as_str();
    pub const CACHE: &str = paths::CACHE.as_str();
    pub const CACHE_BUNDLE_NATIVE: &str = paths::CACHE_BUNDLE_NATIVE.as_str();
    pub const C_CACHE: &str = paths::C_CACHE.as_str();
    pub const COMPLETIONS: &str = paths::COMPLETIONS.as_str();
    pub const ENV_SECRET: &str = paths::ENV_SECRET.as_str();
    pub const AUTH_JSON: &str = paths::AUTH_JSON.as_str();
    pub const V2: &str = paths::V2.as_str();
    pub const V2_LIVE: &str = paths::V2_LIVE.as_str();
}

/// Environment variable names owned by Blaze (one home, never hand-typed across crates).
pub mod env_vars {
    /// Override for Blaze's home directory (when unset, `$HOME` on Unix or `%USERPROFILE%` /
    /// `%LOCALAPPDATA%` on Windows is used).
    pub const BLAZE_HOME: &str = "BLAZE_HOME";
    /// POSIX / shell user home directory variable.
    pub const HOME: &str = "HOME";
    /// Windows user profile directory (`%USERPROFILE%\.blaze`).
    pub const USERPROFILE: &str = "USERPROFILE";
    /// Windows local application data directory (`%LOCALAPPDATA%\blaze`).
    pub const LOCALAPPDATA: &str = "LOCALAPPDATA";
    /// Opt-in runtime stats print on `blaze jit-exec` / `blaze run`.
    pub const BLAZE_STATS: &str = "BLAZE_STATS";
    /// File descriptor carrying the launcher RPC pipe to a JIT child.
    pub const BLAZE_LAUNCH_FD: &str = "BLAZE_LAUNCH_FD";
}

/// Platform executable filename suffix (`".exe"` on Windows, `""` on Unix).
pub const EXE_SUFFIX: &str = if cfg!(windows) { ".exe" } else { "" };

/// Canonical file name of the main `blaze` CLI binary on the current host.
pub const BLAZE_BIN: &str = if cfg!(windows) { "blaze.exe" } else { "blaze" };

/// Canonical file name of `blaze-launcher` on the current host.
pub const LAUNCHER_BIN: &str = if cfg!(windows) { "blaze-launcher.exe" } else { "blaze-launcher" };

/// Canonical file name of `blaze-fact-shim` on the current host.
pub const FACT_SHIM_BIN: &str = if cfg!(windows) { "blaze-fact-shim.exe" } else { "blaze-fact-shim" };

/// Canonical Blaze home folder name under `%LOCALAPPDATA%` on Windows (`%LOCALAPPDATA%\blaze`).
pub const WINDOWS_LOCAL_APP_DATA_DIR: &str = "blaze";

// Match blaze_core::FileName::JOINED_MOST without a dependency on blaze-core.
// A bounded scan sees at most 2048 nonempty components, with no recursion.
const HOST_PATH_BYTES: usize = 4096;

fn valid_host_text(path: &str) -> bool {
    path.len() <= HOST_PATH_BYTES && !path.chars().any(char::is_control)
}

fn after_drive(path: &str) -> Option<&str> {
    match path.as_bytes() {
        [drive, b':', b'\\' | b'/', ..] if drive.is_ascii_alphabetic() => path.get(3..),
        _ => None,
    }
}

fn valid_windows_tail(path: &str) -> bool {
    // Leave explicit dot segments visible to the caller for diagnostics.
    !path.contains(':') && path.split(['/', '\\']).all(|part| {
        matches!(part, "." | "..") || !part.ends_with(['.', ' '])
    })
}

/// Splits a host path at its last separator, excluding that separator even at a root.
/// The parent of `/blaze` is `""` and the parent of `C:\blaze.exe` is `"C:"`.
/// Rejects paths over 4096 bytes, controls, parent traversal, missing separators,
/// and empty or dotted final components.
/// UNC paths must name a child of a share. Verbatim paths require a drive or UNC root.
pub fn split_parent(path: &str) -> Option<(&str, &str)> {
    if !valid_host_text(path) {
        return None;
    }
    let (parent, file) = if !cfg!(windows) && path.starts_with('/') {
        if path.split('/').any(|part| part == "..") {
            return None;
        }
        path.rsplit_once('/')?
    } else {
        let separators = ['/', '\\'];
        if path.split(separators).any(|part| part == "..") {
            return None;
        }
        let (unc, tail) = if let Some(rest) = path.strip_prefix(r"\\?\") {
            if rest.contains('/') {
                return None;
            }
            if let Some(tail) = after_drive(rest) {
                (None, tail)
            } else {
                let unc = rest.strip_prefix(r"UNC\")?;
                (Some(unc), unc)
            }
        } else {
            let unc = path.strip_prefix(separators).and_then(|rest| rest.strip_prefix(separators));
            (unc, after_drive(path).unwrap_or(path))
        };
        if !valid_windows_tail(tail) {
            return None;
        }
        if let Some(unc) = unc {
            let (server, rest) = unc.split_once(separators)?;
            let (share, _) = rest.split_once(separators)?;
            if matches!(server, "" | "." | ".." | "?") || matches!(share, "" | "." | "..") {
                return None;
            }
        }
        path.rsplit_once(separators)?
    };
    if matches!(file, "" | "." | "..") {
        return None;
    }
    Some((parent, file))
}

/// Strips a leading absolute root prefix from `path`, accepting POSIX `/` and Windows drive roots
/// (`C:\...` or `C:/...`). Rejects controls and paths over 4096 bytes.
/// This is a lexical root test. Callers must validate `.` and `..` in the
/// returned suffix before joining it, e.g. via [`ConstPath::try_join`].
pub fn strip_absolute_prefix(path: &str) -> Option<&str> {
    if !valid_host_text(path) {
        return None;
    }
    if let Some(rest) = path.strip_prefix('/') {
        if !cfg!(windows) {
            return Some(rest.trim_start_matches('/'));
        }
        // Do not turn a UNC or device namespace into a local path.
        if let Some(host) = rest.strip_prefix(['/', '\\']) {
            if !host.is_empty() && !host.starts_with(['/', '\\']) {
                return None;
            }
        }
        let tail = rest.trim_start_matches(['/', '\\']);
        return valid_windows_tail(tail).then_some(tail);
    }
    let tail = after_drive(path)?.trim_start_matches(['/', '\\']);
    valid_windows_tail(tail).then_some(tail)
}

/// Returns the separator to use when appending a name. Backslashes in absolute
/// POSIX paths are literal filename characters on Unix.
pub fn preferred_sep(path: &str) -> char {
    if !cfg!(windows) && path.starts_with('/') {
        return '/';
    }
    if path.contains('\\') || (cfg!(windows) && !path.contains('/')) {
        '\\'
    } else {
        '/'
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn const_path_join_parent_and_file_name() {
        assert_eq!(ROOT, ".blaze");
        assert_eq!(checkout::CAUSAL, ".blaze/causal.parquet");
        assert_eq!(checkout::PROFILE, ".blaze/profile.txt");
        assert_eq!(home::BIN, ".blaze/bin");
        assert_eq!(home::paths::BIN.file_name(), "bin");
        assert_eq!(home::paths::BIN.parent(), Some(*ROOT_PATH));
        assert_eq!(home::BINS_GENERATIONS, ".blaze/bins/generations.jsonl");
        assert_eq!(home::paths::BINS_GENERATIONS.file_name(), "generations.jsonl");
        assert_eq!(home::paths::BINS_GENERATIONS.parent(), Some(*home::paths::BINS));
        assert_eq!(home::names::BINS_META, "meta.json");
        assert_eq!(home::BINS_CURRENT, ".blaze/bins/current");
        assert_eq!(home::paths::BINS_CURRENT.file_name(), "current");
        assert_eq!(home::paths::BINS_CURRENT.parent().expect("parent").as_str(), ".blaze/bins");
        assert_eq!(ROOT_PATH.parent(), None);
        assert_eq!(home::BUILD_SCRIPT_MODULES, ".blaze/build-script/modules");
        assert_eq!(home::CACHE_BUNDLE_NATIVE, ".blaze/cache/bundle-native");
    }

    #[test]
    fn relative_validation_reports_the_rejected_component() {
        assert_eq!(ConstPath::try_new(""), Err(ConstPathError::Empty));
        assert_eq!(ROOT_PATH.try_join(""), Err(ConstPathError::Empty));
        assert_eq!(ConstPath::try_new("/x"), Err(ConstPathError::Absolute));
        assert_eq!(ConstPath::try_new("x/"), Err(ConstPathError::TrailingSlash));
        assert_eq!(ConstPath::try_new("x//y"), Err(ConstPathError::EmptySegment));
        assert_eq!(ConstPath::try_new("x/./y"), Err(ConstPathError::Current));
        assert_eq!(ROOT_PATH.try_join("x/.."), Err(ConstPathError::Parent));
        assert_eq!(ROOT_PATH.try_join("x/d:y"), Err(ConstPathError::Drive));
        assert_eq!(ROOT_PATH.try_join("x\\y"), Err(ConstPathError::Backslash));
        assert_eq!(ROOT_PATH.try_join("x\0y"), Err(ConstPathError::Nul));
        assert_eq!(ConstPath::new("x").try_join("..hidden"), Ok(ConstPath::new("x/..hidden")));
    }

    #[test]
    fn relative_path_length_includes_the_join_separator() {
        let bytes = [b'a'; MAX_LEN + 1];
        let text = core::str::from_utf8(&bytes).expect("ASCII");
        assert_eq!(ConstPath::try_new(text), Err(ConstPathError::TooLong));
        let full = ConstPath::try_new(text.split_at(MAX_LEN).0).expect("exact fit");
        assert_eq!(full.try_join("b"), Err(ConstPathError::TooLong));
        let suffix = text.split_at(MAX_LEN - ROOT_PATH.len() - 1).0;
        assert_eq!(ROOT_PATH.try_join(suffix).map(|p| p.len()), Ok(MAX_LEN));
        assert_eq!(ROOT_PATH.try_join(text.split_at(suffix.len() + 1).0), Err(ConstPathError::TooLong));
    }

    #[test]
    fn controls_and_windows_aliases_cannot_enter_a_join() {
        for raw in ["x/\t", "x/\r\nleaf", "x/\u{1b}", "x/\u{7f}", "x/\u{80}", "x/\u{9f}"] {
            assert_eq!(ConstPath::try_new(raw), Err(ConstPathError::Control));
            assert_eq!(ROOT_PATH.try_join(raw), Err(ConstPathError::Control));
            assert_eq!(split_parent(raw), None);
        }
        for raw in [
            "/abs", "//server/share", r"\\server\share", r"\\?\C:\a", "x/C:/b",
            "x/.. /b", "x/leaf.", "x/file:stream", "x/../b", "x/./b",
        ] {
            assert!(ConstPath::try_new(raw).is_err());
            assert!(ROOT_PATH.try_join(raw).is_err());
        }
        assert!(ROOT_PATH.try_join("..hidden/a b").is_ok());
    }

    #[test]
    fn deepest_relative_path_is_bounded_by_bytes() {
        extern crate alloc;
        let deep = "x/".repeat(MAX_LEN / 2 - 1);
        let path = ConstPath::try_new(&alloc::format!("{deep}xy"));
        assert_eq!(path.map(|p| p.len()), Ok(MAX_LEN));
        assert_eq!(path.and_then(|p| p.try_join("z")), Err(ConstPathError::TooLong));
        assert_eq!(ConstPath::try_new(&alloc::format!("{deep}x/y")), Err(ConstPathError::TooLong));
    }

    #[test]
    fn host_helpers_reject_unbounded_and_ambiguous_inputs() {
        extern crate alloc;
        let deep = "/x".repeat(HOST_PATH_BYTES / 2);
        assert!(split_parent(&deep).is_some());
        assert!(strip_absolute_prefix(&deep).is_some());
        let oversized = alloc::format!("{deep}a");
        for raw in [
            oversized.as_str(), "/a\r/b", "/a\n/b", "/a\u{85}/b", r"C:\a\D:\leaf",
            r"C:\a\leaf:stream", r"C:\a\.. \leaf", r"C:relative\leaf",
        ] {
            assert_eq!(split_parent(raw), None);
            assert_eq!(strip_absolute_prefix(raw), None);
        }
        for raw in [
            r"\\server\share\..\leaf", r"\\?\UNC\server\share\D:leaf",
            r"\\server\C:\leaf", r"C:\a\..\b", "/a/../b",
        ] {
            assert_eq!(split_parent(raw), None);
        }
        // HomeRoot needs to distinguish a dotted absolute path from a relative one.
        assert_eq!(strip_absolute_prefix("/a/../b"), Some("a/../b"));
        assert_eq!(split_parent("/a/..hidden/b"), Some(("/a/..hidden", "b")));
        if cfg!(windows) {
            assert_eq!(strip_absolute_prefix("//server/share/leaf"), None);
            assert_eq!(strip_absolute_prefix(r"/\?\C:\leaf"), None);
        }
    }

    #[test]
    #[should_panic(expected = "ConstPath cannot contain a drive prefix")]
    fn rejects_absolute_drive() {
        ConstPath::new("C:/folder");
    }

    #[test]
    #[should_panic(expected = "ConstPath cannot contain a drive prefix")]
    fn rejects_nested_drive_relative_segment() {
        ROOT_PATH.join("folder/d:leaf");
    }

    #[test]
    #[should_panic(expected = "ConstPath cannot contain `..` segment")]
    fn rejects_interior_parent_segment() {
        ROOT_PATH.join("folder/../leaf");
    }

    #[test]
    #[should_panic(expected = "ConstPath cannot contain `..` segment")]
    fn rejects_final_parent_segment() {
        ConstPath::new("folder/..");
    }

    #[test]
    #[should_panic(expected = "ConstPath cannot contain NUL")]
    fn rejects_nul_in_join() {
        ROOT_PATH.join("folder/leaf\0suffix");
    }

    #[test]
    fn const_path_construction_preserves_segment_bytes() {
        const PATH: ConstPath = ConstPath::new("é").join("..hidden/葉");
        assert_eq!(PATH, ConstPath::new("é/..hidden/葉"));
        assert_eq!(PATH.parent(), Some(ConstPath::new("é/..hidden")));
        assert_eq!(PATH.file_name(), "葉");
    }

    #[test]
    fn unc_prefix_is_not_a_file() {
        assert_eq!(split_parent(r"\\server"), None);
        assert_eq!(split_parent(r"\\server\share"), None);
        assert_eq!(split_parent(r"\\server\share\leaf"), Some((r"\\server\share", "leaf")));
        assert_eq!(split_parent(r"\\server/share\leaf"), Some((r"\\server/share", "leaf")));
        assert_eq!(split_parent(r"\\?\C:\bin\exe"), Some((r"\\?\C:\bin", "exe")));
        assert_eq!(split_parent(r"\\?\C:\"), None);
        assert_eq!(split_parent(r"\\?\C:\bin/exe"), None);
        assert_eq!(split_parent(r"\\?\UNC\server\share"), None);
        assert_eq!(split_parent(r"\\?\UNC\server\share\exe"), Some((r"\\?\UNC\server\share", "exe")));
        assert_eq!(split_parent(r"\\?\device\leaf"), None);
        assert_eq!(split_parent(r"\\.\device\leaf"), None);
        if cfg!(windows) {
            assert_eq!(split_parent(r"/\server/share"), None);
            assert_eq!(split_parent(r"//server\share/leaf"), Some((r"//server\share", "leaf")));
        } else {
            assert_eq!(split_parent("//server/share"), Some(("//server", "share")));
        }
    }

    #[test]
    fn root_paths_round_trip_with_one_separator() {
        extern crate alloc;

        for (path, parent, name) in [
            ("/blaze", "", "blaze"),
            ("/é", "", "é"),
            (r"\leaf", "", "leaf"),
            ("C:/leaf", "C:", "leaf"),
            (r"C:\blaze.exe", "C:", "blaze.exe"),
            (r"\\?\C:\leaf", r"\\?\C:", "leaf"),
            (r"\\server\share\leaf", r"\\server\share", "leaf"),
        ] {
            let (folder, file) = split_parent(path).expect("root-level file");
            assert_eq!((folder, file), (parent, name));
            let sep = preferred_sep(path);
            assert_eq!(alloc::format!("{folder}{sep}{file}"), path);
        }
    }

    #[test]
    fn windows_and_posix_path_helpers() {
        assert_eq!(split_parent("/a/."), None);
        assert_eq!(split_parent(r"C:\a\.."), None);
        assert_eq!(split_parent("/a\0/b"), None);
        if !cfg!(windows) {
            assert_eq!(split_parent(r"/a/b\c"), Some(("/a", r"b\c")));
            assert_eq!(preferred_sep(r"/a/b\c"), '/');
            assert_eq!(strip_absolute_prefix(r"//\leaf"), Some(r"\leaf"));
        }
        assert_eq!(split_parent("/opt/blaze/bin/blaze"), Some(("/opt/blaze/bin", "blaze")));
        assert_eq!(split_parent(r"C:\Users\alice\.blaze\bin\blaze.exe"), Some((r"C:\Users\alice\.blaze\bin", "blaze.exe")));
        assert_eq!(split_parent("blaze.exe"), None);
        assert_eq!(split_parent(r"C:\Users\alice\"), None);

        assert_eq!(strip_absolute_prefix("/Users/alice"), Some("Users/alice"));
        assert_eq!(strip_absolute_prefix("///é"), Some("é"));
        assert_eq!(strip_absolute_prefix(r"C:\\/é"), Some("é"));
        assert_eq!(strip_absolute_prefix("/a\0/b"), None);
        assert_eq!(strip_absolute_prefix(r"\\server\share"), None);
        assert_eq!(strip_absolute_prefix(r"\\?\C:\file"), None);
        assert_eq!(strip_absolute_prefix(r"C:\Users\alice"), Some(r"Users\alice"));
        assert_eq!(strip_absolute_prefix("D:/work/repo"), Some("work/repo"));
        assert_eq!(strip_absolute_prefix("relative/path"), None);
        assert_eq!(strip_absolute_prefix("C:relative"), None);

        assert_eq!(preferred_sep(r"C:\Users\alice"), '\\');
        assert_eq!(preferred_sep("/Users/alice"), '/');
        assert_eq!(WINDOWS_LOCAL_APP_DATA_DIR, "blaze");
    }
}
