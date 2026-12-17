//! macOS Seatbelt SBPL profile renderer (one home, rule 30; sans-IO, `#![no_std]`).
//!
//! Used by `bstd::procs::hermetic::seatbelt` for every `Level::Inputs` run on macOS and by
//! `scripts/src/bin/proc_macro_modules` for the native build-script builder so both render the
//! exact same deny-by-default profile without duplicating SBPL rules or pulling `bstd`'s full
//! dependency closure into bootstrap scripts.

#![blaze::sans_io]

use core::ops::Deref;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

/// The loader and the system libraries, read whole (found by narrowing a `(deny default)` profile
/// on macOS 27, arm64). `/usr/lib` holds dyld and libSystem; `/System/Library` the frameworks and
/// `dyld/`; the Cryptex the dyld shared cache.
pub const MACOS_SYSTEM: [&str; 3] = ["/usr/lib", "/System/Library", "/System/Volumes/Preboot/Cryptexes/OS"];

/// What every profile allows before the caller's rules (D65/D69):
/// - `process-fork`: a fork runs only the confined program again, under the same profile; what it
///   may then `execve` is limited to the `Exec` rules.
/// - `sysctl-read`: the C runtime asks the page size and CPU count at start.
/// - `signal (target same-sandbox)`: a program signals itself and its own helpers.
/// - `file-read*` of `/` itself (literal, not subtree): the loader reads `/` before `main`.
const PREAMBLE: &[u8] = b"(version 1)\n(deny default)\n(allow process-fork)\n(allow sysctl-read)\n\
(allow signal (target same-sandbox))\n(allow file-read* (literal \"/\"))\n";

/// What an SBPL rule grants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SbplAccess {
    /// Open to read (and stat, and list where it is a folder).
    Read,
    /// Open to read and map executable (`dlopen` of a verified shared library under `(deny default)`).
    MapExec,
    /// Read, create, write, remove.
    Write,
    /// Run (and read, which a run needs).
    Exec,
}

/// One path rule in a Seatbelt profile.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SbplRule<'a> {
    pub path: &'a str,
    /// `true` for `(subpath ...)`, `false` for `(literal ...)`.
    pub subtree: bool,
    pub access: SbplAccess,
}

/// Why [`render_sbpl`] refused to render a profile.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SbplError {
    OutOfMemory,
    /// Rule `at` has a non-canonical path or a character an SBPL string cannot quote.
    BadPath { at: u32 },
}

/// One spelling of one absolute path: starts at `/`, no empty, `.` or `..` part, no trailing `/`
/// (except `/` itself), valid UTF-8, and no quote, backslash, or control byte.
pub fn one_spelling(path: &[u8]) -> bool {
    if path == b"/" {
        return true;
    }
    if path.first() != Some(&b'/') || path.last() == Some(&b'/') || core::str::from_utf8(path).is_err() {
        return false;
    }
    if path.iter().any(|&b| b < 0x20 || b == 0x7f || b == b'"' || b == b'\\') {
        return false;
    }
    let Some(rest) = path.get(1..) else { return false };
    rest.split(|&b| b == b'/').all(|part| !part.is_empty() && part != b"." && part != b"..")
}

/// Apple's `/bin/bash` (and `/bin/sh`, which delegates to bash 3.2) ignores `TMPDIR` for
/// heredocs (`<<EOF`), calls `access("/private/var/tmp", W_OK)`, and creates an unlinked
/// temp file named `/private/var/tmp/sh-thd-<digits>` (or `sh-thd.<random>`).
///
/// Emitted ONLY when `/bin/bash` or `/bin/sh` is granted `SbplAccess::Exec` (Issue #723):
/// - `file-write-data` on `(literal "/private/var/tmp")` satisfies `access(W_OK)` while still
///   denying creating, reading, listing, or unlinking arbitrary files in `/private/var/tmp`;
/// - `file-read*` + `file-write*` is restricted strictly to single-component `sh-thd.*` /
///   `sh-thd-*` names directly inside `/private/var/tmp` (never `(subpath "/private/var/tmp")`).
const BASH_HEREDOC_RULES: &[u8] = b"\
(allow file-read-metadata (literal \"/var\") (literal \"/private\") (literal \"/private/var\") (literal \"/private/var/tmp\"))\n\
(allow file-write-data (literal \"/private/var/tmp\"))\n\
(allow file-read* file-write* (regex #\"^/private/var/tmp/sh-thd(\\.|-)[^/]+$\"))\n";

/// A NUL-terminated profile, released when the driver finishes with its bytes.
pub struct SbplProfile<'a> {
    bytes: LinearGuard<(Vec<u8>, Alloc<'a>), for<'b> fn((Vec<u8>, Alloc<'b>))>,
}

impl Deref for SbplProfile<'_> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.bytes.0.as_slice()
    }
}

/// Renders `rules` into a NUL-terminated SBPL profile in `alloc`.
pub fn render_sbpl<'a, 'r>(rules: impl Iterator<Item = SbplRule<'r>>, alloc: Alloc<'a>) -> Result<SbplProfile<'a>, SbplError> {
    fn release(#[blaze::consumes] (bytes, alloc): (Vec<u8>, Alloc<'_>)) {
        bytes.drop_with(alloc);
    }
    let mut out = SbplProfile { bytes: LinearGuard::new((Vec::new(), alloc), release) };
    let mut put = |bytes: &[u8]| {
        with alloc = alloc { out.bytes.0.try_extend_from_slice(bytes) }.map_err(|_| SbplError::OutOfMemory)
    };
    let mut allows_posix_shell = false;
    put(PREAMBLE)?;
    for (idx, rule) in rules.enumerate() {
        let path = rule.path.as_bytes();
        if !one_spelling(path) {
            return Err(SbplError::BadPath { at: u32::try_from(idx).unwrap_or(u32::MAX) });
        }
        if rule.access == SbplAccess::Exec && matches!(rule.path, "/bin/bash" | "/bin/sh") {
            allows_posix_shell = true;
        }
        let filter: &[u8] = if rule.subtree { b"subpath" } else { b"literal" };
        let ops: &[&[u8]] = match rule.access {
            SbplAccess::Exec => &[b"process-exec", b"file-read*"],
            SbplAccess::Read => &[b"file-read*"],
            SbplAccess::MapExec => &[b"file-read*", b"file-map-executable"],
            SbplAccess::Write => &[b"file-read*", b"file-write*"],
        };
        for op in ops {
            put(b"(allow ")?;
            put(op)?;
            put(b" (")?;
            put(filter)?;
            put(b" \"")?;
            put(path)?;
            put(b"\"))\n")?;
        }
        // Each ancestor folder's metadata: resolving the path stats every folder above it.
        let mut end = 0usize;
        while let Some(tail) = path.get(end + 1..) {
            let Some(at) = tail.iter().position(|&b| b == b'/') else { break };
            end += 1 + at;
            if let Some(ancestor) = path.get(..end) {
                put(b"(allow file-read-metadata (literal \"")?;
                put(ancestor)?;
                put(b"\"))\n")?;
            }
        }
    }
    if allows_posix_shell {
        put(BASH_HEREDOC_RULES)?;
    }
    put(&[0])?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bash_heredoc_rule_is_gated_on_posix_shell_exec_and_never_opens_var_tmp_subpath() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Without /bin/bash or /bin/sh Exec: no /private/var/tmp or sh-thd allowance.
        let plain = [
            SbplRule { path: "/usr/bin/true", subtree: false, access: SbplAccess::Exec },
            SbplRule { path: "/tmp/out", subtree: true, access: SbplAccess::Write },
        ];
        let buf = match render_sbpl(plain.into_iter(), alloc) {
            Ok(buf) => buf,
            Err(err) => panic!("plain profile renders: {err:?}"),
        };
        let text = match core::str::from_utf8(&buf[..buf.len() - 1]) {
            Ok(text) => text,
            Err(err) => panic!("valid utf8: {err:?}"),
        };
        assert!(!text.contains("/private/var/tmp"), "plain profile must not mention /private/var/tmp:\n{text}");
        assert!(!text.contains("sh-thd"), "plain profile must not mention sh-thd:\n{text}");

        // 2. With /bin/bash Exec: emits ONLY the ultra-narrow sh-thd regex, NEVER (subpath "/private/var/tmp").
        let with_bash = [
            SbplRule { path: "/bin/bash", subtree: false, access: SbplAccess::Exec },
            SbplRule { path: "/tmp/out", subtree: true, access: SbplAccess::Write },
        ];
        let buf = match render_sbpl(with_bash.into_iter(), alloc) {
            Ok(buf) => buf,
            Err(err) => panic!("bash profile renders: {err:?}"),
        };
        let text = match core::str::from_utf8(&buf[..buf.len() - 1]) {
            Ok(text) => text,
            Err(err) => panic!("valid utf8: {err:?}"),
        };
        assert!(text.contains("(allow file-write-data (literal \"/private/var/tmp\"))"), "missing W_OK rule:\n{text}");
        assert!(text.contains("sh-thd(\\.|-)[^/]+$"), "missing narrow sh-thd regex:\n{text}");
        assert!(!text.contains("(subpath \"/private/var/tmp\")"), "must never open global /private/var/tmp:\n{text}");
        assert!(!text.contains("(subpath \"/private/tmp\")"), "must never open global /private/tmp:\n{text}");

        // 3. With /bin/sh Exec (macOS /bin/sh delegates to bash 3.2): same narrow rule.
        let with_sh = [SbplRule { path: "/bin/sh", subtree: false, access: SbplAccess::Exec }];
        let buf = match render_sbpl(with_sh.into_iter(), alloc) {
            Ok(buf) => buf,
            Err(err) => panic!("sh profile renders: {err:?}"),
        };
        let text = match core::str::from_utf8(&buf[..buf.len() - 1]) {
            Ok(text) => text,
            Err(err) => panic!("valid utf8: {err:?}"),
        };
        assert!(text.contains("sh-thd(\\.|-)[^/]+$"), "missing narrow sh-thd regex for /bin/sh:\n{text}");
    }
}
