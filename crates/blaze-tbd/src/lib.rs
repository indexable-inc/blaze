//! A text-based stub of the macOS SDK (`<SDK>/usr/lib/lib<N>.tbd`,
//! `<SDK>/System/Library/Frameworks/<N>.framework/<N>.tbd`), read for the one fact the native
//! image takes from it: the INSTALL NAME, the path a load command names and dyld loads. ld64
//! links `-l<N>` and `-framework <N>` against these stubs and writes the stub's `install-name`
//! into the image's `LC_LOAD_DYLIB`; the path is a fact of the SDK, never one built from the
//! library's name (Foundation and AppKit are kept under `Versions/C`, Tcl under `Versions/8.5`,
//! `-framework System` is `/usr/lib/libSystem.B.dylib`). Sans-IO: bytes in, a name borrowed from
//! them out; the caller reads the file through the file system it was handed (rule 75).
//!
//! The form read is TAPI's YAML text stub of version 4 (llvm/lib/TextAPI/TextStub.cpp; version
//! 5 is JSON, TextStubV5.cpp), which every stub of the macOS 27.2 SDK is: a document opening
//! `--- !tapi-tbd`, with the top-level keys `tbd-version: 4`, `targets: [ <arch>-<platform>, .. ]`
//! (a flow list, which runs over several lines) and `install-name: '<path>'`. Only the FIRST
//! document is read: the documents after it are the libraries it re-exports (libSystem.B.tbd
//! holds 40), whose install names are not the one linked.
//!
//! - The targets must list arm64 macOS: `arm64-macos` or `arm64e-macos` (the SDK's system
//!   stubs list arm64e only, and an arm64 image links against them as ld64 links it).
//! - A stub that lists no exported symbol (PushToTalk.tbd of the 27.2 SDK) is linked all the
//!   same, as ld64 links it: nothing here reads the exports.
//! - Any other form (another version, no install name, a relative one, a quoted name with an
//!   escape in it, a key given twice) is refused by name ([`TbdError`]), never guessed.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::fmt;

/// The first line of a TAPI text stub.
const HEAD: &str = "--- !tapi-tbd";

// Bound UTF-8 validation, individual line scans and target processing independently.
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_LINES: usize = 1_048_576;
const MAX_LINE: usize = 64 * 1024;
const MAX_TARGETS: usize = 256;

/// What a stub says of itself that the image takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stub<'a> {
    /// The library's install name, an absolute path: what the load command names.
    pub install_name: &'a str,
}

/// Why a stub's bytes give no install name for arm64 macOS; `line` is 1-based.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TbdError {
    NotUtf8,
    /// Invalid document framing, unsupported header or oversized input.
    NotTapi,
    /// The first document has no `tbd-version`.
    NoVersion,
    /// The `tbd-version` is not 4, the only form read.
    Version { line: u32 },
    /// The first document has no `install-name`.
    NoInstallName,
    /// The `install-name` is not a plain absolute path (a quoted one with an escape in it, an
    /// empty or a relative one).
    InstallName { line: u32 },
    /// The first document has no `targets`.
    NoTargets,
    /// The target flow list is malformed, unclosed or oversized.
    Targets { line: u32 },
    /// The targets do not list arm64 macOS.
    NotForMacosArm64,
    /// A key of the first document given twice.
    Twice { line: u32 },
}

impl fmt::Display for TbdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TbdError::NotUtf8 => write!(f, "its bytes are not UTF-8"),
            TbdError::NotTapi => write!(f, "malformed, oversized or unsupported TAPI text stub"),
            TbdError::NoVersion => write!(f, "its first document has no `tbd-version`"),
            TbdError::Version { line } => write!(f, "its `tbd-version` (line {line}) is not 4, the only form read"),
            TbdError::NoInstallName => write!(f, "its first document has no `install-name`"),
            TbdError::InstallName { line } => write!(f, "its `install-name` (line {line}) is not a plain absolute path"),
            TbdError::NoTargets => write!(f, "its first document has no `targets`"),
            TbdError::Targets { line } => write!(f, "malformed or oversized target list (line {line})"),
            TbdError::NotForMacosArm64 => write!(f, "its `targets` list neither `arm64-macos` nor `arm64e-macos`"),
            TbdError::Twice { line } => write!(f, "a key of its first document is given twice (line {line})"),
        }
    }
}

/// The install name the stub `bytes` states for arm64 macOS, or why it states none.
/// Accepts up to 64 MiB, 1,048,576 lines, 64 KiB per line and 256 top-level targets.
pub fn read(bytes: &[u8]) -> Result<Stub<'_>, TbdError> {
    if bytes.len() > MAX_BYTES {
        return Err(TbdError::NotTapi);
    }
    let Ok(text) = core::str::from_utf8(bytes) else { return Err(TbdError::NotUtf8) };
    if text.lines().enumerate().any(|(i, s)| {
        i >= MAX_LINES || s.len() > MAX_LINE || s.contains(['\0', '\r'])
    }) {
        return Err(TbdError::NotTapi);
    }
    // Even a stub consisting entirely of newlines fits in this range.
    let mut lines = text.lines().zip(1..u32::MAX);
    match lines.next() {
        Some((first, _)) if first.trim_end() == HEAD => {}
        Some(_) | None => return Err(TbdError::NotTapi),
    }
    let mut version: Option<(&str, u32)> = None;
    let mut install: Option<(&str, u32)> = None;
    let mut targets: Option<(bool, u32)> = None;
    let mut ended = false;
    while let Some((line, at)) = lines.next() {
        // The first document ends at YAML's end marker or the next document's start.
        if document_boundary(line) {
            ended = line.starts_with("...");
            break;
        }
        // An indented line belongs to a nested value; a blank line or a comment is no key.
        if line.is_empty() || line.starts_with([' ', '\t', '#']) {
            continue;
        }
        let (key, value) = line.split_once(':').ok_or(TbdError::NotTapi)?;
        let key = scalar(key.trim_end_matches([' ', '\t'])).ok_or(TbdError::NotTapi)?;
        if !value.is_empty() && !value.starts_with([' ', '\t']) {
            return Err(TbdError::NotTapi);
        }
        let value = value.trim();
        match key {
            "tbd-version" => set(&mut version, (value, at), at)?,
            "install-name" => set(&mut install, (value, at), at)?,
            "targets" => {
                let found = flow_list_has_macos_arm64(value, at, &mut lines)?;
                set(&mut targets, (found, at), at)?;
            }
            _ => {}
        }
    }
    match version {
        None => return Err(TbdError::NoVersion),
        Some((written, line)) if written != "4" => return Err(TbdError::Version { line }),
        Some(_) => {}
    }
    match targets {
        None => return Err(TbdError::NoTargets),
        Some((false, _)) => return Err(TbdError::NotForMacosArm64),
        Some((true, _)) => {}
    }
    let (written, line) = install.ok_or(TbdError::NoInstallName)?;
    let install_name = scalar(written)
        .filter(|path| path.len() > 1 && path.starts_with('/') && !path.chars().any(char::is_control))
        .ok_or(TbdError::InstallName { line })?;
    if ended {
        for (line, _) in lines {
            if line.starts_with("---") && document_boundary(line) {
                break;
            }
            let content = line.trim_start();
            if !content.is_empty() && !content.starts_with('#') {
                return Err(TbdError::NotTapi);
            }
        }
    }
    Ok(Stub { install_name })
}

/// A top-level end marker (`...`) or next-document start (`---`); `...` allows only
/// trailing whitespace or a YAML comment, and `---` must stand alone or precede whitespace.
fn document_boundary(line: &str) -> bool {
    if let Some(rest) = line.strip_prefix("...") {
        if rest.is_empty() {
            return true;
        }
        if rest.starts_with([' ', '\t']) {
            let trimmed = rest.trim_start_matches([' ', '\t']);
            return trimmed.is_empty() || trimmed.starts_with('#');
        }
        return false;
    }
    if let Some(rest) = line.strip_prefix("---") {
        return rest.is_empty() || rest.starts_with([' ', '\t']);
    }
    false
}

/// `slot` set to `value`, once.
fn set<T>(slot: &mut Option<T>, value: T, line: u32) -> Result<(), TbdError> {
    if slot.is_some() {
        return Err(TbdError::Twice { line });
    }
    *slot = Some(value);
    Ok(())
}

/// A YAML scalar as written: single-quoted, double-quoted or plain. A quoted scalar with an
/// escape in it (`''`, a backslash) is not taken: no install name has one.
fn scalar(value: &str) -> Option<&str> {
    if let Some(inner) = value.strip_prefix('\'') {
        let inner = inner.strip_suffix('\'')?;
        return (!inner.contains('\'')).then_some(inner);
    }
    if let Some(inner) = value.strip_prefix('"') {
        let inner = inner.strip_suffix('"')?;
        return (!inner.contains(['"', '\\'])).then_some(inner);
    }
    (!value.is_empty() && !value.contains(" #") && !value.contains("\t#")
        && !value.contains(": ") && !value.contains(":\t")).then_some(value)
}

/// Whether the flow list that opens `value` (on line `at`) and runs on over `lines` names arm64
/// macOS; the lines it runs over are consumed.
fn flow_list_has_macos_arm64<'t>(value: &'t str, at: u32, lines: &mut impl Iterator<Item = (&'t str, u32)>) -> Result<bool, TbdError> {
    let invalid = TbdError::Targets { line: at };
    let mut text = value.strip_prefix('[').ok_or(invalid)?;
    if text.starts_with('#') {
        return Err(invalid);
    }
    let mut found = false;
    let mut need_comma = false;
    let mut remaining = MAX_TARGETS;
    loop {
        // Consume one line, delimiter or scalar. A comment cannot close the
        // list or supply a target, and nested YAML is never expanded.
        text = text.trim_start_matches([' ', '\t']);
        if text.is_empty() || text.starts_with('#') {
            match lines.next() {
                Some((next, _)) if !document_boundary(next) => text = next,
                Some(_) | None => return Err(invalid),
            }
        } else if let Some(rest) = text.strip_prefix(']') {
            let tail = rest.trim_start_matches([' ', '\t']);
            if !tail.is_empty() && !(tail.len() < rest.len() && tail.starts_with('#')) {
                return Err(invalid);
            }
            return Ok(found);
        } else if need_comma {
            text = text.strip_prefix(',').ok_or(invalid)?;
            if text.starts_with('#') {
                return Err(invalid);
            }
            need_comma = false;
        } else {
            remaining = remaining.checked_sub(1).ok_or(invalid)?;
            let end = text.find([',', ']', ' ', '\t']).unwrap_or(text.len());
            let target = scalar(text.get(..end).ok_or(invalid)?).ok_or(invalid)?;
            if !target.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
                || target.split('-').any(str::is_empty)
                || !target.contains('-')
            {
                return Err(invalid);
            }
            found |= macos_arm64(target);
            text = text.get(end..).ok_or(invalid)?;
            need_comma = true;
        }
    }
}

/// `arm64-macos` or `arm64e-macos`.
fn macos_arm64(target: &str) -> bool {
    matches!(target.rsplit_once('-'), Some(("arm64" | "arm64e", "macos")))
}

#[cfg(test)]
mod tests {
    //! The stubs are the heads of the macOS 27.2 SDK's own (Foundation.tbd, libz.tbd,
    //! PushToTalk.tbd, libSystem.B.tbd's first two documents), cut where the read stops.

    use super::{Stub, TbdError, read};

    const FOUNDATION: &str = "--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, x86_64-maccatalyst, arm64e-macos, arm64e-maccatalyst,
                   arm64e.x1-macos, arm64e.x1-maccatalyst ]
install-name:    '/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation'
current-version: 5027.1.8
reexported-libraries:
  - targets:         [ x86_64-macos, arm64e-macos ]
    libraries:       [ '/usr/lib/libobjc.A.dylib' ]
exports:
  - targets:         [ arm64e-macos ]
    symbols:         [ _NSLog ]
...
";

    /// A stub with no exports at all (PushToTalk.tbd's whole first document).
    const NO_EXPORTS: &str = "--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64e-macos, arm64e.x1-macos ]
install-name:    '/System/Library/Frameworks/PushToTalk.framework/Versions/A/PushToTalk'
...
";

    /// libSystem.B.tbd: the first document is libSystem's; the second, a re-exported library's.
    const UMBRELLA: &str = "--- !tapi-tbd
tbd-version:     4
targets:         [ arm64e-macos ]
install-name:    '/usr/lib/libSystem.B.dylib'
reexported-libraries:
  - targets:         [ arm64e-macos ]
    libraries:       [ '/usr/lib/system/libcache.dylib' ]
--- !tapi-tbd
tbd-version:     4
targets:         [ arm64e-macos ]
install-name:    '/usr/lib/system/libcache.dylib'
...
";

    fn name(text: &str) -> Result<&str, TbdError> {
        read(text.as_bytes()).map(|Stub { install_name }| install_name)
    }

    /// The install name is the stub's, read: Foundation's under `Versions/C`, a stub with no
    /// exports linked all the same, and the umbrella's own name, not a re-exported one.
    /// TWIN (the target rule): the same stub listing only x86_64 is refused, and one listing
    /// plain `arm64-macos` on its second line is taken.
    #[test]
    fn the_install_name_is_the_first_documents() {
        assert_eq!(name(FOUNDATION), Ok("/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation"));
        assert_eq!(name(NO_EXPORTS), Ok("/System/Library/Frameworks/PushToTalk.framework/Versions/A/PushToTalk"));
        assert_eq!(name(UMBRELLA), Ok("/usr/lib/libSystem.B.dylib"));
        let intel = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\ninstall-name: '/usr/lib/libz.1.dylib'\n...\n";
        assert_eq!(name(intel), Err(TbdError::NotForMacosArm64));
        let later = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos,\n  arm64-macos ]\ninstall-name: /usr/lib/libz.1.dylib\n";
        assert_eq!(name(later), Ok("/usr/lib/libz.1.dylib"));
    }

    #[test]
    fn a_document_end_stops_keys_and_unfinished_targets() {
        let missing = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n... # end\ninstall-name: /other\n";
        assert_eq!(name(missing), Err(TbdError::NoInstallName));
        let open = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos,\n...  \n]\ninstall-name: /other\n";
        assert_eq!(name(open), Err(TbdError::Targets { line: 3 }));
        let trailing_junk = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /a\n... foo\ninstall-name: /b\n";
        assert_eq!(name(trailing_junk), Err(TbdError::NotTapi));
        let non_boundary_key = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n---extra: ignored\ninstall-name: /usr/lib/libz.1.dylib\n";
        assert_eq!(name(non_boundary_key), Ok("/usr/lib/libz.1.dylib"));
    }

    #[test]
    fn framing_and_quoted_keys_cannot_hide_malformed_fields() {
        let valid = "--- !tapi-tbd\r\ntbd-version: 4\r\ntargets: [ # ]\r\n 'arm64-macos' ] # ok\r\ninstall-name: '/a#b'\r\n... # end\r\n--- !tapi-tbd\r\ninstall-name: /b";
        assert_eq!(name(valid), Ok("/a#b"));
        for text in [
            "--- !tapi-tbd-v3\narchs: [ arm64 ]\ninstall-name: /a",
            "{\"tapi_tbd_version\":5,\"main_library\":{",
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [arm64-macos]\ninstall-name: /a\n# \0",
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [arm64-macos]\ninstall-name: /a\n...\njunk",
        ] {
            assert_eq!(name(text), Err(TbdError::NotTapi));
        }
        let twice = "--- !tapi-tbd\ntbd-version: 4\ntargets: [arm64-macos]\ninstall-name: /a\n'install-name': /b";
        assert_eq!(name(twice), Err(TbdError::Twice { line: 5 }));
        let escaped = "--- !tapi-tbd\ntbd-version: 4\ntargets: [arm64-macos]\ninstall-name: \"/a\\\"b\"";
        assert_eq!(name(escaped), Err(TbdError::InstallName { line: 4 }));
    }

    #[test]
    fn malformed_targets_are_rejected_even_after_a_match() {
        for start in ["[# comment", "[arm64-macos,# comment"] {
            let mut lines = core::iter::once((" arm64-macos ]", 4));
            assert_eq!(super::flow_list_has_macos_arm64(start, 3, &mut lines),
                       Err(TbdError::Targets { line: 3 }));
        }
        for value in ["[arm64-macos, '']", "[arm64-macos, [x]]", "[arm64-macos]junk",
                      "[arm64-macos]#junk", "[arm64-macos,,x-y]", "[arm64-macos,"] {
            assert_eq!(super::flow_list_has_macos_arm64(value, 3, &mut core::iter::empty()),
                       Err(TbdError::Targets { line: 3 }));
        }
    }

    #[test]
    fn target_and_line_limits() -> Result<(), &'static str> {
        let mut lines = core::iter::repeat(("x86_64-macos,", 4)).take(super::MAX_TARGETS - 1)
            .chain(core::iter::once(("]", 5)));
        assert_eq!(super::flow_list_has_macos_arm64("[arm64-macos,", 3, &mut lines), Ok(true));
        let mut excess = core::iter::repeat(("x86_64-macos,", 4)).take(super::MAX_TARGETS)
            .chain(core::iter::once(("]", 5)));
        assert_eq!(super::flow_list_has_macos_arm64("[arm64-macos,", 3, &mut excess),
                   Err(TbdError::Targets { line: 3 }));
        let prefix = b"--- !tapi-tbd\ntbd-version: 4\ntargets: [arm64-macos]\ninstall-name: /a\n";
        let mut bytes = [b'#'; super::MAX_LINE + 128];
        bytes.get_mut(..prefix.len()).ok_or("short fixture")?.copy_from_slice(prefix);
        let limit = prefix.len() + super::MAX_LINE;
        assert_eq!(read(bytes.get(..limit).ok_or("short fixture")?), Ok(Stub { install_name: "/a" }));
        assert_eq!(read(bytes.get(..=limit).ok_or("short fixture")?), Err(TbdError::NotTapi));
        Ok(())
    }

    /// Each other form is refused by name. CONTROL: the stub each case breaks reads.
    #[test]
    fn other_forms_are_refused_by_name() {
        let good = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libz.1.dylib'\n...\n";
        assert_eq!(name(good), Ok("/usr/lib/libz.1.dylib"));
        let cases: [(&str, TbdError); 10] = [
            ("{\"tapi_tbd_version\": 5}", TbdError::NotTapi),
            ("--- !tapi-tbd\ntbd-version: 3\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libz.1.dylib'\n", TbdError::Version { line: 2 }),
            ("--- !tapi-tbd\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libz.1.dylib'\n", TbdError::NoVersion),
            ("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\n...\ninstall-name: '/usr/lib/libz.1.dylib'\n", TbdError::NoInstallName),
            ("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: 'libz.1.dylib'\n", TbdError::InstallName { line: 4 }),
            ("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos,\n", TbdError::Targets { line: 3 }),
            ("--- !tapi-tbd\ntbd-version: 4\ninstall-name: '/usr/lib/libz.1.dylib'\n", TbdError::NoTargets),
            ("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/a'\ninstall-name: '/b'\n", TbdError::Twice { line: 5 }),
            ("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: /a\ninstall-name : /b\n", TbdError::Twice { line: 5 }),
            ("--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: /a\t# comment\n", TbdError::InstallName { line: 4 }),
        ];
        for (text, refused) in cases {
            assert_eq!(name(text), Err(refused), "{text}");
        }
        assert_eq!(read(&[0xFF, 0xFE]), Err(TbdError::NotUtf8));
    }
}
