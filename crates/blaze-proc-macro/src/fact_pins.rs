#![blaze::host_glue]
//! The derived facts' pins at the command's edge, and a fact read answered again now (brief P,
//! port27/tempo-deps NOTES).
//!
//! - [`read_apple_userland`]: the one place the machine is read for them: on macOS the guest's
//!   userland is the host's (`SpawnSetting::userland`), so its `SystemVersion.plist` and kernel
//!   release are read once by the command and handed down (rule 75).
//! - [`command_spawn_setting`]: the command's spawn setting with the pins
//!   ([`SpawnSetting::facts_only`]), made by blaze-build-script's one producer
//!   ([`blaze_build_script::fact_pins::fact_pins`]) from the clang pin table and that text.
//! - [`read_now`]: what a script record's read is now, a derived fact's subject answered again
//!   with the command's pins. The pins are part of what the fact's answer is derived from, so a
//!   record that asked a fact is reused only when today's pins give the same reply (rule 21);
//!   with no pins a fact read cannot be worked out and the list is passed over, so the script
//!   runs again and its spawn is refused by name.

use core::fmt::Display;

use blaze_build_script::{
    fact_pins::{self, CLANG_GUEST_DIR, FactPinsError, OwnedPins, SYSTEM_VERSION_PLIST, UserlandError},
    facts,
    guarded::GuardedString,
};
use blaze_pins::CLANG_JSON;
use blaze_ids::ContentId;
use blaze_own::cap::String as CapString;
use blaze_own::Alloc;
use blaze_record::Digest;

use crate::{
    guarded::{Guarded, Scratch, guard},
    script_sandbox::{Tree, answer_now},
    spawn_route::{FactPins, SpawnSetting, reply_digest},
};

impl FactPins {
    /// The owned pins of the producer, as the spawn setting holds them.
    pub fn from_owned(pins: &OwnedPins<'_>) -> FactPins {
        FactPins {
            clang_version_text: pins.clang_version_text.as_str().to_owned(),
            macos_product_version: pins.macos_product_version.as_str().to_owned(),
            macos_build_version: pins.macos_build_version.as_str().to_owned(),
        }
    }

    /// Borrowed, as `blaze_build_script::facts::answer` takes them.
    pub fn as_pins(&self) -> facts::Pins<'_> {
        facts::Pins {
            clang_version_text: &self.clang_version_text,
            macos_product_version: &self.macos_product_version,
            macos_build_version: &self.macos_build_version,
        }
    }
}

/// The Apple userland's text as the command read it: the plist and the kernel's release.
pub(crate) struct UserlandText<'a> {
    pub(crate) plist: Guarded<'a, CapString>,
    pub(crate) darwin_release: Guarded<'a, CapString>,
}

impl core::fmt::Debug for UserlandText<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("UserlandText")
            .field("plist", &self.plist.0.as_str())
            .field("darwin_release", &self.darwin_release.0.as_str())
            .finish()
    }
}

/// Why the command has no pins for the derived facts: what was read or asked, and why.
#[derive(Debug)]
pub enum CommandPinsError<'a> {
    /// The userland's version file could not be read.
    ReadUserland { path: &'static str, error: std::io::Error },
    /// `uname` failed, or its release is not UTF-8 (`error` is then `InvalidData`).
    KernelRelease { error: std::io::Error },
    /// The userland's text declares no userland ([`UserlandError`], owned).
    NoUserlandKey { key: &'static str },
    MalformedUserland { what: &'static str, text: GuardedString<'a> },
    /// The clang pin table cannot give `clang --version` ([`FactPinsError`], owned).
    ClangPin { field: &'static str },
    VersionMismatch { pinned: GuardedString<'a> },
    NoTriple { target: GuardedString<'a> },
}

impl core::fmt::Display for CommandPinsError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CommandPinsError::ReadUserland { path, error } => {
                write!(f, "{path}: {error}: the Apple userland is not declared, so the derived facts have no pins (brief P, rule 75)")
            }
            CommandPinsError::KernelRelease { error } => {
                write!(f, "the kernel's release (uname): {error}: the derived facts have no pins (brief P, rule 75)")
            }
            CommandPinsError::NoUserlandKey { key } => Display::fmt(&UserlandError::NoKey { key: *key }, f),
            CommandPinsError::MalformedUserland { what, text } => Display::fmt(&UserlandError::Malformed { what: *what, text: text.as_str() }, f),
            CommandPinsError::ClangPin { field } => Display::fmt(&FactPinsError::Pin { field: *field }, f),
            CommandPinsError::VersionMismatch { pinned } => Display::fmt(&FactPinsError::VersionMismatch { pinned: pinned.as_str() }, f),
            CommandPinsError::NoTriple { target } => Display::fmt(&FactPinsError::NoTriple { target: target.as_str() }, f),
        }
    }
}

fn owned_userland<'a>(error: UserlandError<'_>) -> CommandPinsError<'a> using alloc: Alloc<'a> {
    match error {
        UserlandError::NoKey { key } => CommandPinsError::NoUserlandKey { key },
        UserlandError::Malformed { what, text } => CommandPinsError::MalformedUserland { what, text: GuardedString::from_str(text) },
    }
}

fn owned_pin<'a>(error: FactPinsError<'_>) -> CommandPinsError<'a> using alloc: Alloc<'a> {
    match error {
        FactPinsError::Pin { field } => CommandPinsError::ClangPin { field },
        FactPinsError::VersionMismatch { pinned } => CommandPinsError::VersionMismatch { pinned: GuardedString::from_str(pinned) },
        FactPinsError::NoTriple { target } => CommandPinsError::NoTriple { target: GuardedString::from_str(target) },
    }
}

/// The kernel's release, as `uname -r` prints it.
#[cfg(unix)]
fn kernel_release<'a>() -> Result<Guarded<'a, CapString>, CommandPinsError<'a>> using alloc: Alloc<'a> {
    let name = blaze_sys::posix::thread::system_name()
        .map_err(|errno| CommandPinsError::KernelRelease { error: std::io::Error::from_raw_os_error(i32::from(errno.raw())) })?;
    let mut bytes = Scratch::with_capacity(name.release.len());
    for &c in name.release.iter() {
        let [byte] = c.to_ne_bytes();
        if byte == 0 {
            break;
        }
        bytes.push(byte);
    }
    let text = core::str::from_utf8(&bytes)
        .map_err(|error| CommandPinsError::KernelRelease { error: std::io::Error::new(std::io::ErrorKind::InvalidData, error) })?;
    Ok(guard(CapString::from_str(text), alloc))
}

/// The kernel's release: `uname` is Unix-only (used only for Apple userland pins).
#[cfg(not(unix))]
fn kernel_release<'a>() -> Result<Guarded<'a, CapString>, CommandPinsError<'a>> using alloc: Alloc<'a> {
    Err(CommandPinsError::KernelRelease {
        error: std::io::ErrorKind::Unsupported.into(),
    })
}

/// The host's Apple userland, read once by the command (the edge; rule 75): its
/// `SystemVersion.plist` and kernel release. Nothing below the command reads the machine.
pub(crate) fn read_apple_userland<'a>(alloc: Alloc<'a>) -> Result<UserlandText<'a>, CommandPinsError<'a>> {
    let read = std::fs::read_to_string(SYSTEM_VERSION_PLIST).map_err(|error| CommandPinsError::ReadUserland { path: SYSTEM_VERSION_PLIST, error })?;
    let darwin_release = with alloc = alloc { kernel_release()? };
    let plist = with alloc = alloc { guard(CapString::from_str(&read), alloc) };
    Ok(UserlandText { plist, darwin_release })
}

/// The spawn setting with the derived facts' pins for scripts whose guest is `host`, from the
/// userland's `text` and the clang pin table ([`CLANG_JSON`], at `tools/pins/clang.json`).
pub(crate) fn pinned_setting<'a>(host: &str, text: &UserlandText<'_>, alloc: Alloc<'a>) -> Result<SpawnSetting, CommandPinsError<'a>> {
    let userland = fact_pins::apple_userland(text.plist.0.as_str(), text.darwin_release.0.as_str())
        .map_err(|e| with alloc = alloc { owned_userland(e) })?;
    let pins = fact_pins::fact_pins(CLANG_JSON, host, &userland, CLANG_GUEST_DIR, alloc)
        .map_err(|e| with alloc = alloc { owned_pin(e) })?;
    Ok(SpawnSetting::facts_only(FactPins::from_owned(&pins)))
}

/// The spawn setting with the derived facts' pins for Linux scripts whose guest is `host`, from
/// the clang pin table ([`CLANG_JSON`], at `tools/pins/clang.json`).
pub fn linux_pinned_setting<'a>(host: &str, alloc: Alloc<'a>) -> Result<SpawnSetting, CommandPinsError<'a>> {
    let pins = fact_pins::linux_fact_pins(CLANG_JSON, host, CLANG_GUEST_DIR, alloc)
        .map_err(|e| with alloc = alloc { owned_pin(e) })?;
    Ok(SpawnSetting::facts_only(FactPins::from_owned(&pins)))
}

/// The command's spawn setting (chosen once per command beside its executor): for a macOS host,
/// the derived facts' pins from the host's userland, read here; for a pinned Linux host, the
/// derived facts' pins from `tools/pins/clang.json` (no Apple userland); a read or a pin that fails stops
/// the command naming it. Any other host gets [`SpawnSetting::off`] and each fact is refused by
/// name at its spawn.
pub fn command_spawn_setting<'a>(host: &str, alloc: Alloc<'a>) -> Result<SpawnSetting, CommandPinsError<'a>> {
    if host.ends_with("-apple-darwin") {
        let text = read_apple_userland(alloc)?;
        return pinned_setting(host, &text, alloc);
    }
    if matches!(host, "aarch64-unknown-linux-gnu" | "x86_64-unknown-linux-gnu") {
        return linux_pinned_setting(host, alloc);
    }
    Ok(SpawnSetting::off())
}

/// What a read subject says now, when it is a derived fact's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FactNow {
    /// Not a fact's subject (`file:`, `dir:`, `stat:`, `git:` and the rest).
    NotAFact,
    /// A fact's, and the command has no pins: it cannot be worked out now.
    NoPins,
    /// A fact's, answered now: its reply's digest, `None` when it is refused now (which differs
    /// from any recorded answer: a fact is recorded only when answered).
    Answer(Option<ContentId>),
}

/// `subject` ([`facts::subject`]'s form: the program's word, then one argument per line, or a
/// missing program's `absent-program\n<host>\n<name>`, or a compiler probe's
/// `cc-probe\n<answerer>\n<clang>\n<key>`) answered now with `pins` and optional active
/// [`crate::probe_clang::CScriptProbes`]. Fallible because computing a live C-probe runtime
/// closure identity can fail on host filesystem/deadline errors and must propagate rather than
/// downgrading into cache invalidation.
pub fn fact_now_with_probes<'a>(
    subject: &str,
    pins: Option<&FactPins>,
    c_probes: Option<&crate::probe_clang::CScriptProbes>,
    alloc: Alloc<'a>,
) -> Result<FactNow, GuardedString<'a>> {
    // A program found missing (spawn_route.rs `ABSENT_HEAD`, D192): a fact of the pinned base
    // tool set's names and blaze's answered list, not of these pins, so answered with none.
    if let Some(now) = crate::spawn_route::absent_now(subject, alloc) {
        return Ok(FactNow::Answer(now));
    }
    if facts::parse_cc_probe_subject(subject).is_some() {
        let Some(probes) = c_probes else {
            return Ok(FactNow::NoPins);
        };
        let active_answerer = probes.answerer.id(alloc).map_err(|error| GuardedString::from_str_in(error.as_str(), alloc))?;
        let now = crate::probe_clang::c_probe_reply_now(
            subject,
            &active_answerer,
            &probes.clang_sha256,
            &probes.sdk_digest,
            Some(&*probes.records),
            alloc,
        )?
        .flatten();
        return Ok(FactNow::Answer(now));
    }
    Ok(with alloc = alloc { fact_now_pinned(subject, pins) })
}

fn fact_now_pinned(subject: &str, pins: Option<&FactPins>) -> FactNow using alloc: Alloc<'_> {
    if let Some(now) = crate::spawn_route::absent_now(subject, alloc) {
        return FactNow::Answer(now);
    }
    if facts::parse_cc_probe_subject(subject).is_some() {
        return FactNow::NoPins;
    }
    let mut lines = subject.split('\n');
    let head = lines.next().unwrap_or("");
    if !matches!(head, "pkg-config" | "sw_vers" | "cc-version" | "rustc" | "cargo") {
        return FactNow::NotAFact;
    }
    let Some(pins) = pins else { return FactNow::NoPins };
    let mut args = Scratch::new();
    for line in lines {
        // Replay cannot legitimately need more arguments than a spawn can carry.
        if args.len() >= crate::wide(crate::spawn_route::MAX_ARGUMENTS) {
            return FactNow::Answer(None);
        }
        args.push(line);
    }
    let compiler_arg: [&str; 1];
    let question = match (head, args.as_slice()) {
        ("cc-version", [program, arg]) => {
            compiler_arg = [*arg];
            facts::question(program, &compiler_arg)
        }
        ("cc-version", _) => None,
        (program, args) => facts::question(program, args),
    };
    let Some(fact) = question else { return FactNow::Answer(None) };
    match facts::answer(&fact, &pins.as_pins(), alloc) {
        Ok(answer) => FactNow::Answer(Some(reply_digest(answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes()))),
        Err(_) => FactNow::Answer(None),
    }
}

/// `subject` answered now with `pins` (no C probe store: `cc-probe` subjects return
/// [`FactNow::NoPins`]).
pub fn fact_now(subject: &str, pins: Option<&FactPins>, alloc: Alloc<'_>) -> FactNow {
    with alloc = alloc { fact_now_pinned(subject, pins) }
}

/// What the read `subject` is now for a record's lookup: a fact answered with `pins`
/// ([`fact_now`]), anything else by [`answer_now`] in `tree`; `None` where it cannot be worked
/// out now, which passes over that read list.
pub fn read_now(tree: &Tree, subject: &str, pins: Option<&FactPins>, alloc: Alloc<'_>) -> Option<Digest> {
    match fact_now(subject, pins, alloc) {
        FactNow::NotAFact => answer_now(tree, subject).ok().map(|now| now.map_or(Digest::Nothing, Digest::Is)),
        FactNow::NoPins => None,
        FactNow::Answer(now) => Some(now.map_or(Digest::Nothing, Digest::Is)),
    }
}
