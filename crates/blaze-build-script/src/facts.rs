//! Derived facts: spawns a build script makes whose true answer in the deterministic sandbox is
//! known from text blaze already holds, so they need no sandbox at all
//! (port27/hvbox-1116/READINESS.md 1f; recorded like D54's `git:` facts).
//!
//! - `pkg-config` (or `pkgconf`): the sandbox has no system library and no `.pc` file (v1), so
//!   every query naming modules (with or without version constraints) answers "not found", a
//!   query naming no module (including 0-arg `pkg-config`) exits 1 with pkg-config 0.29.2's
//!   `Must specify package names on the command line`, and `--version` answers the fixed string
//!   `0.29.2` (as D54 states `git version 2.51.0`).
//! - `sw_vers -productVersion` / `-buildVersion` / `-productName`: the declared userland's pins.
//! - A C compiler's identity probes (`--version`, `-dumpversion`, `-dumpfullversion`): the
//!   pinned clang's version text, and [`blaze_pins::RUSTC_LLVM`] for the dumped version.
//! - A C compiler's probes (`-E` family detection, `-?`, cc's flag checks): routed here and
//!   answered from tools/pins/answers/clang.json by the caller ([`crate::c_tasks_probe`]).
//!
//! A form not handled here is refused by name ([`FactRefused`]), never guessed. A fact reads no
//! file: its record subject ([`subject`]) is its whole question.

#![blaze::sans_io]

use blaze_own::Alloc;

use crate::guarded::{GuardedString, Scratch};

use crate::probe;

/// A spawn answered as a derived fact: its program's question, borrowed from the spawn.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fact<'s> {
    /// `pkg-config` or `pkgconf` with these arguments.
    PkgConfig { args: &'s [&'s str] },
    /// `sw_vers` with these arguments.
    SwVers { args: &'s [&'s str] },
    /// A C compiler's identity probe: `program` as spawned (a path or a name) and `arg`, one of
    /// `--version`, `-dumpversion`, `-dumpfullversion`.
    CompilerVersion { program: &'s str, arg: &'s str },
    /// A compiler probe ([`crate::c_tasks_probe::is_probe`]): answered from the pinned table
    /// tools/pins/answers/clang.json by the caller (it needs `OUT_DIR`'s files and the spawn's
    /// environment), never from [`Pins`].
    CcProbe { program: &'s str, args: &'s [&'s str] },
    /// `rustc` version query (`-V`, `--version`, `-vV`, `--version --verbose`, ...): answered
    /// from [`crate::probe::version`], never by running host `rustc` (rule 1).
    RustcVersion { verbose: bool },
    /// `rustc --print target-features [--target <triple>]`: answered from
    /// [`crate::probe::target_features`], never by running host `rustc` (rule 1).
    RustcPrintTargetFeatures { target: Option<&'s str> },
    /// `cargo` version query (`-V`, `--version`, `version`): answered from
    /// [`crate::probe::cargo_version`], never by running host `cargo`.
    CargoVersion,
}

/// The pinned values a fact is answered from; the caller passes them (the clang pin row and
/// the declared userland).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pins<'p> {
    /// What the pinned clang prints for `--version`, exactly (its trailing newline included).
    pub clang_version_text: &'p str,
    /// The declared userland's `sw_vers -productVersion` value, without a newline.
    pub macos_product_version: &'p str,
    /// The declared userland's `sw_vers -buildVersion` value, without a newline.
    pub macos_build_version: &'p str,
}

/// A fact's answer, as the spawned program would have exited and printed.
#[derive(Debug, PartialEq, Eq)]
pub struct FactAnswer<'a> {
    pub code: i32,
    pub stdout: GuardedString<'a>,
    pub stderr: GuardedString<'a>,
}

/// Why a fact is not answered: the script stops naming the spawn and this (rule: a form not
/// handled is refused by name, never guessed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FactRefused<'a> {
    /// A `pkg-config` argument the derived fact does not know (an unknown flag, a newline, an
    /// empty or whitespace-only argument, or a malformed version constraint), carried as given.
    PkgConfigArgs { arg: GuardedString<'a> },
    /// `sw_vers` with arguments other than exactly one of `-productVersion`, `-buildVersion`,
    /// `-productName`: the arguments joined by spaces.
    SwVersArgs { args: GuardedString<'a> },
    /// `sw_vers` asked on a host that declares no Apple userland (empty macOS version pins).
    NoAppleUserland,
    /// A compiler probe whose argument is not `--version`, `-dumpversion` or `-dumpfullversion`.
    CompilerArgs { program: GuardedString<'a>, arg: GuardedString<'a> },
    /// A compiler probe asked of [`answer`]: its answer is the table's (`c_tasks_probe`).
    TableProbe,
    /// `rustc -vV` asked with pins whose `clang_version_text` declares no `Target:` triple.
    RustcNoHost,
    /// `rustc --print target-features` asked for an unrecognized target triple.
    RustcTargetFeatures { target: GuardedString<'a> },
}

impl core::fmt::Display for FactRefused<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            FactRefused::PkgConfigArgs { arg } => {
                write!(f, "pkg-config argument `{}` is not one the derived fact answers (READINESS 1f)", arg.as_str())
            }
            FactRefused::SwVersArgs { args } => {
                write!(f, "sw_vers `{}`: only one of -productVersion, -buildVersion, -productName is answered (READINESS 1f)", args.as_str())
            }
            FactRefused::NoAppleUserland => {
                f.write_str("sw_vers: the host declares no Apple userland, so sw_vers is not answered (READINESS 1f)")
            }
            FactRefused::CompilerArgs { program, arg } => {
                write!(f, "`{} {}`: only --version, -dumpversion, -dumpfullversion are answered for a compiler (READINESS 1f)", program.as_str(), arg.as_str())
            }
            FactRefused::TableProbe => f.write_str("a compiler probe is answered from tools/pins/answers/clang.json (c_tasks_probe), not from the fact pins"),
            FactRefused::RustcNoHost => f.write_str("rustc --version --verbose: the fact pins declare no `Target:` host triple (rule 75)"),
            FactRefused::RustcTargetFeatures { target } => {
                write!(f, "rustc --print target-features: target `{}` is not in the pinned feature table (rule 3)", target.as_str())
            }
        }
    }
}

/// The C compilers among [`probe::C_TOOLS`] whose identity probes print the pinned clang's
/// text: the other C tools (`ar`, `cmake`, `ld`, `nasm`, `xcrun`, ...) print their own and are
/// not facts.
const COMPILERS: &[&str] = &["c++", "cc", "clang", "clang++", "cpp", "g++", "gcc"];

/// The identity probes answered for a compiler.
const COMPILER_PROBES: &[&str] = &["--version", "-dumpversion", "-dumpfullversion"];

/// The `sw_vers` options answered.
const SW_VERS_OPTIONS: &[&str] = &["-productVersion", "-buildVersion", "-productName"];

/// What `pkg-config --version` answers: a stated fixed string (the version whose messages
/// [`not_found`] quotes).
pub const PKG_CONFIG_VERSION: &str = "0.29.2";

/// What `pkg-config` prints to stderr when no package name is given (main.c).
const NO_MODULES_STDERR: &str = "Must specify package names on the command line\n";

/// What `sw_vers -productName` prints on every macOS since 11.
const MACOS_PRODUCT_NAME: &str = "macOS";

/// The last path component of a spawned program.
fn name_of(program: &str) -> &str {
    program.rsplit('/').next().unwrap_or(program)
}

/// Recognizes pure `rustc` version queries (`-V`, `--version`, `-vV`, `-Vv`, `--version --verbose`,
/// etc.); returns `Some(verbose)` for version queries and `None` for any try-compile, `--print`,
/// or unknown invocation so the fact shim refuses them loudly (rule 1, rule 3).
fn rustc_version_args(args: &[&str]) -> Option<bool> {
    match args {
        ["-V"] | ["--version"] => Some(false),
        ["-vV"]
        | ["-Vv"]
        | ["--version", "--verbose"]
        | ["--verbose", "--version"]
        | ["-V", "-v"]
        | ["-v", "-V"]
        | ["-V", "--verbose"]
        | ["--verbose", "-V"]
        | ["--version", "-v"]
        | ["-v", "--version"] => Some(true),
        _ => None,
    }
}

/// Derives the Rust host triple for `rustc -vV`'s `host:` line strictly from
/// `pins.clang_version_text`'s `Target:` line (zero ambient `#[cfg]` fallback, rule 75).
fn rustc_host_from_pins<'p>(pins: &'p Pins<'p>) -> Option<&'p str> {
    let mut targets = pins.clang_version_text.lines().filter_map(|line| line.strip_prefix("Target:"));
    let target = targets.next()?.trim();
    if targets.next().is_some() || !valid_target(target) {
        return None;
    }
    // Only Darwin appends its kernel version. A Linux ABI suffix such as
    // gnux32 is part of the target, not a version to discard.
    for (stem, host) in [
        ("arm64-apple-darwin", "aarch64-apple-darwin"),
        ("aarch64-apple-darwin", "aarch64-apple-darwin"),
        ("x86_64-apple-darwin", "x86_64-apple-darwin"),
    ] {
        if let Some(release) = target.strip_prefix(stem) {
            return (release.is_empty() || crate::fact_pins::dotted(release)).then_some(host);
        }
    }
    Some(target)
}

pub(crate) fn valid_target(target: &str) -> bool {
    !target.is_empty() && !target.starts_with('-') && !target.chars().any(|c| c.is_control() || c.is_whitespace())
}

/// Recognizes `rustc --print target-features [--target <triple>]` (either flag order, joined or
/// split value, rejecting repeated or unknown flags or embedded newlines).
fn rustc_print_target_features_args<'s>(args: &[&'s str]) -> Option<Option<&'s str>> {
    let mut saw_print = false;
    let mut target: Option<&'s str> = None;
    let mut i = 0;
    while let Some(&arg) = args.get(i) {
        if arg == "--print=target-features" {
            if saw_print {
                return None;
            }
            saw_print = true;
            i += 1;
        } else if arg == "--print" {
            if saw_print || args.get(i + 1).copied() != Some("target-features") {
                return None;
            }
            saw_print = true;
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--target=") {
            if target.is_some() || !valid_target(val) {
                return None;
            }
            target = Some(val);
            i += 1;
        } else if arg == "--target" {
            let val = *args.get(i + 1)?;
            if target.is_some() || !valid_target(val) {
                return None;
            }
            target = Some(val);
            i += 2;
        } else {
            return None;
        }
    }
    saw_print.then_some(target)
}

/// Reads a spawn as a derived fact, or `None` when it is not one.
pub fn question<'s>(program: &'s str, args: &'s [&'s str]) -> Option<Fact<'s>> {
    let name = name_of(program);
    if matches!(name, "pkg-config" | "pkgconf") {
        return Some(Fact::PkgConfig { args });
    }
    if name == "sw_vers" {
        return match args {
            [one] if SW_VERS_OPTIONS.contains(one) => Some(Fact::SwVers { args }),
            _ => None,
        };
    }
    if name == "rustc" {
        if let Some(verbose) = rustc_version_args(args) {
            return Some(Fact::RustcVersion { verbose });
        }
        if let Some(target) = rustc_print_target_features_args(args) {
            return Some(Fact::RustcPrintTargetFeatures { target });
        }
        return None;
    }
    if probe::is_cargo_version(name, args) {
        return Some(Fact::CargoVersion);
    }
    if crate::c_tasks_probe::is_probe(program, args) {
        return Some(Fact::CcProbe { program, args });
    }
    if probe::is_c_tool(program) && COMPILERS.contains(&name) {
        return match args {
            [one] if COMPILER_PROBES.contains(one) => Some(Fact::CompilerVersion { program, arg: *one }),
            _ => None,
        };
    }
    None
}

/// The six version comparison operators `pkg-config` 0.29.2 accepts (`parse.c`).
fn is_operator(word: &str) -> bool {
    matches!(word, "=" | "<" | "<=" | ">" | ">=" | "!=")
}

/// Whether `word` is a plain module name or version token (non-empty, not a flag, no whitespace,
/// no comparison-operator character, no comma).
fn is_module_or_version(word: &str) -> bool {
    !word.is_empty() && !word.starts_with('-') && !word.chars().any(|c| c.is_whitespace() || matches!(c, '<' | '>' | '=' | '!' | ','))
}

/// State of the `pkg-config` module-list grammar across arguments (`parse.c` `parse_module_list`):
/// `module [op version]` specs separated by whitespace or commas, in single-arg or split-arg form.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ModuleParse {
    /// Start of input, or after a flag; next token must be a module name.
    Ready,
    /// Just saw `,`; a module name must follow (no trailing or double comma).
    AfterComma,
    /// Just saw a module name; next may be an operator, `,`, or another module name.
    AfterModule,
    /// Just saw a comparison operator; a version token must follow.
    ExpectVersion,
    /// Just saw a version token; next may be `,` or another module name (never a second operator).
    AfterVersion,
}

/// `pkg-config` with `args`. The flags known: `--version`, `--exists`, `--libs`, `--cflags`,
/// `--modversion`, `--static`, `--print-errors`, none taking a value; any other is refused.
/// Positional arguments carry module names with optional version constraints (`=`, `<`, `<=`,
/// `>`, `>=`, `!=`), comma- or space-separated, in single-arg (`"glib-2.0 >= 2.56"`) or
/// split-arg (`"glib-2.0"`, `">="`, `"2.56"`) form. Newlines and malformed constraints are
/// refused by name.
fn pkg_config<'a>(args: &[&str]) -> Result<FactAnswer<'a>, FactRefused<'a>> using alloc: Alloc<'a> {
    let (mut version, mut exists, mut output, mut print_errors) = (false, false, false, false);
    let mut modules = Scratch::new();
    let mut state = ModuleParse::Ready;
    let mut last_arg = "";

    for &arg in args {
        if arg.chars().any(|c| c.is_control() && c != '\t') {
            return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
        }
        if arg.starts_with('-') {
            if matches!(state, ModuleParse::ExpectVersion | ModuleParse::AfterComma) {
                return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
            }
            match arg {
                "--version" => version = true,
                "--exists" => exists = true,
                "--libs" | "--cflags" | "--modversion" => output = true,
                "--static" => {}
                "--print-errors" => print_errors = true,
                _ => return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) }),
            }
            state = ModuleParse::Ready;
            continue;
        }

        last_arg = arg;
        let mut saw_token = false;
        for (part_index, comma_part) in arg.split(',').enumerate() {
            if part_index > 0 {
                saw_token = true;
                match state {
                    ModuleParse::AfterModule | ModuleParse::AfterVersion => state = ModuleParse::AfterComma,
                    ModuleParse::Ready | ModuleParse::AfterComma | ModuleParse::ExpectVersion => {
                        return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
                    }
                }
            }
            for word in comma_part.split([' ', '\t']).filter(|w| !w.is_empty()) {
                saw_token = true;
                match state {
                    ModuleParse::Ready | ModuleParse::AfterComma | ModuleParse::AfterVersion => {
                        if !is_module_or_version(word) {
                            return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
                        }
                        modules.push(word);
                        state = ModuleParse::AfterModule;
                    }
                    ModuleParse::AfterModule => {
                        if is_operator(word) {
                            state = ModuleParse::ExpectVersion;
                        } else if is_module_or_version(word) {
                            modules.push(word);
                            state = ModuleParse::AfterModule;
                        } else {
                            return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
                        }
                    }
                    ModuleParse::ExpectVersion => {
                        if !is_module_or_version(word) {
                            return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
                        }
                        state = ModuleParse::AfterVersion;
                    }
                }
            }
        }
        if !saw_token {
            return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(arg) });
        }
    }

    if matches!(state, ModuleParse::ExpectVersion | ModuleParse::AfterComma) {
        return Err(FactRefused::PkgConfigArgs { arg: GuardedString::from_str(last_arg) });
    }
    if version {
        // main.c answers `--version` before it reads any module.
        let mut stdout = GuardedString::from_str(PKG_CONFIG_VERSION);
        stdout.push('\n');
        return Ok(FactAnswer { code: 0, stdout, stderr: GuardedString::new() });
    }
    if modules.is_empty() {
        // main.c: with no package names (including 0-arg `pkg-config`), pkg-config always prints
        // this message to stderr (even under `--exists`) and exits 1.
        return Ok(FactAnswer { code: 1, stdout: GuardedString::new(), stderr: GuardedString::from_str(NO_MODULES_STDERR) });
    }
    // main.c: errors are off by default for `--exists` and for no output option at all
    // (`--print-errors` turns them on), on for every output option.
    let loud = print_errors || (output && !exists);
    let mut stderr = GuardedString::new();
    if loud {
        for &module in modules.iter() {
            // pkg-config 0.29.2 prints the internal_get_package diagnostic followed by
            // the virtual:world package's requirement check.
            blaze_own::text::format_into(
                &mut stderr,
                core::format_args!(
                    "Package {module} was not found in the pkg-config search path.\n\
                     Perhaps you should add the directory containing `{module}.pc'\n\
                     to the PKG_CONFIG_PATH environment variable\n\
                     Package '{module}', required by 'virtual:world', not found\n",
                ),
            );
        }
    }
    Ok(FactAnswer { code: 1, stdout: GuardedString::new(), stderr })
}

fn joined<'a>(args: &[&str], by: char) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::new();
    for (at, arg) in args.iter().enumerate() {
        if at > 0 {
            out.push(by);
        }
        out.push_str(arg);
    }
    out
}

/// Answers a derived fact from the pins.
pub fn answer<'a>(fact: &Fact<'_>, pins: &Pins<'_>, alloc: Alloc<'a>) -> Result<FactAnswer<'a>, FactRefused<'a>> {
    match *fact {
        Fact::PkgConfig { args } => with alloc = alloc { pkg_config(args) },
        Fact::SwVers { args } => {
            if pins.macos_product_version.is_empty() || pins.macos_build_version.is_empty() {
                return Err(FactRefused::NoAppleUserland);
            }
            let value = match args {
                ["-productVersion"] => pins.macos_product_version,
                ["-buildVersion"] => pins.macos_build_version,
                ["-productName"] => MACOS_PRODUCT_NAME,
                _ => return Err(FactRefused::SwVersArgs { args: with alloc = alloc { joined(args, ' ') } }),
            };
            let mut stdout = GuardedString::from_str_in(value, alloc);
            stdout.push('\n');
            Ok(FactAnswer { code: 0, stdout, stderr: GuardedString::new_in(alloc) })
        }
        Fact::CompilerVersion { program, arg } => {
            let stdout = match arg {
                "--version" => GuardedString::from_str_in(pins.clang_version_text, alloc),
                "-dumpversion" | "-dumpfullversion" => {
                    let mut out = GuardedString::from_str_in(blaze_pins::RUSTC_LLVM, alloc);
                    out.push('\n');
                    out
                }
                _ => {
                    return Err(FactRefused::CompilerArgs {
                        program: GuardedString::from_str_in(program, alloc),
                        arg: GuardedString::from_str_in(arg, alloc),
                    });
                }
            };
            Ok(FactAnswer { code: 0, stdout, stderr: GuardedString::new_in(alloc) })
        }
        Fact::CcProbe { .. } => Err(FactRefused::TableProbe),
        Fact::RustcVersion { verbose } => {
            let host = if verbose {
                rustc_host_from_pins(pins).ok_or(FactRefused::RustcNoHost)?
            } else {
                ""
            };
            Ok(FactAnswer {
                code: 0,
                stdout: probe::version(verbose, host, alloc),
                stderr: GuardedString::new_in(alloc),
            })
        }
        Fact::RustcPrintTargetFeatures { target } => {
            let eff_target = match target {
                Some(t) => t,
                None => rustc_host_from_pins(pins).ok_or(FactRefused::RustcNoHost)?,
            };
            let stdout = (with alloc = alloc { probe::target_features(eff_target) })
                .ok_or_else(|| FactRefused::RustcTargetFeatures { target: GuardedString::from_str_in(eff_target, alloc) })?;
            Ok(FactAnswer { code: 0, stdout, stderr: GuardedString::new_in(alloc) })
        }
        Fact::CargoVersion => Ok(FactAnswer {
            code: 0,
            stdout: probe::cargo_version(alloc),
            stderr: GuardedString::new_in(alloc),
        }),
    }
}

/// The head of a per-probe compiler read subject:
/// `cc-probe\n<answerer 64-hex>\n<clang pin 64-hex>\n<probe key 64-hex>`.
pub const CC_PROBE_HEAD: &str = "cc-probe";

/// Stable 32-byte digest of a probe's SDK / sysroot identity (empty string on Linux with no
/// sysroot, or the macOS SDK identity hex).
pub fn sdk_id_digest(sdk_id: &str) -> [u8; 32] {
    blaze_ids::ContentId::of("blaze c-probe sdk id 1", sdk_id.as_bytes()).0
}

/// Parsed fields of a `cc-probe\n<answerer 64-hex>\n<clang 64-hex>\n<sdk 64-hex>\n<key 64-hex>`
/// read subject.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CcProbeSubject {
    pub answerer: blaze_ids::ContentId,
    pub clang: [u8; 32],
    pub sdk: [u8; 32],
    pub key: crate::c_tasks_probe::ProbeKey,
}

/// The read subject for a resolved compiler probe, binding the active answerer strategy, pinned
/// clang archive SHA-256, active SDK identity digest, and canonical [`crate::c_tasks_probe::ProbeKey`].
pub fn cc_probe_subject<'a>(
    answerer: &blaze_ids::ContentId,
    clang: &[u8; 32],
    sdk: &[u8; 32],
    key: &crate::c_tasks_probe::ProbeKey,
) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::with_capacity(CC_PROBE_HEAD.len() + 4 * 65);
    out.push_str(CC_PROBE_HEAD);
    let mut hex = [0u8; 64];
    for bytes in [&answerer.0, clang, sdk, &key.0.0] {
        out.push('\n');
        out.push_str(blaze_hex::encode_array_str(bytes, &mut hex));
    }
    out
}

/// Parses a `cc-probe\n<answerer 64-hex>\n<clang 64-hex>\n<sdk 64-hex>\n<key 64-hex>` read subject.
pub fn parse_cc_probe_subject(subject: &str) -> Option<CcProbeSubject> {
    let rest = subject.strip_prefix(CC_PROBE_HEAD)?.strip_prefix('\n')?;
    let mut parts = rest.split('\n');
    let answerer_hex = parts.next()?;
    let clang_hex = parts.next()?;
    let sdk_hex = parts.next()?;
    let key_hex = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    Some(CcProbeSubject {
        answerer: blaze_ids::ContentId(blaze_hex::decode_lower_array(answerer_hex.as_bytes()).ok()?),
        clang: blaze_hex::decode_lower_array(clang_hex.as_bytes()).ok()?,
        sdk: blaze_hex::decode_lower_array(sdk_hex.as_bytes()).ok()?,
        key: crate::c_tasks_probe::ProbeKey(blaze_ids::ContentId(blaze_hex::decode_lower_array(key_hex.as_bytes()).ok()?)),
    })
}

/// The fact's record subject for the script's read list (as D54's `git:` subjects): the whole
/// question, one field per line. `pkgconf` is recorded as `pkg-config`: both are answered alike.
pub fn subject<'a>(fact: &Fact<'_>) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::new();
    match *fact {
        Fact::PkgConfig { args } => {
            out.push_str("pkg-config");
            for arg in args {
                out.push('\n');
                out.push_str(arg);
            }
        }
        Fact::SwVers { args } => {
            out.push_str("sw_vers");
            for arg in args {
                out.push('\n');
                out.push_str(arg);
            }
        }
        Fact::CompilerVersion { program, arg } => {
            out.push_str("cc-version\n");
            out.push_str(name_of(program));
            out.push('\n');
            out.push_str(arg);
        }
        Fact::CcProbe { program, args } => {
            out.push_str("cc-probe\n");
            out.push_str(name_of(program));
            for arg in args {
                out.push('\n');
                out.push_str(arg);
            }
        }
        Fact::RustcVersion { verbose } => {
            out.push_str(if verbose { "rustc\n--version\n--verbose" } else { "rustc\n--version" });
        }
        Fact::RustcPrintTargetFeatures { target } => {
            out.push_str("rustc\n--print\ntarget-features");
            if let Some(t) = target {
                out.push_str("\n--target\n");
                out.push_str(t);
            }
        }
        Fact::CargoVersion => {
            out.push_str("cargo\n--version");
        }
    }
    out
}
