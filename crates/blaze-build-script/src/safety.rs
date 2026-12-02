//! Static zero-`unsafe` build-script closure verifier and sealed [`ScriptSafety`] proof type
//! (Rules 73/74: type-then-lint-then-rule, verify-once).
//!
//! Before a build script is compiled or executed, [`verify_closure_safety`] scans every
//! non-blessed crate (`krate_idx < untrusted_count`) in its compilation closure for all 13
//! forbidden [`UnsafeConstruct`] classes using a token-accurate lexical Rust scanner
//! ([`scan_source_for_unsafe`]).
//!
//! - When zero forbidden constructs exist anywhere in the untrusted closure, it mints
//!   [`ScriptSafety::VerifiedSafe`] carrying a deterministic BLAKE3 `closure_proof`
//!   ([`ContentId`]) over all verified untrusted crates and source files.
//! - When forbidden constructs exist and every offending crate (or the build-script package
//!   itself) is covered by an explicit [`AllowlistGrant`], it mints
//!   [`ScriptSafety::AllowlistedUnsafe`].
//! - Otherwise, it refuses with [`SafetyRefusal`], naming the offending crate, `file:line:col`,
//!   construct kind, and actionable `[workspace.metadata.blaze.unsafe-scripts]` /
//!   `--allow-unsafe-script` guidance.
//!
//! Both variants of [`ScriptSafety`] are `#[non_exhaustive]` and hold distinct private-field
//! seal types ([`VerifiedSeal`], [`AllowlistSeal`]), so no caller outside this module can
//! fabricate a proof or upgrade an allowlist grant into a zero-`unsafe` proof.

#![blaze::sans_io]
#![deny(blaze::std_use)]

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::{AString, AVec, Alloc, String, Vec};

/// BLAKE3 domain tag for [`ScriptSafety::VerifiedSafe`]'s `closure_proof` (Rule 21).
pub const CLOSURE_PROOF_DOMAIN: &str = "blaze v2 build-script safety proof 1";

/// Maximum number of offending sites retained in one [`SafetyRefusal`] (Rule 18).
pub const MAX_REPORTED_SITES: usize = 32;

/// One of the 13 Rust constructs forbidden in un-allowlisted build-script closures.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum UnsafeConstruct {
    /// `unsafe { ... }` or scoped `unsafe(...) { ... }` block.
    UnsafeBlock = 0,
    /// `unsafe fn` (including `unsafe const fn`, `unsafe async fn`, `unsafe extern ... fn`).
    UnsafeFn = 1,
    /// `unsafe impl` (including `unsafe default impl`).
    UnsafeImpl = 2,
    /// `unsafe trait` (including `unsafe auto trait`).
    UnsafeTrait = 3,
    /// `extern { ... }`, `extern "<abi>" { ... }`, or `unsafe extern "<abi>" { ... }`.
    ExternBlock = 4,
    /// `extern fn` or non-`"Rust"` `extern "<abi>" fn`.
    ExternFn = 5,
    /// `#[link(...)]` or `#[linkage = ...]`.
    LinkAttr = 6,
    /// `#[no_mangle]` or `#[export_name = ...]`.
    ExportAttr = 7,
    /// `#[link_section = ...]`.
    LinkSection = 8,
    /// `asm!(...)` or `naked_asm!(...)`.
    InlineAsm = 9,
    /// `global_asm!(...)`.
    GlobalAsm = 10,
    /// `static mut`.
    StaticMut = 11,
    /// Edition 2024 `#[unsafe(...)]` or bare `#[naked]` unsafe attribute.
    UnsafeAttr = 12,
}

impl UnsafeConstruct {
    /// Every [`UnsafeConstruct`] variant in canonical order.
    pub const ALL: [UnsafeConstruct; 13] = [
        UnsafeConstruct::UnsafeBlock,
        UnsafeConstruct::UnsafeFn,
        UnsafeConstruct::UnsafeImpl,
        UnsafeConstruct::UnsafeTrait,
        UnsafeConstruct::ExternBlock,
        UnsafeConstruct::ExternFn,
        UnsafeConstruct::LinkAttr,
        UnsafeConstruct::ExportAttr,
        UnsafeConstruct::LinkSection,
        UnsafeConstruct::InlineAsm,
        UnsafeConstruct::GlobalAsm,
        UnsafeConstruct::StaticMut,
        UnsafeConstruct::UnsafeAttr,
    ];

    /// Stable single-byte discriminant tag.
    #[inline]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Human-readable construct label for diagnostics.
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            UnsafeConstruct::UnsafeBlock => "`unsafe` block",
            UnsafeConstruct::UnsafeFn => "`unsafe fn`",
            UnsafeConstruct::UnsafeImpl => "`unsafe impl`",
            UnsafeConstruct::UnsafeTrait => "`unsafe trait`",
            UnsafeConstruct::ExternBlock => "`extern` block",
            UnsafeConstruct::ExternFn => "foreign `extern` fn",
            UnsafeConstruct::LinkAttr => "`#[link]`/`#[linkage]` attribute",
            UnsafeConstruct::ExportAttr => "`#[no_mangle]`/`#[export_name]` attribute",
            UnsafeConstruct::LinkSection => "`#[link_section]` attribute",
            UnsafeConstruct::InlineAsm => "inline assembly (`asm!`/`naked_asm!`)",
            UnsafeConstruct::GlobalAsm => "global assembly (`global_asm!`)",
            UnsafeConstruct::StaticMut => "`static mut`",
            UnsafeConstruct::UnsafeAttr => "unsafe attribute (`#[unsafe(..)]`/`#[naked]`)",
        }
    }
}

impl fmt::Display for UnsafeConstruct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// One finding within a single scanned source file, with 1-based `(line, col)` coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SourceFinding {
    pub line: u32,
    pub col: u32,
    pub kind: UnsafeConstruct,
}

/// One concrete occurrence of a forbidden [`UnsafeConstruct`] in an untrusted closure crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnsafeSite<'a> {
    pub package: AString<'a>,
    pub version: AString<'a>,
    pub crate_name: AString<'a>,
    pub file: AString<'a>,
    pub line: u32,
    pub col: u32,
    pub kind: UnsafeConstruct,
}

impl fmt::Display for UnsafeSite<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} v{} (crate `{}`) at {}:{}:{}: {}",
            self.package.as_str(),
            self.version.as_str(),
            self.crate_name.as_str(),
            self.file.as_str(),
            self.line,
            self.col,
            self.kind
        )
    }
}

/// Where an explicit unsafe-script allowlist grant originated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AllowlistSource {
    /// Configured under `[workspace.metadata.blaze.unsafe-scripts]` in `Cargo.toml`.
    Manifest,
    /// Passed via `--allow-unsafe-script=<pkg>[@<version>]` on the CLI.
    CliFlag,
    /// Passed via global CLI opt-in (`--allow-unsafe-scripts` / `--allow-unsafe`).
    CliAllUnsafe,
}

impl AllowlistSource {
    /// Human-readable description of this grant origin.
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            AllowlistSource::Manifest => "[workspace.metadata.blaze.unsafe-scripts]",
            AllowlistSource::CliFlag => "--allow-unsafe-script",
            AllowlistSource::CliAllUnsafe => "--allow-unsafe-scripts",
        }
    }
}

impl fmt::Display for AllowlistSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// One explicit allowlist entry authorizing an unsafe build script or untrusted closure crate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllowlistGrant<'a> {
    /// Package name (`"cc"`, `"my-crate"`, ...); ignored when `source == CliAllUnsafe`.
    pub package: &'a str,
    /// Optional exact package version (`Some("1.0.90")`). `None` matches any version.
    pub version: Option<&'a str>,
    /// Where this grant came from.
    pub source: AllowlistSource,
    /// Optional human-readable rationale (for example from manifest metadata).
    pub reason: Option<&'a str>,
}

impl AllowlistGrant<'_> {
    /// Returns `true` iff this grant authorizes `(package, version)`.
    #[inline]
    pub fn matches(&self, package: &str, version: &str) -> bool {
        match self.source {
            AllowlistSource::CliAllUnsafe => true,
            AllowlistSource::Manifest | AllowlistSource::CliFlag => {
                self.package == package && self.version.is_none_or(|wanted| wanted == version)
            }
        }
    }
}

/// One Rust source file in a build-script compilation closure.
#[derive(Clone, Copy, Debug)]
pub struct ClosureFile<'a> {
    /// Crate-relative or package-relative path (never a machine-specific host path, Rule 21).
    pub path: &'a str,
    /// Full UTF-8 source text of the file.
    pub source: &'a str,
}

/// One crate in a build-script compilation closure.
#[derive(Clone, Copy, Debug)]
pub struct ClosureCrate<'a> {
    pub package: &'a str,
    pub version: &'a str,
    pub crate_name: &'a str,
    pub files: &'a [ClosureFile<'a>],
}

/// Inputs to [`verify_closure_safety`].
#[derive(Clone, Copy, Debug)]
pub struct ClosureSafetyInput<'a> {
    /// Package owning the build script.
    pub script_package: &'a str,
    /// Version of the package owning the build script.
    pub script_version: &'a str,
    /// Crates in the compilation closure. Indices `0..untrusted_count` are non-blessed crates
    /// verified for zero `unsafe`; indices `untrusted_count..` are trusted platform crates
    /// (`core`, `alloc`, `std`, `bstd`, etc.) from the verified sysroot.
    pub crates: &'a [ClosureCrate<'a>],
    /// Number of leading untrusted crates in `crates`. Every crate with
    /// `krate_idx < untrusted_count` is scanned.
    pub untrusted_count: usize,
    /// Explicit manifest / CLI allowlist grants.
    pub allowlist: &'a [AllowlistGrant<'a>],
}

/// Unforgeable zero-sized witness token for [`ScriptSafety::VerifiedSafe`].
///
/// The private unit field prevents construction outside [`crate::safety`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifiedSeal(());

/// Unforgeable zero-sized witness token for [`ScriptSafety::AllowlistedUnsafe`].
///
/// Distinct from [`VerifiedSeal`] so an allowlisted grant can never be forged into a
/// zero-`unsafe` verification proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AllowlistSeal(());

/// Sealed safety proof produced ONLY by [`verify_closure_safety`] (Rules 73/74).
///
/// Both variants are `#[non_exhaustive]` and carry private-constructor seal tokens, so code
/// outside `blaze_build_script::safety` cannot fabricate either variant while still matching
/// exhaustively without a wildcard arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScriptSafety<'a> {
    /// Zero forbidden `unsafe`/FFI/asm constructs exist anywhere in the untrusted closure.
    #[non_exhaustive]
    VerifiedSafe {
        closure_proof: ContentId,
        seal: VerifiedSeal,
    },
    /// At least one forbidden construct exists, and every finding is authorized by an explicit
    /// allowlist grant.
    #[non_exhaustive]
    AllowlistedUnsafe {
        grant: AllowlistSource,
        reason: Option<AString<'a>>,
        first_site: UnsafeSite<'a>,
        seal: AllowlistSeal,
    },
}

impl<'a> ScriptSafety<'a> {
    /// Returns `true` iff the entire untrusted closure verified with zero forbidden constructs.
    #[inline]
    pub const fn is_verified_safe(&self) -> bool {
        matches!(self, ScriptSafety::VerifiedSafe { .. })
    }

    /// Returns the deterministic BLAKE3 closure proof when [`ScriptSafety::VerifiedSafe`].
    #[inline]
    pub const fn closure_proof(&self) -> Option<ContentId> {
        match self {
            ScriptSafety::VerifiedSafe { closure_proof, .. } => Some(*closure_proof),
            ScriptSafety::AllowlistedUnsafe { .. } => None,
        }
    }

    /// Returns the authorizing [`AllowlistSource`] when [`ScriptSafety::AllowlistedUnsafe`].
    #[inline]
    pub const fn allowlist_grant(&self) -> Option<AllowlistSource> {
        match self {
            ScriptSafety::VerifiedSafe { .. } => None,
            ScriptSafety::AllowlistedUnsafe { grant, .. } => Some(*grant),
        }
    }

    /// Returns the first offending [`UnsafeSite`] when [`ScriptSafety::AllowlistedUnsafe`].
    #[inline]
    pub fn first_site(&self) -> Option<&UnsafeSite<'a>> {
        match self {
            ScriptSafety::VerifiedSafe { .. } => None,
            ScriptSafety::AllowlistedUnsafe { first_site, .. } => Some(first_site),
        }
    }

    /// Returns the allowlist rationale, if any, when [`ScriptSafety::AllowlistedUnsafe`].
    #[inline]
    pub fn reason(&self) -> Option<&str> {
        match self {
            ScriptSafety::VerifiedSafe { .. } => None,
            ScriptSafety::AllowlistedUnsafe { reason, .. } => reason.as_ref().map(String::as_str),
        }
    }
}

/// Refusal returned by [`verify_closure_safety`] when one or more untrusted crates contain
/// forbidden constructs without a matching allowlist grant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafetyRefusal<'a> {
    pub script_package: AString<'a>,
    pub script_version: AString<'a>,
    /// Uncovered offending sites in deterministic scan order, bounded by [`MAX_REPORTED_SITES`].
    pub sites: AVec<'a, UnsafeSite<'a>>,
    /// Total number of uncovered offending sites across the untrusted closure.
    pub total_sites: usize,
}

impl fmt::Display for SafetyRefusal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "refused build script for `{}` v{}: found {} forbidden unsafe construct(s) in untrusted closure:",
            self.script_package.as_str(),
            self.script_version.as_str(),
            self.total_sites
        )?;
        for site in self.sites.iter() {
            writeln!(f, "  - {site}")?;
        }
        if self.total_sites > self.sites.len() {
            writeln!(f, "  ... and {} more site(s)", self.total_sites - self.sites.len())?;
        }
        let pkg = self.script_package.as_str();
        if let Some(first) = self.sites.first()
            && first.package.as_str() != pkg
        {
            write!(
                f,
                "to allow this build script explicitly, add `{pkg}` (or `{}`) under `[workspace.metadata.blaze.unsafe-scripts]` in Cargo.toml, or pass `--allow-unsafe-script={pkg}` (or `--allow-unsafe-script={}@{}`)",
                first.package.as_str(),
                first.package.as_str(),
                first.version.as_str(),
            )
        } else {
            write!(
                f,
                "to allow this build script explicitly, add `{pkg}` under `[workspace.metadata.blaze.unsafe-scripts]` in Cargo.toml, or pass `--allow-unsafe-script={pkg}`"
            )
        }
    }
}

/// Verifies every non-blessed crate (`krate_idx < input.untrusted_count`) in a build-script
/// closure and mints the sealed [`ScriptSafety`] proof or returns [`SafetyRefusal`].
///
/// - Returns `Ok(ScriptSafety::VerifiedSafe { closure_proof, .. })` **only** when zero
///   forbidden constructs exist across every untrusted crate in `0..input.untrusted_count`.
/// - Returns `Ok(ScriptSafety::AllowlistedUnsafe { .. })` when findings exist and every
///   offending crate (or the build script itself) is authorized by `input.allowlist`.
/// - Returns `Err(SafetyRefusal)` naming every uncovered crate/file:line:col and the exact
///   allowlist remedies otherwise.
pub fn verify_closure_safety<'a>(
    input: &ClosureSafetyInput<'_>,
    alloc: Alloc<'a>,
) -> Result<ScriptSafety<'a>, SafetyRefusal<'a>> {
    let mut hasher = Hasher::new(CLOSURE_PROOF_DOMAIN);
    let untrusted_len = input.untrusted_count.min(input.crates.len());
    hasher
        .part(input.script_package.as_bytes())
        .part(input.script_version.as_bytes())
        .update(&u64::try_from(untrusted_len).unwrap_or(u64::MAX).to_le_bytes());

    let mut first_covered: Option<(AllowlistSource, Option<&str>, UnsafeSite<'a>)> = None;
    let mut uncovered_sites: AVec<'a, UnsafeSite<'a>> = Vec::new_in(alloc);
    let mut uncovered_total: usize = 0;

    for (krate_idx, krate) in input.crates.iter().enumerate() {
        if krate_idx >= input.untrusted_count {
            break;
        }
        hasher
            .part(krate.package.as_bytes())
            .part(krate.version.as_bytes())
            .part(krate.crate_name.as_bytes())
            .update(&u64::try_from(krate.files.len()).unwrap_or(u64::MAX).to_le_bytes());

        let crate_grant = find_matching_grant(
            input.allowlist,
            input.script_package,
            input.script_version,
            krate.package,
            krate.version,
        );

        for file in krate.files {
            hasher.part(file.path.as_bytes()).part(file.source.as_bytes());

            scan_source_for_unsafe_into(file.source, |hit| {
                match crate_grant {
                    Some(grant) => {
                        if first_covered.is_none() {
                            first_covered = Some((
                                grant.source,
                                grant.reason,
                                make_site(krate, file.path, hit, alloc),
                            ));
                        }
                    }
                    None => {
                        uncovered_total += 1;
                        if uncovered_sites.len() < MAX_REPORTED_SITES {
                            uncovered_sites.push(make_site(krate, file.path, hit, alloc));
                        }
                    }
                }
            });
        }
    }

    if uncovered_total > 0 {
        return Err(SafetyRefusal {
            script_package: String::from_str_in(input.script_package, alloc),
            script_version: String::from_str_in(input.script_version, alloc),
            sites: uncovered_sites,
            total_sites: uncovered_total,
        });
    }

    if let Some((grant, reason, first_site)) = first_covered {
        return Ok(ScriptSafety::AllowlistedUnsafe {
            grant,
            reason: reason.map(|r| String::from_str_in(r, alloc)),
            first_site,
            seal: AllowlistSeal(()),
        });
    }

    Ok(ScriptSafety::VerifiedSafe {
        closure_proof: hasher.finish(),
        seal: VerifiedSeal(()),
    })
}

fn make_site<'a>(
    krate: &ClosureCrate<'_>,
    file_path: &str,
    hit: SourceFinding,
    alloc: Alloc<'a>,
) -> UnsafeSite<'a> {
    UnsafeSite {
        package: String::from_str_in(krate.package, alloc),
        version: String::from_str_in(krate.version, alloc),
        crate_name: String::from_str_in(krate.crate_name, alloc),
        file: String::from_str_in(file_path, alloc),
        line: hit.line,
        col: hit.col,
        kind: hit.kind,
    }
}

/// Finds the highest-precedence grant covering `(krate_package, krate_version)` within
/// `(script_package, script_version)`:
/// 1. Specific `Manifest` / `CliFlag` grant matching the offending crate directly;
/// 2. Specific `Manifest` / `CliFlag` grant matching the owning build-script package;
/// 3. Global `CliAllUnsafe` grant.
fn find_matching_grant<'a>(
    allowlist: &'a [AllowlistGrant<'a>],
    script_package: &str,
    script_version: &str,
    krate_package: &str,
    krate_version: &str,
) -> Option<&'a AllowlistGrant<'a>> {
    if let Some(g) = allowlist.iter().find(|g| {
        g.source != AllowlistSource::CliAllUnsafe && g.matches(krate_package, krate_version)
    }) {
        return Some(g);
    }
    if let Some(g) = allowlist.iter().find(|g| {
        g.source != AllowlistSource::CliAllUnsafe && g.matches(script_package, script_version)
    }) {
        return Some(g);
    }
    allowlist.iter().find(|g| g.source == AllowlistSource::CliAllUnsafe)
}

/// Scans a Rust source file for all 13 [`UnsafeConstruct`] classes, returning every finding
/// with exact 1-based `(line, col)` coordinates in `alloc`.
pub fn scan_source_for_unsafe<'a>(src: &str, alloc: Alloc<'a>) -> AVec<'a, SourceFinding> {
    let mut out = Vec::new_in(alloc);
    scan_source_for_unsafe_into(src, |hit| out.push(hit));
    out
}

/// Zero-allocation streaming form of [`scan_source_for_unsafe`]: invokes `on_finding` for each
/// forbidden construct in source order.
pub fn scan_source_for_unsafe_into(src: &str, mut on_finding: impl FnMut(SourceFinding)) {
    let mut lexer = Lexer::new(src);
    let mut scan = TokenScan::new();
    while let Some(tok) = lexer.next_token() {
        scan.feed(tok, &mut on_finding);
    }
    scan.finish(&mut on_finding);
}

// ---------------------------------------------------------------------------------------------
// Lexical Rust scanner (pure `#![no_std]`, O(N), zero allocations, zero recursion)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind<'s> {
    Ident(&'s str),
    RawIdent(&'s str),
    StringLit { is_rust_abi: bool },
    Lifetime,
    Pound,
    Bang,
    LParen,
    RParen,
    LBrack,
    RBrack,
    LCurly,
    RCurly,
    Comma,
    Colon,
    Other,
}

#[derive(Clone, Copy, Debug)]
struct Token<'s> {
    kind: TokenKind<'s>,
    line: u32,
    col: u32,
}

struct Lexer<'s> {
    src: &'s str,
    bytes: &'s [u8],
    pos: usize,
    line: u32,
    col: u32,
}

impl<'s> Lexer<'s> {
    fn new(src: &'s str) -> Lexer<'s> {
        let mut lexer = Lexer { src, bytes: src.as_bytes(), pos: 0, line: 1, col: 1 };
        // Skip optional UTF-8 BOM at offset 0.
        if lexer.bytes.starts_with(b"\xEF\xBB\xBF") {
            lexer.pos = 3;
        }
        // Skip optional shebang (`#!...` at offset 0 that is not an inner attribute `#![...]`).
        if lexer.bytes.get(lexer.pos..).is_some_and(|rest| rest.starts_with(b"#!"))
            && !is_inner_attr_after_shebang_prefix(&lexer.bytes[lexer.pos + 2..])
        {
            lexer.skip_line_comment();
        }
        lexer
    }

    #[inline]
    fn peek_byte(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn peek_byte_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    #[inline]
    fn peek_char(&self) -> Option<char> {
        self.src.get(self.pos..)?.chars().next()
    }

    #[inline]
    fn bump_char(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.pos += ch.len_utf8();
        if ch == '\n' {
            self.line = self.line.saturating_add(1);
            self.col = 1;
        } else {
            self.col = self.col.saturating_add(1);
        }
        Some(ch)
    }

    #[inline]
    fn bump_ascii(&mut self, n: usize) {
        self.pos += n;
        self.col = self.col.saturating_add(u32::try_from(n).unwrap_or(u32::MAX));
    }

    fn skip_line_comment(&mut self) {
        while let Some(ch) = self.bump_char() {
            if ch == '\n' {
                break;
            }
        }
    }

    fn skip_block_comment(&mut self) {
        // Opening `/*` already consumed. Rust block comments nest.
        let mut depth: u32 = 1;
        while depth > 0 && self.pos < self.bytes.len() {
            if self.peek_byte() == Some(b'/') && self.peek_byte_at(1) == Some(b'*') {
                self.bump_ascii(2);
                depth = depth.saturating_add(1);
            } else if self.peek_byte() == Some(b'*') && self.peek_byte_at(1) == Some(b'/') {
                self.bump_ascii(2);
                depth -= 1;
            } else {
                let _ = self.bump_char();
            }
        }
    }

    fn skip_trivia(&mut self) {
        loop {
            match self.peek_byte() {
                Some(b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c) => {
                    let _ = self.bump_char();
                }
                Some(b'/') => match self.peek_byte_at(1) {
                    Some(b'/') => {
                        self.bump_ascii(2);
                        self.skip_line_comment();
                    }
                    Some(b'*') => {
                        self.bump_ascii(2);
                        self.skip_block_comment();
                    }
                    _ => return,
                },
                Some(b) if !b.is_ascii() => {
                    if self.peek_char().is_some_and(char::is_whitespace) {
                        let _ = self.bump_char();
                    } else {
                        return;
                    }
                }
                _ => return,
            }
        }
    }

    /// Consumes a double-quoted string whose opening `"` has already been consumed.
    /// Returns the raw slice between the opening and closing quotes.
    fn scan_quoted_string_body(&mut self) -> &'s str {
        let start = self.pos;
        while let Some(ch) = self.bump_char() {
            match ch {
                '\\' => {
                    let _ = self.bump_char();
                }
                '"' => {
                    return &self.src[start..self.pos - 1];
                }
                _ => {}
            }
        }
        &self.src[start..self.pos]
    }

    /// Consumes a raw string whose prefix (`r###"`) has already been consumed.
    /// Returns the slice between the opening and closing quotes.
    fn scan_raw_string_body(&mut self, hashes: usize) -> &'s str {
        let start = self.pos;
        while let Some(ch) = self.bump_char() {
            if ch == '"' {
                let close_quote_end = self.pos;
                if self
                    .pos
                    .checked_add(hashes)
                    .and_then(|end| self.bytes.get(self.pos..end))
                    .is_some_and(|s| s.iter().all(|&b| b == b'#'))
                {
                    self.bump_ascii(hashes);
                    return &self.src[start..close_quote_end - 1];
                }
            }
        }
        &self.src[start..self.pos]
    }

    /// Checks whether `bytes[from..]` begins with zero or more `#` followed by `"`.
    fn raw_string_hashes_at(&self, from: usize) -> Option<usize> {
        let mut idx = from;
        while self.bytes.get(idx) == Some(&b'#') {
            idx += 1;
        }
        if self.bytes.get(idx) == Some(&b'"') {
            Some(idx - from)
        } else {
            None
        }
    }

    /// Consumes a char or byte-char literal after its opening `'` (when known to be a literal).
    fn scan_escaped_char_lit(&mut self) {
        // Opening `'` already consumed, next char is `\`.
        let _ = self.bump_char(); // `\`
        let _ = self.bump_char(); // escaped char
        while let Some(ch) = self.bump_char() {
            if ch == '\'' || ch == '\n' {
                break;
            }
        }
    }

    fn scan_ident_tail(&mut self, start: usize) -> &'s str {
        while let Some(ch) = self.peek_char() {
            if is_ident_continue(ch) {
                let _ = self.bump_char();
            } else {
                break;
            }
        }
        &self.src[start..self.pos]
    }

    fn next_token(&mut self) -> Option<Token<'s>> {
        self.skip_trivia();
        let line = self.line;
        let col = self.col;
        let b = self.peek_byte()?;

        let kind = match b {
            b'"' => {
                self.bump_ascii(1);
                let body = self.scan_quoted_string_body();
                TokenKind::StringLit { is_rust_abi: body == "Rust" }
            }
            b'\'' => self.lex_quote(),
            b'b' => self.lex_b_prefix(),
            b'c' => self.lex_c_prefix(),
            b'r' => self.lex_r_prefix(),
            b'#' => {
                self.bump_ascii(1);
                TokenKind::Pound
            }
            b'!' => {
                self.bump_ascii(1);
                TokenKind::Bang
            }
            b'(' => {
                self.bump_ascii(1);
                TokenKind::LParen
            }
            b')' => {
                self.bump_ascii(1);
                TokenKind::RParen
            }
            b'[' => {
                self.bump_ascii(1);
                TokenKind::LBrack
            }
            b']' => {
                self.bump_ascii(1);
                TokenKind::RBrack
            }
            b'{' => {
                self.bump_ascii(1);
                TokenKind::LCurly
            }
            b'}' => {
                self.bump_ascii(1);
                TokenKind::RCurly
            }
            b',' => {
                self.bump_ascii(1);
                TokenKind::Comma
            }
            b':' => {
                self.bump_ascii(1);
                TokenKind::Colon
            }
            _ => {
                let start = self.pos;
                let ch = self.bump_char()?;
                if is_ident_start(ch) {
                    TokenKind::Ident(self.scan_ident_tail(start))
                } else {
                    TokenKind::Other
                }
            }
        };

        Some(Token { kind, line, col })
    }

    fn lex_quote(&mut self) -> TokenKind<'s> {
        self.bump_ascii(1); // consume `'`
        match self.peek_char() {
            Some('\\') => {
                self.scan_escaped_char_lit();
                TokenKind::Other
            }
            Some(ch) if ch != '\n' && ch != '\r' && ch != '\'' => {
                let after_ch = self.pos + ch.len_utf8();
                if self.bytes.get(after_ch) == Some(&b'\'') {
                    // Single-character literal `'x'`.
                    let _ = self.bump_char();
                    self.bump_ascii(1);
                    TokenKind::Other
                } else if ch == 'r'
                    && self.bytes.get(after_ch) == Some(&b'#')
                    && self.src.get(after_ch + 1..).and_then(|s| s.chars().next()).is_some_and(is_ident_start)
                {
                    // Raw lifetime `'r#ident`.
                    self.bump_ascii(2); // `r#`
                    let start = self.pos;
                    let _ = self.bump_char();
                    let _ = self.scan_ident_tail(start);
                    TokenKind::Lifetime
                } else if is_ident_start(ch) {
                    // Lifetime `'a`, `'static`, `'_`.
                    let start = self.pos;
                    let _ = self.bump_char();
                    let _ = self.scan_ident_tail(start);
                    TokenKind::Lifetime
                } else {
                    TokenKind::Other
                }
            }
            _ => TokenKind::Other,
        }
    }

    fn lex_b_prefix(&mut self) -> TokenKind<'s> {
        match self.peek_byte_at(1) {
            Some(b'"') => {
                self.bump_ascii(2);
                let _ = self.scan_quoted_string_body();
                TokenKind::Other
            }
            Some(b'\'') => {
                self.bump_ascii(2);
                if self.peek_byte() == Some(b'\\') {
                    self.scan_escaped_char_lit();
                } else if let Some(ch) = self.bump_char()
                    && ch != '\n'
                    && self.peek_byte() == Some(b'\'')
                {
                    self.bump_ascii(1);
                }
                TokenKind::Other
            }
            Some(b'r') => {
                if let Some(hashes) = self.raw_string_hashes_at(self.pos + 2) {
                    self.bump_ascii(2 + hashes + 1);
                    let _ = self.scan_raw_string_body(hashes);
                    return TokenKind::Other;
                }
                let start = self.pos;
                self.bump_ascii(1);
                TokenKind::Ident(self.scan_ident_tail(start))
            }
            _ => {
                let start = self.pos;
                self.bump_ascii(1);
                TokenKind::Ident(self.scan_ident_tail(start))
            }
        }
    }

    fn lex_c_prefix(&mut self) -> TokenKind<'s> {
        match self.peek_byte_at(1) {
            Some(b'"') => {
                self.bump_ascii(2);
                let _ = self.scan_quoted_string_body();
                TokenKind::Other
            }
            Some(b'r') => {
                if let Some(hashes) = self.raw_string_hashes_at(self.pos + 2) {
                    self.bump_ascii(2 + hashes + 1);
                    let _ = self.scan_raw_string_body(hashes);
                    return TokenKind::Other;
                }
                let start = self.pos;
                self.bump_ascii(1);
                TokenKind::Ident(self.scan_ident_tail(start))
            }
            _ => {
                let start = self.pos;
                self.bump_ascii(1);
                TokenKind::Ident(self.scan_ident_tail(start))
            }
        }
    }

    fn lex_r_prefix(&mut self) -> TokenKind<'s> {
        if let Some(hashes) = self.raw_string_hashes_at(self.pos + 1) {
            self.bump_ascii(1 + hashes + 1);
            let body = self.scan_raw_string_body(hashes);
            return TokenKind::StringLit { is_rust_abi: body == "Rust" };
        }
        if self.peek_byte_at(1) == Some(b'#')
            && self.src.get(self.pos + 2..).and_then(|s| s.chars().next()).is_some_and(is_ident_start)
        {
            self.bump_ascii(2); // `r#`
            let start = self.pos;
            let _ = self.bump_char();
            return TokenKind::RawIdent(self.scan_ident_tail(start));
        }
        let start = self.pos;
        self.bump_ascii(1);
        TokenKind::Ident(self.scan_ident_tail(start))
    }
}

fn is_inner_attr_after_shebang_prefix(after_bang: &[u8]) -> bool {
    for &b in after_bang {
        match b {
            b' ' | b'\t' => {}
            b'[' => return true,
            _ => return false,
        }
    }
    false
}

#[inline]
fn is_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_' || (!ch.is_ascii() && ch.is_alphabetic())
}

#[inline]
fn is_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || (!ch.is_ascii() && ch.is_alphanumeric())
}

// ---------------------------------------------------------------------------------------------
// Token state machine detecting all 13 `UnsafeConstruct` classes
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum After {
    Nothing,
    /// Saw `unsafe` outside an attribute.
    Unsafe { line: u32, col: u32 },
    /// Saw `unsafe(` outside an attribute (blaze scoped `unsafe(caps) { ... }`).
    UnsafeScoped { line: u32, col: u32, depth: u32 },
    /// Saw `extern` (optionally preceded by `unsafe`) and optionally an ABI string.
    Extern {
        unsafe_at: Option<(u32, u32)>,
        extern_at: (u32, u32),
        abi_is_rust: Option<bool>,
    },
    /// Saw `static` outside an attribute: a following `mut` is `StaticMut`.
    Static { line: u32, col: u32 },
    /// Saw `asm`, `naked_asm`, or `global_asm`.
    AsmName { kind: UnsafeConstruct, line: u32, col: u32 },
    /// Saw `asm!`, `naked_asm!`, or `global_asm!`.
    AsmBang { kind: UnsafeConstruct, line: u32, col: u32 },
    /// Saw `#` or `#!`: a following `[` opens an attribute.
    Pound,
}

#[derive(Clone, Copy, Debug)]
enum AttrHead {
    Expect,
    Unsafe,
    Name {
        construct: Option<UnsafeConstruct>,
        is_cfg_attr: bool,
        line: u32,
        col: u32,
    },
    Done,
}

#[derive(Clone, Copy, Debug)]
struct InAttr {
    depth: u32,
    /// Bit `d` is set when a comma at delimiter depth `d` starts a new attribute name
    /// (inside `cfg_attr(predicate, attr1, attr2, ...)`).
    cfg_attr_heads: u64,
    /// Delimiter depth of an active `unsafe(...)` attribute wrapper, if any.
    unsafe_wrapper_depth: Option<u32>,
    head: AttrHead,
}

impl InAttr {
    fn feed(&mut self, tok: Token<'_>, on_finding: &mut impl FnMut(SourceFinding)) {
        let mut opens_cfg_attr = false;
        if let AttrHead::Name { construct, is_cfg_attr, line, col } = self.head {
            self.head = AttrHead::Done;
            match tok.kind {
                // Path-qualified attribute (`#[clippy::...]`, `#[rustfmt::...]`), not bare built-in.
                TokenKind::Colon => {}
                TokenKind::LParen if is_cfg_attr => opens_cfg_attr = true,
                _ => {
                    if let Some(kind) = construct {
                        // Avoid duplicating `UnsafeAttr` when `naked` appears inside `#[unsafe(naked)]`.
                        let already_reported_unsafe_attr =
                            kind == UnsafeConstruct::UnsafeAttr && self.unsafe_wrapper_depth.is_some();
                        if !already_reported_unsafe_attr {
                            on_finding(SourceFinding { line, col, kind });
                        }
                    }
                }
            }
        }

        match tok.kind {
            TokenKind::LParen | TokenKind::LBrack | TokenKind::LCurly => {
                self.depth = self.depth.saturating_add(1);
                if opens_cfg_attr {
                    match 1u64.checked_shl(self.depth) {
                        Some(bit) => self.cfg_attr_heads |= bit,
                        None => {
                            // Fail-closed if `cfg_attr` is nested past 63 delimiter levels.
                            on_finding(SourceFinding {
                                line: tok.line,
                                col: tok.col,
                                kind: UnsafeConstruct::UnsafeAttr,
                            });
                        }
                    }
                }
                if matches!(self.head, AttrHead::Unsafe) && tok.kind == TokenKind::LParen {
                    self.unsafe_wrapper_depth = Some(self.depth);
                    self.head = AttrHead::Expect;
                }
            }
            TokenKind::RParen | TokenKind::RBrack | TokenKind::RCurly => {
                if self.unsafe_wrapper_depth == Some(self.depth) {
                    self.unsafe_wrapper_depth = None;
                }
                if let Some(bit) = 1u64.checked_shl(self.depth) {
                    self.cfg_attr_heads &= !bit;
                }
                self.depth = self.depth.saturating_sub(1);
            }
            TokenKind::Comma
                if 1u64.checked_shl(self.depth).is_some_and(|bit| (self.cfg_attr_heads & bit) != 0) =>
            {
                self.head = AttrHead::Expect;
            }
            TokenKind::Ident("unsafe") if matches!(self.head, AttrHead::Expect) => {
                on_finding(SourceFinding {
                    line: tok.line,
                    col: tok.col,
                    kind: UnsafeConstruct::UnsafeAttr,
                });
                self.head = AttrHead::Unsafe;
            }
            TokenKind::Ident(name) | TokenKind::RawIdent(name)
                if matches!(self.head, AttrHead::Expect) =>
            {
                self.head = AttrHead::Name {
                    construct: classify_attr_name(name),
                    is_cfg_attr: name == "cfg_attr",
                    line: tok.line,
                    col: tok.col,
                };
            }
            _ if matches!(self.head, AttrHead::Expect | AttrHead::Unsafe) => {
                self.head = AttrHead::Done;
            }
            _ => {}
        }
    }
}

fn classify_attr_name(name: &str) -> Option<UnsafeConstruct> {
    match name {
        "link" | "linkage" => Some(UnsafeConstruct::LinkAttr),
        "no_mangle" | "export_name" => Some(UnsafeConstruct::ExportAttr),
        "link_section" => Some(UnsafeConstruct::LinkSection),
        "naked" => Some(UnsafeConstruct::UnsafeAttr),
        _ => None,
    }
}

fn classify_asm_name(name: &str) -> Option<UnsafeConstruct> {
    match name {
        "asm" | "naked_asm" => Some(UnsafeConstruct::InlineAsm),
        "global_asm" => Some(UnsafeConstruct::GlobalAsm),
        _ => None,
    }
}

struct TokenScan {
    after: After,
    attr: Option<InAttr>,
}

impl TokenScan {
    const fn new() -> TokenScan {
        TokenScan { after: After::Nothing, attr: None }
    }

    fn feed(&mut self, tok: Token<'_>, on_finding: &mut impl FnMut(SourceFinding)) {
        if let Some(attr) = &mut self.attr {
            attr.feed(tok, on_finding);
            if attr.depth == 0 {
                self.attr = None;
            }
            // Still detect `asm!`/`global_asm!`/`naked_asm!` inside attribute arguments, while
            // never firing `After::Unsafe` on `#[unsafe(..)]` or `#[blaze::trust(unsafe, ..)]`.
            self.feed_asm_only(tok, on_finding);
            return;
        }

        let consumed = match (self.after, tok.kind) {
            // `unsafe { ... }`
            (After::Unsafe { line, col }, TokenKind::LCurly) => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
                self.after = After::Nothing;
                true
            }
            // `unsafe(caps) { ... }` (blaze scoped unsafe block)
            (After::Unsafe { line, col }, TokenKind::LParen) => {
                self.after = After::UnsafeScoped { line, col, depth: 1 };
                true
            }
            // `unsafe fn`
            (After::Unsafe { line, col }, TokenKind::Ident("fn")) => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeFn });
                self.after = After::Nothing;
                true
            }
            // `unsafe impl`
            (After::Unsafe { line, col }, TokenKind::Ident("impl")) => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeImpl });
                self.after = After::Nothing;
                true
            }
            // `unsafe trait`
            (After::Unsafe { line, col }, TokenKind::Ident("trait")) => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeTrait });
                self.after = After::Nothing;
                true
            }
            // `unsafe extern ...`
            (After::Unsafe { line, col }, TokenKind::Ident("extern")) => {
                self.after = After::Extern {
                    unsafe_at: Some((line, col)),
                    extern_at: (tok.line, tok.col),
                    abi_is_rust: None,
                };
                true
            }
            // Inside `unsafe(...)`: track balanced parens, then emit `UnsafeBlock`.
            (After::UnsafeScoped { line, col, depth }, TokenKind::LParen) => {
                self.after = After::UnsafeScoped { line, col, depth: depth.saturating_add(1) };
                true
            }
            (After::UnsafeScoped { line, col, depth }, TokenKind::RParen) => {
                let next_depth = depth.saturating_sub(1);
                if next_depth == 0 {
                    on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
                    self.after = After::Nothing;
                } else {
                    self.after = After::UnsafeScoped { line, col, depth: next_depth };
                }
                true
            }
            // Qualifiers/interior tokens that keep the current pending state open:
            // - `unsafe const fn`, `unsafe async fn`, `unsafe default impl`, `unsafe auto trait`
            // - non-paren interior tokens of `unsafe(caps)`
            // - `#!` before `[` in an inner attribute `#![...]`
            (After::Unsafe { .. }, TokenKind::Ident("const" | "async" | "default" | "auto"))
            | (After::UnsafeScoped { .. }, _)
            | (After::Pound, TokenKind::Bang) => true,
            // Any other token after `unsafe`: fail-closed as `UnsafeBlock` and re-process `tok`.
            (After::Unsafe { line, col }, _) => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
                self.after = After::Nothing;
                false
            }

            // `extern "<abi>" ...`
            (
                After::Extern { unsafe_at, extern_at, abi_is_rust: None },
                TokenKind::StringLit { is_rust_abi },
            ) => {
                self.after = After::Extern {
                    unsafe_at,
                    extern_at,
                    abi_is_rust: Some(is_rust_abi),
                };
                true
            }
            // `extern { ... }`, `extern "<abi>" { ... }`, `unsafe extern "<abi>" { ... }`
            (After::Extern { unsafe_at, extern_at, .. }, TokenKind::LCurly) => {
                let (line, col) = unsafe_at.unwrap_or(extern_at);
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::ExternBlock });
                self.after = After::Nothing;
                true
            }
            // `extern fn ...`, `extern "<abi>" fn ...`, `unsafe extern "<abi>" fn ...`
            (After::Extern { unsafe_at, extern_at, abi_is_rust }, TokenKind::Ident("fn")) => {
                if let Some((line, col)) = unsafe_at {
                    on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeFn });
                }
                if abi_is_rust != Some(true) {
                    on_finding(SourceFinding {
                        line: extern_at.0,
                        col: extern_at.1,
                        kind: UnsafeConstruct::ExternFn,
                    });
                }
                self.after = After::Nothing;
                true
            }
            // `extern crate foo;` (safe unless preceded by `unsafe`)
            (After::Extern { unsafe_at, abi_is_rust: None, .. }, TokenKind::Ident("crate")) => {
                if let Some((line, col)) = unsafe_at {
                    on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
                }
                self.after = After::Nothing;
                true
            }
            // Any other token after `extern`: flush pending unsafe/non-Rust ABI and re-process `tok`.
            (After::Extern { unsafe_at, extern_at, abi_is_rust }, _) => {
                if let Some((line, col)) = unsafe_at {
                    on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
                }
                if abi_is_rust == Some(false) {
                    on_finding(SourceFinding {
                        line: extern_at.0,
                        col: extern_at.1,
                        kind: UnsafeConstruct::ExternFn,
                    });
                }
                self.after = After::Nothing;
                false
            }

            // `static mut`
            (After::Static { line, col }, TokenKind::Ident("mut")) => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::StaticMut });
                self.after = After::Nothing;
                true
            }

            // `asm!` / `naked_asm!` / `global_asm!`
            (After::AsmName { kind, line, col }, TokenKind::Bang) => {
                self.after = After::AsmBang { kind, line, col };
                true
            }
            (
                After::AsmBang { kind, line, col },
                TokenKind::LParen | TokenKind::LBrack | TokenKind::LCurly,
            ) => {
                on_finding(SourceFinding { line, col, kind });
                self.after = After::Nothing;
                true
            }

            // Attributes: `#[...]` and `#![...]`
            (After::Pound, TokenKind::LBrack) => {
                self.attr = Some(InAttr {
                    depth: 1,
                    cfg_attr_heads: 0,
                    unsafe_wrapper_depth: None,
                    head: AttrHead::Expect,
                });
                self.after = After::Nothing;
                true
            }

            // Pending non-unsafe states broken by an unrelated token: clear and re-process `tok`.
            (
                After::Static { .. }
                | After::AsmName { .. }
                | After::AsmBang { .. }
                | After::Pound,
                _,
            ) => {
                self.after = After::Nothing;
                false
            }

            (After::Nothing, _) => false,
        };

        if !consumed {
            self.start_after(tok);
        }
    }

    fn feed_asm_only(&mut self, tok: Token<'_>, on_finding: &mut impl FnMut(SourceFinding)) {
        match (self.after, tok.kind) {
            (After::AsmName { kind, line, col }, TokenKind::Bang) => {
                self.after = After::AsmBang { kind, line, col };
            }
            (
                After::AsmBang { kind, line, col },
                TokenKind::LParen | TokenKind::LBrack | TokenKind::LCurly,
            ) => {
                on_finding(SourceFinding { line, col, kind });
                self.after = After::Nothing;
            }
            _ => match tok.kind {
                TokenKind::Ident(name) | TokenKind::RawIdent(name) => {
                    if let Some(kind) = classify_asm_name(name) {
                        self.after = After::AsmName { kind, line: tok.line, col: tok.col };
                    } else {
                        self.after = After::Nothing;
                    }
                }
                _ => {
                    self.after = After::Nothing;
                }
            },
        }
    }

    fn start_after(&mut self, tok: Token<'_>) {
        self.after = match tok.kind {
            TokenKind::Ident("unsafe") => After::Unsafe { line: tok.line, col: tok.col },
            TokenKind::Ident("extern") => After::Extern {
                unsafe_at: None,
                extern_at: (tok.line, tok.col),
                abi_is_rust: None,
            },
            TokenKind::Ident("static") => After::Static { line: tok.line, col: tok.col },
            TokenKind::Ident(name) | TokenKind::RawIdent(name) => match classify_asm_name(name) {
                Some(kind) => After::AsmName { kind, line: tok.line, col: tok.col },
                None => After::Nothing,
            },
            TokenKind::Pound => After::Pound,
            _ => After::Nothing,
        };
    }

    fn finish(&mut self, on_finding: &mut impl FnMut(SourceFinding)) {
        match self.after {
            After::Unsafe { line, col } | After::UnsafeScoped { line, col, .. } => {
                on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
            }
            After::Extern { unsafe_at, extern_at, abi_is_rust } => {
                if let Some((line, col)) = unsafe_at {
                    on_finding(SourceFinding { line, col, kind: UnsafeConstruct::UnsafeBlock });
                }
                if abi_is_rust == Some(false) {
                    on_finding(SourceFinding {
                        line: extern_at.0,
                        col: extern_at.1,
                        kind: UnsafeConstruct::ExternFn,
                    });
                }
            }
            After::Nothing
            | After::Static { .. }
            | After::AsmName { .. }
            | After::AsmBang { .. }
            | After::Pound => {}
        }
        self.after = After::Nothing;
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{String, Vec, format_in};
    use blaze_sim::Config;

    use super::{
        AllowlistGrant, AllowlistSource, ClosureCrate, ClosureFile, ClosureSafetyInput,
        ScriptSafety, SourceFinding, UnsafeConstruct, scan_source_for_unsafe,
        verify_closure_safety,
    };

    #[test]
    fn scanner_detects_all_thirteen_unsafe_constructs_with_exact_coords() {
        let alloc = blaze_own::testing::heap().alloc();

        let cases: &[(&str, &[(u32, u32, UnsafeConstruct)])] = &[
            // 1. UnsafeBlock (normal + blaze scoped)
            (
                "fn f() {\n    unsafe {\n        let _ = 1;\n    }\n}",
                &[(2, 5, UnsafeConstruct::UnsafeBlock)],
            ),
            (
                "fn f() { unsafe(raw_ptr) { let _ = 1; } }",
                &[(1, 10, UnsafeConstruct::UnsafeBlock)],
            ),
            // 2. UnsafeFn (plain, const, async, extern "Rust", fn ptr)
            ("pub unsafe fn danger() {}", &[(1, 5, UnsafeConstruct::UnsafeFn)]),
            ("pub unsafe const fn danger() {}", &[(1, 5, UnsafeConstruct::UnsafeFn)]),
            ("pub unsafe async fn danger() {}", &[(1, 5, UnsafeConstruct::UnsafeFn)]),
            ("type F = unsafe fn();", &[(1, 10, UnsafeConstruct::UnsafeFn)]),
            (
                "pub unsafe extern \"Rust\" fn danger() {}",
                &[(1, 5, UnsafeConstruct::UnsafeFn)],
            ),
            // 3. UnsafeImpl
            ("unsafe impl Send for Foo {}", &[(1, 1, UnsafeConstruct::UnsafeImpl)]),
            ("unsafe default impl Trait for Foo {}", &[(1, 1, UnsafeConstruct::UnsafeImpl)]),
            // 4. UnsafeTrait
            ("pub unsafe trait Marker {}", &[(1, 5, UnsafeConstruct::UnsafeTrait)]),
            ("unsafe auto trait Marker {}", &[(1, 1, UnsafeConstruct::UnsafeTrait)]),
            // 5. ExternBlock (bare, C, Rust, unsafe extern)
            ("extern { fn f(); }", &[(1, 1, UnsafeConstruct::ExternBlock)]),
            ("extern \"C\" { fn f(); }", &[(1, 1, UnsafeConstruct::ExternBlock)]),
            ("extern \"Rust\" { fn f(); }", &[(1, 1, UnsafeConstruct::ExternBlock)]),
            ("unsafe extern \"C\" { safe fn f(); }", &[(1, 1, UnsafeConstruct::ExternBlock)]),
            // 6. ExternFn (bare extern fn, C, system, unsafe extern "C" fn)
            ("extern fn f() {}", &[(1, 1, UnsafeConstruct::ExternFn)]),
            ("extern \"C\" fn f() {}", &[(1, 1, UnsafeConstruct::ExternFn)]),
            ("extern \"system\" fn f() {}", &[(1, 1, UnsafeConstruct::ExternFn)]),
            (
                "pub unsafe extern \"C\" fn f() {}",
                &[
                    (1, 5, UnsafeConstruct::UnsafeFn),
                    (1, 12, UnsafeConstruct::ExternFn),
                ],
            ),
            // 7. LinkAttr (#[link], #[linkage], inside #[cfg_attr])
            (
                "#[link(name = \"c\")]\nextern \"C\" { fn c(); }",
                &[
                    (1, 3, UnsafeConstruct::LinkAttr),
                    (2, 1, UnsafeConstruct::ExternBlock),
                ],
            ),
            (
                "#[linkage = \"weak\"] static X: u8 = 0;",
                &[(1, 3, UnsafeConstruct::LinkAttr)],
            ),
            (
                "#[cfg_attr(unix, link(name = \"m\"))] fn f() {}",
                &[(1, 18, UnsafeConstruct::LinkAttr)],
            ),
            // 8. ExportAttr (#[no_mangle], #[export_name], inside nested #[cfg_attr])
            ("#[no_mangle]\nfn f() {}", &[(1, 3, UnsafeConstruct::ExportAttr)]),
            (
                "#[export_name = \"sym\"] fn f() {}",
                &[(1, 3, UnsafeConstruct::ExportAttr)],
            ),
            (
                "#[cfg_attr(any(a, b), inline, cfg_attr(c, export_name = \"g\"))] fn f() {}",
                &[(1, 43, UnsafeConstruct::ExportAttr)],
            ),
            // 9. LinkSection (#[link_section], inside #[cfg_attr])
            (
                "#[link_section = \".init\"] static X: u8 = 0;",
                &[(1, 3, UnsafeConstruct::LinkSection)],
            ),
            (
                "#[cfg_attr(unix, link_section = \".x\")] static X: u8 = 0;",
                &[(1, 18, UnsafeConstruct::LinkSection)],
            ),
            // 10. InlineAsm (asm!, core::arch::asm!, naked_asm!)
            ("fn f() { asm!(\"nop\"); }", &[(1, 10, UnsafeConstruct::InlineAsm)]),
            (
                "fn f() { core::arch::asm!(\"nop\"); }",
                &[(1, 22, UnsafeConstruct::InlineAsm)],
            ),
            (
                "fn f() { naked_asm!(\"ret\"); }",
                &[(1, 10, UnsafeConstruct::InlineAsm)],
            ),
            // 11. GlobalAsm (global_asm!, path-qualified)
            ("global_asm!(\".globl x\");", &[(1, 1, UnsafeConstruct::GlobalAsm)]),
            (
                "core::arch::global_asm!(\".globl x\");",
                &[(1, 13, UnsafeConstruct::GlobalAsm)],
            ),
            // 12. StaticMut
            ("static mut COUNT: u32 = 0;", &[(1, 1, UnsafeConstruct::StaticMut)]),
            (
                "pub static /* comment */ mut COUNT: u32 = 0;",
                &[(1, 5, UnsafeConstruct::StaticMut)],
            ),
            // 13. UnsafeAttr (#[unsafe(...)], #[naked], inside #[cfg_attr])
            (
                "#[unsafe(no_mangle)] fn f() {}",
                &[
                    (1, 3, UnsafeConstruct::UnsafeAttr),
                    (1, 10, UnsafeConstruct::ExportAttr),
                ],
            ),
            (
                "#[unsafe(naked)] fn f() {}",
                &[(1, 3, UnsafeConstruct::UnsafeAttr)],
            ),
            ("#[naked] fn f() {}", &[(1, 3, UnsafeConstruct::UnsafeAttr)]),
            (
                "#[cfg_attr(unix, unsafe(link_section = \".text\"))] static X: u8 = 0;",
                &[
                    (1, 18, UnsafeConstruct::UnsafeAttr),
                    (1, 25, UnsafeConstruct::LinkSection),
                ],
            ),
        ];

        for &(src, expected) in cases {
            let hits = scan_source_for_unsafe(src, alloc);
            let mut want = Vec::with_capacity_in(expected.len(), alloc);
            for &(line, col, kind) in expected {
                want.push(SourceFinding { line, col, kind });
            }
            assert_eq!(hits.as_slice(), want.as_slice(), "source: {src:?}");
        }

        // Verify our table covered all 13 `UnsafeConstruct` variants.
        let mut covered = [false; 13];
        for &(_, expected) in cases {
            for &(_, _, kind) in expected {
                covered[kind.tag() as usize] = true;
            }
        }
        for kind in UnsafeConstruct::ALL {
            assert!(covered[kind.tag() as usize], "missing test case for {kind:?}");
        }
    }

    #[test]
    fn scanner_negative_controls_produce_zero_findings() {
        let alloc = blaze_own::testing::heap().alloc();

        let safe_sources: &[&str] = &[
            // Standard safe Rust + lint directives
            "#![forbid(unsafe_code)]\n#![deny(unsafe_code, unsafe_op_in_unsafe_fn)]\nfn main() { println!(\"hello\"); }\n",
            // Comments (line, doc, nested block)
            "// unsafe { } static mut X: u8 = 0; extern \"C\" {} asm!(\"nop\")\nfn ok() {}\n",
            "/// unsafe fn bad()\n//! global_asm!(\"x\")\nfn ok() {}\n",
            "/* unsafe { /* nested */ static mut X: u8 = 0; #[no_mangle] } */ fn ok() {}\n",
            // Normal, escaped, byte, C, and raw strings
            "fn ok() { let a = \"unsafe { } static mut X = 0; asm!()\"; let b = \"escaped \\\" unsafe {}\"; }",
            "fn ok() { let a = r#\"unsafe { } global_asm!(\"\") #[no_mangle]\"#; let b = r##\" \"# unsafe {} \"##; }",
            "fn ok() { let a = b\"unsafe {}\"; let b = br#\"static mut X\"#; let c = c\"extern \\\"C\\\" {}\"; let d = cr#\"asm!()\"#; }",
            // Char literals and byte char literals (including quotes and escapes)
            "fn ok() { let a = '\"'; let b = '\\''; let c = '\\\\'; let d = b'\"'; let e = b'\\''; }",
            // Lifetimes (especially `'static mut`) and immutable statics
            "fn ok(x: &'static mut u32) -> &'static u32 { x }\nstatic SAFE: u32 = 42;\nstatic REF: &mut u32 = todo!();\n",
            // Raw identifiers and look-alike identifiers
            "fn r#unsafe() { let unsafe_code = 1; let x_unsafe = 2; let static_mut = 3; let r#static = 4; let r#extern = 5; }",
            // Safe extern forms (`extern "Rust" fn`, `extern crate`)
            "extern crate core;\nextern \"Rust\" fn rust_abi() {}\n",
            // Safe attributes, cfg predicates, and tool attributes
            "#[doc = \"no_mangle\"]\n#[cfg(feature = \"link\")]\n#[doc(alias = \"export_name\")]\n#[cfg_attr(no_mangle, inline)]\n#[clippy::no_mangle]\nfn link() { let asm = 1; if asm != 2 { naked(); } }\n",
            // Shebang line
            "#!/usr/bin/env rust\nfn main() {}\n",
        ];

        for &src in safe_sources {
            let hits = scan_source_for_unsafe(src, alloc);
            assert!(
                hits.is_empty(),
                "expected zero findings for safe source {src:?}, got {hits:?}"
            );
        }
    }

    #[test]
    fn scanner_handles_tricky_string_and_raw_string_escapes() {
        let alloc = blaze_own::testing::heap().alloc();

        // Trailing escaped backslash closes normal string, so `unsafe {}` after it IS live code.
        let hits = scan_source_for_unsafe("fn f() { let _ = \"foo\\\\\"; unsafe {} }", alloc);
        assert_eq!(
            hits.as_slice(),
            &[SourceFinding { line: 1, col: 27, kind: UnsafeConstruct::UnsafeBlock }]
        );

        // Raw strings have no backslash escapes, so `r"foo\"` closes before `unsafe {}`.
        let hits = scan_source_for_unsafe("fn f() { let _ = r\"foo\\\"; unsafe {} }", alloc);
        assert_eq!(
            hits.as_slice(),
            &[SourceFinding { line: 1, col: 27, kind: UnsafeConstruct::UnsafeBlock }]
        );
    }

    #[test]
    fn verify_closure_safety_refuses_by_default_and_formats_actionable_guidance() {
        let alloc = blaze_own::testing::heap().alloc();

        let script_files = [ClosureFile {
            path: "build.rs",
            source: "#![forbid(unsafe_code)]\nfn main() { println!(\"cargo::rustc-cfg=ok\"); }\n",
        }];
        let dep_files = [ClosureFile {
            path: "src/lib.rs",
            source: "pub fn helper() {\n    unsafe { }\n}\n",
        }];
        let blessed_files = [ClosureFile {
            path: "src/lib.rs",
            source: "pub unsafe fn core_intrinsic() { asm!(\"nop\"); }\n",
        }];

        let crates = [
            ClosureCrate {
                package: "my-app",
                version: "0.1.0",
                crate_name: "build_script_build",
                files: &script_files,
            },
            ClosureCrate {
                package: "sketchy-dep",
                version: "0.3.2",
                crate_name: "sketchy_dep",
                files: &dep_files,
            },
            // Index 2 >= untrusted_count (2): blessed platform crate, allowed to use unsafe.
            ClosureCrate {
                package: "core",
                version: "0.0.0",
                crate_name: "core",
                files: &blessed_files,
            },
        ];

        let input = ClosureSafetyInput {
            script_package: "my-app",
            script_version: "0.1.0",
            crates: &crates,
            untrusted_count: 2,
            allowlist: &[],
        };

        let refusal = verify_closure_safety(&input, alloc)
            .expect_err("un-allowlisted unsafe in untrusted dep must be refused");
        assert_eq!(refusal.total_sites, 1);
        assert_eq!(refusal.sites.len(), 1);
        assert_eq!(refusal.sites[0].package.as_str(), "sketchy-dep");
        assert_eq!(refusal.sites[0].version.as_str(), "0.3.2");
        assert_eq!(refusal.sites[0].crate_name.as_str(), "sketchy_dep");
        assert_eq!(refusal.sites[0].file.as_str(), "src/lib.rs");
        assert_eq!(refusal.sites[0].line, 2);
        assert_eq!(refusal.sites[0].col, 5);
        assert_eq!(refusal.sites[0].kind, UnsafeConstruct::UnsafeBlock);

        let rendered = format_in!(alloc, "{refusal}");
        let text = rendered.as_str();
        assert!(text.contains("my-app"), "refusal missing script package: {text}");
        assert!(text.contains("sketchy-dep"), "refusal missing offending package: {text}");
        assert!(text.contains("src/lib.rs:2:5"), "refusal missing file:line:col: {text}");
        assert!(
            text.contains("[workspace.metadata.blaze.unsafe-scripts]"),
            "refusal missing manifest guidance: {text}"
        );
        assert!(
            text.contains("--allow-unsafe-script=my-app"),
            "refusal missing CLI guidance: {text}"
        );
    }

    #[test]
    fn verify_closure_safety_allowlist_matching_and_clean_verified_safe() {
        let alloc = blaze_own::testing::heap().alloc();

        let clean_files = [ClosureFile { path: "build.rs", source: "fn main() {}\n" }];
        let unsafe_dep_files = [ClosureFile { path: "src/lib.rs", source: "static mut G: u8 = 0;\n" }];
        let blessed_files = [ClosureFile { path: "src/lib.rs", source: "unsafe fn sys() {}\n" }];

        // 1. Clean untrusted closure (with unsafe blessed crate at index >= untrusted_count) -> VerifiedSafe
        let clean_crates = [
            ClosureCrate {
                package: "clean-pkg",
                version: "1.0.0",
                crate_name: "build_script_build",
                files: &clean_files,
            },
            ClosureCrate {
                package: "core",
                version: "0.0.0",
                crate_name: "core",
                files: &blessed_files,
            },
        ];
        let clean_input = ClosureSafetyInput {
            script_package: "clean-pkg",
            script_version: "1.0.0",
            crates: &clean_crates,
            untrusted_count: 1,
            allowlist: &[],
        };
        let proof1 = verify_closure_safety(&clean_input, alloc).expect("clean closure verifies");
        let proof2 = verify_closure_safety(&clean_input, alloc).expect("deterministic proof");
        assert!(proof1.is_verified_safe());
        assert_eq!(proof1.closure_proof(), proof2.closure_proof());
        assert!(proof1.closure_proof().is_some());

        // 2. Allowlist matching by manifest (specific dep + version), wrong version refused, CLI flag, CliAllUnsafe
        let dirty_crates = [
            ClosureCrate {
                package: "app",
                version: "0.1.0",
                crate_name: "build_script_build",
                files: &clean_files,
            },
            ClosureCrate {
                package: "cc",
                version: "1.2.3",
                crate_name: "cc",
                files: &unsafe_dep_files,
            },
        ];

        // Wrong version does NOT match.
        let wrong_ver = [AllowlistGrant {
            package: "cc",
            version: Some("1.2.4"),
            source: AllowlistSource::Manifest,
            reason: Some("audited"),
        }];
        let err = verify_closure_safety(
            &ClosureSafetyInput {
                script_package: "app",
                script_version: "0.1.0",
                crates: &dirty_crates,
                untrusted_count: 2,
                allowlist: &wrong_ver,
            },
            alloc,
        );
        assert!(err.is_err(), "wrong version grant must not allowlist");

        // Exact dep manifest grant matches.
        let manifest_grant = [AllowlistGrant {
            package: "cc",
            version: Some("1.2.3"),
            source: AllowlistSource::Manifest,
            reason: Some("audited C toolchain wrapper"),
        }];
        let allowed = verify_closure_safety(
            &ClosureSafetyInput {
                script_package: "app",
                script_version: "0.1.0",
                crates: &dirty_crates,
                untrusted_count: 2,
                allowlist: &manifest_grant,
            },
            alloc,
        )
        .expect("matching manifest grant allows unsafe closure");
        match allowed {
            ScriptSafety::AllowlistedUnsafe { grant, reason, first_site, .. } => {
                assert_eq!(grant, AllowlistSource::Manifest);
                assert_eq!(reason.as_ref().map(String::as_str), Some("audited C toolchain wrapper"));
                assert_eq!(first_site.package.as_str(), "cc");
                assert_eq!(first_site.kind, UnsafeConstruct::StaticMut);
            }
            ScriptSafety::VerifiedSafe { .. } => panic!("must not mint VerifiedSafe for unsafe closure"),
        }

        // CLI flag for owning script package matches.
        let cli_flag = [AllowlistGrant {
            package: "app",
            version: None,
            source: AllowlistSource::CliFlag,
            reason: None,
        }];
        let allowed_cli = verify_closure_safety(
            &ClosureSafetyInput {
                script_package: "app",
                script_version: "0.1.0",
                crates: &dirty_crates,
                untrusted_count: 2,
                allowlist: &cli_flag,
            },
            alloc,
        )
        .expect("CLI flag for script package allows closure");
        assert_eq!(allowed_cli.allowlist_grant(), Some(AllowlistSource::CliFlag));

        // Global CliAllUnsafe matches.
        let cli_all = [AllowlistGrant {
            package: "*",
            version: None,
            source: AllowlistSource::CliAllUnsafe,
            reason: None,
        }];
        let allowed_all = verify_closure_safety(
            &ClosureSafetyInput {
                script_package: "app",
                script_version: "0.1.0",
                crates: &dirty_crates,
                untrusted_count: 2,
                allowlist: &cli_all,
            },
            alloc,
        )
        .expect("CliAllUnsafe allows closure");
        assert_eq!(allowed_all.allowlist_grant(), Some(AllowlistSource::CliAllUnsafe));
    }

    #[test]
    fn partial_allowlist_never_hides_second_uncovered_unsafe_crate() {
        let alloc = blaze_own::testing::heap().alloc();

        let dep_a = [ClosureFile { path: "src/lib.rs", source: "unsafe fn a() {}\n" }];
        let dep_b = [ClosureFile { path: "src/lib.rs", source: "fn b() { asm!(\"nop\"); }\n" }];
        let crates = [
            ClosureCrate { package: "dep-a", version: "0.1.0", crate_name: "dep_a", files: &dep_a },
            ClosureCrate { package: "dep-b", version: "0.1.0", crate_name: "dep_b", files: &dep_b },
        ];
        let grants = [AllowlistGrant {
            package: "dep-a",
            version: None,
            source: AllowlistSource::Manifest,
            reason: Some("audited"),
        }];
        let refusal = verify_closure_safety(
            &ClosureSafetyInput {
                script_package: "my-app",
                script_version: "0.1.0",
                crates: &crates,
                untrusted_count: 2,
                allowlist: &grants,
            },
            alloc,
        )
        .expect_err("allowlisting dep-a must not excuse uncovered dep-b");
        assert_eq!(refusal.total_sites, 1);
        assert_eq!(refusal.sites[0].package.as_str(), "dep-b");
        assert_eq!(refusal.sites[0].kind, UnsafeConstruct::InlineAsm);
    }

    /// Property test (`blaze-sim`): across randomized multi-crate closures, safe decoys,
    /// planted forbidden constructs from all 13 classes, and blessed sysroot crates,
    /// `ScriptSafety::VerifiedSafe` is NEVER returned when any forbidden construct is planted
    /// in any untrusted crate, and is ALWAYS returned when untrusted crates are clean.
    #[test]
    fn sim_verified_safe_never_returned_when_any_forbidden_construct_planted() {
        const SAFE_FRAGMENTS: &[&str] = &[
            "#![forbid(unsafe_code)]\n",
            "fn safe_helper(x: &'static mut u32) -> u32 { *x }\n",
            "static OK: u32 = 7;\n",
            "extern crate core;\n",
            "extern \"Rust\" fn rust_ok() {}\n",
            "// unsafe { } static mut X: u8 = 0; asm!(\"nop\")\n",
            "/* outer /* inner unsafe fn f() {} */ global_asm!(\"x\") */\n",
            "fn strs() { let _ = \"unsafe { } #[no_mangle]\"; let _ = r#\"static mut X\"#; let _ = '\"'; let _ = '\\''; }\n",
            "fn r#unsafe() { let unsafe_code = 1; let static_mut = 2; }\n",
            "#[cfg_attr(no_mangle, inline)]\nfn decoys() {}\n",
        ];

        const FORBIDDEN_SNIPPETS: &[(UnsafeConstruct, &str)] = &[
            (UnsafeConstruct::UnsafeBlock, "fn p0() { unsafe { } }\n"),
            (UnsafeConstruct::UnsafeFn, "unsafe fn p1() {}\n"),
            (UnsafeConstruct::UnsafeImpl, "unsafe impl Send for P2 {}\n"),
            (UnsafeConstruct::UnsafeTrait, "unsafe trait P3 {}\n"),
            (UnsafeConstruct::ExternBlock, "extern \"C\" { fn p4(); }\n"),
            (UnsafeConstruct::ExternFn, "extern \"C\" fn p5() {}\n"),
            (UnsafeConstruct::LinkAttr, "#[link(name = \"c\")] extern \"Rust\" fn p6() {}\n"),
            (UnsafeConstruct::ExportAttr, "#[no_mangle] fn p7() {}\n"),
            (UnsafeConstruct::LinkSection, "#[link_section = \".s\"] static P8: u8 = 0;\n"),
            (UnsafeConstruct::InlineAsm, "fn p9() { asm!(\"nop\"); }\n"),
            (UnsafeConstruct::GlobalAsm, "global_asm!(\".nop\");\n"),
            (UnsafeConstruct::StaticMut, "static mut P11: u32 = 0;\n"),
            (UnsafeConstruct::UnsafeAttr, "#[unsafe(naked)] fn p12() {}\n"),
        ];

        const PKG_NAMES: &[&str] = &["script-root", "dep-alpha", "dep-beta", "dep-gamma"];

        blaze_sim::check(Config::cases(256), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let untrusted_count = 1 + tape.index(3, "untrusted_count");
            let blessed_count = tape.index(3, "blessed_count");
            let plant_any = tape.coin("plant_forbidden");

            let mut file_texts: Vec<Vec<String<blaze_own::Alloc<'_>>, blaze_own::Alloc<'_>>, blaze_own::Alloc<'_>> =
                Vec::with_capacity_in(untrusted_count + blessed_count, alloc);
            let mut planted_total: usize = 0;

            for krate_idx in 0..untrusted_count {
                let n_files = 1 + tape.index(2, "files_in_crate");
                let mut texts = Vec::with_capacity_in(n_files, alloc);
                for file_idx in 0..n_files {
                    let mut src = String::new_in(alloc);
                    let n_frags = 1 + tape.index(3, "safe_frags");
                    for _ in 0..n_frags {
                        let frag = *tape.pick(SAFE_FRAGMENTS, "safe_frag").unwrap_or(&SAFE_FRAGMENTS[0]);
                        src.push_str(frag);
                    }
                    // Plant at least once when `plant_any` is true (guaranteed on crate 0 file 0 if not planted yet).
                    let must_plant = plant_any && krate_idx + 1 == untrusted_count && file_idx + 1 == n_files && planted_total == 0;
                    if must_plant || (plant_any && tape.coin("plant_here")) {
                        let (_, snippet) = *tape
                            .pick(FORBIDDEN_SNIPPETS, "forbidden_snippet")
                            .unwrap_or(&FORBIDDEN_SNIPPETS[0]);
                        src.push_str(snippet);
                        planted_total += 1;
                    }
                    texts.push(src);
                }
                file_texts.push(texts);
            }

            // Blessed crates (indices >= untrusted_count) contain forbidden constructs that MUST be ignored.
            for _ in 0..blessed_count {
                let mut texts = Vec::with_capacity_in(1, alloc);
                let mut src = String::new_in(alloc);
                for &(_, snippet) in FORBIDDEN_SNIPPETS {
                    src.push_str(snippet);
                }
                texts.push(src);
                file_texts.push(texts);
            }

            let mut file_vecs: Vec<Vec<ClosureFile<'_>, blaze_own::Alloc<'_>>, blaze_own::Alloc<'_>> =
                Vec::with_capacity_in(file_texts.len(), alloc);
            for texts in file_texts.iter() {
                let mut files = Vec::with_capacity_in(texts.len(), alloc);
                for (i, text) in texts.iter().enumerate() {
                    let path = if i == 0 { "src/lib.rs" } else { "src/extra.rs" };
                    files.push(ClosureFile { path, source: text.as_str() });
                }
                file_vecs.push(files);
            }

            let mut crates: Vec<ClosureCrate<'_>, blaze_own::Alloc<'_>> =
                Vec::with_capacity_in(file_vecs.len(), alloc);
            for (idx, files) in file_vecs.iter().enumerate() {
                let (pkg, crate_name) = if idx < untrusted_count {
                    (PKG_NAMES[idx], PKG_NAMES[idx])
                } else {
                    ("core", "core")
                };
                crates.push(ClosureCrate {
                    package: pkg,
                    version: "0.1.0",
                    crate_name,
                    files: files.as_slice(),
                });
            }

            let allow_script = tape.coin("allow_script");
            let grant = [AllowlistGrant {
                package: "script-root",
                version: Some("0.1.0"),
                source: AllowlistSource::Manifest,
                reason: Some("sim test"),
            }];
            let allowlist: &[AllowlistGrant<'_>] = if allow_script { &grant } else { &[] };

            let input = ClosureSafetyInput {
                script_package: "script-root",
                script_version: "0.1.0",
                crates: crates.as_slice(),
                untrusted_count,
                allowlist,
            };

            let verdict = verify_closure_safety(&input, alloc);
            if planted_total == 0 {
                let proof = verdict.expect("clean untrusted closure must verify safe");
                assert!(proof.is_verified_safe(), "clean closure must return VerifiedSafe");
            } else if allow_script {
                let proof = verdict.expect("allowlisted closure must pass");
                assert!(
                    !proof.is_verified_safe(),
                    "planted forbidden construct must NEVER return VerifiedSafe"
                );
                assert_eq!(proof.allowlist_grant(), Some(AllowlistSource::Manifest));
            } else {
                let refusal = verdict.expect_err("un-allowlisted planted construct must be refused");
                assert!(
                    refusal.total_sites >= planted_total,
                    "refusal total_sites {} < planted {}",
                    refusal.total_sites,
                    planted_total
                );
                assert!(!refusal.sites.is_empty());
            }
        });
    }
}
