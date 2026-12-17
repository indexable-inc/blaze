//! Static zero-`unsafe` closure classifier and sealed [`ScriptSafety`] proof type
//! (Rules 9, 73, 74: sandbox-everything, type-then-lint-then-rule, verify-once).
//!
//! Before a build script or proc macro is compiled or executed, [`verify_closure_safety`] scans
//! every non-blessed crate (`krate_idx < untrusted_count`) in its compilation closure for all 13
//! [`UnsafeConstruct`] classes using a token-accurate lexical Rust scanner
//! ([`scan_source_for_unsafe`]) and classifies it into the exact execution/sandbox tier:
//!
//! - [`ScriptSafety::VerifiedSafe`]: zero `unsafe`/FFI/asm constructs anywhere in the untrusted
//!   closure; carries a deterministic BLAKE3 `closure_proof` ([`ContentId`]) authorizing fast
//!   in-process traced execution.
//! - [`ScriptSafety::MemUnsafeOnly`]: only memory-level `unsafe` (`unsafe {}`, `unsafe fn`,
//!   `unsafe impl`, `unsafe trait`, `static mut`, `#[unsafe(..)]`), zero FFI/linker/asm
//!   (proc macros -> OS-confined worker; pure-Rust build scripts -> traced OS-confined child).
//! - [`ScriptSafety::NativeFfi`]: contains foreign FFI, linker/export attributes, or inline/global
//!   assembly (proc macros -> OS-confined worker; build scripts -> hermetic `OUT_DIR`-only jail).
//!
//! Every variant of [`ScriptSafety`] is `#[non_exhaustive]` and carries a private-field seal
//! token ([`VerifiedSeal`] / [`UnsafeSeal`]), so no caller outside this module can fabricate a
//! zero-`unsafe` proof.

#![blaze::sans_io]
#![deny(blaze::std_use)]

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::Vec;
use blaze_own::Alloc;

use crate::guarded::guard;

/// BLAKE3 domain tag for [`ScriptSafety::VerifiedSafe`]'s `closure_proof` (Rule 21).
pub const CLOSURE_PROOF_DOMAIN: &str = "blaze v2 build-script safety proof 2";

/// What kind of host-executed Rust module is being audited.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum TargetKind {
    BuildScript = 0,
    ProcMacro = 1,
}

impl TargetKind {
    /// Stable single-byte discriminant tag.
    #[inline]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Decodes a [`TargetKind`] from its single-byte tag.
    #[inline]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::BuildScript),
            1 => Some(Self::ProcMacro),
            _ => None,
        }
    }

    /// Human-readable target label for diagnostics.
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            Self::BuildScript => "build script",
            Self::ProcMacro => "proc-macro",
        }
    }
}

impl fmt::Display for TargetKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// Coarse risk classification across all uncovered forbidden constructs in a refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum UnsafeClass {
    /// Only memory-level `unsafe` (`unsafe {}`, `unsafe fn`, `unsafe impl`, `unsafe trait`,
    /// `static mut`, `#[unsafe(..)]`), with zero FFI/linker/asm constructs.
    MemUnsafeOnly = 0,
    /// At least one foreign FFI, linker/export attribute, or inline/global assembly construct.
    NativeFfi = 1,
}

impl UnsafeClass {
    /// Stable single-byte discriminant tag.
    #[inline]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Decodes an [`UnsafeClass`] from its single-byte tag.
    #[inline]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::MemUnsafeOnly),
            1 => Some(Self::NativeFfi),
            _ => None,
        }
    }
}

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

    /// Decodes an [`UnsafeConstruct`] from its single-byte tag.
    #[inline]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(UnsafeConstruct::UnsafeBlock),
            1 => Some(UnsafeConstruct::UnsafeFn),
            2 => Some(UnsafeConstruct::UnsafeImpl),
            3 => Some(UnsafeConstruct::UnsafeTrait),
            4 => Some(UnsafeConstruct::ExternBlock),
            5 => Some(UnsafeConstruct::ExternFn),
            6 => Some(UnsafeConstruct::LinkAttr),
            7 => Some(UnsafeConstruct::ExportAttr),
            8 => Some(UnsafeConstruct::LinkSection),
            9 => Some(UnsafeConstruct::InlineAsm),
            10 => Some(UnsafeConstruct::GlobalAsm),
            11 => Some(UnsafeConstruct::StaticMut),
            12 => Some(UnsafeConstruct::UnsafeAttr),
            _ => None,
        }
    }

    /// Returns `true` iff this construct crosses into native FFI, linker/symbol export, or
    /// inline/global assembly (as opposed to pure memory-level `unsafe`).
    #[inline]
    pub const fn is_native_ffi(self) -> bool {
        matches!(
            self,
            UnsafeConstruct::ExternBlock
                | UnsafeConstruct::ExternFn
                | UnsafeConstruct::LinkAttr
                | UnsafeConstruct::ExportAttr
                | UnsafeConstruct::LinkSection
                | UnsafeConstruct::InlineAsm
                | UnsafeConstruct::GlobalAsm
        )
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

/// One finding within a single scanned source file, with 1-based `(line, col)` coordinates
/// and byte offsets `(byte_start, byte_end)` covering the offending token.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SourceFinding {
    pub line: u32,
    pub col: u32,
    pub byte_start: u32,
    pub byte_end: u32,
    pub kind: UnsafeConstruct,
}

/// One Rust source file in a build-script or proc-macro compilation closure.
#[derive(Clone, Copy, Debug)]
pub struct ClosureFile<'a> {
    /// Crate-relative or package-relative path (never a machine-specific host path, Rule 21).
    pub path: &'a str,
    /// Full UTF-8 source text of the file.
    pub source: &'a str,
}

/// One crate in a build-script or proc-macro compilation closure.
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
    /// Whether this closure is a build script or a proc-macro crate.
    pub target_kind: TargetKind,
    /// Package owning the build script or proc-macro.
    pub script_package: &'a str,
    /// Version of the package owning the build script or proc-macro.
    pub script_version: &'a str,
    /// Crates in the compilation closure. Indices `0..untrusted_count` are non-blessed crates
    /// scanned for `unsafe`/FFI/asm; indices `untrusted_count..` are trusted platform crates
    /// (`core`, `alloc`, `std`, `bstd`, etc.) from the verified sysroot.
    pub crates: &'a [ClosureCrate<'a>],
    /// Number of leading untrusted crates in `crates`. Every crate with
    /// `krate_idx < untrusted_count` is scanned.
    pub untrusted_count: usize,
}

/// Unforgeable zero-sized witness token for [`ScriptSafety::VerifiedSafe`].
///
/// The private unit field prevents construction outside [`crate::safety`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifiedSeal(());

/// Unforgeable zero-sized witness token for [`ScriptSafety::MemUnsafeOnly`] and
/// [`ScriptSafety::NativeFfi`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnsafeSeal(());

/// Sealed safety classification produced ONLY by [`verify_closure_safety`] (Rules 9, 73, 74).
///
/// Every variant is `#[non_exhaustive]` and carries a private-constructor seal token, so code
/// outside `blaze_build_script::safety` cannot fabricate a `VerifiedSafe` proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScriptSafety {
    /// Zero `unsafe`/FFI/asm constructs exist anywhere in the untrusted closure.
    #[non_exhaustive]
    VerifiedSafe {
        closure_proof: ContentId,
        seal: VerifiedSeal,
    },
    /// Only memory-level `unsafe` exists in the untrusted closure (zero FFI/linker/asm).
    #[non_exhaustive]
    MemUnsafeOnly {
        total_sites: usize,
        seal: UnsafeSeal,
    },
    /// At least one foreign FFI, linker/export attribute, or inline/global assembly construct
    /// exists in the untrusted closure.
    #[non_exhaustive]
    NativeFfi {
        total_sites: usize,
        ffi_sites: usize,
        seal: UnsafeSeal,
    },
}

impl ScriptSafety {
    /// Returns `true` iff the entire untrusted closure verified with zero `unsafe`/FFI/asm constructs.
    #[inline]
    pub const fn is_verified_safe(&self) -> bool {
        matches!(self, ScriptSafety::VerifiedSafe { .. })
    }

    /// Returns the deterministic BLAKE3 closure proof when [`ScriptSafety::VerifiedSafe`].
    #[inline]
    pub const fn closure_proof(&self) -> Option<ContentId> {
        match self {
            ScriptSafety::VerifiedSafe { closure_proof, .. } => Some(*closure_proof),
            ScriptSafety::MemUnsafeOnly { .. } | ScriptSafety::NativeFfi { .. } => None,
        }
    }

    /// Returns the coarse [`UnsafeClass`] when the closure contains `unsafe` (`None` if `VerifiedSafe`).
    #[inline]
    pub const fn unsafe_class(&self) -> Option<UnsafeClass> {
        match self {
            ScriptSafety::VerifiedSafe { .. } => None,
            ScriptSafety::MemUnsafeOnly { .. } => Some(UnsafeClass::MemUnsafeOnly),
            ScriptSafety::NativeFfi { .. } => Some(UnsafeClass::NativeFfi),
        }
    }
}

/// Scans every non-blessed crate (`krate_idx < input.untrusted_count`) in a build-script or
/// proc-macro closure and mints the sealed [`ScriptSafety`] tier classification:
///
/// - [`ScriptSafety::VerifiedSafe`] when zero `unsafe`/FFI/asm constructs exist across every
///   untrusted crate in `0..input.untrusted_count`.
/// - [`ScriptSafety::MemUnsafeOnly`] when only memory-level `unsafe` exists (zero FFI/linker/asm).
/// - [`ScriptSafety::NativeFfi`] when at least one FFI/linker/export/asm construct exists.
pub fn verify_closure_safety(input: &ClosureSafetyInput<'_>) -> ScriptSafety {
    let mut hasher = Hasher::new(CLOSURE_PROOF_DOMAIN);
    let untrusted_len = input.untrusted_count.min(input.crates.len());
    hasher
        .update(&[input.target_kind.tag()])
        .part(input.script_package.as_bytes())
        .part(input.script_version.as_bytes())
        .update(&u64::try_from(untrusted_len).unwrap_or(u64::MAX).to_le_bytes());

    let mut total_sites: usize = 0;
    let mut ffi_sites: usize = 0;

    for (krate_idx, krate) in input.crates.iter().enumerate() {
        if krate_idx >= input.untrusted_count {
            break;
        }
        hasher
            .part(krate.package.as_bytes())
            .part(krate.version.as_bytes())
            .part(krate.crate_name.as_bytes())
            .update(&u64::try_from(krate.files.len()).unwrap_or(u64::MAX).to_le_bytes());

        for file in krate.files {
            hasher.part(file.path.as_bytes()).part(file.source.as_bytes());
            scan_source_for_unsafe_into(file.source, |hit| {
                total_sites = total_sites.saturating_add(1);
                if hit.kind.is_native_ffi() {
                    ffi_sites = ffi_sites.saturating_add(1);
                }
            });
        }
    }

    if total_sites == 0 {
        ScriptSafety::VerifiedSafe {
            closure_proof: hasher.finish(),
            seal: VerifiedSeal(()),
        }
    } else if ffi_sites > 0 {
        ScriptSafety::NativeFfi {
            total_sites,
            ffi_sites,
            seal: UnsafeSeal(()),
        }
    } else {
        ScriptSafety::MemUnsafeOnly {
            total_sites,
            seal: UnsafeSeal(()),
        }
    }
}

/// Scans a Rust source file for all 13 [`UnsafeConstruct`] classes, returning every finding
/// with exact 1-based `(line, col)` coordinates in `alloc`.
pub fn scan_source_for_unsafe(src: &str) -> Vec<SourceFinding> using alloc: Alloc<'_> {
    let mut out = guard(Vec::new(), alloc);
    scan_source_for_unsafe_into(src, |hit| with alloc = alloc { out.0.push(hit) });
    out.dismiss().0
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
    byte_start: u32,
    byte_end: u32,
}

impl Token<'_> {
    #[inline]
    const fn span(&self) -> Span {
        Span { line: self.line, col: self.col, start: self.byte_start, end: self.byte_end }
    }
}

#[derive(Clone, Copy, Debug)]
struct Span {
    line: u32,
    col: u32,
    start: u32,
    end: u32,
}

impl Span {
    #[inline]
    const fn finding(self, kind: UnsafeConstruct) -> SourceFinding {
        SourceFinding {
            line: self.line,
            col: self.col,
            byte_start: self.start,
            byte_end: self.end,
            kind,
        }
    }

    #[inline]
    const fn extended_to(self, other: Span) -> Span {
        if other.line == self.line && other.end >= self.end {
            Span { line: self.line, col: self.col, start: self.start, end: other.end }
        } else {
            self
        }
    }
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
        if lexer.bytes.get(lexer.pos..)
            .and_then(|rest| rest.strip_prefix(b"#!"))
            .is_some_and(|after_bang| !is_inner_attr_after_shebang_prefix(after_bang))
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
                    Some(_) | None => return,
                },
                Some(b) if !b.is_ascii() => {
                    if self.peek_char().is_some_and(char::is_whitespace) {
                        let _ = self.bump_char();
                    } else {
                        return;
                    }
                }
                Some(_) | None => return,
            }
        }
    }

    /// Consumes a double-quoted string whose opening `"` has already been consumed.
    /// Returns the raw slice between the opening and closing quotes.
    fn scan_quoted_string_body(&mut self) -> Option<&'s str> {
        let start = self.pos;
        while let Some(ch) = self.bump_char() {
            match ch {
                '\\' => {
                    let _ = self.bump_char();
                }
                '"' => {
                    return self.src.get(start..self.pos - 1);
                }
                _ => {}
            }
        }
        self.src.get(start..self.pos)
    }

    /// Consumes a raw string whose prefix (`r###"`) has already been consumed.
    /// Returns the slice between the opening and closing quotes.
    fn scan_raw_string_body(&mut self, hashes: usize) -> Option<&'s str> {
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
                    return self.src.get(start..close_quote_end - 1);
                }
            }
        }
        self.src.get(start..self.pos)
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

    fn scan_ident_tail(&mut self, start: usize) -> Option<&'s str> {
        while let Some(ch) = self.peek_char() {
            if is_ident_continue(ch) {
                let _ = self.bump_char();
            } else {
                break;
            }
        }
        self.src.get(start..self.pos)
    }

    fn next_token(&mut self) -> Option<Token<'s>> {
        self.skip_trivia();
        let line = self.line;
        let col = self.col;
        let byte_start = u32::try_from(self.pos).unwrap_or(u32::MAX);
        let b = self.peek_byte()?;

        let kind = match b {
            b'"' => {
                self.bump_ascii(1);
                let body = self.scan_quoted_string_body();
                TokenKind::StringLit { is_rust_abi: body == Some("Rust") }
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
                    self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::Ident)
                } else {
                    TokenKind::Other
                }
            }
        };

        let byte_end = u32::try_from(self.pos).unwrap_or(u32::MAX);
        Some(Token { kind, line, col, byte_start, byte_end })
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
            Some(_) | None => TokenKind::Other,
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
                } else if self.bump_char().is_some_and(|ch| ch != '\n')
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
                self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::Ident)
            }
            Some(_) | None => {
                let start = self.pos;
                self.bump_ascii(1);
                self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::Ident)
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
                self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::Ident)
            }
            Some(_) | None => {
                let start = self.pos;
                self.bump_ascii(1);
                self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::Ident)
            }
        }
    }

    fn lex_r_prefix(&mut self) -> TokenKind<'s> {
        if let Some(hashes) = self.raw_string_hashes_at(self.pos + 1) {
            self.bump_ascii(1 + hashes + 1);
            let body = self.scan_raw_string_body(hashes);
            return TokenKind::StringLit { is_rust_abi: body == Some("Rust") };
        }
        if self.peek_byte_at(1) == Some(b'#')
            && self.src.get(self.pos + 2..).and_then(|s| s.chars().next()).is_some_and(is_ident_start)
        {
            self.bump_ascii(2); // `r#`
            let start = self.pos;
            let _ = self.bump_char();
            return self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::RawIdent);
        }
        let start = self.pos;
        self.bump_ascii(1);
        self.scan_ident_tail(start).map_or(TokenKind::Other, TokenKind::Ident)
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
    Unsafe { span: Span },
    /// Saw `unsafe(` outside an attribute (blaze scoped `unsafe(caps) { ... }`).
    UnsafeScoped { span: Span, depth: u32 },
    /// Saw `unsafe(caps)` outside an attribute; a following `{` completes an `UnsafeBlock`.
    UnsafeAfterParen { span: Span },
    /// Saw `extern` (optionally preceded by `unsafe`) and optionally an ABI string.
    Extern {
        unsafe_at: Option<Span>,
        extern_at: Span,
        abi_is_rust: Option<bool>,
    },
    /// Saw `static` outside an attribute: a following `mut` is `StaticMut`.
    Static { span: Span },
    /// Saw `asm`, `naked_asm`, or `global_asm`.
    AsmName { kind: UnsafeConstruct, span: Span },
    /// Saw `asm!`, `naked_asm!`, or `global_asm!`.
    AsmBang { kind: UnsafeConstruct, span: Span },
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
        span: Span,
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
        if let AttrHead::Name { construct, is_cfg_attr, span } = self.head {
            self.head = AttrHead::Done;
            opens_cfg_attr = tok.kind == TokenKind::LParen && is_cfg_attr;
            if let Some(kind) = construct {
                // Skip qualified paths and avoid reporting `#[unsafe(naked)]` twice.
                let already_reported = kind == UnsafeConstruct::UnsafeAttr && self.unsafe_wrapper_depth.is_some();
                if tok.kind != TokenKind::Colon && !already_reported {
                    on_finding(span.finding(kind));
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
                            on_finding(tok.span().finding(UnsafeConstruct::UnsafeAttr));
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
                on_finding(tok.span().finding(UnsafeConstruct::UnsafeAttr));
                self.head = AttrHead::Unsafe;
            }
            TokenKind::Ident(name) | TokenKind::RawIdent(name)
                if matches!(self.head, AttrHead::Expect) =>
            {
                self.head = AttrHead::Name {
                    construct: classify_attr_name(name),
                    is_cfg_attr: name == "cfg_attr",
                    span: tok.span(),
                };
            }
            TokenKind::Comma | TokenKind::Ident(_) | TokenKind::RawIdent(_)
            | TokenKind::StringLit { .. } | TokenKind::Lifetime | TokenKind::Pound
            | TokenKind::Bang | TokenKind::Colon | TokenKind::Other => {
                if matches!(self.head, AttrHead::Expect | AttrHead::Unsafe) {
                    self.head = AttrHead::Done;
                }
            }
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
            if !matches!(self.after, After::AsmName { .. } | After::AsmBang { .. }) {
                self.start_asm(tok);
                return;
            }
            // A pending asm invocation uses the same transitions as ordinary tokens.
        }

        let consumed = match (self.after, tok.kind) {
            // `unsafe { ... }` or `unsafe(caps) { ... }`
            (After::Unsafe { span } | After::UnsafeAfterParen { span }, TokenKind::LCurly) => {
                on_finding(span.finding(UnsafeConstruct::UnsafeBlock));
                self.after = After::Nothing;
                true
            }
            // `unsafe(caps) { ... }` (blaze scoped unsafe block)
            (After::Unsafe { span }, TokenKind::LParen) => {
                self.after = After::UnsafeScoped { span, depth: 1 };
                true
            }
            // `unsafe fn`
            (After::Unsafe { span }, TokenKind::Ident("fn")) => {
                on_finding(span.finding(UnsafeConstruct::UnsafeFn));
                self.after = After::Nothing;
                true
            }
            // `unsafe impl`
            (After::Unsafe { span }, TokenKind::Ident("impl")) => {
                on_finding(span.finding(UnsafeConstruct::UnsafeImpl));
                self.after = After::Nothing;
                true
            }
            // `unsafe trait`
            (After::Unsafe { span }, TokenKind::Ident("trait")) => {
                on_finding(span.finding(UnsafeConstruct::UnsafeTrait));
                self.after = After::Nothing;
                true
            }
            // `unsafe extern ...`
            (After::Unsafe { span }, TokenKind::Ident("extern")) => {
                self.after = After::Extern {
                    unsafe_at: Some(span),
                    extern_at: tok.span(),
                    abi_is_rust: None,
                };
                true
            }
            // Inside `unsafe(...)`: track balanced parens, then require `{` for `UnsafeBlock`.
            (After::UnsafeScoped { span, depth }, TokenKind::LParen) => {
                self.after = After::UnsafeScoped { span, depth: depth.saturating_add(1) };
                true
            }
            (After::UnsafeScoped { span, depth }, TokenKind::RParen) => {
                let next_depth = depth.saturating_sub(1);
                if next_depth == 0 {
                    self.after = After::UnsafeAfterParen { span };
                } else {
                    self.after = After::UnsafeScoped { span, depth: next_depth };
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
            // Any other token after `unsafe` (e.g. `Token![unsafe]`, macro args `[unsafe]` / `(unsafe)`):
            // not an `unsafe` block or item; clear and re-process `tok`.
            (After::Unsafe { .. } | After::UnsafeAfterParen { .. }, _) => {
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
                let span = match unsafe_at {
                    Some(u) => u.extended_to(extern_at),
                    None => extern_at,
                };
                on_finding(span.finding(UnsafeConstruct::ExternBlock));
                self.after = After::Nothing;
                true
            }
            // `extern fn ...`, `extern "<abi>" fn ...`, `unsafe extern "<abi>" fn ...`
            (After::Extern { unsafe_at, extern_at, abi_is_rust }, TokenKind::Ident("fn")) => {
                if let Some(span) = unsafe_at {
                    on_finding(span.finding(UnsafeConstruct::UnsafeFn));
                }
                if abi_is_rust != Some(true) {
                    on_finding(extern_at.finding(UnsafeConstruct::ExternFn));
                }
                self.after = After::Nothing;
                true
            }
            // `extern crate foo;` (safe unless preceded by `unsafe`)
            (After::Extern { unsafe_at, abi_is_rust: None, .. }, TokenKind::Ident("crate")) => {
                if let Some(span) = unsafe_at {
                    on_finding(span.finding(UnsafeConstruct::UnsafeBlock));
                }
                self.after = After::Nothing;
                true
            }
            // Any other token after `extern`: flush pending unsafe/non-Rust ABI and re-process `tok`.
            (After::Extern { unsafe_at, extern_at, abi_is_rust }, _) => {
                if let Some(span) = unsafe_at {
                    on_finding(span.finding(UnsafeConstruct::UnsafeBlock));
                }
                if abi_is_rust == Some(false) {
                    on_finding(extern_at.finding(UnsafeConstruct::ExternFn));
                }
                self.after = After::Nothing;
                false
            }

            // `static mut`
            (After::Static { span }, TokenKind::Ident("mut")) => {
                on_finding(span.extended_to(tok.span()).finding(UnsafeConstruct::StaticMut));
                self.after = After::Nothing;
                true
            }

            // `asm!` / `naked_asm!` / `global_asm!`
            (After::AsmName { kind, span }, TokenKind::Bang) => {
                self.after = After::AsmBang { kind, span: span.extended_to(tok.span()) };
                true
            }
            (
                After::AsmBang { kind, span },
                TokenKind::LParen | TokenKind::LBrack | TokenKind::LCurly,
            ) => {
                on_finding(span.finding(kind));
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

        if !consumed && self.attr.is_some() {
            self.start_asm(tok);
        } else if !consumed {
            self.start_after(tok);
        }
    }

    fn start_asm(&mut self, tok: Token<'_>) {
        self.after = After::Nothing;
        if let TokenKind::Ident(name) | TokenKind::RawIdent(name) = tok.kind {
            if let Some(kind) = classify_asm_name(name) {
                self.after = After::AsmName { kind, span: tok.span() };
            }
        }
    }

    fn start_after(&mut self, tok: Token<'_>) {
        self.after = match tok.kind {
            TokenKind::Ident("unsafe") => After::Unsafe { span: tok.span() },
            TokenKind::Ident("extern") => After::Extern {
                unsafe_at: None,
                extern_at: tok.span(),
                abi_is_rust: None,
            },
            TokenKind::Ident("static") => After::Static { span: tok.span() },
            TokenKind::Ident(_) | TokenKind::RawIdent(_) => return self.start_asm(tok),
            TokenKind::Pound => After::Pound,
            TokenKind::StringLit { .. } | TokenKind::Lifetime | TokenKind::Bang
            | TokenKind::LParen | TokenKind::RParen | TokenKind::LBrack | TokenKind::RBrack
            | TokenKind::LCurly | TokenKind::RCurly | TokenKind::Comma | TokenKind::Colon
            | TokenKind::Other => After::Nothing,
        };
    }

    fn finish(&mut self, on_finding: &mut impl FnMut(SourceFinding)) {
        match self.after {
            After::Extern { unsafe_at, extern_at, abi_is_rust } => {
                if let Some(span) = unsafe_at {
                    on_finding(span.finding(UnsafeConstruct::UnsafeBlock));
                }
                if abi_is_rust == Some(false) {
                    on_finding(extern_at.finding(UnsafeConstruct::ExternFn));
                }
            }
            After::Nothing
            | After::Unsafe { .. }
            | After::UnsafeScoped { .. }
            | After::UnsafeAfterParen { .. }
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
    use blaze_own::Alloc;
    use blaze_own::cap::{String, Vec};
    use blaze_sim::Config;

    use crate::guarded::{Guarded, Scratch, guard};

    use super::{
        ClosureCrate, ClosureFile, ClosureSafetyInput, ScriptSafety, TargetKind, UnsafeClass,
        SourceFinding, UnsafeConstruct, scan_source_for_unsafe, verify_closure_safety,
    };

    fn scan<'a>(src: &str, alloc: Alloc<'a>) -> Guarded<'a, Vec<SourceFinding>> {
        with alloc = alloc { guard(scan_source_for_unsafe(src), alloc) }
    }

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
            let hits = scan(src, alloc);
            let mut got = with alloc = alloc { Scratch::with_capacity(hits.0.len()) };
            for h in hits.0.iter() {
                assert!(
                    h.byte_start < h.byte_end && (h.byte_end as usize) <= src.len(),
                    "invalid byte span {:?} for source {src:?}",
                    h
                );
                assert!(
                    src.is_char_boundary(h.byte_start as usize)
                        && src.is_char_boundary(h.byte_end as usize),
                    "non-UTF8 boundary span {:?} for source {src:?}",
                    h
                );
                with alloc = alloc { got.push((h.line, h.col, h.kind)) };
            }
            assert_eq!(got.as_slice(), expected, "source: {src:?}");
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
            let hits = scan(src, alloc);
            assert!(
                hits.0.is_empty(),
                "expected zero findings for safe source {src:?}, got {:?}", hits.0.as_slice()
            );
        }
    }

    #[test]
    fn scanner_ignores_token_macro_unsafe_but_flags_unsafe_block() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn parse(input: S) { if input.peek(Token![unsafe]) { foo!(unsafe); bar!(unsafe(x)); } }";
        assert!(scan(src, alloc).0.is_empty(), "Token![unsafe] and macro args must not be flagged");
        let hits = scan("fn f() { unsafe { let _ = 1; } }", alloc);
        let hits = hits.0.as_slice();
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].kind, UnsafeConstruct::UnsafeBlock);
    }

    #[test]
    fn scanner_handles_tricky_string_and_raw_string_escapes() {
        let alloc = blaze_own::testing::heap().alloc();

        // Trailing escaped backslash closes normal string, so `unsafe {}` after it IS live code.
        let src1 = "fn f() { let _ = \"foo\\\\\"; unsafe {} }";
        let hits = scan(src1, alloc);
        let hits = hits.0.as_slice();
        assert_eq!(hits.len(), 1);
        assert_eq!((hits[0].line, hits[0].col, hits[0].kind), (1, 27, UnsafeConstruct::UnsafeBlock));
        assert_eq!(&src1[hits[0].byte_start as usize..hits[0].byte_end as usize], "unsafe");

        // Raw strings have no backslash escapes, so `r"foo\"` closes before `unsafe {}`.
        let src2 = "fn f() { let _ = r\"foo\\\"; unsafe {} }";
        let hits = scan(src2, alloc);
        let hits = hits.0.as_slice();
        assert_eq!(hits.len(), 1);
        assert_eq!((hits[0].line, hits[0].col, hits[0].kind), (1, 27, UnsafeConstruct::UnsafeBlock));
        assert_eq!(&src2[hits[0].byte_start as usize..hits[0].byte_end as usize], "unsafe");
    }

    #[test]
    fn verify_closure_safety_classifies_verified_safe_mem_unsafe_and_native_ffi() {
        let script_files = [ClosureFile {
            path: "build.rs",
            source: "#![forbid(unsafe_code)]\nfn main() { println!(\"cargo::rustc-cfg=ok\"); }\n",
        }];
        let mem_dep_files = [ClosureFile {
            path: "src/lib.rs",
            source: "pub fn helper() {\n    unsafe { }\n}\n",
        }];
        let ffi_dep_files = [ClosureFile {
            path: "src/sys.rs",
            source: "extern \"C\" { fn c_call(); }\n",
        }];
        let blessed_files = [ClosureFile {
            path: "src/lib.rs",
            source: "pub unsafe fn core_intrinsic() { asm!(\"nop\"); }\n",
        }];

        // 1. Clean untrusted closure (with unsafe blessed crate at index >= untrusted_count) -> VerifiedSafe.
        let clean_crates = [
            ClosureCrate {
                package: "my-app",
                version: "0.1.0",
                crate_name: "build_script_build",
                files: &script_files,
            },
            ClosureCrate {
                package: "core",
                version: "0.0.0",
                crate_name: "core",
                files: &blessed_files,
            },
        ];
        let clean_input = ClosureSafetyInput {
            target_kind: TargetKind::BuildScript,
            script_package: "my-app",
            script_version: "0.1.0",
            crates: &clean_crates,
            untrusted_count: 1,
        };
        let proof1 = verify_closure_safety(&clean_input);
        let proof2 = verify_closure_safety(&clean_input);
        assert!(proof1.is_verified_safe());
        assert_eq!(proof1.closure_proof(), proof2.closure_proof());
        let macro_input = ClosureSafetyInput { target_kind: TargetKind::ProcMacro, ..clean_input };
        assert_ne!(proof1.closure_proof(), verify_closure_safety(&macro_input).closure_proof());
        assert!(proof1.closure_proof().is_some());
        assert_eq!(proof1.unsafe_class(), None);

        // 2. Memory-unsafe only dep -> MemUnsafeOnly (never VerifiedSafe).
        let mem_crates = [
            ClosureCrate {
                package: "my-app",
                version: "0.1.0",
                crate_name: "build_script_build",
                files: &script_files,
            },
            ClosureCrate {
                package: "syn",
                version: "2.0.100",
                crate_name: "syn",
                files: &mem_dep_files,
            },
            ClosureCrate {
                package: "core",
                version: "0.0.0",
                crate_name: "core",
                files: &blessed_files,
            },
        ];
        let mem_verdict = verify_closure_safety(&ClosureSafetyInput {
            target_kind: TargetKind::ProcMacro,
            script_package: "serde_derive",
            script_version: "1.0.229",
            crates: &mem_crates,
            untrusted_count: 2,
        });
        assert!(!mem_verdict.is_verified_safe());
        assert_eq!(mem_verdict.unsafe_class(), Some(UnsafeClass::MemUnsafeOnly));
        assert!(matches!(mem_verdict, ScriptSafety::MemUnsafeOnly { total_sites: 1, .. }));

        // 3. FFI dep -> NativeFfi.
        let ffi_crates = [
            ClosureCrate {
                package: "syn",
                version: "2.0.100",
                crate_name: "syn",
                files: &mem_dep_files,
            },
            ClosureCrate {
                package: "sys-dep",
                version: "0.1.0",
                crate_name: "sys_dep",
                files: &ffi_dep_files,
            },
        ];
        let ffi_verdict = verify_closure_safety(&ClosureSafetyInput {
            target_kind: TargetKind::BuildScript,
            script_package: "ring",
            script_version: "0.17.14",
            crates: &ffi_crates,
            untrusted_count: 2,
        });
        assert!(!ffi_verdict.is_verified_safe());
        assert_eq!(ffi_verdict.unsafe_class(), Some(UnsafeClass::NativeFfi));
        assert!(matches!(ffi_verdict, ScriptSafety::NativeFfi { total_sites: 2, ffi_sites: 1, .. }));
    }

    /// Property test (`blaze-sim`): across randomized multi-crate closures, safe decoys,
    /// planted forbidden constructs from all 13 classes, and blessed sysroot crates,
    /// `ScriptSafety::VerifiedSafe` is NEVER returned when any construct is planted in any
    /// untrusted crate, `NativeFfi` is returned iff any FFI/link/asm construct is planted,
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

    /// `MemUnsafeOnly` is returned when only memory-unsafe constructs are planted, and
    /// `VerifiedSafe` is ALWAYS returned when untrusted crates are clean.
    #[test]
    fn sim_verified_safe_never_returned_when_any_forbidden_construct_planted() {
        blaze_sim::check(Config::cases(256), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let untrusted_count = 1 + tape.index(3, "untrusted_count");
            let blessed_count = tape.index(3, "blessed_count");
            let plant_any = tape.coin("plant_forbidden");

            with alloc = alloc {
                let mut file_texts = Scratch::with_capacity(untrusted_count + blessed_count);
                let mut planted_total: usize = 0;
                let mut planted_ffi: usize = 0;

                for krate_idx in 0..untrusted_count {
                    let n_files = 1 + tape.index(2, "files_in_crate");
                    let mut texts = Scratch::with_capacity(n_files);
                    for file_idx in 0..n_files {
                        let mut src = guard(String::new(), alloc);
                        let n_frags = 1 + tape.index(3, "safe_frags");
                        for _ in 0..n_frags {
                            let frag = *tape.pick(SAFE_FRAGMENTS, "safe_frag").unwrap_or(&SAFE_FRAGMENTS[0]);
                            src.0.push_str(frag);
                        }
                        let must_plant = plant_any && krate_idx + 1 == untrusted_count && file_idx + 1 == n_files && planted_total == 0;
                        if must_plant || (plant_any && tape.coin("plant_here")) {
                            let (kind, snippet) = *tape
                                .pick(FORBIDDEN_SNIPPETS, "forbidden_snippet")
                                .unwrap_or(&FORBIDDEN_SNIPPETS[0]);
                            src.0.push_str(snippet);
                            planted_total += 1;
                            if kind.is_native_ffi() {
                                planted_ffi += 1;
                            }
                        }
                        texts.push(src);
                    }
                    file_texts.push(texts);
                }

                // Blessed crates (indices >= untrusted_count) contain unsafe/FFI constructs that MUST be ignored.
                for _ in 0..blessed_count {
                    let mut texts = Scratch::with_capacity(1);
                    let mut src = guard(String::new(), alloc);
                    for &(_, snippet) in FORBIDDEN_SNIPPETS {
                        src.0.push_str(snippet);
                    }
                    texts.push(src);
                    file_texts.push(texts);
                }

                let mut file_vecs = Scratch::with_capacity(file_texts.len());
                for texts in file_texts.iter() {
                    let mut files = Scratch::with_capacity(texts.len());
                    for (i, text) in texts.iter().enumerate() {
                        let path = if i == 0 { "src/lib.rs" } else { "src/extra.rs" };
                        files.push(ClosureFile { path, source: text.0.as_str() });
                    }
                    file_vecs.push(files);
                }

                let mut crates = Scratch::with_capacity(file_vecs.len());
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

                let input = ClosureSafetyInput {
                    target_kind: TargetKind::BuildScript,
                    script_package: "script-root",
                    script_version: "0.1.0",
                    crates: crates.as_slice(),
                    untrusted_count,
                };

                let verdict = verify_closure_safety(&input);
                if planted_total == 0 {
                    assert!(verdict.is_verified_safe(), "clean closure must return VerifiedSafe");
                } else if planted_ffi > 0 {
                    assert_eq!(verdict.unsafe_class(), Some(UnsafeClass::NativeFfi));
                } else {
                    assert_eq!(verdict.unsafe_class(), Some(UnsafeClass::MemUnsafeOnly));
                }
            }
        });
    }
}
