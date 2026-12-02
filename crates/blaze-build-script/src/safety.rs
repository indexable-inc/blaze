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

/// Maximum number of representative offending sites retained in one [`SafetyRefusal`] (Rule 18).
pub const MAX_REPORTED_SITES: usize = 5;

/// Maximum UTF-8 byte length of one self-contained inline source snippet (Rule 18).
pub const MAX_SNIPPET_BYTES: usize = 256;

/// Magic header for deterministic binary encoding of [`SafetyRefusal`].
const REFUSAL_MAGIC: &[u8; 4] = b"BSR1";

/// Maximum crate rollup entries accepted when decoding a [`SafetyRefusal`] (Rule 18).
const MAX_DECODED_CRATES: usize = 1024;

/// Maximum sites accepted when decoding a [`SafetyRefusal`] (Rule 18).
const MAX_DECODED_SITES: usize = 32;

/// Maximum single string length accepted when decoding a [`SafetyRefusal`] (Rule 18).
const MAX_DECODED_STR_BYTES: usize = 1024;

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

/// Per-crate tally of uncovered forbidden constructs across an audited closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrateUnsafeCount<'a> {
    pub package: AString<'a>,
    pub version: AString<'a>,
    pub crate_name: AString<'a>,
    pub total: usize,
    pub mem_unsafe: usize,
    pub native_ffi: usize,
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
    /// Self-contained 1–3 line source excerpt (capped to [`MAX_SNIPPET_BYTES`], zero host paths).
    pub snippet: AString<'a>,
    /// 0-based line number of the first line of `snippet` within `file`.
    pub snippet_first_line: u32,
    /// Byte span `(start, end)` of the offending construct within `snippet`.
    pub span: (u32, u32),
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
    /// Whether this closure is a build script or a proc-macro crate.
    pub target_kind: TargetKind,
    /// Package owning the build script or proc-macro.
    pub script_package: &'a str,
    /// Version of the package owning the build script or proc-macro.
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
    pub target_kind: TargetKind,
    pub script_package: AString<'a>,
    pub script_version: AString<'a>,
    /// Representative uncovered offending sites (prioritizing `NativeFfi`, then diverse
    /// highest-count crates), bounded by [`MAX_REPORTED_SITES`].
    pub sites: AVec<'a, UnsafeSite<'a>>,
    /// Per-crate tally of all uncovered sites, sorted descending by `total`.
    pub crate_counts: AVec<'a, CrateUnsafeCount<'a>>,
    /// Total number of uncovered offending sites across the untrusted closure.
    pub total_sites: usize,
    /// Total number of uncovered native FFI / linker / asm sites.
    pub ffi_sites: usize,
    /// Coarse risk classification across all uncovered sites.
    pub class: UnsafeClass,
}

/// Typed failure when decoding a serialized [`SafetyRefusal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefusalDecodeError {
    pub at: usize,
    pub what: &'static str,
}

impl fmt::Display for RefusalDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "blaze_build_script::safety: refusal decode error at byte {}: {}", self.at, self.what)
    }
}

impl core::error::Error for RefusalDecodeError {}

impl<'a> SafetyRefusal<'a> {
    /// Appends a deterministic binary representation (`BSR1`) of this refusal to `out`.
    pub fn encode(&self, out: &mut AVec<'_, u8>) {
        out.extend_from_slice(REFUSAL_MAGIC);
        out.push(self.target_kind.tag());
        out.push(self.class.tag());
        put_str(out, self.script_package.as_str());
        put_str(out, self.script_version.as_str());
        put_u32(out, u32::try_from(self.total_sites).unwrap_or(u32::MAX));
        put_u32(out, u32::try_from(self.ffi_sites).unwrap_or(u32::MAX));
        put_u32(out, u32::try_from(self.crate_counts.len()).unwrap_or(u32::MAX));
        for c in self.crate_counts.iter() {
            put_str(out, c.package.as_str());
            put_str(out, c.version.as_str());
            put_str(out, c.crate_name.as_str());
            put_u32(out, u32::try_from(c.total).unwrap_or(u32::MAX));
            put_u32(out, u32::try_from(c.mem_unsafe).unwrap_or(u32::MAX));
            put_u32(out, u32::try_from(c.native_ffi).unwrap_or(u32::MAX));
        }
        put_u32(out, u32::try_from(self.sites.len()).unwrap_or(u32::MAX));
        for s in self.sites.iter() {
            put_str(out, s.package.as_str());
            put_str(out, s.version.as_str());
            put_str(out, s.crate_name.as_str());
            put_str(out, s.file.as_str());
            put_u32(out, s.line);
            put_u32(out, s.col);
            out.push(s.kind.tag());
            put_str(out, s.snippet.as_str());
            put_u32(out, s.snippet_first_line);
            put_u32(out, s.span.0);
            put_u32(out, s.span.1);
        }
    }

    /// Decodes a [`SafetyRefusal`] from its deterministic binary representation (`BSR1`).
    pub fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<SafetyRefusal<'a>, RefusalDecodeError> {
        let mut r = BinReader { bytes, at: 0 };
        let magic = r.take(4, "magic header")?;
        if magic != REFUSAL_MAGIC {
            return Err(RefusalDecodeError { at: 0, what: "expected BSR1 refusal header" });
        }
        let target_at = r.at;
        let target_kind = TargetKind::from_tag(r.u8("target kind")?)
            .ok_or(RefusalDecodeError { at: target_at, what: "unknown target kind tag" })?;
        let class_at = r.at;
        let class = UnsafeClass::from_tag(r.u8("unsafe class")?)
            .ok_or(RefusalDecodeError { at: class_at, what: "unknown unsafe class tag" })?;
        let script_package = String::from_str_in(r.str("script_package")?, alloc);
        let script_version = String::from_str_in(r.str("script_version")?, alloc);
        let total_sites = r.u32("total_sites")? as usize;
        let ffi_sites = r.u32("ffi_sites")? as usize;

        let crate_count_at = r.at;
        let crate_len = r.u32("crate_counts length")? as usize;
        if crate_len > MAX_DECODED_CRATES {
            return Err(RefusalDecodeError { at: crate_count_at, what: "crate_counts exceeds cap" });
        }
        let mut crate_counts: AVec<'a, CrateUnsafeCount<'a>> = Vec::with_capacity_in(crate_len, alloc);
        for _ in 0..crate_len {
            let package = String::from_str_in(r.str("crate package")?, alloc);
            let version = String::from_str_in(r.str("crate version")?, alloc);
            let crate_name = String::from_str_in(r.str("crate_name")?, alloc);
            let total = r.u32("crate total")? as usize;
            let mem_unsafe = r.u32("crate mem_unsafe")? as usize;
            let native_ffi = r.u32("crate native_ffi")? as usize;
            crate_counts.push(CrateUnsafeCount {
                package,
                version,
                crate_name,
                total,
                mem_unsafe,
                native_ffi,
            });
        }

        let site_count_at = r.at;
        let site_len = r.u32("sites length")? as usize;
        if site_len > MAX_DECODED_SITES {
            return Err(RefusalDecodeError { at: site_count_at, what: "sites exceeds cap" });
        }
        let mut sites: AVec<'a, UnsafeSite<'a>> = Vec::with_capacity_in(site_len, alloc);
        for _ in 0..site_len {
            let package = String::from_str_in(r.str("site package")?, alloc);
            let version = String::from_str_in(r.str("site version")?, alloc);
            let crate_name = String::from_str_in(r.str("site crate_name")?, alloc);
            let file = String::from_str_in(r.str("site file")?, alloc);
            let line = r.u32("site line")?;
            let col = r.u32("site col")?;
            let kind_at = r.at;
            let kind = UnsafeConstruct::from_tag(r.u8("site kind")?)
                .ok_or(RefusalDecodeError { at: kind_at, what: "unknown unsafe construct tag" })?;
            let snippet = String::from_str_in(r.str("site snippet")?, alloc);
            let snippet_first_line = r.u32("site snippet_first_line")?;
            let span_at = r.at;
            let span_start = r.u32("site span start")?;
            let span_end = r.u32("site span end")?;
            if span_start > span_end || span_end as usize > snippet.len() {
                return Err(RefusalDecodeError { at: span_at, what: "site span out of snippet bounds" });
            }
            sites.push(UnsafeSite {
                package,
                version,
                crate_name,
                file,
                line,
                col,
                kind,
                snippet,
                snippet_first_line,
                span: (span_start, span_end),
            });
        }

        if r.at != bytes.len() {
            return Err(RefusalDecodeError { at: r.at, what: "trailing bytes after refusal record" });
        }
        Ok(SafetyRefusal {
            target_kind,
            script_package,
            script_version,
            sites,
            crate_counts,
            total_sites,
            ffi_sites,
            class,
        })
    }

    /// Encodes this refusal as a lowercase hexadecimal UTF-8 string wrapping [`Self::encode`].
    ///
    /// Suitable for passing through UTF-8 note/failure channels (such as `Did::FailedSaying` and
    /// `engine_lines::Entry::Note`) with zero loss of structure.
    pub fn encode_hex<'b>(&self, alloc: Alloc<'b>) -> AString<'b> {
        let mut raw: AVec<'b, u8> = Vec::new_in(alloc);
        self.encode(&mut raw);
        let mut hex = String::with_capacity_in(raw.len() * 2, alloc);
        const HEX: &[u8; 16] = b"0123456789abcdef";
        for &b in raw.iter() {
            hex.push(char::from(HEX[(b >> 4) as usize]));
            hex.push(char::from(HEX[(b & 0x0f) as usize]));
        }
        hex
    }

    /// Decodes a [`SafetyRefusal`] previously encoded with [`Self::encode_hex`].
    pub fn decode_hex(hex: &str, alloc: Alloc<'a>) -> Result<SafetyRefusal<'a>, RefusalDecodeError> {
        let b = hex.as_bytes();
        if !b.len().is_multiple_of(2) {
            return Err(RefusalDecodeError { at: b.len(), what: "odd hex length" });
        }
        let mut raw: AVec<'a, u8> = Vec::with_capacity_in(b.len() / 2, alloc);
        for (idx, pair) in b.chunks_exact(2).enumerate() {
            let hi = decode_nibble(pair[0])
                .ok_or(RefusalDecodeError { at: idx * 2, what: "invalid hex digit" })?;
            let lo = decode_nibble(pair[1])
                .ok_or(RefusalDecodeError { at: idx * 2 + 1, what: "invalid hex digit" })?;
            raw.push((hi << 4) | lo);
        }
        Self::decode(raw.as_slice(), alloc)
    }
}

#[inline]
fn decode_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[inline]
fn put_u32(out: &mut AVec<'_, u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

#[inline]
fn put_str(out: &mut AVec<'_, u8>, s: &str) {
    put_u32(out, u32::try_from(s.len()).unwrap_or(u32::MAX));
    out.extend_from_slice(s.as_bytes());
}

struct BinReader<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl<'b> BinReader<'b> {
    fn take(&mut self, n: usize, what: &'static str) -> Result<&'b [u8], RefusalDecodeError> {
        let end = self.at.checked_add(n).ok_or(RefusalDecodeError { at: self.at, what })?;
        let slice = self.bytes.get(self.at..end).ok_or(RefusalDecodeError { at: self.at, what })?;
        self.at = end;
        Ok(slice)
    }

    fn u8(&mut self, what: &'static str) -> Result<u8, RefusalDecodeError> {
        Ok(self.take(1, what)?[0])
    }

    fn u32(&mut self, what: &'static str) -> Result<u32, RefusalDecodeError> {
        let b = self.take(4, what)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn str(&mut self, what: &'static str) -> Result<&'b str, RefusalDecodeError> {
        let len_at = self.at;
        let len = self.u32(what)? as usize;
        if len > MAX_DECODED_STR_BYTES {
            return Err(RefusalDecodeError { at: len_at, what: "string exceeds cap" });
        }
        let s_at = self.at;
        let slice = self.take(len, what)?;
        core::str::from_utf8(slice).map_err(|_| RefusalDecodeError { at: s_at, what: "invalid UTF-8 string" })
    }
}

impl fmt::Display for SafetyRefusal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind_label = self.target_kind.label();
        let sites_word = if self.total_sites == 1 { "site" } else { "sites" };
        match self.class {
            UnsafeClass::MemUnsafeOnly => writeln!(
                f,
                "refused {kind_label} for `{}` v{}: found {} forbidden unsafe {sites_word} (memory unsafe only, 0 FFI/syscalls):",
                self.script_package.as_str(),
                self.script_version.as_str(),
                self.total_sites
            )?,
            UnsafeClass::NativeFfi => writeln!(
                f,
                "refused {kind_label} for `{}` v{}: found {} forbidden unsafe {sites_word} (native FFI/asm: {}):",
                self.script_package.as_str(),
                self.script_version.as_str(),
                self.total_sites,
                self.ffi_sites
            )?,
        }
        if !self.crate_counts.is_empty() {
            write!(f, "  crates: ")?;
            for (i, c) in self.crate_counts.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{} ({})", c.package.as_str(), c.total)?;
            }
            writeln!(f)?;
        }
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
                "to allow this {kind_label} explicitly, add `{pkg}` (or `{}`) under `[workspace.metadata.blaze.unsafe-scripts]` in Cargo.toml, or pass `--allow-unsafe-script={pkg}` (or `--allow-unsafe-script={}@{}`)",
                first.package.as_str(),
                first.package.as_str(),
                first.version.as_str(),
            )
        } else {
            write!(
                f,
                "to allow this {kind_label} explicitly, add `{pkg}` under `[workspace.metadata.blaze.unsafe-scripts]` in Cargo.toml, or pass `--allow-unsafe-script={pkg}`"
            )
        }
    }
}

/// Verifies every non-blessed crate (`krate_idx < input.untrusted_count`) in a build-script
/// or proc-macro closure and mints the sealed [`ScriptSafety`] proof or returns [`SafetyRefusal`].
///
/// - Returns `Ok(ScriptSafety::VerifiedSafe { closure_proof, .. })` **only** when zero
///   forbidden constructs exist across every untrusted crate in `0..input.untrusted_count`.
/// - Returns `Ok(ScriptSafety::AllowlistedUnsafe { .. })` when findings exist and every
///   offending crate (or the owning package itself) is authorized by `input.allowlist`.
/// - Returns `Err(SafetyRefusal)` with per-crate rollups, FFI classification, representative
///   inline source snippets, and actionable allowlist guidance otherwise.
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
    let mut uncovered_total: usize = 0;
    let mut uncovered_ffi: usize = 0;

    // Per-crate accumulator: (tally, up to 2 NativeFfi candidates, up to 2 MemUnsafe candidates).
    struct CrateBucket<'a> {
        count: CrateUnsafeCount<'a>,
        ffi_sites: AVec<'a, UnsafeSite<'a>>,
        mem_sites: AVec<'a, UnsafeSite<'a>>,
    }
    let mut buckets: AVec<'a, CrateBucket<'a>> = Vec::new_in(alloc);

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

        let mut bucket_idx: Option<usize> = None;

        for file in krate.files {
            hasher.part(file.path.as_bytes()).part(file.source.as_bytes());

            scan_source_for_unsafe_into(file.source, |hit| {
                match crate_grant {
                    Some(grant) => {
                        if first_covered.is_none() {
                            first_covered = Some((
                                grant.source,
                                grant.reason,
                                make_site(krate, file.path, file.source, hit, alloc),
                            ));
                        }
                    }
                    None => {
                        uncovered_total += 1;
                        let is_ffi = hit.kind.is_native_ffi();
                        if is_ffi {
                            uncovered_ffi += 1;
                        }
                        let idx = match bucket_idx {
                            Some(i) => i,
                            None => {
                                // Merge if the same (package, version, crate_name) appears across units.
                                let existing = buckets.iter().position(|b| {
                                    b.count.package.as_str() == krate.package
                                        && b.count.version.as_str() == krate.version
                                        && b.count.crate_name.as_str() == krate.crate_name
                                });
                                let i = match existing {
                                    Some(i) => i,
                                    None => {
                                        let i = buckets.len();
                                        buckets.push(CrateBucket {
                                            count: CrateUnsafeCount {
                                                package: String::from_str_in(krate.package, alloc),
                                                version: String::from_str_in(krate.version, alloc),
                                                crate_name: String::from_str_in(krate.crate_name, alloc),
                                                total: 0,
                                                mem_unsafe: 0,
                                                native_ffi: 0,
                                            },
                                            ffi_sites: Vec::new_in(alloc),
                                            mem_sites: Vec::new_in(alloc),
                                        });
                                        i
                                    }
                                };
                                bucket_idx = Some(i);
                                i
                            }
                        };
                        let b = &mut buckets[idx];
                        b.count.total += 1;
                        if is_ffi {
                            b.count.native_ffi += 1;
                            if b.ffi_sites.len() < 2 {
                                b.ffi_sites.push(make_site(krate, file.path, file.source, hit, alloc));
                            }
                        } else {
                            b.count.mem_unsafe += 1;
                            if b.mem_sites.len() < 2 {
                                b.mem_sites.push(make_site(krate, file.path, file.source, hit, alloc));
                            }
                        }
                    }
                }
            });
        }
    }

    if uncovered_total > 0 {
        // Sort crates descending by total sites, then native_ffi, then ascending by identity (Rule 25).
        buckets.sort_unstable_by(|a, b| {
            b.count
                .total
                .cmp(&a.count.total)
                .then_with(|| b.count.native_ffi.cmp(&a.count.native_ffi))
                .then_with(|| a.count.package.as_str().cmp(b.count.package.as_str()))
                .then_with(|| a.count.version.as_str().cmp(b.count.version.as_str()))
                .then_with(|| a.count.crate_name.as_str().cmp(b.count.crate_name.as_str()))
        });

        // Select up to `MAX_REPORTED_SITES` representative sites:
        // 1. First NativeFfi site from each crate (diverse FFI crates first)
        // 2. Remaining NativeFfi sites
        // 3. First MemUnsafe site from each crate not yet represented
        // 4. Remaining MemUnsafe sites
        let mut selected: AVec<'a, UnsafeSite<'a>> = Vec::with_capacity_in(MAX_REPORTED_SITES, alloc);
        let mut crate_has_site: AVec<'a, bool> = Vec::with_capacity_in(buckets.len(), alloc);
        crate_has_site.resize(buckets.len(), false);
        let mut ffi_cursor: AVec<'a, usize> = Vec::with_capacity_in(buckets.len(), alloc);
        ffi_cursor.resize(buckets.len(), 0);
        let mut mem_cursor: AVec<'a, usize> = Vec::with_capacity_in(buckets.len(), alloc);
        mem_cursor.resize(buckets.len(), 0);

        for (i, b) in buckets.iter().enumerate() {
            if selected.len() >= MAX_REPORTED_SITES {
                break;
            }
            if let Some(site) = b.ffi_sites.first() {
                selected.push(site.clone());
                crate_has_site[i] = true;
                ffi_cursor[i] = 1;
            }
        }
        for (i, b) in buckets.iter().enumerate() {
            while selected.len() < MAX_REPORTED_SITES && ffi_cursor[i] < b.ffi_sites.len() {
                selected.push(b.ffi_sites[ffi_cursor[i]].clone());
                crate_has_site[i] = true;
                ffi_cursor[i] += 1;
            }
        }
        for (i, b) in buckets.iter().enumerate() {
            if selected.len() >= MAX_REPORTED_SITES {
                break;
            }
            if !crate_has_site[i]
                && let Some(site) = b.mem_sites.first()
            {
                selected.push(site.clone());
                crate_has_site[i] = true;
                mem_cursor[i] = 1;
            }
        }
        for (i, b) in buckets.iter().enumerate() {
            while selected.len() < MAX_REPORTED_SITES && mem_cursor[i] < b.mem_sites.len() {
                selected.push(b.mem_sites[mem_cursor[i]].clone());
                mem_cursor[i] += 1;
            }
        }

        let mut crate_counts: AVec<'a, CrateUnsafeCount<'a>> = Vec::with_capacity_in(buckets.len(), alloc);
        for b in buckets.into_iter() {
            crate_counts.push(b.count);
        }

        let class = if uncovered_ffi > 0 {
            UnsafeClass::NativeFfi
        } else {
            UnsafeClass::MemUnsafeOnly
        };

        return Err(SafetyRefusal {
            target_kind: input.target_kind,
            script_package: String::from_str_in(input.script_package, alloc),
            script_version: String::from_str_in(input.script_version, alloc),
            sites: selected,
            crate_counts,
            total_sites: uncovered_total,
            ffi_sites: uncovered_ffi,
            class,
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
    source: &str,
    hit: SourceFinding,
    alloc: Alloc<'a>,
) -> UnsafeSite<'a> {
    let (snippet, snippet_first_line, span) = extract_snippet(source, hit, alloc);
    UnsafeSite {
        package: String::from_str_in(krate.package, alloc),
        version: String::from_str_in(krate.version, alloc),
        crate_name: String::from_str_in(krate.crate_name, alloc),
        file: String::from_str_in(file_path, alloc),
        line: hit.line,
        col: hit.col,
        kind: hit.kind,
        snippet,
        snippet_first_line,
        span,
    }
}

/// Extracts a bounded 1–2 line UTF-8 snippet around `hit` from `source`, returning
/// `(snippet, snippet_first_line_0based, (span_start, span_end))`.
fn extract_snippet<'a>(
    source: &str,
    hit: SourceFinding,
    alloc: Alloc<'a>,
) -> (AString<'a>, u32, (u32, u32)) {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let raw_start = (hit.byte_start as usize).min(len);
    let raw_end = (hit.byte_end as usize).clamp(raw_start, len);
    let start = floor_char_boundary(source, raw_start);
    let end = ceil_char_boundary(source, raw_end).max(start);

    let cur_line_start = bytes[..start].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
    let mut cur_line_end = bytes[end..].iter().position(|&b| b == b'\n').map_or(len, |i| end + i);
    if cur_line_end > cur_line_start && bytes[cur_line_end - 1] == b'\r' {
        cur_line_end -= 1;
    }

    let hit_line_0 = hit.line.saturating_sub(1);

    // Try including 1 preceding non-blank context line when it fits comfortably within `MAX_SNIPPET_BYTES`.
    if cur_line_start > 0 && cur_line_end.saturating_sub(cur_line_start) <= MAX_SNIPPET_BYTES {
        let prev_end_raw = cur_line_start - 1;
        let prev_line_start = bytes[..prev_end_raw].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
        let prev_end = if prev_end_raw > prev_line_start && bytes[prev_end_raw - 1] == b'\r' {
            prev_end_raw - 1
        } else {
            prev_end_raw
        };
        let prev_non_blank = bytes[prev_line_start..prev_end].iter().any(|&b| !b.is_ascii_whitespace());
        let combined_len = (prev_end - prev_line_start) + 1 + (cur_line_end - cur_line_start);
        if prev_non_blank && combined_len <= MAX_SNIPPET_BYTES && hit_line_0 > 0 {
            let mut out = String::with_capacity_in(combined_len, alloc);
            out.push_str(&source[prev_line_start..prev_end]);
            out.push('\n');
            let prefix_len = out.len();
            out.push_str(&source[cur_line_start..cur_line_end]);
            let s0 = u32::try_from(prefix_len + (start - cur_line_start)).unwrap_or(0);
            let s1 = u32::try_from(prefix_len + (end - cur_line_start).min(cur_line_end - cur_line_start)).unwrap_or(s0);
            return (out, hit_line_0 - 1, (s0, s1.max(s0)));
        }
    }

    // Single line: keep exact line prefix when the span ends within `MAX_SNIPPET_BYTES`,
    // otherwise window around the offending token on valid UTF-8 boundaries.
    let (win_start, win_end) = if cur_line_end.saturating_sub(cur_line_start) <= MAX_SNIPPET_BYTES {
        (cur_line_start, cur_line_end)
    } else if end.saturating_sub(cur_line_start) <= MAX_SNIPPET_BYTES {
        (cur_line_start, floor_char_boundary(source, cur_line_start + MAX_SNIPPET_BYTES).min(cur_line_end))
    } else {
        let half = MAX_SNIPPET_BYTES / 2;
        let ws = ceil_char_boundary(source, start.saturating_sub(half).max(cur_line_start));
        let we = floor_char_boundary(source, (ws + MAX_SNIPPET_BYTES).min(cur_line_end)).max(end.min(cur_line_end));
        (ws.min(start), we.max(start))
    };

    let snippet = String::from_str_in(&source[win_start..win_end], alloc);
    let s0 = u32::try_from(start.saturating_sub(win_start).min(snippet.len())).unwrap_or(0);
    let s1 = u32::try_from(end.saturating_sub(win_start).min(snippet.len())).unwrap_or(s0);
    (snippet, hit_line_0, (s0, s1.max(s0)))
}

#[inline]
fn floor_char_boundary(s: &str, mut idx: usize) -> usize {
    idx = idx.min(s.len());
    while idx > 0 && !s.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

#[inline]
fn ceil_char_boundary(s: &str, mut idx: usize) -> usize {
    idx = idx.min(s.len());
    while idx < s.len() && !s.is_char_boundary(idx) {
        idx += 1;
    }
    idx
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
        let byte_start = u32::try_from(self.pos).unwrap_or(u32::MAX);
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
                            on_finding(span.finding(kind));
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

        if !consumed {
            self.start_after(tok);
        }
    }

    fn feed_asm_only(&mut self, tok: Token<'_>, on_finding: &mut impl FnMut(SourceFinding)) {
        match (self.after, tok.kind) {
            (After::AsmName { kind, span }, TokenKind::Bang) => {
                self.after = After::AsmBang { kind, span: span.extended_to(tok.span()) };
            }
            (
                After::AsmBang { kind, span },
                TokenKind::LParen | TokenKind::LBrack | TokenKind::LCurly,
            ) => {
                on_finding(span.finding(kind));
                self.after = After::Nothing;
            }
            _ => match tok.kind {
                TokenKind::Ident(name) | TokenKind::RawIdent(name) => {
                    if let Some(kind) = classify_asm_name(name) {
                        self.after = After::AsmName { kind, span: tok.span() };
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
            TokenKind::Ident("unsafe") => After::Unsafe { span: tok.span() },
            TokenKind::Ident("extern") => After::Extern {
                unsafe_at: None,
                extern_at: tok.span(),
                abi_is_rust: None,
            },
            TokenKind::Ident("static") => After::Static { span: tok.span() },
            TokenKind::Ident(name) | TokenKind::RawIdent(name) => match classify_asm_name(name) {
                Some(kind) => After::AsmName { kind, span: tok.span() },
                None => After::Nothing,
            },
            TokenKind::Pound => After::Pound,
            _ => After::Nothing,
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
    use blaze_own::{String, Vec, format_in};
    use blaze_sim::Config;

    use super::{
        AllowlistGrant, AllowlistSource, ClosureCrate, ClosureFile, ClosureSafetyInput,
        MAX_REPORTED_SITES, MAX_SNIPPET_BYTES, SafetyRefusal, ScriptSafety, TargetKind,
        UnsafeClass, UnsafeConstruct, scan_source_for_unsafe, verify_closure_safety,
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
            let mut got = Vec::with_capacity_in(hits.len(), alloc);
            for h in hits.iter() {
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
                got.push((h.line, h.col, h.kind));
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
            let hits = scan_source_for_unsafe(src, alloc);
            assert!(
                hits.is_empty(),
                "expected zero findings for safe source {src:?}, got {hits:?}"
            );
        }
    }

    #[test]
    fn scanner_ignores_token_macro_unsafe_but_flags_unsafe_block() {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn parse(input: S) { if input.peek(Token![unsafe]) { foo!(unsafe); bar!(unsafe(x)); } }";
        assert!(scan_source_for_unsafe(src, alloc).is_empty(), "Token![unsafe] and macro args must not be flagged");
        let hits = scan_source_for_unsafe("fn f() { unsafe { let _ = 1; } }", alloc);
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].kind, UnsafeConstruct::UnsafeBlock);
    }

    #[test]
    fn scanner_handles_tricky_string_and_raw_string_escapes() {
        let alloc = blaze_own::testing::heap().alloc();

        // Trailing escaped backslash closes normal string, so `unsafe {}` after it IS live code.
        let src1 = "fn f() { let _ = \"foo\\\\\"; unsafe {} }";
        let hits = scan_source_for_unsafe(src1, alloc);
        assert_eq!(hits.len(), 1);
        assert_eq!((hits[0].line, hits[0].col, hits[0].kind), (1, 27, UnsafeConstruct::UnsafeBlock));
        assert_eq!(&src1[hits[0].byte_start as usize..hits[0].byte_end as usize], "unsafe");

        // Raw strings have no backslash escapes, so `r"foo\"` closes before `unsafe {}`.
        let src2 = "fn f() { let _ = r\"foo\\\"; unsafe {} }";
        let hits = scan_source_for_unsafe(src2, alloc);
        assert_eq!(hits.len(), 1);
        assert_eq!((hits[0].line, hits[0].col, hits[0].kind), (1, 27, UnsafeConstruct::UnsafeBlock));
        assert_eq!(&src2[hits[0].byte_start as usize..hits[0].byte_end as usize], "unsafe");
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
            target_kind: TargetKind::BuildScript,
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
            target_kind: TargetKind::BuildScript,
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
                target_kind: TargetKind::BuildScript,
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
                target_kind: TargetKind::BuildScript,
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
                target_kind: TargetKind::BuildScript,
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
                target_kind: TargetKind::BuildScript,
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
                target_kind: TargetKind::BuildScript,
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
                target_kind: TargetKind::BuildScript,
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

    #[test]
    fn refusal_rollup_ffi_priority_snippets_and_codec_roundtrip() {
        let alloc = blaze_own::testing::heap().alloc();

        let syn_files = [ClosureFile {
            path: "src/buffer.rs",
            source: "pub fn begin(ptr: *const u8) -> u8 {\n    unsafe { *ptr }\n}\npub unsafe fn a() {}\npub unsafe fn b() {}\n",
        }];
        let pm2_files = [ClosureFile {
            path: "src/fallback.rs",
            source: "struct S;\nunsafe impl Send for S {}\n",
        }];
        let ffi_files = [ClosureFile {
            path: "src/sys.rs",
            source: "// native binding\nextern \"C\" {\n    fn c_call();\n}\n",
        }];

        // 1. ProcMacro with only memory-unsafe constructs -> MemUnsafeOnly, sorted by count desc.
        let mem_crates = [
            ClosureCrate { package: "proc-macro2", version: "1.0.95", crate_name: "proc_macro2", files: &pm2_files },
            ClosureCrate { package: "syn", version: "2.0.100", crate_name: "syn", files: &syn_files },
        ];
        let mem_refusal = verify_closure_safety(
            &ClosureSafetyInput {
                target_kind: TargetKind::ProcMacro,
                script_package: "serde_derive",
                script_version: "1.0.229",
                crates: &mem_crates,
                untrusted_count: 2,
                allowlist: &[],
            },
            alloc,
        )
        .expect_err("mem-unsafe proc-macro must be refused");
        assert_eq!(mem_refusal.target_kind, TargetKind::ProcMacro);
        assert_eq!(mem_refusal.class, UnsafeClass::MemUnsafeOnly);
        assert_eq!(mem_refusal.total_sites, 4);
        assert_eq!(mem_refusal.ffi_sites, 0);
        assert_eq!(mem_refusal.crate_counts.len(), 2);
        assert_eq!(mem_refusal.crate_counts[0].package.as_str(), "syn");
        assert_eq!(mem_refusal.crate_counts[0].total, 3);
        assert_eq!(mem_refusal.crate_counts[1].package.as_str(), "proc-macro2");
        assert_eq!(mem_refusal.crate_counts[1].total, 1);
        // Diverse crates: first site from syn, second from proc-macro2.
        assert_eq!(mem_refusal.sites[0].package.as_str(), "syn");
        assert_eq!(mem_refusal.sites[1].package.as_str(), "proc-macro2");
        assert!(mem_refusal.sites.len() <= MAX_REPORTED_SITES);
        // Snippet for syn line 2 includes preceding context line 1 -> snippet_first_line == 0.
        let s0 = &mem_refusal.sites[0];
        assert_eq!(s0.line, 2);
        assert_eq!(s0.snippet_first_line, 0);
        assert_eq!(&s0.snippet.as_str()[s0.span.0 as usize..s0.span.1 as usize], "unsafe");
        assert!(s0.snippet.len() <= MAX_SNIPPET_BYTES);
        // Display names `proc-macro`, never `build script`.
        let disp = format_in!(alloc, "{mem_refusal}");
        assert!(disp.as_str().contains("proc-macro `serde_derive`") || disp.as_str().contains("refused proc-macro for `serde_derive`"), "{disp}");
        assert!(!disp.as_str().contains("build script"), "{disp}");

        // 2. BuildScript with FFI dep -> NativeFfi, and FFI site prioritized first.
        let ffi_crates = [
            ClosureCrate { package: "syn", version: "2.0.100", crate_name: "syn", files: &syn_files },
            ClosureCrate { package: "sys-dep", version: "0.1.0", crate_name: "sys_dep", files: &ffi_files },
        ];
        let ffi_refusal = verify_closure_safety(
            &ClosureSafetyInput {
                target_kind: TargetKind::BuildScript,
                script_package: "pcre2-sys",
                script_version: "0.2.10",
                crates: &ffi_crates,
                untrusted_count: 2,
                allowlist: &[],
            },
            alloc,
        )
        .expect_err("ffi build script must be refused");
        assert_eq!(ffi_refusal.target_kind, TargetKind::BuildScript);
        assert_eq!(ffi_refusal.class, UnsafeClass::NativeFfi);
        assert_eq!(ffi_refusal.ffi_sites, 1);
        assert_eq!(ffi_refusal.sites[0].package.as_str(), "sys-dep");
        assert!(ffi_refusal.sites[0].kind.is_native_ffi());
        assert_eq!(
            &ffi_refusal.sites[0].snippet.as_str()[ffi_refusal.sites[0].span.0 as usize..ffi_refusal.sites[0].span.1 as usize],
            "extern"
        );

        // 3. Deterministic binary & hex round-trip.
        let mut raw = Vec::new_in(alloc);
        ffi_refusal.encode(&mut raw);
        let decoded = SafetyRefusal::decode(raw.as_slice(), alloc).expect("binary decode");
        assert_eq!(decoded, ffi_refusal);

        let hex = mem_refusal.encode_hex(alloc);
        let decoded_hex = SafetyRefusal::decode_hex(hex.as_str(), alloc).expect("hex decode");
        assert_eq!(decoded_hex, mem_refusal);

        // Malformed inputs fail cleanly with typed error.
        assert!(SafetyRefusal::decode(b"BAD!", alloc).is_err());
        assert!(SafetyRefusal::decode_hex("abc", alloc).is_err());
        assert!(SafetyRefusal::decode_hex("zzzz", alloc).is_err());
    }

    #[test]
    fn long_line_snippet_is_bounded_and_span_stays_in_bounds() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut long = String::new_in(alloc);
        long.push_str("fn f() { let _ = \"");
        for _ in 0..300 {
            long.push('a');
        }
        long.push_str("\"; unsafe { 1 } }\n");
        let files = [ClosureFile { path: "src/long.rs", source: long.as_str() }];
        let crates = [ClosureCrate {
            package: "minified",
            version: "0.1.0",
            crate_name: "minified",
            files: &files,
        }];
        let refusal = verify_closure_safety(
            &ClosureSafetyInput {
                target_kind: TargetKind::BuildScript,
                script_package: "minified",
                script_version: "0.1.0",
                crates: &crates,
                untrusted_count: 1,
                allowlist: &[],
            },
            alloc,
        )
        .expect_err("must refuse");
        let site = &refusal.sites[0];
        assert!(site.snippet.len() <= MAX_SNIPPET_BYTES + 16, "snippet len {}", site.snippet.len());
        assert_eq!(&site.snippet.as_str()[site.span.0 as usize..site.span.1 as usize], "unsafe");
    }
}
