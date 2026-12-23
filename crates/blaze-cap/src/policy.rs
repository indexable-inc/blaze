//! Fine-grained capability policy model (`CapabilityPolicy`, `FsRule`, `NetRule`, `EnvRule`,
//! `ProcRule`, `ResourceLimits`), canonical path/host/CIDR validation, built-in sensitive path /
//! cloud metadata IP / secret env denials, and safe named presets.
//!
//! Zero stored allocators (`cap::SmallVec` + `&BrandedAlloc<'id, A>` + `DropWith`), zero `unsafe`,
//! zero `core::fmt`, zero `as` casts.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::{
    AllocFailure, Brand, BrandedAlloc, DropWith, Erased, FixedString, cap::SmallVec,
};
use blaze_text::{Put, Show, Writes};

use crate::plant::CapPlant;

/// Maximum byte length of a canonical filesystem path stored in a rule or denial.
pub const MAX_PATH_LEN: usize = 256;
/// Maximum byte length of a hostname or IP literal stored in a rule or denial (RFC 1035 max 253).
pub const MAX_HOST_LEN: usize = 253;
/// Maximum byte length of an environment variable, executable, or crate name.
pub const MAX_NAME_LEN: usize = 128;
/// Maximum number of rules per section in a single policy (Rule 18: bounded tables).
pub const MAX_POLICY_RULES_PER_SECTION: usize = 512;

/// Number of explicit `using` domains, independent of intrinsic effect rows.
pub const CAP_DOMAIN_BITS: usize = 8;

/// The domains a body requires. Individual operations still need broker grants.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CapSet(u16);

const _: () = assert!(core::mem::size_of::<CapSet>() <= 2);

impl CapSet {
    pub const NONE: Self = Self(0);
    pub const ALLOC: Self = Self(1 << 0);
    pub const FS: Self = Self(1 << 1);
    pub const NET: Self = Self(1 << 2);
    pub const ENV: Self = Self(1 << 3);
    pub const PROC: Self = Self(1 << 4);
    pub const STDIO: Self = Self(1 << 5);
    pub const CLOCK: Self = Self(1 << 6);
    pub const RNG: Self = Self(1 << 7);
    pub const ALL: Self = Self((1 << CAP_DOMAIN_BITS) - 1);
    /// CTFE supplies allocation from its compile-time arena.
    pub const CTFE_ALLOWED: Self = Self::ALLOC;
    /// All domains outside the compile-time arena block CTFE.
    pub const CTFE_FORBIDDEN: Self = Self::ALL.difference(Self::CTFE_ALLOWED);

    /// Canonical names in bit order.
    pub const DOMAINS: [(&'static str, Self); CAP_DOMAIN_BITS] = [
        ("alloc", Self::ALLOC),
        ("fs", Self::FS),
        ("net", Self::NET),
        ("env", Self::ENV),
        ("proc", Self::PROC),
        ("stdio", Self::STDIO),
        ("clock", Self::CLOCK),
        ("rng", Self::RNG),
    ];

    /// Keep only defined domains.
    pub const fn from_bits(bits: u16) -> Self {
        Self(bits & Self::ALL.0)
    }

    pub const fn bits(self) -> u16 {
        self.0
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "alloc" | "Alloc" => Some(Self::ALLOC),
            "fs" | "Fs" => Some(Self::FS),
            "net" | "Net" => Some(Self::NET),
            "env" | "Env" => Some(Self::ENV),
            "proc" | "Proc" => Some(Self::PROC),
            "stdio" | "Stdio" => Some(Self::STDIO),
            "clock" | "Clock" => Some(Self::CLOCK),
            "rng" | "Rng" => Some(Self::RNG),
            _ => None,
        }
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Exact capability domains to report in a CTFE refusal.
    pub const fn ctfe_blocking_caps(self) -> Self {
        self.intersection(Self::CTFE_FORBIDDEN)
    }

    /// Whether the compile-time arena supplies every required capability.
    pub const fn is_ctfe_eligible(self) -> bool {
        self.ctfe_blocking_caps().is_empty()
    }

    pub const fn contains(self, required: Self) -> bool {
        self.0 & required.0 == required.0
    }

    pub const fn is_subset_of(self, other: Self) -> bool {
        other.contains(self)
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
}

const _: () = assert!(
    CapSet::CTFE_FORBIDDEN.bits()
        == (CapSet::FS.bits()
            | CapSet::NET.bits()
            | CapSet::ENV.bits()
            | CapSet::PROC.bits()
            | CapSet::STDIO.bits()
            | CapSet::CLOCK.bits()
            | CapSet::RNG.bits())
);

impl Default for CapSet {
    fn default() -> Self {
        Self::NONE
    }
}

impl Show for CapSet {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str("using {");
        let mut separator = "";
        for (name, domain) in Self::DOMAINS {
            if self.contains(domain) {
                let _ = out.str(separator).str(name);
                separator = ", ";
            }
        }
        let _ = out.str("}");
    }
}

/// Validation error for paths, hosts, names, CIDRs, or port ranges.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PathError {
    /// Input was empty.
    Empty,
    /// Input exceeded the fixed byte capacity.
    TooLong,
    /// Inline storage refused a validated input at this byte capacity.
    StorageFull(usize),
    /// Input contained a NUL byte or control character.
    ControlByte,
    /// Path was not an absolute canonical POSIX path starting with `/`.
    NotAbsolute,
    /// Path contained a `..` or `.` segment (traversal or non-canonical).
    DotSegment,
    /// Path contained consecutive slashes `//` or a non-root trailing `/`.
    NonCanonicalSlash,
    /// Hostname or suffix contained invalid characters or structure.
    InvalidHost,
    /// Suffix domain lacked an alphabetic TLD label (would overlap numeric IPv4 literals).
    NumericTldSuffix,
    /// IPv4 CIDR prefix length exceeded 32.
    InvalidCidrPrefix,
    /// Port range had `start > end`.
    InvertedPortRange,
    /// Env variable name contained `=`.
    InvalidEnvName,
}

impl Show for PathError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let msg = match self {
            Self::Empty => "empty identifier or path",
            Self::TooLong => "identifier or path exceeds fixed byte cap",
            Self::StorageFull(cap) => {
                let _ = out.str("validated input exceeds storage capacity of ").int(*cap).str(" bytes");
                return;
            }
            Self::ControlByte => "contains NUL or ASCII control byte",
            Self::NotAbsolute => "path must be absolute (start with '/')",
            Self::DotSegment => "path contains '.' or '..' segment",
            Self::NonCanonicalSlash => "path contains '//' or trailing '/'",
            Self::InvalidHost => "invalid hostname or IP literal",
            Self::NumericTldSuffix => "suffix domain must end with an alphabetic TLD label",
            Self::InvalidCidrPrefix => "IPv4 CIDR prefix length must be <= 32",
            Self::InvertedPortRange => "port range start must be <= end",
            Self::InvalidEnvName => "environment variable name must not contain '='",
        };
        let _ = out.str(msg);
    }
}

/// Errors produced when building or attenuating a [`CapabilityPolicy`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CapError {
    /// Allocation through the caller's branded allocator failed.
    Alloc(AllocFailure),
    /// A path, host, name, CIDR, or port range failed validation.
    InvalidInput(PathError),
    /// Adding a rule would exceed [`MAX_POLICY_RULES_PER_SECTION`].
    RuleLimitExceeded,
}

impl From<AllocFailure> for CapError {
    #[inline]
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl From<PathError> for CapError {
    #[inline]
    fn from(err: PathError) -> Self {
        Self::InvalidInput(err)
    }
}

impl Show for CapError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Alloc(_) => {
                let _ = out.str("capability policy allocation failed");
            }
            Self::InvalidInput(e) => {
                let _ = out.str("invalid capability input: ").show(e);
            }
            Self::RuleLimitExceeded => {
                let _ = out
                    .str("capability policy exceeded max rules per section (")
                    .int(MAX_POLICY_RULES_PER_SECTION)
                    .str(")");
            }
        }
    }
}

/// Denials keep the longest prefix of whole characters that fits. Stop at the
/// first refusal even if a later, shorter character would fit.
fn denial_prefix<const N: usize>(raw: &str) -> FixedString<N> {
    let mut prefix = FixedString::<N>::new();
    for ch in raw.chars() {
        if prefix.try_push(ch).is_err() {
            break;
        }
    }
    prefix
}

#[cfg(test)]
#[test]
fn denial_prefix_stops_before_a_split_character() {
    assert_eq!(denial_prefix::<3>("a€b").as_str(), "a");
    assert_eq!(denial_prefix::<4>("a€b").as_str(), "a€");
    assert_eq!(denial_prefix::<5>("a€b").as_str(), "a€b");
}

/// Canonical absolute POSIX path stored inline with zero heap allocation (up to 256 bytes).
///
/// Guaranteed invariants (verified once at construction, Rule 74):
/// - non-empty, starts with `/`
/// - no NUL or ASCII control bytes (`< 0x20` or `0x7F`)
/// - no `.` or `..` segments
/// - no `//` and no trailing `/` except for root `"/"`
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FixedPath {
    inner: FixedString<MAX_PATH_LEN>,
}

impl FixedPath {
    /// Validates and constructs a canonical [`FixedPath`].
    pub fn from_canonical(raw: &str) -> Result<Self, PathError> {
        validate_canonical_path(raw)?;
        let mut inner = FixedString::<MAX_PATH_LEN>::new();
        inner.try_push_str(raw).map_err(|full| PathError::StorageFull(full.cap))?;
        Ok(Self { inner })
    }

    /// Constructs a best-effort display copy of a raw (possibly non-canonical) path strictly for
    /// error reporting in [`crate::CapDenied`]. Truncates cleanly at a UTF-8 boundary if longer
    /// than [`MAX_PATH_LEN`].
    pub(crate) fn for_denial_display(raw: &str) -> Self {
        Self { inner: denial_prefix(raw) }
    }

    /// Returns the path as a `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        self.inner.as_str()
    }

    /// Returns the path byte length.
    #[inline]
    pub const fn len(&self) -> usize {
        self.inner.len()
    }

    /// Returns whether the path is empty (only possible for denial display of an empty input).
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }
}

impl Ord for FixedPath {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for FixedPath {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Show for FixedPath {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str(self.as_str());
    }
}

/// Validates that `raw` is a canonical absolute POSIX path.
pub fn validate_canonical_path(raw: &str) -> Result<(), PathError> {
    if raw.is_empty() {
        return Err(PathError::Empty);
    }
    if raw.len() > MAX_PATH_LEN {
        return Err(PathError::TooLong);
    }
    let bytes = raw.as_bytes();
    if bytes.first() != Some(&b'/') {
        return Err(PathError::NotAbsolute);
    }
    for &b in bytes {
        if b < 0x20 || b == 0x7F {
            return Err(PathError::ControlByte);
        }
    }
    if raw.len() > 1 && bytes.last() == Some(&b'/') {
        return Err(PathError::NonCanonicalSlash);
    }
    if raw == "/" {
        return Ok(());
    }
    // Check segments after the leading '/'.
    let rest = raw.get(1..).unwrap_or("");
    for seg in rest.split('/') {
        if seg.is_empty() {
            return Err(PathError::NonCanonicalSlash);
        }
        if seg == "." || seg == ".." {
            return Err(PathError::DotSegment);
        }
    }
    Ok(())
}

/// Canonical lowercase ASCII hostname or IP literal stored inline (up to 253 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FixedHost {
    inner: FixedString<MAX_HOST_LEN>,
}

impl FixedHost {
    /// Validates and canonicalizes a host (ASCII lowercased, optional trailing dot stripped for
    /// DNS names, optional `[...]` brackets stripped for IPv6 literals).
    pub fn from_host(raw: &str) -> Result<Self, PathError> {
        if raw.is_empty() {
            return Err(PathError::Empty);
        }
        // Strip optional surrounding IPv6 brackets `[...]`.
        let unwrapped = if raw.starts_with('[') && raw.ends_with(']') && raw.len() >= 2 {
            raw.get(1..raw.len() - 1).unwrap_or("")
        } else {
            raw
        };
        // Strip single trailing DNS root dot if present (and not empty).
        let trimmed = if !unwrapped.contains(':') && unwrapped.len() > 1 && unwrapped.ends_with('.') {
            unwrapped.get(..unwrapped.len() - 1).unwrap_or("")
        } else {
            unwrapped
        };
        if trimmed.is_empty() {
            return Err(PathError::Empty);
        }
        if trimmed.len() > MAX_HOST_LEN {
            return Err(PathError::TooLong);
        }
        let mut inner = FixedString::<MAX_HOST_LEN>::new();
        for b in trimmed.bytes() {
            if b < 0x20 || b == 0x7F {
                return Err(PathError::ControlByte);
            }
            let valid = b.is_ascii_alphanumeric() || b == b'.' || b == b'-' || b == b':';
            if !valid {
                return Err(PathError::InvalidHost);
            }
            let lower = b.to_ascii_lowercase();
            inner.try_push(char::from(lower)).map_err(|full| PathError::StorageFull(full.cap))?;
        }
        let s = inner.as_str();
        if s.contains(':') || raw.starts_with('[') {
            if parse_ipv6(s).is_none() {
                return Err(PathError::InvalidHost);
            }
        } else {
            // Reject ambiguous legacy IPv4 spellings (octal, hexadecimal, shortened)
            // that a resolver could interpret differently from our strict IPv4 parser.
            let mut numeric = true;
            for label in s.split('.') {
                if label.is_empty() || label.len() > 63
                    || label.starts_with('-') || label.ends_with('-')
                {
                    return Err(PathError::InvalidHost);
                }
                numeric &= match label.strip_prefix("0x") {
                    Some(hex) => !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()),
                    None => label.bytes().all(|b| b.is_ascii_digit()),
                };
            }
            if numeric && parse_ipv4(s).is_none() {
                return Err(PathError::InvalidHost);
            }
        }
        Ok(Self { inner })
    }

    /// Validates and canonicalizes a suffix domain (optional leading `.` stripped, must end with
    /// an alphabetic TLD label so domain suffixes are strictly disjoint from IPv4 literals).
    pub fn from_suffix_domain(raw: &str) -> Result<Self, PathError> {
        let stripped = raw.strip_prefix('.').unwrap_or(raw);
        let host = Self::from_host(stripped)?;
        if host.as_str().contains(':') {
            return Err(PathError::InvalidHost);
        }
        let last_label = host.as_str().rsplit('.').next().unwrap_or("");
        let has_alpha = last_label.bytes().any(|b| b.is_ascii_alphabetic());
        if !has_alpha {
            return Err(PathError::NumericTldSuffix);
        }
        Ok(host)
    }

    /// Best-effort bounded display copy for denial diagnostics.
    pub(crate) fn for_denial_display(raw: &str) -> Self {
        Self { inner: denial_prefix(raw) }
    }

    /// Returns the canonical lowercase host string.
    #[inline]
    pub fn as_str(&self) -> &str {
        self.inner.as_str()
    }
}

impl Ord for FixedHost {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for FixedHost {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Show for FixedHost {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str(self.as_str());
    }
}

/// Bounded identifier for env vars, executables, and crate names (up to 128 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FixedName {
    inner: FixedString<MAX_NAME_LEN>,
}

impl FixedName {
    /// Validates a general identifier (non-empty, no control bytes, <= 128 bytes).
    pub fn from_name(raw: &str) -> Result<Self, PathError> {
        if raw.is_empty() {
            return Err(PathError::Empty);
        }
        if raw.len() > MAX_NAME_LEN {
            return Err(PathError::TooLong);
        }
        for b in raw.bytes() {
            if b < 0x20 || b == 0x7F {
                return Err(PathError::ControlByte);
            }
        }
        let mut inner = FixedString::<MAX_NAME_LEN>::new();
        inner.try_push_str(raw).map_err(|full| PathError::StorageFull(full.cap))?;
        Ok(Self { inner })
    }

    /// Validates an environment variable name (non-empty, no `=`, no control bytes).
    pub fn from_env_name(raw: &str) -> Result<Self, PathError> {
        let name = Self::from_name(raw)?;
        if name.as_str().as_bytes().contains(&b'=') {
            return Err(PathError::InvalidEnvName);
        }
        Ok(name)
    }

    /// Validates an executable allowlist entry (either a bare program name with no `/` or a
    /// canonical absolute path).
    pub fn from_executable(raw: &str) -> Result<Self, PathError> {
        // Root is a valid filesystem prefix, but has no executable basename.
        if raw == "/" {
            return Err(PathError::Empty);
        }
        let name = Self::from_name(raw)?;
        if raw.starts_with('/') {
            validate_canonical_path(raw)?;
        } else if raw.contains('/') || raw == "." || raw == ".." {
            return Err(PathError::DotSegment);
        }
        Ok(name)
    }

    /// Best-effort bounded display copy for denial diagnostics.
    pub(crate) fn for_denial_display(raw: &str) -> Self {
        Self { inner: denial_prefix(raw) }
    }

    /// Returns the name as `&str`.
    #[inline]
    pub fn as_str(&self) -> &str {
        self.inner.as_str()
    }
}

impl Ord for FixedName {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for FixedName {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Show for FixedName {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let _ = out.str(self.as_str());
    }
}

/// Filesystem access mode.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FsAccess {
    /// Read-only access (open for read, stat, readdir).
    Read,
    /// Write-only access (create, write, truncate, unlink, mkdir).
    Write,
    /// Both read and write access.
    ReadWrite,
}

impl FsAccess {
    const BIT_READ: u8 = 0b01;
    const BIT_WRITE: u8 = 0b10;

    /// Encodes as canonical 2-bit bitmask.
    #[inline]
    pub const fn bits(self) -> u8 {
        match self {
            Self::Read => Self::BIT_READ,
            Self::Write => Self::BIT_WRITE,
            Self::ReadWrite => Self::BIT_READ | Self::BIT_WRITE,
        }
    }

    /// Decodes from canonical 2-bit bitmask.
    #[inline]
    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0b01 => Some(Self::Read),
            0b10 => Some(Self::Write),
            0b11 => Some(Self::ReadWrite),
            _ => None,
        }
    }

    /// Returns whether `self` includes read access.
    #[inline]
    pub const fn has_read(self) -> bool {
        (self.bits() & Self::BIT_READ) != 0
    }

    /// Returns whether `self` includes write access.
    #[inline]
    pub const fn has_write(self) -> bool {
        (self.bits() & Self::BIT_WRITE) != 0
    }

    /// Returns whether `self` grants all bits required by `requested`.
    #[inline]
    pub const fn allows(self, requested: Self) -> bool {
        (self.bits() & requested.bits()) == requested.bits()
    }

    /// Exact intersection of two access modes.
    #[inline]
    pub const fn intersect(self, other: Self) -> Option<Self> {
        Self::from_bits(self.bits() & other.bits())
    }
}

impl Show for FsAccess {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let s = match self {
            Self::Read => "read",
            Self::Write => "write",
            Self::ReadWrite => "read+write",
        };
        let _ = out.str(s);
    }
}

/// Fine-grained filesystem capability rule.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FsRule {
    pub access: FsAccess,
    pub canonical_prefix: FixedPath,
}

impl FsRule {
    /// Constructs a validated filesystem rule.
    pub fn new(access: FsAccess, canonical_prefix: &str) -> Result<Self, PathError> {
        Ok(Self { access, canonical_prefix: FixedPath::from_canonical(canonical_prefix)? })
    }

    /// Exact set-theoretic intersection of two filesystem rules.
    pub fn intersect(&self, other: &Self, plant: CapPlant) -> Option<Self> {
        let access = self.access.intersect(other.access)?;
        let p1 = self.canonical_prefix.as_str();
        let p2 = other.canonical_prefix.as_str();
        let narrower = if path_matches_prefix_planted(p1, p2, plant) {
            self.canonical_prefix
        } else if path_matches_prefix_planted(p2, p1, plant) {
            other.canonical_prefix
        } else {
            return None;
        };
        Some(Self { access, canonical_prefix: narrower })
    }
}

/// Strict segment-boundary prefix match on canonical POSIX paths.
///
/// For example:
/// - `path_matches_prefix("/app/data", "/app/data") == true`
/// - `path_matches_prefix("/app/data/file.txt", "/app/data") == true`
/// - `path_matches_prefix("/app/data-secret", "/app/data") == false`
/// - `path_matches_prefix("/app/data2", "/app/data") == false`
#[inline]
pub fn path_matches_prefix(canonical_path: &str, canonical_prefix: &str) -> bool {
    path_matches_prefix_planted(canonical_path, canonical_prefix, CapPlant::None)
}

/// Planted-bug-aware variant of [`path_matches_prefix`] for oracle controls.
#[inline]
pub fn path_matches_prefix_planted(
    canonical_path: &str,
    canonical_prefix: &str,
    plant: CapPlant,
) -> bool {
    // A denial diagnostic can also carry an unvalidated FixedPath. In particular
    // the empty string would otherwise match every absolute path at byte zero.
    if validate_canonical_path(canonical_path).is_err()
        || validate_canonical_path(canonical_prefix).is_err()
    {
        return false;
    }
    matches_validated_path(canonical_path, canonical_prefix, plant)
}

fn matches_validated_path(canonical_path: &str, canonical_prefix: &str, plant: CapPlant) -> bool {
    // Any nonempty segment prefix of a validated path is itself canonical.
    if canonical_prefix.is_empty() {
        return false;
    }
    if plant.active(CapPlant::FsPrefixWithoutSegmentBoundary) {
        return canonical_path.starts_with(canonical_prefix);
    }
    if canonical_prefix == "/" {
        return canonical_path.starts_with('/');
    }
    if canonical_path == canonical_prefix {
        return true;
    }
    canonical_path.starts_with(canonical_prefix)
        && canonical_path.as_bytes().get(canonical_prefix.len()) == Some(&b'/')
}

/// Built-in sensitive path categories denied by default (even inside `workspace_dev_default`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SensitivePathKind {
    /// SSH keys/config (`~/.ssh`, `.../.ssh/...`).
    SshCredentials,
    /// AWS credentials (`~/.aws`, `.../.aws/...`).
    AwsCredentials,
    /// GnuPG keyring (`~/.gnupg`, `.../.gnupg/...`).
    GnupgKeyring,
    /// Kubernetes config (`~/.kube`, `.../.kube/...`).
    KubeConfig,
    /// System password shadow file (`/etc/shadow`).
    EtcShadow,
    /// Dotenv secret file (`.env`, `.env.*`).
    DotEnv,
}

impl Show for SensitivePathKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let s = match self {
            Self::SshCredentials => "~/.ssh",
            Self::AwsCredentials => "~/.aws",
            Self::GnupgKeyring => "~/.gnupg",
            Self::KubeConfig => "~/.kube",
            Self::EtcShadow => "/etc/shadow",
            Self::DotEnv => ".env",
        };
        let _ = out.str(s);
    }
}

/// Returns the [`SensitivePathKind`] if `canonical_path` targets any built-in sensitive path
/// (`~/.ssh`, `~/.aws`, `~/.gnupg`, `~/.kube`, `/etc/shadow`, or `.env` / `.env.*`).
pub fn is_builtin_sensitive_path(canonical_path: &str) -> Option<SensitivePathKind> {
    if path_matches_prefix(canonical_path, "/etc/shadow") {
        return Some(SensitivePathKind::EtcShadow);
    }
    for seg in canonical_path.split('/') {
        match seg {
            ".ssh" => return Some(SensitivePathKind::SshCredentials),
            ".aws" => return Some(SensitivePathKind::AwsCredentials),
            ".gnupg" => return Some(SensitivePathKind::GnupgKeyring),
            ".kube" => return Some(SensitivePathKind::KubeConfig),
            ".env" => return Some(SensitivePathKind::DotEnv),
            _ => {
                if seg.starts_with(".env.") {
                    return Some(SensitivePathKind::DotEnv);
                }
            }
        }
    }
    None
}

/// Network socket direction / operation kind.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NetKind {
    /// Outbound connection (`connect`).
    Connect,
    /// Inbound listener (`bind` / `listen`).
    Listen,
}

impl Show for NetKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let s = match self {
            Self::Connect => "connect",
            Self::Listen => "listen",
        };
        let _ = out.str(s);
    }
}

/// Inclusive TCP/UDP port range (`start..=end`).
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortRange {
    pub start: u16,
    pub end: u16,
}

impl PortRange {
    /// Validates an inclusive port range `start..=end`.
    #[inline]
    pub const fn new(start: u16, end: u16) -> Result<Self, PathError> {
        if start > end {
            return Err(PathError::InvertedPortRange);
        }
        Ok(Self { start, end })
    }

    /// Single exact port.
    #[inline]
    pub const fn single(port: u16) -> Self {
        Self { start: port, end: port }
    }

    /// Any non-zero port (`1..=65535`).
    #[inline]
    pub const fn any() -> Self {
        Self { start: 1, end: 65535 }
    }

    /// Returns whether `port` falls within `start..=end`.
    #[inline]
    pub const fn contains(self, port: u16) -> bool {
        port >= self.start && port <= self.end
    }

    /// Exact intersection of two port ranges.
    #[inline]
    pub const fn intersect(self, other: Self) -> Option<Self> {
        let start = if self.start > other.start { self.start } else { other.start };
        let end = if self.end < other.end { self.end } else { other.end };
        if start <= end {
            Some(Self { start, end })
        } else {
            None
        }
    }
}

impl Show for PortRange {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if self.start == self.end {
            let _ = out.int(self.start);
        } else {
            let _ = out.int(self.start).byte(b'-').int(self.end);
        }
    }
}

/// Canonical IPv4 CIDR block (`addr` masked to `prefix_len`, `prefix_len <= 32`).
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CidrV4 {
    pub addr: [u8; 4],
    pub prefix_len: u8,
}

impl CidrV4 {
    /// Constructs a canonical IPv4 CIDR block, masking off host bits beyond `prefix_len`.
    pub const fn new(addr: [u8; 4], prefix_len: u8) -> Result<Self, PathError> {
        if prefix_len > 32 {
            return Err(PathError::InvalidCidrPrefix);
        }
        let mask = ipv4_prefix_mask(prefix_len);
        let masked = u32::from_be_bytes(addr) & mask;
        Ok(Self { addr: masked.to_be_bytes(), prefix_len })
    }

    /// Loopback CIDR `127.0.0.0/8`.
    #[inline]
    pub const fn loopback() -> Self {
        Self { addr: [127, 0, 0, 0], prefix_len: 8 }
    }

    /// Returns whether this CIDR contains `ip`.
    #[inline]
    pub const fn contains(self, ip: [u8; 4]) -> bool {
        if self.prefix_len > 32 {
            return false;
        }
        let mask = ipv4_prefix_mask(self.prefix_len);
        (u32::from_be_bytes(ip) & mask) == u32::from_be_bytes(self.addr)
    }

    /// Returns whether `self` is a superset of (or equal to) `other`.
    #[inline]
    pub const fn contains_cidr(self, other: Self) -> bool {
        self.prefix_len <= other.prefix_len && other.contains(other.addr) && self.contains(other.addr)
    }

    /// Exact intersection of two IPv4 CIDR blocks (always a CIDR block or empty).
    #[inline]
    pub const fn intersect(self, other: Self) -> Option<Self> {
        if self.contains_cidr(other) {
            Some(other)
        } else if other.contains_cidr(self) {
            Some(self)
        } else {
            None
        }
    }
}

impl Show for CidrV4 {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let [a, b, c, d] = self.addr;
        let _ = out
            .int(a)
            .byte(b'.')
            .int(b)
            .byte(b'.')
            .int(c)
            .byte(b'.')
            .int(d)
            .byte(b'/')
            .int(self.prefix_len);
    }
}

#[inline]
const fn ipv4_prefix_mask(prefix_len: u8) -> u32 {
    if prefix_len == 0 {
        0
    } else if prefix_len >= 32 {
        u32::MAX
    } else {
        let shift = 32 - u32::from_le_bytes([prefix_len, 0, 0, 0]);
        match u32::MAX.checked_shl(shift) {
            Some(m) => m,
            None => 0,
        }
    }
}

/// Host matching pattern in a [`NetRule`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HostPattern {
    /// Exact lowercase hostname or IP literal (e.g. `api.example.com`, `10.0.0.5`).
    ExactHost(FixedHost),
    /// DNS domain suffix on a dot boundary (e.g. `example.com` matches `example.com` and
    /// `api.example.com`, NEVER `evil-example.com`).
    SuffixDomain(FixedHost),
    /// Loopback endpoints only (`localhost`, `127.0.0.0/8`, `::1`).
    LoopbackOnly,
    /// IPv4 CIDR range (e.g. `10.0.0.0/8`).
    CidrV4(CidrV4),
}

impl HostPattern {
    /// Returns whether a canonical lowercase `host` matches this pattern.
    pub fn matches_canonical(&self, host: &str) -> bool {
        match self {
            Self::ExactHost(exact) => {
                if exact.as_str() == host {
                    return true;
                }
                // Also match canonicalized IPv6 textual variants (e.g. `::1` vs `0:0::1`).
                if let (Some(a), Some(b)) = (parse_ipv6(exact.as_str()), parse_ipv6(host)) {
                    return a == b;
                }
                false
            }
            Self::SuffixDomain(suffix) => host_matches_suffix(host, suffix.as_str()),
            Self::LoopbackOnly => is_loopback_host(host),
            Self::CidrV4(cidr) => parse_ipv4(host).is_some_and(|ip| cidr.contains(ip)),
        }
    }

    // A mapped socket reaches the same endpoint as native IPv4. Apply denials
    // across both spellings without extending IPv4 grants to IPv6 sockets.
    fn denies(&self, host: &str) -> bool {
        if self.matches_canonical(host) {
            return true;
        }
        let Some(ip) = ipv4_endpoint(host) else {
            return false;
        };
        match self {
            Self::ExactHost(h) => ipv4_endpoint(h.as_str()) == Some(ip),
            Self::CidrV4(cidr) => cidr.contains(ip),
            Self::LoopbackOnly => matches!(ip, [127, ..]),
            Self::SuffixDomain(_) => false,
        }
    }

    /// Exact set-theoretic intersection of two host patterns.
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        match (self, other) {
            (Self::ExactHost(a), Self::ExactHost(b)) => {
                if a == b {
                    Some(Self::ExactHost(*a))
                } else if let (Some(ia), Some(ib)) = (parse_ipv6(a.as_str()), parse_ipv6(b.as_str()))
                {
                    if ia == ib { Some(Self::ExactHost(*a)) } else { None }
                } else {
                    None
                }
            }
            (Self::ExactHost(h), Self::SuffixDomain(s))
            | (Self::SuffixDomain(s), Self::ExactHost(h)) => {
                if host_matches_suffix(h.as_str(), s.as_str()) {
                    Some(Self::ExactHost(*h))
                } else {
                    None
                }
            }
            (Self::ExactHost(h), Self::LoopbackOnly)
            | (Self::LoopbackOnly, Self::ExactHost(h)) => {
                if is_loopback_host(h.as_str()) {
                    Some(Self::ExactHost(*h))
                } else {
                    None
                }
            }
            (Self::ExactHost(h), Self::CidrV4(c))
            | (Self::CidrV4(c), Self::ExactHost(h)) => {
                if parse_ipv4(h.as_str()).is_some_and(|ip| c.contains(ip)) {
                    Some(Self::ExactHost(*h))
                } else {
                    None
                }
            }
            (Self::SuffixDomain(s1), Self::SuffixDomain(s2)) => {
                if host_matches_suffix(s1.as_str(), s2.as_str()) {
                    Some(Self::SuffixDomain(*s1))
                } else if host_matches_suffix(s2.as_str(), s1.as_str()) {
                    Some(Self::SuffixDomain(*s2))
                } else {
                    None
                }
            }
            (Self::SuffixDomain(s), Self::LoopbackOnly)
            | (Self::LoopbackOnly, Self::SuffixDomain(s)) => {
                // A single DNS label has no proper suffix on a dot boundary.
                if s.as_str() == "localhost" {
                    Some(Self::ExactHost(*s))
                } else {
                    None
                }
            }
            (Self::SuffixDomain(_), Self::CidrV4(_))
            | (Self::CidrV4(_), Self::SuffixDomain(_)) => {
                // SuffixDomain requires an alphabetic TLD; IPv4 literals are strictly numeric.
                None
            }
            (Self::LoopbackOnly, Self::LoopbackOnly) => Some(Self::LoopbackOnly),
            (Self::LoopbackOnly, Self::CidrV4(c))
            | (Self::CidrV4(c), Self::LoopbackOnly) => {
                c.intersect(CidrV4::loopback()).map(Self::CidrV4)
            }
            (Self::CidrV4(c1), Self::CidrV4(c2)) => c1.intersect(*c2).map(Self::CidrV4),
        }
    }
}

impl Show for HostPattern {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::ExactHost(h) => {
                let _ = out.show(h);
            }
            Self::SuffixDomain(s) => {
                let _ = out.str("*.").show(s);
            }
            Self::LoopbackOnly => {
                let _ = out.str("loopback");
            }
            Self::CidrV4(c) => {
                let _ = out.show(c);
            }
        }
    }
}

/// Fine-grained network capability rule.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NetRule {
    pub kind: NetKind,
    pub host: HostPattern,
    pub port: PortRange,
}

impl NetRule {
    /// Constructs a network rule.
    #[inline]
    pub const fn new(kind: NetKind, host: HostPattern, port: PortRange) -> Self {
        Self { kind, host, port }
    }

    pub(crate) fn validate(&self) -> Result<(), PathError> {
        let _ = PortRange::new(self.port.start, self.port.end)?;
        match self.host {
            HostPattern::ExactHost(host) => {
                let _ = canonical_host(host.as_str(), false)?;
            }
            HostPattern::SuffixDomain(host) => {
                let _ = canonical_host(host.as_str(), true)?;
            }
            HostPattern::LoopbackOnly => {}
            HostPattern::CidrV4(cidr) => {
                let _ = canonical_cidr(cidr.addr, cidr.prefix_len)?;
            }
        }
        Ok(())
    }

    /// Exact set-theoretic intersection of two network rules.
    pub fn intersect(&self, other: &Self) -> Option<Self> {
        if self.kind != other.kind {
            return None;
        }
        let port = self.port.intersect(other.port)?;
        let host = self.host.intersect(&other.host)?;
        Some(Self { kind: self.kind, host, port })
    }
}

pub(crate) fn canonical_host(raw: &str, suffix: bool) -> Result<FixedHost, PathError> {
    let host = if suffix {
        FixedHost::from_suffix_domain(raw)?
    } else {
        FixedHost::from_host(raw)?
    };
    if host.as_str() != raw {
        return Err(PathError::InvalidHost);
    }
    Ok(host)
}

pub(crate) fn canonical_cidr(addr: [u8; 4], prefix_len: u8) -> Result<CidrV4, PathError> {
    let cidr = CidrV4::new(addr, prefix_len)?;
    if cidr.addr != addr {
        return Err(PathError::InvalidHost);
    }
    Ok(cidr)
}

/// Matches a canonical lowercase `host` against a suffix domain on a dot boundary.
/// Only matches DNS names whose last label contains an ASCII alphabetic byte (disjoint from IPs).
pub fn host_matches_suffix(host: &str, suffix: &str) -> bool {
    if host.contains(':') {
        return false;
    }
    let last_label = host.rsplit('.').next().unwrap_or("");
    if !last_label.bytes().any(|b| b.is_ascii_alphabetic()) {
        return false;
    }
    if host == suffix {
        return true;
    }
    host.len() > suffix.len()
        && host.ends_with(suffix)
        && host.as_bytes().get(host.len() - suffix.len() - 1) == Some(&b'.')
}

/// Parses a strict dotted-decimal IPv4 address (`a.b.c.d`, no leading zeros except `"0"`).
pub fn parse_ipv4(s: &str) -> Option<[u8; 4]> {
    let mut octets = [0u8; 4];
    let mut parts = s.split('.');
    for octet in &mut octets {
        let part = parts.next()?;
        if part.is_empty() || part.len() > 3 {
            return None;
        }
        if part.len() > 1 && part.starts_with('0') {
            return None;
        }
        let mut val: u16 = 0;
        for b in part.bytes() {
            if !b.is_ascii_digit() {
                return None;
            }
            val = val * 10 + u16::from(b - b'0');
        }
        *octet = u8::try_from(val).ok()?;
    }
    if parts.next().is_none() { Some(octets) } else { None }
}

/// Parses a standard IPv6 literal (with optional `[...]` brackets) into 8 big-endian 16-bit groups.
pub fn parse_ipv6(raw: &str) -> Option<[u16; 8]> {
    let s = if raw.starts_with('[') && raw.ends_with(']') && raw.len() >= 2 {
        raw.get(1..raw.len() - 1)?
    } else {
        raw
    };
    // The core parser also accepts standard IPv6 literals with a dotted IPv4 tail.
    match s.parse::<core::net::Ipv6Addr>() {
        Ok(ip) => Some(ip.segments()),
        Err(_) => None,
    }
}

fn ipv4_endpoint(host: &str) -> Option<[u8; 4]> {
    if let Some(v6) = parse_ipv6(host) {
        return core::net::Ipv6Addr::from(v6).to_ipv4_mapped().map(|ip| ip.octets());
    }
    parse_ipv4(host)
}

/// Returns whether `host` refers to a loopback address (`localhost`, `127.0.0.0/8`, or `::1`).
pub fn is_loopback_host(host: &str) -> bool {
    if host.eq_ignore_ascii_case("localhost") {
        return true;
    }
    if let Some(ip) = parse_ipv4(host) {
        return matches!(ip, [127, ..]);
    }
    if let Some(v6) = parse_ipv6(host) {
        return v6 == [0, 0, 0, 0, 0, 0, 0, 1];
    }
    false
}

/// Returns whether `host` targets a cloud instance metadata endpoint (`169.254.169.254`,
/// `169.254.170.2`, `fd00:ec2::254`, `metadata.google.internal`, `metadata.goog`).
pub fn is_cloud_metadata_host(host: &str) -> bool {
    let trimmed = host.trim_end_matches('.');
    if trimmed.eq_ignore_ascii_case("metadata.google.internal")
        || trimmed.eq_ignore_ascii_case("metadata.goog")
    {
        return true;
    }
    if let Some(ip) = ipv4_endpoint(trimmed) {
        return ip == [169, 254, 169, 254] || ip == [169, 254, 170, 2];
    }
    parse_ipv6(trimmed) == Some([0xfd00, 0x0ec2, 0, 0, 0, 0, 0, 0x0254])
}

/// Environment variable capability rule.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EnvRule {
    pub var_name: FixedName,
}

impl EnvRule {
    /// Constructs a validated environment variable rule.
    pub fn new(var_name: &str) -> Result<Self, PathError> {
        Ok(Self { var_name: FixedName::from_env_name(var_name)? })
    }
}

/// Returns whether an environment variable name looks like a credential or secret
/// (`*_KEY`, `*_TOKEN`, `*_SECRET`, `*_PASSWORD`, `*_CREDENTIAL*`, `AWS_*`, etc.).
pub fn is_secret_looking_env(name: &str) -> bool {
    // Compare ASCII-case-insensitively without allocating.
    if eq_ascii_ci(name, "SECRET")
        || eq_ascii_ci(name, "TOKEN")
        || eq_ascii_ci(name, "PASSWORD")
        || eq_ascii_ci(name, "PASSWD")
        || eq_ascii_ci(name, "SSH_AUTH_SOCK")
        || eq_ascii_ci(name, "DATABASE_URL")
    {
        return true;
    }
    if starts_with_ascii_ci(name, "AWS_")
        || starts_with_ascii_ci(name, "OPENAI_")
        || starts_with_ascii_ci(name, "ANTHROPIC_")
        || starts_with_ascii_ci(name, "GEMINI_")
        || starts_with_ascii_ci(name, "STRIPE_")
        || starts_with_ascii_ci(name, "GITHUB_TOKEN")
    {
        return true;
    }
    ends_with_ascii_ci(name, "_KEY")
        || ends_with_ascii_ci(name, "_TOKEN")
        || ends_with_ascii_ci(name, "_SECRET")
        || ends_with_ascii_ci(name, "_PASSWORD")
        || ends_with_ascii_ci(name, "_PASSWD")
        || name.as_bytes().windows(b"_CREDENTIAL".len())
            .any(|part| part.eq_ignore_ascii_case(b"_CREDENTIAL"))
        || ends_with_ascii_ci(name, "_AUTH")
}

#[inline]
fn eq_ascii_ci(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

#[inline]
fn starts_with_ascii_ci(haystack: &str, prefix: &str) -> bool {
    haystack.len() >= prefix.len()
        && haystack
            .as_bytes()
            .get(..prefix.len())
            .is_some_and(|head| head.eq_ignore_ascii_case(prefix.as_bytes()))
}

#[inline]
fn ends_with_ascii_ci(haystack: &str, suffix: &str) -> bool {
    haystack.len() >= suffix.len()
        && haystack
            .as_bytes()
            .get(haystack.len() - suffix.len()..)
            .is_some_and(|tail| tail.eq_ignore_ascii_case(suffix.as_bytes()))
}

/// Subprocess execution capability rule.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProcRule {
    pub executable: FixedName,
}

impl ProcRule {
    /// Constructs a validated subprocess allow/deny rule.
    pub fn new(executable: &str) -> Result<Self, PathError> {
        Ok(Self { executable: FixedName::from_executable(executable)? })
    }
}

/// Quantitative resource bounds enforced alongside capabilities.
#[blaze::no_auto]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ResourceLimits {
    /// Maximum linear heap / sandbox memory budget in bytes.
    pub max_memory_bytes: u64,
    /// Maximum execution fuel / deterministic instruction budget.
    pub max_fuel: u64,
    /// Maximum concurrent open file descriptors.
    pub max_open_fds: u32,
}

const _: () = assert!(core::mem::size_of::<ResourceLimits>() <= 24);

impl ResourceLimits {
    /// Default limits for `remote_run_default` (256 MiB, 1B fuel, 16 fds).
    pub const fn remote_run_default() -> Self {
        Self { max_memory_bytes: 256 * 1024 * 1024, max_fuel: 1_000_000_000, max_open_fds: 16 }
    }

    /// Default limits for `workspace_dev_default` (2 GiB, 100B fuel, 256 fds).
    pub const fn workspace_dev_default() -> Self {
        Self {
            max_memory_bytes: 2 * 1024 * 1024 * 1024,
            max_fuel: 100_000_000_000,
            max_open_fds: 256,
        }
    }

    /// Default limits for `pure_dependency` (64 MiB, 100M fuel, 0 fds).
    pub const fn pure_dependency() -> Self {
        Self { max_memory_bytes: 64 * 1024 * 1024, max_fuel: 100_000_000, max_open_fds: 0 }
    }

    /// Unbounded limits for explicit `--allow-all`.
    pub const fn unlimited() -> Self {
        Self { max_memory_bytes: u64::MAX, max_fuel: u64::MAX, max_open_fds: u32::MAX }
    }

    /// Monotone attenuation: component-wise minimum.
    #[inline]
    pub const fn attenuate(self, other: Self) -> Self {
        Self {
            max_memory_bytes: if self.max_memory_bytes < other.max_memory_bytes {
                self.max_memory_bytes
            } else {
                other.max_memory_bytes
            },
            max_fuel: if self.max_fuel < other.max_fuel { self.max_fuel } else { other.max_fuel },
            max_open_fds: if self.max_open_fds < other.max_open_fds {
                self.max_open_fds
            } else {
                other.max_open_fds
            },
        }
    }
}

/// One bounded policy section. Keep its allocator brand invariant when sections move
/// independently between policies, including during effect-based attenuation.
#[blaze::linear]
pub struct PolicyRules<'id, T> {
    rules: SmallVec<T>,
    _brand: Brand<'id>,
}

// The section limit applies before every growth, so both counters fit in u16.
const _: () = assert!(MAX_POLICY_RULES_PER_SECTION < 1 << 16);
const _: () = assert!(core::mem::size_of::<PolicyRules<'static, FsRule>>() <= 12);

impl<'id, T: Copy> PolicyRules<'id, T> {
    const fn new() -> Self {
        Self { rules: SmallVec::new(), _brand: Brand::PHANTOM }
    }

    /// Inherit a section without exceeding the manifest rule limit.
    pub fn try_extend_from_slice<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        rules: &[T],
    ) -> Result<(), CapError> {
        if self.rules.len().saturating_add(rules.len()) > MAX_POLICY_RULES_PER_SECTION {
            return Err(CapError::RuleLimitExceeded);
        }
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { self.rules.try_extend_from_slice(rules)?; }
        Ok(())
    }
}

impl<T> PolicyRules<'_, T> {
    pub fn as_slice(&self) -> &[T] {
        self.rules.as_slice()
    }

    pub fn len(&self) -> usize {
        self.rules.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }
}

/// Complete capability policy for a process, embedded binary, or individual crate.
///
/// Linear policy with **zero stored allocator** (`PolicyRules<'id, _>`): pass the
/// matching `&BrandedAlloc<'id, A>` to mutating operations and consume via [`Self::free`] or
/// [`DropWith::drop_with`].
#[blaze::linear]
pub struct CapabilityPolicy<'id> {
    /// Explicit `--allow-all` opt-out (still honors explicit `*_deny` rules).
    pub allow_all: bool,
    /// Enforces built-in sensitive path denials (`~/.ssh`, `~/.aws`, `~/.gnupg`, `~/.kube`,
    /// `/etc/shadow`, `.env`), cloud metadata IP denials (`169.254.169.254`, `fd00:ec2::254`,
    /// `metadata.google.internal`), and default denial of secret-looking env vars.
    pub enforce_builtin_denies: bool,
    /// Standard I/O streams (`stdin`/`stdout`/`stderr`).
    pub allow_stdio: bool,
    /// Monotonic clock reads.
    pub allow_monotonic_clock: bool,
    /// Deterministic seeded PRNG access.
    pub allow_deterministic_rng: bool,
    /// Explicit filesystem allowlist rules.
    pub fs_allow: PolicyRules<'id, FsRule>,
    /// Explicit filesystem denylist rules (deny ALWAYS beats allow).
    pub fs_deny: PolicyRules<'id, FsRule>,
    /// Explicit network allowlist rules.
    pub net_allow: PolicyRules<'id, NetRule>,
    /// Explicit network denylist rules (deny ALWAYS beats allow).
    pub net_deny: PolicyRules<'id, NetRule>,
    /// Explicit environment variable allowlist.
    pub env_allow: PolicyRules<'id, EnvRule>,
    /// Explicit environment variable denylist (deny ALWAYS beats allow).
    pub env_deny: PolicyRules<'id, EnvRule>,
    /// Explicit subprocess executable allowlist.
    pub proc_allow: PolicyRules<'id, ProcRule>,
    /// Explicit subprocess executable denylist (deny ALWAYS beats allow).
    pub proc_deny: PolicyRules<'id, ProcRule>,
    /// Quantitative memory, fuel, and file-descriptor caps.
    pub limits: ResourceLimits,
}

// Eight 12-byte sections, 24 bytes of limits and five flags, aligned to eight.
const _: () = assert!(core::mem::size_of::<CapabilityPolicy<'static>>() <= 128);

impl<'id> CapabilityPolicy<'id> {
    /// Domain preflight only. Even the pure dependency budget permits bounded allocation
    /// when its memory limit is positive. Rule denials still apply at each hostcall.
    pub fn granted_caps(&self) -> CapSet {
        let mut caps = CapSet::NONE;
        for (domain, granted) in [
            (CapSet::ALLOC, self.limits.max_memory_bytes > 0),
            (CapSet::FS, self.allow_all || !self.fs_allow.is_empty()),
            (CapSet::NET, self.allow_all || !self.net_allow.is_empty()),
            (CapSet::ENV, self.allow_all || !self.env_allow.is_empty()),
            (CapSet::PROC, self.allow_all || !self.proc_allow.is_empty()),
            (CapSet::STDIO, self.allow_stdio),
            (CapSet::CLOCK, self.allow_monotonic_clock),
            (CapSet::RNG, self.allow_deterministic_rng),
        ] {
            if granted {
                caps = caps.union(domain);
            }
        }
        caps
    }

    /// Reports all missing `using` domains together.
    pub fn permits_caps(&self, required: CapSet) -> Result<(), CapSet> {
        let missing = required.difference(self.granted_caps());
        if missing.is_empty() { Ok(()) } else { Err(missing) }
    }

    /// Only explicit allocation and descriptor-using domains raise the baseline budgets.
    pub const fn limits_for_caps(caps: CapSet) -> ResourceLimits {
        let mut limits = ResourceLimits::pure_dependency();
        let dev = ResourceLimits::workspace_dev_default();
        if caps.contains(CapSet::ALLOC) {
            limits.max_memory_bytes = dev.max_memory_bytes;
        }
        let descriptors = CapSet::FS.union(CapSet::NET).union(CapSet::STDIO).union(CapSet::PROC);
        if !caps.intersection(descriptors).is_empty() {
            limits.max_open_fds = dev.max_open_fds;
        }
        limits
    }

    /// Builds a standalone policy. Rule-based domains require explicit allowlists.
    pub const fn for_caps(caps: CapSet) -> Self {
        let mut policy = Self::pure_dependency();
        policy.allow_stdio = caps.contains(CapSet::STDIO);
        policy.allow_monotonic_clock = caps.contains(CapSet::CLOCK);
        policy.allow_deterministic_rng = caps.contains(CapSet::RNG);
        policy.limits = Self::limits_for_caps(caps);
        policy
    }

    /// **DENY-ALL** default for remote/untrusted runs: stdio + monotonic clock + deterministic
    /// RNG only; zero FS, zero Net, zero Env, zero Proc; built-in denials active.
    pub const fn remote_run_default() -> Self {
        let mut policy = Self::pure_dependency();
        policy.allow_stdio = true;
        policy.allow_monotonic_clock = true;
        policy.allow_deterministic_rng = true;
        policy.limits = ResourceLimits::remote_run_default();
        policy
    }

    /// No host access for third-party transitive dependencies.
    /// Denies stdio, clock, RNG, FS, Net, Env, and Proc by default.
    pub const fn pure_dependency() -> Self {
        Self {
            allow_all: false,
            enforce_builtin_denies: true,
            allow_stdio: false,
            allow_monotonic_clock: false,
            allow_deterministic_rng: false,
            fs_allow: PolicyRules::new(),
            fs_deny: PolicyRules::new(),
            net_allow: PolicyRules::new(),
            net_deny: PolicyRules::new(),
            env_allow: PolicyRules::new(),
            env_deny: PolicyRules::new(),
            proc_allow: PolicyRules::new(),
            proc_deny: PolicyRules::new(),
            limits: ResourceLimits::pure_dependency(),
        }
    }

    /// Explicit `--allow-all` opt-out (allows FS, Net, Env, Proc unless explicitly denied).
    pub const fn allow_all() -> Self {
        let mut policy = Self::remote_run_default();
        policy.allow_all = true;
        policy.enforce_builtin_denies = false;
        policy.limits = ResourceLimits::unlimited();
        policy
    }

    /// Safe local development default: Read/Write scoped strictly inside `workspace_root` (still
    /// denying `.env`, `~/.ssh`, `~/.aws`, `~/.gnupg`, `~/.kube`, `/etc/shadow`, and `..`
    /// traversal), safe terminal env (`TERM`, `LANG`, `TZ`, `NO_COLOR`), zero Net, zero Proc.
    pub fn workspace_dev_default<A: Allocator>(
        workspace_root: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CapError> {
        let rule = FsRule::new(FsAccess::ReadWrite, workspace_root)?;
        Self::remote_run_default().try_populate(alloc, |policy| {
            policy.limits = ResourceLimits::workspace_dev_default();
            policy.allow_fs(rule, alloc)?;
            for var in ["TERM", "LANG", "TZ", "NO_COLOR"] {
                policy.allow_env(EnvRule::new(var)?, alloc)?;
            }
            Ok(())
        })
    }

    /// Publish the completed policy or release every partially filled section.
    pub(crate) fn try_populate<A: Allocator, E>(
        #[blaze::consumes] self,
        alloc: &BrandedAlloc<'id, A>,
        populate: impl FnOnce(&mut Self) -> Result<(), E>,
    ) -> Result<Self, E> {
        let mut policy = crate::Scoped::new(self, alloc);
        populate(&mut policy)?;
        Ok(policy.into_inner())
    }

    /// Deep-clones this policy into `alloc` with zero leaks on OOM.
    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CapError> {
        let mut out = Self::pure_dependency();
        out.allow_all = self.allow_all;
        out.enforce_builtin_denies = self.enforce_builtin_denies;
        out.allow_stdio = self.allow_stdio;
        out.allow_monotonic_clock = self.allow_monotonic_clock;
        out.allow_deterministic_rng = self.allow_deterministic_rng;
        out.limits = self.limits;
        self.copy_rules_to(out, CapSet::ALL, alloc)
    }

    /// Retains only explicit rules in selected domains, never the blanket `allow_all`.
    /// Empty requests need no rule copies because all host access is already denied.
    pub fn attenuate_to_caps<A: Allocator>(
        &self,
        caps: CapSet,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CapError> {
        let mut out = Self::for_caps(caps);
        out.limits = out.limits.attenuate(self.limits);
        if caps.is_empty() {
            return Ok(out);
        }
        out.allow_stdio &= self.allow_stdio;
        out.allow_monotonic_clock &= self.allow_monotonic_clock;
        out.allow_deterministic_rng &= self.allow_deterministic_rng;
        self.copy_rules_to(out, caps, alloc)
    }

    /// Appends explicit denials to a policy under construction. On error earlier
    /// sections may have been copied, so keep the destination guarded until success.
    pub fn copy_denies_from<A: Allocator>(
        &mut self,
        parent: &Self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        self.fs_deny.try_extend_from_slice(alloc, parent.fs_deny.as_slice())?;
        self.net_deny.try_extend_from_slice(alloc, parent.net_deny.as_slice())?;
        self.env_deny.try_extend_from_slice(alloc, parent.env_deny.as_slice())?;
        self.proc_deny.try_extend_from_slice(alloc, parent.proc_deny.as_slice())?;
        Ok(())
    }

    fn copy_rules_to<A: Allocator>(
        &self,
        out: Self,
        caps: CapSet,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CapError> {
        out.try_populate(alloc, |out| {
            if caps.contains(CapSet::FS) {
                out.fs_allow.try_extend_from_slice(alloc, self.fs_allow.as_slice())?;
            }
            if caps.contains(CapSet::NET) {
                out.net_allow.try_extend_from_slice(alloc, self.net_allow.as_slice())?;
            }
            if caps.contains(CapSet::ENV) {
                out.env_allow.try_extend_from_slice(alloc, self.env_allow.as_slice())?;
            }
            if caps.contains(CapSet::PROC) {
                out.proc_allow.try_extend_from_slice(alloc, self.proc_allow.as_slice())?;
            }
            out.copy_denies_from(self, alloc)
        })
    }

    /// Adds a filesystem allow rule (deduplicated).
    pub fn allow_fs<A: Allocator>(
        &mut self,
        rule: FsRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        validate_canonical_path(rule.canonical_prefix.as_str())?;
        push_unique(&mut self.fs_allow, rule, alloc)
    }

    /// Adds a filesystem deny rule (deduplicated; deny always beats allow).
    pub fn deny_fs<A: Allocator>(
        &mut self,
        rule: FsRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        validate_canonical_path(rule.canonical_prefix.as_str())?;
        push_unique(&mut self.fs_deny, rule, alloc)
    }

    /// Adds a network allow rule (deduplicated).
    pub fn allow_net<A: Allocator>(
        &mut self,
        rule: NetRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        rule.validate()?;
        push_unique(&mut self.net_allow, rule, alloc)
    }

    /// Adds a network deny rule (deduplicated; deny always beats allow).
    pub fn deny_net<A: Allocator>(
        &mut self,
        rule: NetRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        rule.validate()?;
        push_unique(&mut self.net_deny, rule, alloc)
    }

    /// Adds an environment variable allow rule (deduplicated).
    pub fn allow_env<A: Allocator>(
        &mut self,
        rule: EnvRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        let _ = FixedName::from_env_name(rule.var_name.as_str())?;
        push_unique(&mut self.env_allow, rule, alloc)
    }

    /// Adds an environment variable deny rule (deduplicated; deny always beats allow).
    pub fn deny_env<A: Allocator>(
        &mut self,
        rule: EnvRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        let _ = FixedName::from_env_name(rule.var_name.as_str())?;
        push_unique(&mut self.env_deny, rule, alloc)
    }

    /// Adds a subprocess allow rule (deduplicated).
    pub fn allow_proc<A: Allocator>(
        &mut self,
        rule: ProcRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        let _ = FixedName::from_executable(rule.executable.as_str())?;
        push_unique(&mut self.proc_allow, rule, alloc)
    }

    /// Adds a subprocess deny rule (deduplicated; deny always beats allow).
    pub fn deny_proc<A: Allocator>(
        &mut self,
        rule: ProcRule,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CapError> {
        let _ = FixedName::from_executable(rule.executable.as_str())?;
        push_unique(&mut self.proc_deny, rule, alloc)
    }

    /// Returns whether this policy has no host access, independent of memory and fuel.
    pub fn is_pure_dependency(&self) -> bool {
        !self.allow_all
            && !self.allow_stdio
            && !self.allow_monotonic_clock
            && !self.allow_deterministic_rng
            && self.fs_allow.is_empty()
            && self.net_allow.is_empty()
            && self.env_allow.is_empty()
            && self.proc_allow.is_empty()
    }

    /// Evaluates whether a filesystem access is permitted by this policy.
    pub fn evaluate_fs(
        &self,
        access: FsAccess,
        raw_path: &str,
        plant: CapPlant,
    ) -> Result<(), FsDenyCause> {
        if validate_canonical_path(raw_path).is_err() {
            return Err(FsDenyCause::NonCanonicalPath);
        }
        if self.enforce_builtin_denies {
            if let Some(kind) = is_builtin_sensitive_path(raw_path) {
                return Err(FsDenyCause::SensitivePath(kind));
            }
        }
        // Check read and write bits independently so `ReadWrite` is allowed iff both Read and
        // Write are explicitly permitted and neither is explicitly denied.
        if access.has_read() {
            self.evaluate_fs_bit(raw_path, FsAccess::Read, plant)?;
        }
        if access.has_write() {
            self.evaluate_fs_bit(raw_path, FsAccess::Write, plant)?;
        }
        Ok(())
    }

    fn evaluate_fs_bit(
        &self,
        canonical_path: &str,
        bit: FsAccess,
        plant: CapPlant,
    ) -> Result<(), FsDenyCause> {
        // Explicit deny ALWAYS beats allow.
        for rule in self.fs_deny.as_slice() {
            if rule.access.allows(bit)
                && matches_validated_path(canonical_path, rule.canonical_prefix.as_str(), plant)
            {
                return Err(FsDenyCause::ExplicitDeny);
            }
        }
        if self.allow_all {
            return Ok(());
        }
        for rule in self.fs_allow.as_slice() {
            if rule.access.allows(bit)
                && matches_validated_path(canonical_path, rule.canonical_prefix.as_str(), plant)
            {
                return Ok(());
            }
        }
        Err(FsDenyCause::NotAllowed)
    }

    /// Evaluates whether a network operation is permitted by this policy.
    pub fn evaluate_net(
        &self,
        kind: NetKind,
        raw_host: &str,
        port: u16,
        plant: CapPlant,
    ) -> Result<(), NetDenyCause> {
        let canonical = FixedHost::from_host(raw_host).map_err(NetDenyCause::InvalidHost)?;
        let host = canonical.as_str();
        if self.enforce_builtin_denies
            && !plant.active(CapPlant::SkipMetadataIpDeny)
            && is_cloud_metadata_host(host)
        {
            return Err(NetDenyCause::CloudMetadataIp);
        }
        // Explicit deny ALWAYS beats allow.
        for rule in self.net_deny.as_slice() {
            if rule.kind == kind && rule.port.contains(port) && rule.host.denies(host) {
                return Err(NetDenyCause::ExplicitDeny);
            }
        }
        if self.allow_all {
            return Ok(());
        }
        for rule in self.net_allow.as_slice() {
            if rule.kind == kind && rule.port.contains(port) && rule.host.matches_canonical(host) {
                return Ok(());
            }
        }
        Err(NetDenyCause::NotAllowed)
    }

    /// Evaluates whether reading an environment variable is permitted by this policy.
    pub fn evaluate_env(&self, var_name: &str) -> Result<(), EnvDenyCause> {
        if FixedName::from_env_name(var_name).is_err() {
            return Err(EnvDenyCause::NotAllowed);
        }
        // Explicit deny ALWAYS beats allow.
        for rule in self.env_deny.as_slice() {
            if rule.var_name.as_str() == var_name {
                return Err(EnvDenyCause::ExplicitDeny);
            }
        }
        // Explicit allowlist overrides secret-looking heuristic ("unless explicitly allowlisted").
        for rule in self.env_allow.as_slice() {
            if rule.var_name.as_str() == var_name {
                return Ok(());
            }
        }
        if self.enforce_builtin_denies && is_secret_looking_env(var_name) {
            return Err(EnvDenyCause::SecretLookingEnv);
        }
        if self.allow_all {
            return Ok(());
        }
        Err(EnvDenyCause::NotAllowed)
    }

    /// Evaluates whether spawning an executable is permitted by this policy.
    pub fn evaluate_proc(&self, exe_name: &str) -> Result<(), ProcDenyCause> {
        if FixedName::from_executable(exe_name).is_err() {
            return Err(ProcDenyCause::NotAllowed);
        }
        // Explicit deny ALWAYS beats allow.
        for rule in self.proc_deny.as_slice() {
            if rule.executable.as_str() == exe_name {
                return Err(ProcDenyCause::ExplicitDeny);
            }
        }
        if self.allow_all {
            return Ok(());
        }
        for rule in self.proc_allow.as_slice() {
            if rule.executable.as_str() == exe_name {
                return Ok(());
            }
        }
        Err(ProcDenyCause::NotAllowed)
    }

    /// Frees all rule buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        // Bind in reverse so unwinding preserves the remaining teardown order.
        let _proc_deny = crate::Scoped::new(self.proc_deny.rules, handle);
        let _proc_allow = crate::Scoped::new(self.proc_allow.rules, handle);
        let _env_deny = crate::Scoped::new(self.env_deny.rules, handle);
        let _env_allow = crate::Scoped::new(self.env_allow.rules, handle);
        let _net_deny = crate::Scoped::new(self.net_deny.rules, handle);
        let _net_allow = crate::Scoped::new(self.net_allow.rules, handle);
        let _fs_deny = crate::Scoped::new(self.fs_deny.rules, handle);
        let _fs_allow = crate::Scoped::new(self.fs_allow.rules, handle);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CapabilityPolicy<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Internal filesystem evaluation denial cause.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FsDenyCause {
    NonCanonicalPath,
    SensitivePath(SensitivePathKind),
    ExplicitDeny,
    NotAllowed,
}

/// Internal network evaluation denial cause.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NetDenyCause {
    InvalidHost(PathError),
    CloudMetadataIp,
    ExplicitDeny,
    NotAllowed,
}

/// Internal environment variable evaluation denial cause.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EnvDenyCause {
    ExplicitDeny,
    SecretLookingEnv,
    NotAllowed,
}

/// Internal subprocess evaluation denial cause.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProcDenyCause {
    ExplicitDeny,
    NotAllowed,
}

pub(crate) fn push_unique<'id, T: Copy + PartialEq, A: Allocator>(
    vec: &mut PolicyRules<'id, T>,
    item: T,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CapError> {
    if vec.as_slice().contains(&item) {
        return Ok(());
    }
    vec.try_extend_from_slice(alloc, core::slice::from_ref(&item))
}
