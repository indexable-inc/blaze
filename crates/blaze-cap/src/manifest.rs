//! Embeddable canonical `.blzcap` binary manifest (`BLZCAP01`, v1, BLAKE3 trailer, strict
//! bounds) and Rule-74 verify-once [`VerifiedCapManifest`] decoder.
//!
//! Designed for embedding directly into AOT executables (`.blzcap` section in ELF/Mach-O/PE) and
//! `WarmBootImage` (`BZEX01`). Encoding sorts and deduplicates every section so identical policies
//! produce byte-identical manifests regardless of rule insertion order (Rule 25).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{
    Alloc, AllocFailure, Brand, BrandedAlloc, DropWith, Erased,
    cap::Vec,
};
use blaze_text::{Put, Show, Writes};

use crate::plant::CapPlant;
use crate::policy::{
    CapError, CapabilityPolicy, EnvRule, FixedName, FixedPath, FsAccess,
    FsRule, HostPattern, NetKind, NetRule, PathError, PortRange, ProcRule, ResourceLimits,
    canonical_cidr, canonical_host,
};

/// 8-byte `.blzcap` magic header (`BLZCAP01`).
pub const BLZCAP_MAGIC: [u8; 8] = *b"BLZCAP01";
/// Current `.blzcap` binary format version.
pub const BLZCAP_VERSION: u16 = 1;
/// Hard upper bound on `.blzcap` manifest size in bytes (Rule 18 / Trust rule).
pub const MAX_MANIFEST_BYTES: usize = 65_536;
/// Hard upper bound on rule count per section in a `.blzcap` manifest.
pub const MAX_RULES_PER_SECTION: usize = crate::policy::MAX_POLICY_RULES_PER_SECTION;

/// Fixed header byte size: magic(8) + version(2) + flags(2) + limits(8+8+4=20) + 8 counts(16) = 48.
const HEADER_LEN: usize = 48;
/// BLAKE3 trailer byte length.
const TRAILER_LEN: usize = blaze_blake3::OUT_LEN;

const FLAG_ALLOW_ALL: u16 = 1 << 0;
const FLAG_ENFORCE_BUILTIN_DENIES: u16 = 1 << 1;
const FLAG_ALLOW_STDIO: u16 = 1 << 2;
const FLAG_ALLOW_MONOTONIC_CLOCK: u16 = 1 << 3;
const FLAG_ALLOW_DETERMINISTIC_RNG: u16 = 1 << 4;
const KNOWN_FLAGS_MASK: u16 = FLAG_ALLOW_ALL
    | FLAG_ENFORCE_BUILTIN_DENIES
    | FLAG_ALLOW_STDIO
    | FLAG_ALLOW_MONOTONIC_CLOCK
    | FLAG_ALLOW_DETERMINISTIC_RNG;

const HOST_TAG_EXACT: u8 = 1;
const HOST_TAG_SUFFIX: u8 = 2;
const HOST_TAG_LOOPBACK: u8 = 3;
const HOST_TAG_CIDR_V4: u8 = 4;

const NET_KIND_CONNECT: u8 = 1;
const NET_KIND_LISTEN: u8 = 2;

/// Errors returned by [`encode_blzcap`] and [`decode_blzcap`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ManifestError {
    /// Branded allocator OOM.
    Alloc(AllocFailure),
    /// Manifest exceeded [`MAX_MANIFEST_BYTES`].
    TooLarge,
    /// Manifest was shorter than the required header + trailer or truncated mid-record.
    Truncated,
    /// Magic header did not match `BLZCAP01`.
    InvalidMagic,
    /// Format version was not [`BLZCAP_VERSION`].
    UnsupportedVersion(u16),
    /// Header flags contained unknown reserved bits.
    UnknownFlags(u16),
    /// Section rule count exceeded [`MAX_RULES_PER_SECTION`].
    TooManyRules,
    /// Invalid enum tag (`FsAccess`, `NetKind`, or `HostPattern`).
    InvalidTag(u8),
    /// Embedded string was not valid UTF-8.
    InvalidUtf8(core::str::Utf8Error),
    /// A count or byte length exceeded its 16-bit wire field.
    WireLength { value: usize, source: core::num::TryFromIntError },
    /// Embedded path, host, CIDR, port range, or name failed canonical validation.
    InvalidRule(PathError),
    /// Unexpected extra bytes remained between end of payload and BLAKE3 trailer.
    TrailingBytes,
    /// BLAKE3 trailer did not match the canonical payload.
    DigestMismatch,
}

impl From<AllocFailure> for ManifestError {
    #[inline]
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}

impl From<PathError> for ManifestError {
    #[inline]
    fn from(e: PathError) -> Self {
        Self::InvalidRule(e)
    }
}

impl From<CapError> for ManifestError {
    #[inline]
    fn from(e: CapError) -> Self {
        match e {
            CapError::Alloc(a) => Self::Alloc(a),
            CapError::InvalidInput(p) => Self::InvalidRule(p),
            CapError::RuleLimitExceeded => Self::TooManyRules,
        }
    }
}

impl Show for ManifestError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Alloc(_) => {
                let _ = out.str(".blzcap allocation failed");
            }
            Self::TooLarge => {
                let _ = out.str(".blzcap manifest exceeds max size");
            }
            Self::Truncated => {
                let _ = out.str(".blzcap manifest is truncated");
            }
            Self::InvalidMagic => {
                let _ = out.str(".blzcap magic mismatch (expected BLZCAP01)");
            }
            Self::UnsupportedVersion(v) => {
                let _ = out.str(".blzcap unsupported version ").int(*v);
            }
            Self::UnknownFlags(f) => {
                let _ = out.str(".blzcap unknown flag bits 0x").hex(*f);
            }
            Self::TooManyRules => {
                let _ = out.str(".blzcap section exceeds rule limit");
            }
            Self::InvalidTag(t) => {
                let _ = out.str(".blzcap invalid discriminant tag ").int(*t);
            }
            Self::InvalidUtf8(error) => {
                let _ = out.str(".blzcap invalid UTF-8 at string byte ").int(error.valid_up_to());
            }
            Self::WireLength { value, .. } => {
                let _ = out.str(".blzcap length exceeds u16: ").int(*value);
            }
            Self::InvalidRule(e) => {
                let _ = out.str(".blzcap invalid rule: ").show(e);
            }
            Self::TrailingBytes => {
                let _ = out.str(".blzcap contains trailing unconsumed bytes");
            }
            Self::DigestMismatch => {
                let _ = out.str(".blzcap BLAKE3 trailer digest mismatch");
            }
        }
    }
}

/// Rule-74 verify-once decoded `.blzcap` manifest proof.
///
/// Only constructible via [`decode_blzcap`] after checking magic, version, bounds, canonical
/// rules, and the 32-byte BLAKE3 integrity trailer.
#[blaze::linear]
pub struct VerifiedCapManifest<'id> {
    policy: CapabilityPolicy<'id>,
    digest: [u8; TRAILER_LEN],
}

impl<'id> VerifiedCapManifest<'id> {
    /// Verified capability policy.
    #[inline]
    pub const fn policy(&self) -> &CapabilityPolicy<'id> {
        &self.policy
    }

    /// Verified 32-byte BLAKE3 digest of the canonical payload.
    #[inline]
    pub const fn digest(&self) -> [u8; TRAILER_LEN] {
        self.digest
    }

    /// Consumes the proof wrapper and hands back the owned [`CapabilityPolicy`].
    #[inline]
    #[blaze::consumes]
    pub fn into_policy(self) -> CapabilityPolicy<'id> {
        self.policy
    }

    /// Frees the underlying policy in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.policy.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for VerifiedCapManifest<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Canonical manifest bytes owned by the caller's branded allocator.
#[blaze::linear]
pub struct EncodedManifest<'id> {
    bytes: Vec<u8>,
    _brand: Brand<'id>,
}

impl<'id> EncodedManifest<'id> {
    pub fn as_slice(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    #[cfg(test)]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [u8] {
        self.bytes.as_mut_slice()
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        self.bytes.drop_with(erased.handle());
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EncodedManifest<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Encodes `policy` into a deterministic canonical `.blzcap` byte vector (`BLZCAP01` + v1 +
/// sorted deduplicated rule tables + 32-byte BLAKE3 trailer).
pub fn encode_blzcap<'id, A: Allocator>(
    policy: &CapabilityPolicy<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<EncodedManifest<'id>, ManifestError> {
    let erased = Erased::new(alloc.alloc());
    let bytes = with alloc = erased.handle() { encode_bytes(policy)? };
    Ok(EncodedManifest { bytes, _brand: alloc.brand() })
}

struct Scratch<'a, T>(Vec<T>, Alloc<'a>);

impl<T> Drop for Scratch<'_, T> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

fn encode_bytes(policy: &CapabilityPolicy<'_>) -> Result<Vec<u8>, ManifestError>
using alloc: Alloc<'_> {
    validate_export_rules(policy)?;
    let mut out = Scratch(Vec::new(), alloc);
    write_manifest(policy, &mut out.0)?;
    Ok(blaze_own::replace_linear(&mut out.0, Vec::new()))
}

fn write_manifest(policy: &CapabilityPolicy<'_>, out: &mut Vec<u8>) -> Result<(), ManifestError>
using alloc: Alloc<'_> {
    let mut flags: u16 = 0;
    if policy.allow_all {
        flags |= FLAG_ALLOW_ALL;
    }
    if policy.enforce_builtin_denies {
        flags |= FLAG_ENFORCE_BUILTIN_DENIES;
    }
    if policy.allow_stdio {
        flags |= FLAG_ALLOW_STDIO;
    }
    if policy.allow_monotonic_clock {
        flags |= FLAG_ALLOW_MONOTONIC_CLOCK;
    }
    if policy.allow_deterministic_rng {
        flags |= FLAG_ALLOW_DETERMINISTIC_RNG;
    }

    let mut emit = |bytes: &[u8]| -> Result<(), ManifestError> {
        if out.len().saturating_add(bytes.len()) > MAX_MANIFEST_BYTES {
            return Err(ManifestError::TooLarge);
        }
        out.try_extend_from_slice(bytes)?;
        Ok(())
    };
    emit(&BLZCAP_MAGIC)?;
    emit(&BLZCAP_VERSION.to_le_bytes())?;
    emit(&flags.to_le_bytes())?;
    emit(&policy.limits.max_memory_bytes.to_le_bytes())?;
    emit(&policy.limits.max_fuel.to_le_bytes())?;
    emit(&policy.limits.max_open_fds.to_le_bytes())?;

    // Reserve the count fields so only one sorted section is live at a time.
    const COUNT_BYTES: usize = 8 * core::mem::size_of::<u16>();
    emit(&[0; COUNT_BYTES])?;
    let mut fs = |rule: &FsRule| {
        emit(&[rule.access.bits()])?;
        encode_len_str(&mut emit, rule.canonical_prefix.as_str())
    };
    let fs_allow = write_section(policy.fs_allow.as_slice(), &mut fs)?;
    let fs_deny = write_section(policy.fs_deny.as_slice(), &mut fs)?;
    let mut net = |rule: &NetRule| encode_net_rule(&mut emit, rule);
    let net_allow = write_section(policy.net_allow.as_slice(), &mut net)?;
    let net_deny = write_section(policy.net_deny.as_slice(), &mut net)?;
    let mut env = |rule: &EnvRule| encode_len_str(&mut emit, rule.var_name.as_str());
    let env_allow = write_section(policy.env_allow.as_slice(), &mut env)?;
    let env_deny = write_section(policy.env_deny.as_slice(), &mut env)?;
    let mut proc_rule = |rule: &ProcRule| encode_len_str(&mut emit, rule.executable.as_str());
    let proc_allow = write_section(policy.proc_allow.as_slice(), &mut proc_rule)?;
    let proc_deny = write_section(policy.proc_deny.as_slice(), &mut proc_rule)?;
    let counts = [fs_allow, fs_deny, net_allow, net_deny, env_allow, env_deny, proc_allow, proc_deny];
    let fields = out.as_mut_slice().get_mut(HEADER_LEN - COUNT_BYTES..HEADER_LEN)
        .ok_or(ManifestError::Truncated)?;
    for (field, count) in fields.chunks_exact_mut(2).zip(counts) {
        field.copy_from_slice(&count.to_le_bytes());
    }

    if out.len() + TRAILER_LEN > MAX_MANIFEST_BYTES {
        return Err(ManifestError::TooLarge);
    }
    let digest = blaze_blake3::hash(out.as_slice());
    out.try_extend_from_slice(&digest)?;
    Ok(())
}

/// Verifies and decodes a `.blzcap` binary manifest into a Rule-74 [`VerifiedCapManifest`].
pub fn decode_blzcap<'id, A: Allocator>(
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedCapManifest<'id>, ManifestError> {
    decode_blzcap_planted(bytes, alloc, CapPlant::None)
}

/// Planted-bug-aware variant of [`decode_blzcap`] for integrity oracle controls.
pub fn decode_blzcap_planted<'id, A: Allocator>(
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
    plant: CapPlant,
) -> Result<VerifiedCapManifest<'id>, ManifestError> {
    if bytes.len() > MAX_MANIFEST_BYTES {
        return Err(ManifestError::TooLarge);
    }
    if bytes.len() < HEADER_LEN + TRAILER_LEN {
        return Err(ManifestError::Truncated);
    }
    let payload_len = bytes.len() - TRAILER_LEN;
    let payload = bytes.get(..payload_len).ok_or(ManifestError::Truncated)?;
    let trailer = bytes.get(payload_len..).ok_or(ManifestError::Truncated)?;

    let computed = blaze_blake3::hash(payload);
    if !plant.active(CapPlant::SkipManifestTrailerVerify) && trailer != computed {
        return Err(ManifestError::DigestMismatch);
    }

    let mut cur = Reader::new(payload);
    let magic = cur.read_exact::<8>()?;
    if magic != BLZCAP_MAGIC {
        return Err(ManifestError::InvalidMagic);
    }
    let version = cur.read_u16()?;
    if version != BLZCAP_VERSION {
        return Err(ManifestError::UnsupportedVersion(version));
    }
    let flags = cur.read_u16()?;
    if (flags & !KNOWN_FLAGS_MASK) != 0 {
        return Err(ManifestError::UnknownFlags(flags & !KNOWN_FLAGS_MASK));
    }
    let max_memory_bytes = cur.read_u64()?;
    let max_fuel = cur.read_u64()?;
    let max_open_fds = cur.read_u32()?;

    let policy = CapabilityPolicy {
        allow_all: (flags & FLAG_ALLOW_ALL) != 0,
        enforce_builtin_denies: (flags & FLAG_ENFORCE_BUILTIN_DENIES) != 0,
        allow_stdio: (flags & FLAG_ALLOW_STDIO) != 0,
        allow_monotonic_clock: (flags & FLAG_ALLOW_MONOTONIC_CLOCK) != 0,
        allow_deterministic_rng: (flags & FLAG_ALLOW_DETERMINISTIC_RNG) != 0,
        limits: ResourceLimits { max_memory_bytes, max_fuel, max_open_fds },
        ..CapabilityPolicy::pure_dependency()
    };
    let policy = policy.try_populate(alloc, |policy| decode_sections(cur, policy, alloc))?;
    Ok(VerifiedCapManifest { policy, digest: computed })
}

fn decode_sections<'id, A: Allocator>(
    mut cur: Reader<'_>,
    policy: &mut CapabilityPolicy<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    let fs_allow_n = cur.read_section_count()?;
    let fs_deny_n = cur.read_section_count()?;
    let net_allow_n = cur.read_section_count()?;
    let net_deny_n = cur.read_section_count()?;
    let env_allow_n = cur.read_section_count()?;
    let env_deny_n = cur.read_section_count()?;
    let proc_allow_n = cur.read_section_count()?;
    let proc_deny_n = cur.read_section_count()?;

    // Each decoder validates its rule. Append in wire order and verify strict
    // ordering below, avoiding a linear duplicate search for every insertion.
    for _ in 0..fs_allow_n {
        let rule = decode_fs_rule(&mut cur)?;
        policy.fs_allow.try_extend_from_slice(alloc, &[rule])?;
    }
    for _ in 0..fs_deny_n {
        let rule = decode_fs_rule(&mut cur)?;
        policy.fs_deny.try_extend_from_slice(alloc, &[rule])?;
    }
    for _ in 0..net_allow_n {
        let rule = decode_net_rule(&mut cur)?;
        policy.net_allow.try_extend_from_slice(alloc, &[rule])?;
    }
    for _ in 0..net_deny_n {
        let rule = decode_net_rule(&mut cur)?;
        policy.net_deny.try_extend_from_slice(alloc, &[rule])?;
    }
    for _ in 0..env_allow_n {
        let s = cur.read_str()?;
        policy.env_allow.try_extend_from_slice(alloc, &[EnvRule::new(s)?])?;
    }
    for _ in 0..env_deny_n {
        let s = cur.read_str()?;
        policy.env_deny.try_extend_from_slice(alloc, &[EnvRule::new(s)?])?;
    }
    for _ in 0..proc_allow_n {
        let s = cur.read_str()?;
        policy.proc_allow.try_extend_from_slice(alloc, &[ProcRule::new(s)?])?;
    }
    for _ in 0..proc_deny_n {
        let s = cur.read_str()?;
        policy.proc_deny.try_extend_from_slice(alloc, &[ProcRule::new(s)?])?;
    }
    if !cur.bytes.is_empty() {
        return Err(ManifestError::TrailingBytes);
    }
    // A trailer over an alternate ordering or repeated rows is not a
    // digest of the canonical policy.
    if !canonical_section(policy.fs_allow.as_slice(), fs_allow_n)
        || !canonical_section(policy.fs_deny.as_slice(), fs_deny_n)
        || !canonical_section(policy.net_allow.as_slice(), net_allow_n)
        || !canonical_section(policy.net_deny.as_slice(), net_deny_n)
        || !canonical_section(policy.env_allow.as_slice(), env_allow_n)
        || !canonical_section(policy.env_deny.as_slice(), env_deny_n)
        || !canonical_section(policy.proc_allow.as_slice(), proc_allow_n)
        || !canonical_section(policy.proc_deny.as_slice(), proc_deny_n)
    {
        return Err(ManifestError::DigestMismatch);
    }
    Ok(())
}

fn canonical_section<T: Ord>(rules: &[T], count: usize) -> bool {
    rules.len() == count && rules.iter().zip(rules.iter().skip(1)).all(|(a, b)| a < b)
}

fn write_section<T: Copy + Ord>(
    slice: &[T],
    write: &mut impl FnMut(&T) -> Result<(), ManifestError>,
) -> Result<u16, ManifestError> using alloc: Alloc<'_> {
    if slice.len() > MAX_RULES_PER_SECTION {
        return Err(ManifestError::TooManyRules);
    }
    let mut section = Scratch(Vec::try_from_slice(slice)?, alloc);
    section.0.sort_unstable();
    section.0.dedup();
    let count = section.0.len();
    section.0.iter().try_for_each(write)?;
    u16::try_from(count).map_err(|source| ManifestError::WireLength { value: count, source })
}

fn encode_len_str(
    emit: &mut impl FnMut(&[u8]) -> Result<(), ManifestError>,
    s: &str,
) -> Result<(), ManifestError> {
    let len = u16::try_from(s.len())
        .map_err(|source| ManifestError::WireLength { value: s.len(), source })?;
    emit(&len.to_le_bytes())?;
    emit(s.as_bytes())
}

// Public section extension can import diagnostic strings or raw CIDR fields.
// Never serialize a rule that a decoder or an OS filter would reinterpret.
pub(crate) fn validate_export_rules(policy: &CapabilityPolicy<'_>) -> Result<(), PathError> {
    for rule in policy.fs_allow.iter().chain(policy.fs_deny.iter()) {
        crate::policy::validate_canonical_path(rule.canonical_prefix.as_str())?;
    }
    for rule in policy.env_allow.iter().chain(policy.env_deny.iter()) {
        let _ = FixedName::from_env_name(rule.var_name.as_str())?;
    }
    for rule in policy.proc_allow.iter().chain(policy.proc_deny.iter()) {
        let _ = FixedName::from_executable(rule.executable.as_str())?;
    }
    for rule in policy.net_allow.iter().chain(policy.net_deny.iter()) {
        rule.validate()?;
    }
    Ok(())
}

fn encode_net_rule(
    emit: &mut impl FnMut(&[u8]) -> Result<(), ManifestError>,
    rule: &NetRule,
) -> Result<(), ManifestError> {
    let kind_tag = match rule.kind {
        NetKind::Connect => NET_KIND_CONNECT,
        NetKind::Listen => NET_KIND_LISTEN,
    };
    emit(&[kind_tag])?;
    emit(&rule.port.start.to_le_bytes())?;
    emit(&rule.port.end.to_le_bytes())?;
    match &rule.host {
        HostPattern::ExactHost(h) => {
            emit(&[HOST_TAG_EXACT])?;
            encode_len_str(emit, h.as_str())
        }
        HostPattern::SuffixDomain(s) => {
            emit(&[HOST_TAG_SUFFIX])?;
            encode_len_str(emit, s.as_str())
        }
        HostPattern::LoopbackOnly => emit(&[HOST_TAG_LOOPBACK]),
        HostPattern::CidrV4(c) => {
            emit(&[HOST_TAG_CIDR_V4])?;
            emit(&c.addr)?;
            emit(&[c.prefix_len])
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
}

const _: () = assert!(core::mem::size_of::<Reader<'static>>() <= 16);

impl<'a> Reader<'a> {
    #[inline]
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ManifestError> {
        let slice = self.bytes.get(..len).ok_or(ManifestError::Truncated)?;
        self.bytes = self.bytes.get(len..).ok_or(ManifestError::Truncated)?;
        Ok(slice)
    }

    fn read_exact<const N: usize>(&mut self) -> Result<[u8; N], ManifestError> {
        let slice = self.read_slice(N)?;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }

    fn read_u8(&mut self) -> Result<u8, ManifestError> {
        let [byte] = self.read_exact::<1>()?;
        Ok(byte)
    }

    fn read_u16(&mut self) -> Result<u16, ManifestError> {
        Ok(u16::from_le_bytes(self.read_exact::<2>()?))
    }

    fn read_u32(&mut self) -> Result<u32, ManifestError> {
        Ok(u32::from_le_bytes(self.read_exact::<4>()?))
    }

    fn read_u64(&mut self) -> Result<u64, ManifestError> {
        Ok(u64::from_le_bytes(self.read_exact::<8>()?))
    }

    fn read_section_count(&mut self) -> Result<usize, ManifestError> {
        let n = usize::from(self.read_u16()?);
        if n > MAX_RULES_PER_SECTION {
            return Err(ManifestError::TooManyRules);
        }
        Ok(n)
    }

    fn read_str(&mut self) -> Result<&'a str, ManifestError> {
        let len = usize::from(self.read_u16()?);
        let raw = self.read_slice(len)?;
        core::str::from_utf8(raw).map_err(ManifestError::InvalidUtf8)
    }
}

fn decode_fs_rule(cur: &mut Reader<'_>) -> Result<FsRule, ManifestError> {
    let bits = cur.read_u8()?;
    let access = FsAccess::from_bits(bits).ok_or(ManifestError::InvalidTag(bits))?;
    let path = cur.read_str()?;
    Ok(FsRule { access, canonical_prefix: FixedPath::from_canonical(path)? })
}

fn decode_net_rule(cur: &mut Reader<'_>) -> Result<NetRule, ManifestError> {
    let kind_tag = cur.read_u8()?;
    let kind = match kind_tag {
        NET_KIND_CONNECT => NetKind::Connect,
        NET_KIND_LISTEN => NetKind::Listen,
        other => return Err(ManifestError::InvalidTag(other)),
    };
    let start = cur.read_u16()?;
    let end = cur.read_u16()?;
    let port = PortRange::new(start, end)?;
    let host_tag = cur.read_u8()?;
    let host = match host_tag {
        HOST_TAG_EXACT => HostPattern::ExactHost(canonical_host(cur.read_str()?, false)?),
        HOST_TAG_SUFFIX => {
            HostPattern::SuffixDomain(canonical_host(cur.read_str()?, true)?)
        }
        HOST_TAG_LOOPBACK => HostPattern::LoopbackOnly,
        HOST_TAG_CIDR_V4 => {
            let addr = cur.read_exact::<4>()?;
            let prefix_len = cur.read_u8()?;
            HostPattern::CidrV4(canonical_cidr(addr, prefix_len)?)
        }
        other => return Err(ManifestError::InvalidTag(other)),
    };
    Ok(NetRule { kind, host, port })
}

#[cfg(test)]
#[test]
fn reject_noncanonical_network_grants_and_section_order() {
    use crate::policy::CidrV4;
    use crate::tests::{ok, run_leak_checked};

    let raw = [NET_KIND_CONNECT, 80, 0, 80, 0, HOST_TAG_CIDR_V4, 10, 1, 2, 3, 8];
    assert!(decode_net_rule(&mut Reader::new(&raw)).is_err());
    assert!(canonical_host("EXAMPLE.COM.", false).is_err());
    assert!(canonical_host(".example.com", true).is_err());
    assert!(!canonical_section(&[2, 1], 2));
    assert!(!canonical_section(&[1], 2));
    run_leak_checked(|alloc| {
        let mut p = crate::Scoped::new(CapabilityPolicy::pure_dependency(), alloc);
        let cidr = CidrV4 { addr: [10, 1, 2, 3], prefix_len: 8 };
        let rule = NetRule::new(NetKind::Connect, HostPattern::CidrV4(cidr), PortRange::single(80));
        ok(p.net_allow.try_extend_from_slice(alloc, &[rule]));
        match encode_blzcap(&p, alloc) {
            Err(e) => assert!(e == ManifestError::InvalidRule(PathError::InvalidHost)),
            Ok(bytes) => {
                bytes.free(alloc);
                panic!("noncanonical CIDR would broaden on decode");
            }
        }
    });
}
