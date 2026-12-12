//! Embeddable canonical `.blzcap` binary manifest (`BLZCAP01`, v1, BLAKE3 trailer, strict
//! bounds) and Rule-74 verify-once [`VerifiedCapManifest`] decoder.
//!
//! Designed for embedding directly into AOT executables (`.blzcap` section in ELF/Mach-O/PE) and
//! `WarmBootImage` (`BZEX01`). Encoding sorts and deduplicates every section so identical policies
//! produce byte-identical manifests regardless of rule insertion order (Rule 25).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{AllocFailure, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::plant::CapPlant;
use crate::policy::{
    CapError, CapabilityPolicy, CidrV4, EnvRule, FixedHost, FixedName, FixedPath, FsAccess,
    FsRule, HostPattern, NetKind, NetRule, PathError, PortRange, ProcRule, ResourceLimits,
};

/// 8-byte `.blzcap` magic header (`BLZCAP01`).
pub const BLZCAP_MAGIC: [u8; 8] = *b"BLZCAP01";
/// Current `.blzcap` binary format version.
pub const BLZCAP_VERSION: u16 = 1;
/// Hard upper bound on `.blzcap` manifest size in bytes (Rule 18 / Trust rule).
pub const MAX_MANIFEST_BYTES: usize = 65_536;
/// Hard upper bound on rule count per section in a `.blzcap` manifest.
pub const MAX_RULES_PER_SECTION: usize = 512;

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
    InvalidUtf8,
    /// Embedded path, host, CIDR, port range, or name failed canonical validation.
    InvalidRule(PathError),
    /// Unexpected extra bytes remained between end of payload and BLAKE3 trailer.
    TrailingBytes,
    /// BLAKE3 trailer did not match computed digest of the payload.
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
            Self::InvalidUtf8 => {
                let _ = out.str(".blzcap contains invalid UTF-8");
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

/// Encodes `policy` into a deterministic canonical `.blzcap` byte vector (`BLZCAP01` + v1 +
/// sorted deduplicated rule tables + 32-byte BLAKE3 trailer).
pub fn encode_blzcap<'id, A: Allocator>(
    policy: &CapabilityPolicy<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, ManifestError> {
    let fs_allow = LinearGuard::new(sort_dedup_copy(policy.fs_allow.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let fs_deny = LinearGuard::new(sort_dedup_copy(policy.fs_deny.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let net_allow = LinearGuard::new(sort_dedup_copy(policy.net_allow.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let net_deny = LinearGuard::new(sort_dedup_copy(policy.net_deny.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let env_allow = LinearGuard::new(sort_dedup_copy(policy.env_allow.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let env_deny = LinearGuard::new(sort_dedup_copy(policy.env_deny.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let proc_allow =
        LinearGuard::new(sort_dedup_copy(policy.proc_allow.as_slice(), alloc)?, |v| {
            v.free(alloc);
        });
    let proc_deny = LinearGuard::new(sort_dedup_copy(policy.proc_deny.as_slice(), alloc)?, |v| {
        v.free(alloc);
    });
    let mut out = UnmanagedVec::new();

    let res = (|| -> Result<(), ManifestError> {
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

        push_bytes(&mut out, &BLZCAP_MAGIC, alloc)?;
        push_u16(&mut out, BLZCAP_VERSION, alloc)?;
        push_u16(&mut out, flags, alloc)?;
        push_u64(&mut out, policy.limits.max_memory_bytes, alloc)?;
        push_u64(&mut out, policy.limits.max_fuel, alloc)?;
        push_u32(&mut out, policy.limits.max_open_fds, alloc)?;

        push_section_count(&mut out, fs_allow.len(), alloc)?;
        push_section_count(&mut out, fs_deny.len(), alloc)?;
        push_section_count(&mut out, net_allow.len(), alloc)?;
        push_section_count(&mut out, net_deny.len(), alloc)?;
        push_section_count(&mut out, env_allow.len(), alloc)?;
        push_section_count(&mut out, env_deny.len(), alloc)?;
        push_section_count(&mut out, proc_allow.len(), alloc)?;
        push_section_count(&mut out, proc_deny.len(), alloc)?;

        for r in fs_allow.as_slice() {
            encode_fs_rule(&mut out, r, alloc)?;
        }
        for r in fs_deny.as_slice() {
            encode_fs_rule(&mut out, r, alloc)?;
        }
        for r in net_allow.as_slice() {
            encode_net_rule(&mut out, r, alloc)?;
        }
        for r in net_deny.as_slice() {
            encode_net_rule(&mut out, r, alloc)?;
        }
        for r in env_allow.as_slice() {
            encode_len_str(&mut out, r.var_name.as_str(), alloc)?;
        }
        for r in env_deny.as_slice() {
            encode_len_str(&mut out, r.var_name.as_str(), alloc)?;
        }
        for r in proc_allow.as_slice() {
            encode_len_str(&mut out, r.executable.as_str(), alloc)?;
        }
        for r in proc_deny.as_slice() {
            encode_len_str(&mut out, r.executable.as_str(), alloc)?;
        }

        if out.len() + TRAILER_LEN > MAX_MANIFEST_BYTES {
            return Err(ManifestError::TooLarge);
        }
        let digest = blaze_blake3::hash(out.as_slice());
        push_bytes(&mut out, &digest, alloc)?;
        Ok(())
    })();

    match res {
        Ok(()) => Ok(out),
        Err(e) => {
            out.free(alloc);
            Err(e)
        }
    }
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
    if plant != CapPlant::SkipManifestTrailerVerify && trailer != computed {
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

    let fs_allow_n = cur.read_section_count()?;
    let fs_deny_n = cur.read_section_count()?;
    let net_allow_n = cur.read_section_count()?;
    let net_deny_n = cur.read_section_count()?;
    let env_allow_n = cur.read_section_count()?;
    let env_deny_n = cur.read_section_count()?;
    let proc_allow_n = cur.read_section_count()?;
    let proc_deny_n = cur.read_section_count()?;

    let mut policy = CapabilityPolicy {
        allow_all: (flags & FLAG_ALLOW_ALL) != 0,
        enforce_builtin_denies: (flags & FLAG_ENFORCE_BUILTIN_DENIES) != 0,
        allow_stdio: (flags & FLAG_ALLOW_STDIO) != 0,
        allow_monotonic_clock: (flags & FLAG_ALLOW_MONOTONIC_CLOCK) != 0,
        allow_deterministic_rng: (flags & FLAG_ALLOW_DETERMINISTIC_RNG) != 0,
        fs_allow: UnmanagedVec::new(),
        fs_deny: UnmanagedVec::new(),
        net_allow: UnmanagedVec::new(),
        net_deny: UnmanagedVec::new(),
        env_allow: UnmanagedVec::new(),
        env_deny: UnmanagedVec::new(),
        proc_allow: UnmanagedVec::new(),
        proc_deny: UnmanagedVec::new(),
        limits: ResourceLimits { max_memory_bytes, max_fuel, max_open_fds },
    };

    let res = (|| -> Result<(), ManifestError> {
        for _ in 0..fs_allow_n {
            let rule = decode_fs_rule(&mut cur)?;
            policy.allow_fs(rule, alloc)?;
        }
        for _ in 0..fs_deny_n {
            let rule = decode_fs_rule(&mut cur)?;
            policy.deny_fs(rule, alloc)?;
        }
        for _ in 0..net_allow_n {
            let rule = decode_net_rule(&mut cur)?;
            policy.allow_net(rule, alloc)?;
        }
        for _ in 0..net_deny_n {
            let rule = decode_net_rule(&mut cur)?;
            policy.deny_net(rule, alloc)?;
        }
        for _ in 0..env_allow_n {
            let s = cur.read_str()?;
            policy.allow_env(EnvRule { var_name: FixedName::from_env_name(s)? }, alloc)?;
        }
        for _ in 0..env_deny_n {
            let s = cur.read_str()?;
            policy.deny_env(EnvRule { var_name: FixedName::from_env_name(s)? }, alloc)?;
        }
        for _ in 0..proc_allow_n {
            let s = cur.read_str()?;
            policy.allow_proc(ProcRule { executable: FixedName::from_executable(s)? }, alloc)?;
        }
        for _ in 0..proc_deny_n {
            let s = cur.read_str()?;
            policy.deny_proc(ProcRule { executable: FixedName::from_executable(s)? }, alloc)?;
        }
        if cur.remaining() != 0 {
            return Err(ManifestError::TrailingBytes);
        }
        Ok(())
    })();

    match res {
        Ok(()) => Ok(VerifiedCapManifest { policy, digest: computed }),
        Err(e) => {
            policy.free(alloc);
            Err(e)
        }
    }
}

fn sort_dedup_copy<'id, T: Copy + Ord, A: Allocator>(
    slice: &[T],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, T>, ManifestError> {
    if slice.len() > MAX_RULES_PER_SECTION {
        return Err(ManifestError::TooManyRules);
    }
    let mut v = UnmanagedVec::new();
    if let Err(e) = v.try_extend_from_slice(alloc, slice) {
        v.free(alloc);
        return Err(ManifestError::Alloc(e));
    }
    // Insertion sort on bounded <= 512 items: zero extra allocation, deterministic, `#![no_std]`.
    let s = v.as_mut_slice();
    let mut i: usize = 1;
    while i < s.len() {
        let mut j = i;
        while j > 0 && s[j - 1] > s[j] {
            s.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
    // Deduplicate adjacent identical elements in place.
    let mut write: usize = 0;
    let mut read: usize = 0;
    while read < v.len() {
        let item = v.as_slice()[read];
        if write == 0 || v.as_slice()[write - 1] != item {
            v.as_mut_slice()[write] = item;
            write += 1;
        }
        read += 1;
    }
    while v.len() > write {
        let _ = v.pop();
    }
    Ok(v)
}

fn push_bytes<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    if out.len().saturating_add(bytes.len()) > MAX_MANIFEST_BYTES {
        return Err(ManifestError::TooLarge);
    }
    out.try_extend_from_slice(alloc, bytes)?;
    Ok(())
}

fn push_u8<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    v: u8,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    push_bytes(out, &[v], alloc)
}

fn push_u16<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    v: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    push_bytes(out, &v.to_le_bytes(), alloc)
}

fn push_u32<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    v: u32,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    push_bytes(out, &v.to_le_bytes(), alloc)
}

fn push_u64<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    v: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    push_bytes(out, &v.to_le_bytes(), alloc)
}

fn push_section_count<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    count: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    if count > MAX_RULES_PER_SECTION {
        return Err(ManifestError::TooManyRules);
    }
    let c = u16::try_from(count).map_err(|_| ManifestError::TooManyRules)?;
    push_u16(out, c, alloc)
}

fn encode_len_str<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    let len = u16::try_from(s.len()).map_err(|_| ManifestError::TooLarge)?;
    push_u16(out, len, alloc)?;
    push_bytes(out, s.as_bytes(), alloc)
}

fn encode_fs_rule<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    rule: &FsRule,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    push_u8(out, rule.access.bits(), alloc)?;
    encode_len_str(out, rule.canonical_prefix.as_str(), alloc)
}

fn encode_net_rule<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    rule: &NetRule,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ManifestError> {
    let kind_tag = match rule.kind {
        NetKind::Connect => NET_KIND_CONNECT,
        NetKind::Listen => NET_KIND_LISTEN,
    };
    push_u8(out, kind_tag, alloc)?;
    push_u16(out, rule.port.start, alloc)?;
    push_u16(out, rule.port.end, alloc)?;
    match &rule.host {
        HostPattern::ExactHost(h) => {
            push_u8(out, HOST_TAG_EXACT, alloc)?;
            encode_len_str(out, h.as_str(), alloc)
        }
        HostPattern::SuffixDomain(s) => {
            push_u8(out, HOST_TAG_SUFFIX, alloc)?;
            encode_len_str(out, s.as_str(), alloc)
        }
        HostPattern::LoopbackOnly => push_u8(out, HOST_TAG_LOOPBACK, alloc),
        HostPattern::CidrV4(c) => {
            push_u8(out, HOST_TAG_CIDR_V4, alloc)?;
            push_bytes(out, &c.addr, alloc)?;
            push_u8(out, c.prefix_len, alloc)
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    #[inline]
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    #[inline]
    const fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ManifestError> {
        let end = self.pos.checked_add(len).ok_or(ManifestError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(ManifestError::Truncated)?;
        self.pos = end;
        Ok(slice)
    }

    fn read_exact<const N: usize>(&mut self) -> Result<[u8; N], ManifestError> {
        let slice = self.read_slice(N)?;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }

    fn read_u8(&mut self) -> Result<u8, ManifestError> {
        Ok(self.read_exact::<1>()?[0])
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
        core::str::from_utf8(raw).map_err(|_| ManifestError::InvalidUtf8)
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
        HOST_TAG_EXACT => HostPattern::ExactHost(FixedHost::from_host(cur.read_str()?)?),
        HOST_TAG_SUFFIX => {
            HostPattern::SuffixDomain(FixedHost::from_suffix_domain(cur.read_str()?)?)
        }
        HOST_TAG_LOOPBACK => HostPattern::LoopbackOnly,
        HOST_TAG_CIDR_V4 => {
            let addr = cur.read_exact::<4>()?;
            let prefix_len = cur.read_u8()?;
            HostPattern::CidrV4(CidrV4::new(addr, prefix_len)?)
        }
        other => return Err(ManifestError::InvalidTag(other)),
    };
    Ok(NetRule { kind, host, port })
}
