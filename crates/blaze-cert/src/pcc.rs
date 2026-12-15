//! Canonical Proof-Carrying Code (`PccEnvelope`) format and Rule-74 load-time / link-time
//! verification gate ([`VerifiedArtifact`]).
//!
//! See `docs/v2/plan/design/software-2040-pcc.md` for the full three-tier PCC architecture:
//!
//! - [`CertKind::BitVecLrat`]: fixed-width bitvector / translation-validation UNSAT refutation
//!   checked by [`crate::bv_lrat::verify_lrat_text`].
//! - [`CertKind::CoinductiveLrat`]: coinductive transition-system invariant backed by two
//!   independent LRAT certificates (initiation and consecution).
//! - [`CertKind::CicExport`]: dependent Calculus of Inductive Constructions theorem in Lean 4
//!   `.export` format verified from scratch by [`crate::lean_kernel::KernelEnv`] against
//!   [`crate::lean_kernel::DEFAULT_ALLOWED_AXIOMS`].
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use core::fmt;

use blaze_int::Int;
use blaze_own::cap::String;
use blaze_own::{AString, Alloc, format_in};

pub use crate::bv_lrat::LratTrimStats;
use crate::bv_lrat::{trim_lrat_for_cnf, verify_lrat_text};
use crate::guarded::{Guarded, format_scratch, guard};
use crate::lean_kernel::{DEFAULT_ALLOWED_AXIOMS, KernelEnv};

/// Current canonical `BLAZE-PCC-V1` envelope format version.
pub const PCC_FORMAT_VERSION: u32 = 1;

const WIRE_MAGIC: &str = "BLAZE-PCC-V1";
const WIRE_END: &str = "END-BLAZE-PCC-V1";
const EFFECT_FLAG_MASK: u8 = 0b0001_1111;
const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";

/// Bitmask / structured manifest of effects an artifact is certified to stay within.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct EffectManifest {
    pub pure: bool,
    pub no_alloc: bool,
    pub no_panic: bool,
    pub non_blocking: bool,
    pub sans_io: bool,
}

impl EffectManifest {
    pub const fn pure_total() -> Self {
        Self {
            pure: true,
            no_alloc: true,
            no_panic: true,
            non_blocking: true,
            sans_io: true,
        }
    }

    /// True iff `self` uses no effect forbidden by `policy` (if policy requires `no_alloc`, self
    /// must have `no_alloc`).
    pub const fn satisfies(&self, policy: &Self) -> bool {
        (!policy.pure || self.pure)
            && (!policy.no_alloc || self.no_alloc)
            && (!policy.no_panic || self.no_panic)
            && (!policy.non_blocking || self.non_blocking)
            && (!policy.sans_io || self.sans_io)
    }

    pub fn encode_flags(&self) -> u8 {
        u8::from(self.pure)
            | (u8::from(self.no_alloc) << 1)
            | (u8::from(self.no_panic) << 2)
            | (u8::from(self.non_blocking) << 3)
            | (u8::from(self.sans_io) << 4)
    }

    pub fn decode_flags(bits: u8) -> Self {
        Self {
            pure: (bits & (1 << 0)) != 0,
            no_alloc: (bits & (1 << 1)) != 0,
            no_panic: (bits & (1 << 2)) != 0,
            non_blocking: (bits & (1 << 3)) != 0,
            sans_io: (bits & (1 << 4)) != 0,
        }
    }
}

/// Which tiny TCB checker verifies this envelope's certificate payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertKind {
    /// Native fixed-width bitvector theorem / translation validation / coinductive invariant
    /// (LRAT).
    BitVecLrat,
    /// Coinductive transition system: two LRAT certificates (initiation + consecution).
    CoinductiveLrat,
    /// Unbounded dependent/inductive CIC theorem (.export verified by `KernelEnv`).
    CicExport,
}

impl CertKind {
    const fn code(self) -> u8 {
        match self {
            CertKind::BitVecLrat => 1,
            CertKind::CoinductiveLrat => 2,
            CertKind::CicExport => 3,
        }
    }

    const fn as_tag(self) -> &'static str {
        match self {
            CertKind::BitVecLrat => "bitvec-lrat",
            CertKind::CoinductiveLrat => "coinductive-lrat",
            CertKind::CicExport => "cic-export",
        }
    }

    fn from_tag(tag: &str) -> Option<Self> {
        match tag {
            "bitvec-lrat" => Some(CertKind::BitVecLrat),
            "coinductive-lrat" => Some(CertKind::CoinductiveLrat),
            "cic-export" => Some(CertKind::CicExport),
            _ => None,
        }
    }
}

/// Self-contained, portable, content-addressed Proof-Carrying Code envelope.
/// Never committed to source; lives in Blaze's content-addressed store or ships inside binaries.
#[derive(Debug)]
pub struct PccEnvelope<'a> {
    pub version: u32,
    pub item: AString<'a>,
    pub kind: CertKind,
    pub effects: EffectManifest,
    pub spec_blake3: [u8; 32],
    pub impl_blake3: [u8; 32],
    pub cert_blake3: [u8; 32],
    pub envelope_blake3: [u8; 32],
    pub payload_a: AString<'a>,
    pub payload_b: AString<'a>,
}

/// Rule-74 proof token minted ONLY by [`verify_pcc_envelope`] after full BLAKE3 integrity,
/// effect-policy compliance, and fresh zero-trust TCB kernel verification.
/// Private constructor prevents forging outside this module.
pub struct VerifiedArtifact<'a> {
    item: Guarded<'a, String>,
    kind: CertKind,
    effects: EffectManifest,
    spec_blake3: [u8; 32],
    impl_blake3: [u8; 32],
    envelope_blake3: [u8; 32],
    checked_steps: u32,
}

impl fmt::Debug for VerifiedArtifact<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedArtifact")
            .field("item", &self.item())
            .field("kind", &self.kind)
            .field("effects", &self.effects)
            .field("spec_blake3", &self.spec_blake3)
            .field("impl_blake3", &self.impl_blake3)
            .field("envelope_blake3", &self.envelope_blake3)
            .field("checked_steps", &self.checked_steps)
            .finish()
    }
}

impl<'a> VerifiedArtifact<'a> {
    pub fn item(&self) -> &str {
        self.item.0.as_str()
    }

    pub fn kind(&self) -> CertKind {
        self.kind
    }

    pub fn effects(&self) -> EffectManifest {
        self.effects
    }

    pub fn spec_blake3(&self) -> [u8; 32] {
        self.spec_blake3
    }

    pub fn impl_blake3(&self) -> [u8; 32] {
        self.impl_blake3
    }

    pub fn envelope_blake3(&self) -> [u8; 32] {
        self.envelope_blake3
    }

    pub fn checked_steps(&self) -> u32 {
        self.checked_steps
    }

    pub fn envelope_hex<'b>(&self, alloc: Alloc<'b>) -> AString<'b> {
        AString::from_str_in(hex_str(&hex_encode_32(&self.envelope_blake3)), alloc)
    }
}

/// Compute a canonical 32-byte BLAKE3 digest of `data`.
pub fn blake3_bytes(data: &[u8]) -> [u8; 32] {
    blaze_blake3::hash(data)
}

/// Encode a 32-byte digest as 64 lowercase ASCII hexadecimal digits.
pub fn hex_encode_32(digest: &[u8; 32]) -> [u8; 64] {
    let mut bytes = [0; 64];
    for (pair, &byte) in bytes.chunks_exact_mut(2).zip(digest) {
        pair[0] = HEX_DIGITS[usize::from(byte >> 4)];
        pair[1] = HEX_DIGITS[usize::from(byte & 0x0f)];
    }
    bytes
}

fn hex_str(bytes: &[u8; 64]) -> &str {
    core::str::from_utf8(bytes).expect("hex digits are ASCII")
}

fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

fn hex_decode_32<'a>(hex: &str, field: &str) -> Result<[u8; 32], Guarded<'a, String>> using alloc: Alloc<'a> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: field `{field}` must be 64 lowercase hex characters, got {}", bytes.len()),
        ));
    }
    let mut out = [0u8; 32];
    let nibble = |i: usize| {
        hex_nibble(bytes[i]).ok_or_else(|| {
            format_scratch(alloc, format_args!("pcc: invalid lowercase hex character in `{field}` at byte {i}"))
        })
    };
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = (nibble(i * 2)? << 4) | nibble(i * 2 + 1)?;
    }
    Ok(out)
}

fn hash_len_bytes(hasher: &mut blaze_blake3::Hasher, bytes: &[u8]) {
    let len_u64 = bytes.len().widen_to::<u64>();
    let len_le = len_u64.to_le_bytes();
    hasher.update(&len_le);
    hasher.update(bytes);
}

fn compute_cert_blake3(payload_a: &str, payload_b: &str) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze.pcc.cert.v1\0");
    hash_len_bytes(&mut hasher, payload_a.as_bytes());
    hash_len_bytes(&mut hasher, payload_b.as_bytes());
    hasher.finalize()
}

fn compute_envelope_blake3(
    version: u32,
    item: &str,
    kind: CertKind,
    effects: EffectManifest,
    spec_blake3: &[u8; 32],
    impl_blake3: &[u8; 32],
    cert_blake3: &[u8; 32],
    payload_a: &str,
    payload_b: &str,
) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze.pcc.envelope.v1\0");
    let ver_le = version.to_le_bytes();
    hasher.update(&ver_le);
    hash_len_bytes(&mut hasher, item.as_bytes());
    let meta = [kind.code(), effects.encode_flags()];
    hasher.update(&meta);
    hasher.update(spec_blake3);
    hasher.update(impl_blake3);
    hasher.update(cert_blake3);
    hash_len_bytes(&mut hasher, payload_a.as_bytes());
    hash_len_bytes(&mut hasher, payload_b.as_bytes());
    hasher.finalize()
}

fn seal_inner<'a>(
    item: &str,
    kind: CertKind,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    payload_a: AString<'a>,
    payload_b: AString<'a>,
) -> PccEnvelope<'a> using alloc: Alloc<'a> {
    let spec_blake3 = blake3_bytes(spec_bytes);
    let impl_blake3 = blake3_bytes(impl_bytes);
    let cert_blake3 = compute_cert_blake3(payload_a.as_str(), payload_b.as_str());
    let envelope_blake3 = compute_envelope_blake3(
        PCC_FORMAT_VERSION,
        item,
        kind,
        effects,
        &spec_blake3,
        &impl_blake3,
        &cert_blake3,
        payload_a.as_str(),
        payload_b.as_str(),
    );
    let item_owned = AString::from_str_in(item, alloc);
    PccEnvelope {
        version: PCC_FORMAT_VERSION,
        item: item_owned,
        kind,
        effects,
        spec_blake3,
        impl_blake3,
        cert_blake3,
        envelope_blake3,
        payload_a,
        payload_b,
    }
}

fn pack_cnf_lrat<'a>(cnf: &str, raw_lrat: &str) -> (AString<'a>, LratTrimStats)
using alloc: Alloc<'a>
{
    let mut trimmed = guard(String::with_capacity(raw_lrat.len()), alloc);
    let (lrat, stats) = match trim_lrat_for_cnf(cnf, raw_lrat, |ch| trimmed.0.push(ch)) {
        Ok(stats) => (trimmed.0.as_str(), stats),
        // Preserve malformed input for the independent verifier, never a partial trim.
        Err(_) => (raw_lrat, LratTrimStats::default()),
    };
    let header_a = format_scratch(alloc, format_args!("cnf_len:{}\n", cnf.len()));
    let header_b = format_scratch(alloc, format_args!("lrat_len:{}\n", lrat.len()));
    let header_a = header_a.0.as_str();
    let header_b = header_b.0.as_str();
    let total = header_a.len() + cnf.len() + 1 + header_b.len() + lrat.len() + 1;
    let mut out = AString::with_capacity_in(total, alloc);
    out.push_str(header_a);
    out.push_str(cnf);
    out.push('\n');
    out.push_str(header_b);
    out.push_str(lrat);
    out.push('\n');
    (out, stats)
}

fn unpack_cnf_lrat<'s, 'a>(
    packed: &'s str,
    phase: &str,
) -> Result<(&'s str, &'s str), Guarded<'a, String>> using alloc: Alloc<'a> {
    let (cnf, rest) = take_len_block(packed, "cnf_len:", phase)?;
    let (lrat, tail) = take_len_block(rest, "lrat_len:", phase)?;
    if !tail.is_empty() {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: coinductive `{phase}` payload has {} unexpected trailing bytes", tail.len()),
        ));
    }
    Ok((cnf, lrat))
}

fn take_line<'s, 'a>(
    input: &'s str,
    context: &str,
) -> Result<(&'s str, &'s str), Guarded<'a, String>> using alloc: Alloc<'a> {
    let Some(nl) = input.find('\n') else {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: missing newline while parsing `{context}`"),
        ));
    };
    let line = &input[..nl];
    let rest = &input[nl + 1..];
    Ok((line, rest))
}

fn take_prefixed_line<'s, 'a>(
    input: &'s str,
    prefix: &str,
) -> Result<(&'s str, &'s str), Guarded<'a, String>> using alloc: Alloc<'a> {
    let (line, rest) = take_line(input, prefix)?;
    let Some(val) = line.strip_prefix(prefix) else {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: expected line starting with `{prefix}`"),
        ));
    };
    Ok((val, rest))
}

fn take_len_block<'s, 'a>(
    input: &'s str,
    prefix: &str,
    context: &str,
) -> Result<(&'s str, &'s str), Guarded<'a, String>> using alloc: Alloc<'a> {
    let (len_str, after_hdr) = take_prefixed_line(input, prefix)?;
    let byte_len = match len_str.parse::<usize>() {
        Ok(n) => n,
        Err(_) => {
            return Err(format_scratch(
                alloc,
                format_args!("pcc: invalid byte length `{len_str}` for `{context}`"),
            ));
        }
    };
    if byte_len >= after_hdr.len() {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: truncated `{context}` payload: need {} bytes plus newline, have {}", byte_len, after_hdr.len()),
        ));
    }
    if !after_hdr.is_char_boundary(byte_len) {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: `{context}` byte length {byte_len} splits a UTF-8 code point"),
        ));
    }
    let body = &after_hdr[..byte_len];
    let after_body = &after_hdr[byte_len..];
    let Some(rest) = after_body.strip_prefix('\n') else {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: missing terminating newline after `{context}` payload"),
        ));
    };
    Ok((body, rest))
}

/// Seal a native bitvector / translation-validation LRAT certificate into a canonical
/// [`PccEnvelope`], running untrusted backward-mark [`trim_lrat_for_cnf`] before sealing and
/// returning the [`LratTrimStats`].
pub fn seal_bitvec_lrat_with_stats<'a>(
    item: &str,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    cnf_text: &str,
    lrat_text: &str,
    alloc: Alloc<'a>,
) -> (PccEnvelope<'a>, LratTrimStats) {
    with alloc = alloc {
        let payload_a = AString::from_str_in(cnf_text, alloc);
        let mut payload_b = AString::with_capacity_in(lrat_text.len(), alloc);
        let trim_stats = match trim_lrat_for_cnf(cnf_text, lrat_text, |ch| payload_b.push(ch)) {
            Ok(stats) => stats,
            Err(_) => {
                // The verifier must see the original input even if trimming emitted a prefix.
                payload_b.truncate(0);
                payload_b.push_str(lrat_text);
                LratTrimStats::default()
            }
        };
        let env = seal_inner(
            item,
            CertKind::BitVecLrat,
            effects,
            spec_bytes,
            impl_bytes,
            payload_a,
            payload_b,
        );
        (env, trim_stats)
    }
}

/// Seal a native bitvector / translation-validation LRAT certificate into a canonical
/// [`PccEnvelope`] (automatically trimming unused LRAT steps to shrink `BLAZE-PCC-V1` wire size).
pub fn seal_bitvec_lrat<'a>(
    item: &str,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    cnf_text: &str,
    lrat_text: &str,
    alloc: Alloc<'a>,
) -> PccEnvelope<'a> {
    seal_bitvec_lrat_with_stats(item, effects, spec_bytes, impl_bytes, cnf_text, lrat_text, alloc).0
}

/// Seal a coinductive transition-system proof (initiation LRAT + consecution LRAT) into a
/// canonical [`PccEnvelope`], trimming both LRAT proofs before packing and returning
/// `(envelope, init_trim_stats, step_trim_stats)`.
pub fn seal_coinductive_lrat_with_stats<'a>(
    item: &str,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    init_cnf: &str,
    init_lrat: &str,
    step_cnf: &str,
    step_lrat: &str,
    alloc: Alloc<'a>,
) -> (PccEnvelope<'a>, LratTrimStats, LratTrimStats) {
    with alloc = alloc {
        let (payload_a, init_stats) = pack_cnf_lrat(init_cnf, init_lrat);
        let (payload_b, step_stats) = pack_cnf_lrat(step_cnf, step_lrat);
        let env = seal_inner(
            item,
            CertKind::CoinductiveLrat,
            effects,
            spec_bytes,
            impl_bytes,
            payload_a,
            payload_b,
        );
        (env, init_stats, step_stats)
    }
}

/// Seal a coinductive transition-system proof (initiation LRAT + consecution LRAT) into a
/// canonical [`PccEnvelope`] (automatically trimming both LRAT proofs).
pub fn seal_coinductive_lrat<'a>(
    item: &str,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    init_cnf: &str,
    init_lrat: &str,
    step_cnf: &str,
    step_lrat: &str,
    alloc: Alloc<'a>,
) -> PccEnvelope<'a> {
    seal_coinductive_lrat_with_stats(
        item, effects, spec_bytes, impl_bytes, init_cnf, init_lrat, step_cnf, step_lrat, alloc,
    )
    .0
}

/// Seal a dependent CIC theorem `.export` certificate into a canonical [`PccEnvelope`].
pub fn seal_cic_export<'a>(
    item: &str,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    theorem_name: &str,
    export_text: &str,
    alloc: Alloc<'a>,
) -> PccEnvelope<'a> {
    with alloc = alloc {
        let payload_a = AString::from_str_in(theorem_name, alloc);
        let payload_b = AString::from_str_in(export_text, alloc);
        seal_inner(
            item,
            CertKind::CicExport,
            effects,
            spec_bytes,
            impl_bytes,
            payload_a,
            payload_b,
        )
    }
}

/// Deterministic canonical text wire format (`BLAZE-PCC-V1`) with length-prefixed payloads so
/// arbitrary newlines/symbols round-trip losslessly.
pub fn serialize_envelope<'a>(env: &PccEnvelope<'a>, alloc: Alloc<'a>) -> AString<'a> {
    let effect_bits = env.effects.encode_flags();
    let kind_tag = env.kind.as_tag();

    let header = format_scratch(
        alloc,
        format_args!(
            "{WIRE_MAGIC}\nversion: {}\nkind: {kind_tag}\neffects: {effect_bits}\nspec_blake3: {}\nimpl_blake3: {}\ncert_blake3: {}\nenvelope_blake3: {}\n",
            env.version,
            hex_str(&hex_encode_32(&env.spec_blake3)),
            hex_str(&hex_encode_32(&env.impl_blake3)),
            hex_str(&hex_encode_32(&env.cert_blake3)),
            hex_str(&hex_encode_32(&env.envelope_blake3)),
        ),
    );
    let item_hdr = format_scratch(alloc, format_args!("item_len: {}\n", env.item.len()));
    let pa_hdr = format_scratch(alloc, format_args!("payload_a_len: {}\n", env.payload_a.len()));
    let pb_hdr = format_scratch(alloc, format_args!("payload_b_len: {}\n", env.payload_b.len()));
    let parts = [
        header.0.as_str(),
        item_hdr.0.as_str(), env.item.as_str(), "\n",
        pa_hdr.0.as_str(), env.payload_a.as_str(), "\n",
        pb_hdr.0.as_str(), env.payload_b.as_str(), "\n",
        WIRE_END, "\n",
    ];
    let total = parts.iter().map(|part| part.len()).sum();
    let mut out = AString::with_capacity_in(total, alloc);
    for part in parts {
        out.push_str(part);
    }
    out
}

/// Parse a canonical `BLAZE-PCC-V1` text wire envelope.
///
/// Note: parsing checks syntax, version, effect-flag range, and exact byte lengths; call
/// [`verify_pcc_envelope`] or [`verify_pcc_wire`] to enforce BLAKE3 integrity, effect policy, and
/// TCB kernel checking.
pub fn parse_envelope<'a>(wire: &str) -> Result<PccEnvelope<'a>, Guarded<'a, String>> using alloc: Alloc<'a> {
    let (magic, rest) = take_line(wire, "magic")?;
    if magic != WIRE_MAGIC {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: invalid wire magic `{magic}` (expected `{WIRE_MAGIC}`)"),
        ));
    }

    let (ver_str, rest) = take_prefixed_line(rest, "version: ")?;
    let version = match ver_str.parse::<u32>() {
        Ok(v) => v,
        Err(_) => {
            return Err(format_scratch(alloc, format_args!("pcc: invalid version `{ver_str}`")));
        }
    };
    if version != PCC_FORMAT_VERSION {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: unsupported wire version {version} (expected {PCC_FORMAT_VERSION})"),
        ));
    }

    let (kind_str, rest) = take_prefixed_line(rest, "kind: ")?;
    let Some(kind) = CertKind::from_tag(kind_str) else {
        return Err(format_scratch(alloc, format_args!("pcc: unknown cert kind `{kind_str}`")));
    };

    let (eff_str, rest) = take_prefixed_line(rest, "effects: ")?;
    let effect_bits = match eff_str.parse::<u8>() {
        Ok(b) => b,
        Err(_) => {
            return Err(format_scratch(
                alloc,
                format_args!("pcc: invalid effects bitmask `{eff_str}`"),
            ));
        }
    };
    if (effect_bits & !EFFECT_FLAG_MASK) != 0 {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: unknown reserved bits in effects mask {effect_bits:#04x}"),
        ));
    }
    let effects = EffectManifest::decode_flags(effect_bits);

    let (spec_hex, rest) = take_prefixed_line(rest, "spec_blake3: ")?;
    let spec_blake3 = hex_decode_32(spec_hex, "spec_blake3")?;

    let (impl_hex, rest) = take_prefixed_line(rest, "impl_blake3: ")?;
    let impl_blake3 = hex_decode_32(impl_hex, "impl_blake3")?;

    let (cert_hex, rest) = take_prefixed_line(rest, "cert_blake3: ")?;
    let cert_blake3 = hex_decode_32(cert_hex, "cert_blake3")?;

    let (env_hex, rest) = take_prefixed_line(rest, "envelope_blake3: ")?;
    let envelope_blake3 = hex_decode_32(env_hex, "envelope_blake3")?;

    let (item_str, rest) = take_len_block(rest, "item_len: ", "item")?;
    let (pa_str, rest) = take_len_block(rest, "payload_a_len: ", "payload_a")?;
    let (pb_str, rest) = take_len_block(rest, "payload_b_len: ", "payload_b")?;

    let end_ok = rest == WIRE_END || rest == "END-BLAZE-PCC-V1\n";
    if !end_ok {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: expected closing `{WIRE_END}` trailer with no trailing bytes"),
        ));
    }

    let item = AString::from_str_in(item_str, alloc);
    let payload_a = AString::from_str_in(pa_str, alloc);
    let payload_b = AString::from_str_in(pb_str, alloc);

    Ok(PccEnvelope {
        version,
        item,
        kind,
        effects,
        spec_blake3,
        impl_blake3,
        cert_blake3,
        envelope_blake3,
        payload_a,
        payload_b,
    })
}

/// The standalone zero-trust load-time / link-time verification gate:
/// 1. Validates format version.
/// 2. Recomputes `cert_blake3` and `envelope_blake3` -> rejects any single-bit tampering.
/// 3. Checks `env.effects.satisfies(required_effects)` -> rejects capability/effect violations.
/// 4. Dispatches to the fresh TCB kernel (`verify_lrat_text` or fresh
///    `KernelEnv::load_export + verify_theorem(&DEFAULT_ALLOWED_AXIOMS)`).
/// 5. ONLY if all checks pass, mints and returns [`VerifiedArtifact`].
pub fn verify_pcc_envelope<'a>(
    env: &PccEnvelope<'a>,
    required_effects: &EffectManifest,
    alloc: Alloc<'a>,
) -> Result<VerifiedArtifact<'a>, AString<'a>> {
    if env.version != PCC_FORMAT_VERSION {
        return Err(format_in!(
            alloc,
            "pcc: unsupported envelope version {} (expected {})",
            env.version,
            PCC_FORMAT_VERSION
        ));
    }

    let expected_cert = compute_cert_blake3(env.payload_a.as_str(), env.payload_b.as_str());
    if expected_cert != env.cert_blake3 {
        return Err(format_in!(
            alloc,
            "pcc: cert_blake3 integrity check failed for item `{}`",
            env.item.as_str()
        ));
    }

    let expected_env = compute_envelope_blake3(
        env.version,
        env.item.as_str(),
        env.kind,
        env.effects,
        &env.spec_blake3,
        &env.impl_blake3,
        &env.cert_blake3,
        env.payload_a.as_str(),
        env.payload_b.as_str(),
    );
    if expected_env != env.envelope_blake3 {
        return Err(format_in!(
            alloc,
            "pcc: envelope_blake3 integrity check failed for item `{}`",
            env.item.as_str()
        ));
    }

    if !env.effects.satisfies(required_effects) {
        let env_bits = env.effects.encode_flags();
        let req_bits = required_effects.encode_flags();
        return Err(format_in!(
            alloc,
            "pcc: effect policy rejected item `{}` (envelope={env_bits:#04x}, required={req_bits:#04x})",
            env.item.as_str()
        ));
    }

    // The external verifier returns an allocator-owning diagnostic. Keep scratch
    // errors guarded until that conversion, including if the output allocation fails.
    let diagnostic = |err: Guarded<'_, String>| AString::from_str_in(err.0.as_str(), alloc);
    let checked_steps = match env.kind {
        CertKind::BitVecLrat => with alloc = alloc {
            verify_lrat_text(env.payload_a.as_str(), env.payload_b.as_str()).map_err(diagnostic)?
        },
        CertKind::CoinductiveLrat => with alloc = alloc {
            let (init_cnf, init_lrat) =
                unpack_cnf_lrat(env.payload_a.as_str(), "init").map_err(diagnostic)?;
            let (step_cnf, step_lrat) =
                unpack_cnf_lrat(env.payload_b.as_str(), "step").map_err(diagnostic)?;
            let init_steps = verify_lrat_text(init_cnf, init_lrat).map_err(diagnostic)?;
            let step_steps = verify_lrat_text(step_cnf, step_lrat).map_err(diagnostic)?;
            init_steps.saturating_add(step_steps)
        },
        CertKind::CicExport => {
            let theorem_name = env.payload_a.as_str();
            if theorem_name.is_empty() {
                return Err(format_in!(
                    alloc,
                    "pcc: CicExport envelope for `{}` has an empty theorem name",
                    env.item.as_str()
                ));
            }
            let mut kernel = KernelEnv::new_in(alloc);
            let summary = match kernel.load_export(env.payload_b.as_str()) {
                Ok(s) => s,
                Err(err) => {
                    return Err(format_in!(
                        alloc,
                        "pcc: CicExport load_export failed for `{}` (theorem `{theorem_name}`): {err}",
                        env.item.as_str()
                    ));
                }
            };
            let Some(thm_id) = kernel.lookup_name(theorem_name) else {
                return Err(format_in!(
                    alloc,
                    "pcc: CicExport theorem `{theorem_name}` missing from export for `{}`",
                    env.item.as_str()
                ));
            };
            match kernel.verify_theorem(thm_id, &DEFAULT_ALLOWED_AXIOMS) {
                Ok(_verified) => summary.decls,
                Err(err) => {
                    return Err(format_in!(
                        alloc,
                        "pcc: CicExport verify_theorem failed for `{}` (theorem `{theorem_name}`): {err}",
                        env.item.as_str()
                    ));
                }
            }
        }
    };

    let item_owned = with alloc = alloc {
        guard(String::from_str(env.item.as_str()), alloc)
    };
    Ok(VerifiedArtifact {
        item: item_owned,
        kind: env.kind,
        effects: env.effects,
        spec_blake3: env.spec_blake3,
        impl_blake3: env.impl_blake3,
        envelope_blake3: env.envelope_blake3,
        checked_steps,
    })
}

/// Parse a `BLAZE-PCC-V1` wire envelope and run the full zero-trust [`verify_pcc_envelope`] gate.
pub fn verify_pcc_wire<'a>(
    wire: &str,
    required_effects: &EffectManifest,
    alloc: Alloc<'a>,
) -> Result<VerifiedArtifact<'a>, AString<'a>> {
    let env = with alloc = alloc { parse_envelope(wire) }
        .map_err(|err| AString::from_str_in(err.0.as_str(), alloc))?;
    verify_pcc_envelope(&env, required_effects, alloc)
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::String;
    use blaze_own::Alloc;

    use crate::guarded::{Guarded, guard};
    use crate::lean_kernel::{Decl, KernelEnv};
    use crate::pcc::{
        CertKind, EffectManifest, PCC_FORMAT_VERSION, hex_encode_32, seal_bitvec_lrat,
        seal_cic_export, seal_coinductive_lrat, serialize_envelope, verify_pcc_wire,
    };

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn flip_one_wire_byte<'a>(
        wire: &str,
        needle: &str,
        replacement: &str,
    ) -> Guarded<'a, String> using alloc: Alloc<'a> {
        assert_eq!(needle.len(), replacement.len());
        let pos = wire.find(needle).expect("needle must exist in wire");
        let mut out = guard(String::with_capacity(wire.len()), alloc);
        out.0.push_str(&wire[..pos]);
        out.0.push_str(replacement);
        out.0.push_str(&wire[pos + needle.len()..]);
        out
    }

    #[test]
    fn pcc_parse_error_reaches_the_wire_verifier() {
        let alloc = test_alloc();
        let err = verify_pcc_wire("BLAZE-PCC-V1\n", &EffectManifest::pure_total(), alloc)
            .expect_err("the version line is missing");
        assert_eq!(err.as_str(), "pcc: missing newline while parsing `version: `");
    }

    #[test]
    fn pcc_bitvec_lrat_round_trip_and_tamper_rejection() {
        let alloc = test_alloc();
        let cnf = "p cnf 1 2\n1 0\n-1 0\n";
        let lrat = "3 0 1 2 0\n";

        let env = seal_bitvec_lrat(
            "demo::unsat_unit",
            EffectManifest::pure_total(),
            b"spec: forall x, x && !x == false",
            b"impl: unreachable_bv",
            cnf,
            lrat,
            alloc,
        );
        assert_eq!(env.version, PCC_FORMAT_VERSION);

        let wire = serialize_envelope(&env, alloc);
        let verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("valid BitVecLrat envelope must verify");

        assert_eq!(verified.item(), "demo::unsat_unit");
        assert_eq!(verified.kind(), CertKind::BitVecLrat);
        assert_eq!(verified.effects(), EffectManifest::pure_total());
        assert_eq!(verified.spec_blake3(), env.spec_blake3);
        assert_eq!(verified.impl_blake3(), env.impl_blake3);
        assert_eq!(verified.envelope_blake3(), env.envelope_blake3);
        assert!(verified.checked_steps() >= 1);

        let digest = hex_encode_32(&env.envelope_blake3);
        let expected_hex = super::hex_str(&digest);
        let verified_hex = verified.envelope_hex(alloc);
        assert_eq!(verified_hex.as_str(), expected_hex);
        assert_eq!(verified_hex.len(), 64);

        // Tamper 1 byte inside payload_a (preserving byte length) -> MUST fail.
        let tampered_payload = with alloc = alloc {
            flip_one_wire_byte(wire.as_str(), "-1 0\n", "-2 0\n")
        };
        let payload_err = verify_pcc_wire(
            tampered_payload.0.as_str(),
            &EffectManifest::pure_total(),
            alloc,
        );
        assert!(payload_err.is_err(), "1-byte payload tamper must be rejected");

        // Tamper 1 byte inside envelope_blake3 header digest -> MUST fail.
        let first_ch = expected_hex.as_bytes()[0];
        let alt_ch = if first_ch == b'0' { '1' } else { '0' };
        let (env_line, flipped_hex) = with alloc = alloc {
            let mut env_line = guard(String::from_str("envelope_blake3: "), alloc);
            env_line.0.push_str(expected_hex);
            let mut flipped_hex = guard(String::from_str("envelope_blake3: "), alloc);
            flipped_hex.0.push(alt_ch);
            flipped_hex.0.push_str(&expected_hex[1..]);
            (env_line, flipped_hex)
        };
        let tampered_digest = with alloc = alloc {
            flip_one_wire_byte(wire.as_str(), env_line.0.as_str(), flipped_hex.0.as_str())
        };
        let digest_err = verify_pcc_wire(
            tampered_digest.0.as_str(),
            &EffectManifest::pure_total(),
            alloc,
        );
        assert!(digest_err.is_err(), "1-byte header digest tamper must be rejected");

        // Effect policy enforcement: non-pure envelope MUST fail pure_total() policy.
        let non_pure = EffectManifest {
            pure: false,
            no_alloc: true,
            no_panic: true,
            non_blocking: true,
            sans_io: true,
        };
        let non_pure_env = seal_bitvec_lrat(
            "demo::impure_unit",
            non_pure,
            b"spec: impure",
            b"impl: impure",
            cnf,
            lrat,
            alloc,
        );
        let non_pure_wire = serialize_envelope(&non_pure_env, alloc);
        let policy_err = verify_pcc_wire(
            non_pure_wire.as_str(),
            &EffectManifest::pure_total(),
            alloc,
        );
        assert!(policy_err.is_err(), "non-pure envelope must fail pure_total policy");

        let relaxed_ok = verify_pcc_wire(
            non_pure_wire.as_str(),
            &EffectManifest::default(),
            alloc,
        );
        assert!(relaxed_ok.is_ok(), "non-pure envelope should pass relaxed policy");
    }

    #[test]
    fn pcc_coinductive_lrat_round_trip() {
        let alloc = test_alloc();
        let init_cnf = "p cnf 1 2\n1 0\n-1 0\n";
        let init_lrat = "3 0 1 2 0\n";
        let step_cnf = "p cnf 1 2\n1 0\n-1 0\n";
        let step_lrat = "3 0 1 2 0\n";

        let env = seal_coinductive_lrat(
            "demo::coinductive_counter",
            EffectManifest::pure_total(),
            b"spec: init(s) => inv(s) && inv(s) && step(s, s') => inv(s')",
            b"impl: fn step(s: u64) -> u64",
            init_cnf,
            init_lrat,
            step_cnf,
            step_lrat,
            alloc,
        );

        let wire = serialize_envelope(&env, alloc);
        let verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("valid CoinductiveLrat envelope must verify");

        assert_eq!(verified.item(), "demo::coinductive_counter");
        assert_eq!(verified.kind(), CertKind::CoinductiveLrat);
        assert_eq!(verified.effects(), EffectManifest::pure_total());
        assert_eq!(verified.envelope_blake3(), env.envelope_blake3);
        assert!(verified.checked_steps() >= 2);
    }

    #[test]
    fn pcc_cic_export_round_trip() {
        let alloc = test_alloc();
        let mut kenv = KernelEnv::new_in(alloc);

        // Prove `Prop.id : ∀ (P : Prop), P → P := λ (P : Prop) (h : P) => h` with zero axioms.
        let prop = kenv.mk_prop();
        let b0 = kenv.mk_bvar(0);
        let b1 = kenv.mk_bvar(1);
        let thm_name = kenv.intern_name("Prop.id");
        let inner_ty = kenv.mk_forall(b0, b1);
        let thm_ty = kenv.mk_forall(prop, inner_ty);
        let inner_pf = kenv.mk_lam(b0, b0);
        let thm_pf = kenv.mk_lam(prop, inner_pf);
        kenv.check_decl(Decl::Def {
            name: thm_name,
            level_params: &[],
            ty: thm_ty,
            value: thm_pf,
            is_theorem: true,
        })
        .expect("Prop.id must type-check in KernelEnv");

        let export_text = kenv
            .export_theorem_cert(thm_name)
            .expect("export_theorem_cert must succeed");

        let env = seal_cic_export(
            "demo::prop_id",
            EffectManifest::pure_total(),
            b"spec: forall P: Prop, P -> P",
            b"impl: Prop.id",
            "Prop.id",
            export_text.as_str(),
            alloc,
        );

        let wire = serialize_envelope(&env, alloc);
        let verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("valid CicExport envelope must verify");

        assert_eq!(verified.item(), "demo::prop_id");
        assert_eq!(verified.kind(), CertKind::CicExport);
        assert_eq!(verified.effects(), EffectManifest::pure_total());
        assert_eq!(verified.spec_blake3(), env.spec_blake3);
        assert_eq!(verified.impl_blake3(), env.impl_blake3);
        assert_eq!(verified.envelope_blake3(), env.envelope_blake3);
        assert!(verified.checked_steps() >= 1);
    }

    #[test]
    fn pcc_bitvec_lrat_sealing_trims_redundant_steps_and_shrinks_wire() {
        let alloc = test_alloc();
        let cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
        let redundant_lrat = "\
5 2 0 1 3 0
6 1 0 1 2 0
7 1 2 0 5 0
7 d 5 7 0
8 -2 0 2 4 0
9 -1 0 3 4 0
10 0 6 9 0
11 0 6 9 0
";

        let (env, stats) = crate::pcc::seal_bitvec_lrat_with_stats(
            "demo::trimmed_lrat",
            EffectManifest::pure_total(),
            b"spec: redundant proof trim",
            b"impl: trimmed_bv",
            cnf,
            redundant_lrat,
            alloc,
        );
        assert_eq!(stats.original_steps, 7);
        assert_eq!(stats.trimmed_steps, 3);
        assert!(stats.trimmed_steps < stats.original_steps);
        assert!(
            env.payload_b.len() < redundant_lrat.len(),
            "sealed PCC LRAT payload ({}) must be strictly smaller than untrimmed ({})",
            env.payload_b.len(),
            redundant_lrat.len()
        );

        let wire = serialize_envelope(&env, alloc);
        let verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("trimmed BLAZE-PCC-V1 envelope must pass unmodified zero-TCB checker");
        assert_eq!(verified.kind(), CertKind::BitVecLrat);
        assert_eq!(verified.checked_steps(), stats.trimmed_steps);
    }
}
