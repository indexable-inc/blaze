//! Canonical Proof-Carrying Code (`PccEnvelope`) format and Rule-74 load-time / link-time
//! verification gate ([`VerifiedArtifact`]).
//!
//! See `docs/v2/plan/design/software-2040-pcc.md` for the full three-tier PCC architecture:
//!
//! - [`CertKind::BitVecLrat`]: fixed-width bitvector / translation-validation UNSAT refutation
//!   checked by [`crate::bv_lrat::verify_lrat_text`].
//! - [`CertKind::CoinductiveLrat`]: coinductive transition-system invariant backed by two
//!   independent LRAT certificates (initiation and consecution).
//! - [`KInductionEnvelope`]: separate wire format for all k initial depths and the step,
//!   checked together before [`VerifiedKInduction`] can be exported.
//! - [`CertKind::CicExport`]: dependent Calculus of Inductive Constructions theorem in Lean 4
//!   `.export` format verified from scratch by [`crate::lean_kernel::KernelEnv`] against
//!   [`crate::lean_kernel::DEFAULT_ALLOWED_AXIOMS`].
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use core::fmt;

use blaze_int::Int;
use blaze_own::cap::{String, Vec};
use blaze_own::Alloc;

pub use crate::bv_lrat::LratTrimStats;
use crate::bv_lrat::{trim_lrat_for_cnf, verify_lrat_text};
use crate::guarded::{Guarded, format_scratch, guard};
use crate::lean_kernel::{DEFAULT_ALLOWED_AXIOMS, KernelEnv};

/// Current canonical `BLAZE-PCC-V1` envelope format version.
pub const PCC_FORMAT_VERSION: u32 = 1;

pub const K_INDUCTION_FORMAT_VERSION: u32 = 1;
const KIND_MAGIC: &str = "BLAZE-KIND-V1";
const KIND_END: &str = "END-BLAZE-KIND-V1";
pub const K_INDUCTION_MAX_K: u32 = 1024;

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
    pub item: Guarded<'a, String>,
    pub kind: CertKind,
    pub effects: EffectManifest,
    pub spec_blake3: [u8; 32],
    pub impl_blake3: [u8; 32],
    pub cert_blake3: [u8; 32],
    pub envelope_blake3: [u8; 32],
    pub payload_a: Guarded<'a, String>,
    pub payload_b: Guarded<'a, String>,
}

/// Refutation of a counterexample at one initial depth.
#[derive(Debug)]
pub struct KInductionBaseProof<'a> {
    pub depth: u32,
    pub cnf: Guarded<'a, String>,
    pub lrat: Guarded<'a, String>,
}

/// Untrusted k-induction data. Verification requires exactly the ordered depths 0..k.
#[derive(Debug)]
pub struct KInductionEnvelope<'a> {
    pub version: u32,
    pub item: Guarded<'a, String>,
    pub effects: EffectManifest,
    pub k: u32,
    pub spec_blake3: [u8; 32],
    pub impl_blake3: [u8; 32],
    pub cert_blake3: [u8; 32],
    pub envelope_blake3: [u8; 32],
    pub base_proofs: Guarded<'a, Vec<KInductionBaseProof<'a>>>,
    pub step_cnf: Guarded<'a, String>,
    pub step_lrat: Guarded<'a, String>,
}

/// Owns the canonical bytes checked by [`verify_k_induction_envelope`]. Exporting these
/// bytes cannot accidentally pick up subsequent edits to the untrusted envelope.
pub struct VerifiedKInduction<'a> {
    item: Guarded<'a, String>,
    effects: EffectManifest,
    k: u32,
    base_count: usize,
    spec_blake3: [u8; 32],
    impl_blake3: [u8; 32],
    envelope_blake3: [u8; 32],
    checked_steps: u32,
    wire: Guarded<'a, String>,
}

impl fmt::Debug for VerifiedKInduction<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedKInduction")
            .field("item", &self.item())
            .field("effects", &self.effects)
            .field("k", &self.k)
            .field("base_count", &self.base_count)
            .field("spec_blake3", &self.spec_blake3)
            .field("impl_blake3", &self.impl_blake3)
            .field("envelope_blake3", &self.envelope_blake3)
            .field("checked_steps", &self.checked_steps)
            .finish_non_exhaustive()
    }
}

impl VerifiedKInduction<'_> {
    pub fn item(&self) -> &str {
        self.item.as_str()
    }

    pub fn effects(&self) -> EffectManifest {
        self.effects
    }

    pub fn k(&self) -> u32 {
        self.k
    }

    pub fn base_count(&self) -> usize {
        self.base_count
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

    pub fn envelope_hex<'b>(&self) -> Guarded<'b, String> using alloc: Alloc<'b> {
        format_scratch(alloc, format_args!("{}", HexDigest(&self.envelope_blake3)))
    }

    pub fn checked_steps(&self) -> u32 {
        self.checked_steps
    }

    pub fn wire(&self) -> &str {
        self.wire.as_str()
    }
}

#[derive(Debug)]
pub enum VerifiedWire<'a> {
    Pcc(VerifiedArtifact<'a>),
    KInduction(VerifiedKInduction<'a>),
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

    pub fn envelope_hex<'b>(&self) -> Guarded<'b, String> using alloc: Alloc<'b> {
        format_scratch(alloc, format_args!("{}", HexDigest(&self.envelope_blake3)))
    }
}

/// Compute a canonical 32-byte BLAKE3 digest of `data`.
pub fn blake3_bytes(data: &[u8]) -> [u8; 32] {
    blaze_blake3::hash(data)
}

/// Encode a 32-byte digest as 64 lowercase ASCII hexadecimal digits.
pub fn hex_encode_32(digest: &[u8; 32]) -> [u8; 64] {
    let mut bytes = [0; 64];
    for ([hi, lo], &byte) in bytes.as_chunks_mut::<2>().0.iter_mut().zip(digest) {
        *hi = HEX_DIGITS[usize::from(byte >> 4)];
        *lo = HEX_DIGITS[usize::from(byte & 0x0f)];
    }
    bytes
}

struct HexDigest<'a>(&'a [u8; 32]);

impl fmt::Display for HexDigest<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for digit in hex_encode_32(self.0) {
            fmt::Write::write_char(f, char::from(digit))?;
        }
        Ok(())
    }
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
    let nibble = |digit: u8, i: usize| {
        hex_nibble(digit).ok_or_else(|| {
            format_scratch(alloc, format_args!("pcc: invalid lowercase hex character in `{field}` at byte {i}"))
        })
    };
    for (i, (byte, &[hi, lo])) in out.iter_mut().zip(bytes.as_chunks::<2>().0).enumerate() {
        *byte = (nibble(hi, i * 2)? << 4) | nibble(lo, i * 2 + 1)?;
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

fn compute_k_induction_cert_blake3(
    k: u32,
    bases: &[KInductionBaseProof<'_>],
    step_cnf: &str,
    step_lrat: &str,
) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze.kind.cert.v1\0");
    hasher.update(&k.to_le_bytes());
    hasher.update(&bases.len().widen_to::<u64>().to_le_bytes());
    for base in bases {
        hasher.update(&base.depth.to_le_bytes());
        hash_len_bytes(&mut hasher, base.cnf.as_str().as_bytes());
        hash_len_bytes(&mut hasher, base.lrat.as_str().as_bytes());
    }
    hash_len_bytes(&mut hasher, step_cnf.as_bytes());
    hash_len_bytes(&mut hasher, step_lrat.as_bytes());
    hasher.finalize()
}

// The recomputed certificate digest commits to every indexed base and the step.
fn compute_k_induction_envelope_blake3(
    version: u32,
    item: &str,
    effects: EffectManifest,
    k: u32,
    spec_blake3: &[u8; 32],
    impl_blake3: &[u8; 32],
    cert_blake3: &[u8; 32],
) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze.kind.envelope.v1\0");
    hasher.update(&version.to_le_bytes());
    hash_len_bytes(&mut hasher, item.as_bytes());
    hasher.update(&[effects.encode_flags()]);
    hasher.update(&k.to_le_bytes());
    hasher.update(spec_blake3);
    hasher.update(impl_blake3);
    hasher.update(cert_blake3);
    hasher.finalize()
}

fn seal_inner<'a>(
    item: &str,
    kind: CertKind,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    payload_a: Guarded<'a, String>,
    payload_b: Guarded<'a, String>,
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
    let item_owned = Guarded::from_str(item);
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

fn trim_for_sealing<'a>(cnf: &str, raw_lrat: &str) -> (Guarded<'a, String>, LratTrimStats)
using alloc: Alloc<'a>
{
    let mut trimmed = guard(String::with_capacity(raw_lrat.len()), alloc);
    let stats = match trim_lrat_for_cnf(cnf, raw_lrat, |ch| trimmed.0.push(ch)) {
        Ok(stats) => stats,
        Err(_) => {
            // Preserve malformed input for the independent verifier, never a partial trim.
            trimmed.0.truncate(0);
            trimmed.0.push_str(raw_lrat);
            LratTrimStats::default()
        }
    };
    (trimmed, stats)
}

fn pack_cnf_lrat<'a>(cnf: &str, raw_lrat: &str) -> (Guarded<'a, String>, LratTrimStats)
using alloc: Alloc<'a>
{
    let (trimmed, stats) = trim_for_sealing(cnf, raw_lrat);
    let lrat = trimmed.as_str();
    let header_a = format_scratch(alloc, format_args!("cnf_len:{}\n", cnf.len()));
    let header_b = format_scratch(alloc, format_args!("lrat_len:{}\n", lrat.len()));
    let header_a = header_a.0.as_str();
    let header_b = header_b.0.as_str();
    (join_wire(&[header_a, cnf, "\n", header_b, lrat, "\n"]), stats)
}

fn join_wire<'a>(parts: &[&str]) -> Guarded<'a, String> using alloc: Alloc<'a> {
    // An unrepresentable payload must fail framing, never produce a valid prefix.
    let total = parts.iter().try_fold(0usize, |n, part| n.checked_add(part.len()));
    let Some(len) = total.filter(|&n| isize::try_from(n).is_ok()) else {
        return guard(String::new(), alloc);
    };
    let mut out = guard(String::with_capacity(len), alloc);
    for &part in parts {
        out.0.push_str(part);
    }
    out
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
    let Some((line, rest)) = input.split_once('\n') else {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: missing newline while parsing `{context}`"),
        ));
    };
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
    let Some((body, after_body)) = after_hdr.split_at_checked(byte_len) else {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: `{context}` byte length {byte_len} splits a UTF-8 code point"),
        ));
    };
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
        let payload_a = Guarded::from_str(cnf_text);
        let (payload_b, trim_stats) = trim_for_sealing(cnf_text, lrat_text);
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

/// Preserve the supplied depths and order, including mistakes. Only the independent
/// verification gate can certify that the bases cover 0..k and every proof checks.
pub fn seal_k_induction_lrat<'a>(
    item: &str,
    effects: EffectManifest,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    k: u32,
    base_proofs: &[(u32, &str, &str)],
    step_cnf: &str,
    step_lrat: &str,
    alloc: Alloc<'a>,
) -> KInductionEnvelope<'a> {
    with alloc = alloc {
        let mut bases = guard(Vec::with_capacity(base_proofs.len()), alloc);
        for &(depth, cnf, lrat) in base_proofs {
            bases.0.push(KInductionBaseProof {
                depth,
                cnf: Guarded::from_str(cnf),
                lrat: trim_for_sealing(cnf, lrat).0,
            });
        }
        let (step_lrat, _) = trim_for_sealing(step_cnf, step_lrat);
        let spec_blake3 = blake3_bytes(spec_bytes);
        let impl_blake3 = blake3_bytes(impl_bytes);
        let cert_blake3 = compute_k_induction_cert_blake3(
            k, bases.0.as_slice(), step_cnf, step_lrat.as_str(),
        );
        let envelope_blake3 = compute_k_induction_envelope_blake3(
            K_INDUCTION_FORMAT_VERSION, item, effects, k, &spec_blake3, &impl_blake3, &cert_blake3,
        );
        KInductionEnvelope {
            version: K_INDUCTION_FORMAT_VERSION,
            item: Guarded::from_str(item),
            effects,
            k,
            spec_blake3,
            impl_blake3,
            cert_blake3,
            envelope_blake3,
            base_proofs: bases,
            step_cnf: Guarded::from_str(step_cnf),
            step_lrat,
        }
    }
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
        let payload_a = Guarded::from_str(theorem_name);
        let payload_b = Guarded::from_str(export_text);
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

/// Canonical k-induction wire. Lengths count UTF-8 bytes and exclude block terminators.
pub fn serialize_k_induction_envelope<'a>(
    env: &KInductionEnvelope<'_>,
) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut out = format_scratch(
        alloc,
        format_args!(
            "{KIND_MAGIC}\nversion: {}\nk: {}\neffects: {}\n\
             spec_blake3: {}\nimpl_blake3: {}\ncert_blake3: {}\nenvelope_blake3: {}\n\
             item_len: {}\n{}\nbase_count: {}\n",
            env.version,
            env.k,
            env.effects.encode_flags(),
            HexDigest(&env.spec_blake3),
            HexDigest(&env.impl_blake3),
            HexDigest(&env.cert_blake3),
            HexDigest(&env.envelope_blake3),
            env.item.len(),
            env.item.as_str(),
            env.base_proofs.len(),
        ),
    );
    for base in env.base_proofs.as_slice() {
        crate::guarded::format_into(
            &mut out.0,
            format_args!(
                "base_depth: {}\nbase_cnf_len: {}\n{}\nbase_lrat_len: {}\n{}\n",
                base.depth,
                base.cnf.len(),
                base.cnf.as_str(),
                base.lrat.len(),
                base.lrat.as_str(),
            ),
        );
    }
    crate::guarded::format_into(
        &mut out.0,
        format_args!(
            "step_cnf_len: {}\n{}\nstep_lrat_len: {}\n{}\n{KIND_END}\n",
            env.step_cnf.len(),
            env.step_cnf.as_str(),
            env.step_lrat.len(),
            env.step_lrat.as_str(),
        ),
    );
    out
}

fn take_number<'s, 'a, T: core::str::FromStr>(
    input: &'s str,
    prefix: &str,
) -> Result<(T, &'s str), Guarded<'a, String>> using alloc: Alloc<'a> {
    let (text, rest) = take_prefixed_line(input, prefix)?;
    let value = text.parse::<T>().map_err(|_| {
        format_scratch(alloc, format_args!("pcc: invalid integer after `{prefix}`"))
    })?;
    Ok((value, rest))
}

/// Decode the bounded sequence of bases. Use [`verify_k_induction_wire`] to check
/// hashes, depth order and policy, and replay every LRAT proof.
pub fn parse_k_induction_envelope<'a>(
    wire: &str,
) -> Result<KInductionEnvelope<'a>, Guarded<'a, String>> using alloc: Alloc<'a> {
    let (magic, rest) = take_line(wire, "magic")?;
    if magic != KIND_MAGIC {
        return Err(format_scratch(alloc, format_args!("pcc: expected `{KIND_MAGIC}`")));
    }
    let (version, rest) = take_number::<u32>(rest, "version: ")?;
    if version != K_INDUCTION_FORMAT_VERSION {
        return Err(format_scratch(alloc, format_args!("pcc: unsupported k-induction version {version}")));
    }
    let (k, rest) = take_number::<u32>(rest, "k: ")?;
    let (bits, rest) = take_number::<u8>(rest, "effects: ")?;
    if bits & !EFFECT_FLAG_MASK != 0 {
        return Err(format_scratch(alloc, format_args!("pcc: unknown effects bits in {bits:#x}")));
    }
    let effects = EffectManifest::decode_flags(bits);
    let (spec_hex, rest) = take_prefixed_line(rest, "spec_blake3: ")?;
    let spec_blake3 = hex_decode_32(spec_hex, "spec_blake3")?;
    let (impl_hex, rest) = take_prefixed_line(rest, "impl_blake3: ")?;
    let impl_blake3 = hex_decode_32(impl_hex, "impl_blake3")?;
    let (cert_hex, rest) = take_prefixed_line(rest, "cert_blake3: ")?;
    let cert_blake3 = hex_decode_32(cert_hex, "cert_blake3")?;
    let (env_hex, rest) = take_prefixed_line(rest, "envelope_blake3: ")?;
    let envelope_blake3 = hex_decode_32(env_hex, "envelope_blake3")?;
    let (item, rest) = take_len_block(rest, "item_len: ", "item")?;
    let (count, mut rest) = take_number::<usize>(rest, "base_count: ")?;
    checked_k_induction_count(k, count)?;
    let mut base_proofs = guard(Vec::with_capacity(count), alloc);
    for _ in 0..count {
        let (depth, tail) = take_number::<u32>(rest, "base_depth: ")?;
        let (cnf, tail) = take_len_block(tail, "base_cnf_len: ", "base CNF")?;
        let (lrat, tail) = take_len_block(tail, "base_lrat_len: ", "base LRAT")?;
        base_proofs.0.push(KInductionBaseProof {
            depth,
            cnf: Guarded::from_str(cnf),
            lrat: Guarded::from_str(lrat),
        });
        rest = tail;
    }
    let (step_cnf, rest) = take_len_block(rest, "step_cnf_len: ", "step CNF")?;
    let (step_lrat, rest) = take_len_block(rest, "step_lrat_len: ", "step LRAT")?;
    if rest.strip_suffix('\n') != Some(KIND_END) {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: expected closing `{KIND_END}` line with no trailing bytes"),
        ));
    }
    Ok(KInductionEnvelope {
        version,
        item: Guarded::from_str(item),
        effects,
        k,
        spec_blake3,
        impl_blake3,
        cert_blake3,
        envelope_blake3,
        base_proofs,
        step_cnf: Guarded::from_str(step_cnf),
        step_lrat: Guarded::from_str(step_lrat),
    })
}

/// Deterministic canonical text wire format (`BLAZE-PCC-V1`) with length-prefixed payloads so
/// arbitrary newlines/symbols round-trip losslessly.
pub fn serialize_envelope<'a>(env: &PccEnvelope<'_>) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let effect_bits = env.effects.encode_flags();
    let kind_tag = env.kind.as_tag();

    let header = format_scratch(
        alloc,
        format_args!(
            "{WIRE_MAGIC}\nversion: {}\nkind: {kind_tag}\neffects: {effect_bits}\nspec_blake3: {}\nimpl_blake3: {}\ncert_blake3: {}\nenvelope_blake3: {}\n",
            env.version,
            HexDigest(&env.spec_blake3),
            HexDigest(&env.impl_blake3),
            HexDigest(&env.cert_blake3),
            HexDigest(&env.envelope_blake3),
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
    join_wire(&parts)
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

    let item = Guarded::from_str(item_str);
    let payload_a = Guarded::from_str(pa_str);
    let payload_b = Guarded::from_str(pb_str);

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

/// Accumulate every byte difference before testing the result.
pub(crate) fn digests_equal_ct(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for (&left, &right) in a.iter().zip(b) {
        diff |= left ^ right;
    }
    core::hint::black_box(diff) == 0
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
) -> Result<VerifiedArtifact<'a>, Guarded<'a, String>> {
    if env.version != PCC_FORMAT_VERSION {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: unsupported envelope version {} (expected {})", env.version, PCC_FORMAT_VERSION),
        ));
    }

    let expected_cert = compute_cert_blake3(env.payload_a.as_str(), env.payload_b.as_str());
    if !digests_equal_ct(&expected_cert, &env.cert_blake3) {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: cert_blake3 integrity check failed for item `{}`", env.item.as_str()),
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
    if !digests_equal_ct(&expected_env, &env.envelope_blake3) {
        return Err(format_scratch(
            alloc,
            format_args!("pcc: envelope_blake3 integrity check failed for item `{}`", env.item.as_str()),
        ));
    }

    if !env.effects.satisfies(required_effects) {
        let env_bits = env.effects.encode_flags();
        let req_bits = required_effects.encode_flags();
        return Err(format_scratch(
            alloc,
            format_args!(
                "pcc: effect policy rejected item `{}` (envelope={env_bits:#04x}, required={req_bits:#04x})",
                env.item.as_str(),
            ),
        ));
    }

    let checked_steps = match env.kind {
        CertKind::BitVecLrat => with alloc = alloc {
            verify_lrat_text(env.payload_a.as_str(), env.payload_b.as_str())?
        },
        CertKind::CoinductiveLrat => with alloc = alloc {
            let (init_cnf, init_lrat) = unpack_cnf_lrat(env.payload_a.as_str(), "init")?;
            let (step_cnf, step_lrat) = unpack_cnf_lrat(env.payload_b.as_str(), "step")?;
            let init_steps = verify_lrat_text(init_cnf, init_lrat)?;
            let step_steps = verify_lrat_text(step_cnf, step_lrat)?;
            init_steps.checked_add(step_steps).ok_or_else(|| {
                format_scratch(alloc, format_args!("pcc: coinductive proof step count exceeds u32"))
            })?
        },
        CertKind::CicExport => {
            let theorem_name = env.payload_a.as_str();
            if theorem_name.is_empty() {
                return Err(format_scratch(
                    alloc,
                    format_args!("pcc: CicExport envelope for `{}` has an empty theorem name", env.item.as_str()),
                ));
            }
            let mut kernel = KernelEnv::new_in(alloc);
            let summary = match kernel.load_export(env.payload_b.as_str()) {
                Ok(s) => s,
                Err(err) => {
                    return Err(format_scratch(
                        alloc,
                        format_args!(
                            "pcc: CicExport load_export failed for `{}` (theorem `{theorem_name}`): {err}",
                            env.item.as_str(),
                        ),
                    ));
                }
            };
            let Some(thm_id) = kernel.lookup_name(theorem_name) else {
                return Err(format_scratch(
                    alloc,
                    format_args!(
                        "pcc: CicExport theorem `{theorem_name}` missing from export for `{}`",
                        env.item.as_str(),
                    ),
                ));
            };
            match kernel.verify_theorem(thm_id, &DEFAULT_ALLOWED_AXIOMS) {
                Ok(_verified) => summary.decls,
                Err(err) => {
                    return Err(format_scratch(
                        alloc,
                        format_args!(
                            "pcc: CicExport verify_theorem failed for `{}` (theorem `{theorem_name}`): {err}",
                            env.item.as_str(),
                        ),
                    ));
                }
            }
        }
    };

    let item_owned = with alloc = alloc {
        Guarded::from_str(env.item.as_str())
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
) -> Result<VerifiedArtifact<'a>, Guarded<'a, String>> {
    let env = with alloc = alloc { parse_envelope(wire)? };
    verify_pcc_envelope(&env, required_effects, alloc)
}

// Apply the same resource bound to direct verification and parsing so every
// verified token can be reloaded from its wire representation.
fn checked_k_induction_count<'a>(k: u32, count: usize) -> Result<(), Guarded<'a, String>>
using alloc: Alloc<'a>
{
    if k == 0 || k > K_INDUCTION_MAX_K {
        return Err(format_scratch(alloc, format_args!("k-induction: k={k} outside 1..={K_INDUCTION_MAX_K}")));
    }
    let k_usize = usize::try_from(k).map_err(|err| {
        format_scratch(alloc, format_args!("k-induction: k={k} does not fit usize: {err}"))
    })?;
    if count != k_usize {
        return Err(format_scratch(
            alloc, format_args!("k-induction: expected {k} base proofs, got {count}"),
        ));
    }
    Ok(())
}

/// Check the complete ordered base sequence and the step before capturing the
/// canonical wire bytes. No producer-supplied proof counts or step totals are trusted.
pub fn verify_k_induction_envelope<'a>(
    env: &KInductionEnvelope<'a>,
    required_effects: &EffectManifest,
    alloc: Alloc<'a>,
) -> Result<VerifiedKInduction<'a>, Guarded<'a, String>> {
    if env.version != K_INDUCTION_FORMAT_VERSION {
        return Err(format_scratch(
            alloc, format_args!("k-induction: unsupported envelope version {}", env.version),
        ));
    }
    let bases = env.base_proofs.as_slice();
    with alloc = alloc { checked_k_induction_count(env.k, bases.len())? };
    for (depth, base) in (0..env.k).zip(bases) {
        if base.depth != depth {
            return Err(format_scratch(
                alloc,
                format_args!("k-induction: expected base depth {depth}, got {}", base.depth),
            ));
        }
    }

    let cert = compute_k_induction_cert_blake3(
        env.k, bases, env.step_cnf.as_str(), env.step_lrat.as_str(),
    );
    if !digests_equal_ct(&cert, &env.cert_blake3) {
        return Err(format_scratch(
            alloc, format_args!("k-induction: cert_blake3 mismatch for {}", env.item.as_str()),
        ));
    }
    let envelope = compute_k_induction_envelope_blake3(
        env.version, env.item.as_str(), env.effects, env.k, &env.spec_blake3, &env.impl_blake3, &cert,
    );
    if !digests_equal_ct(&envelope, &env.envelope_blake3) {
        return Err(format_scratch(
            alloc, format_args!("k-induction: envelope_blake3 mismatch for {}", env.item.as_str()),
        ));
    }
    if !env.effects.satisfies(required_effects) {
        return Err(format_scratch(
            alloc, format_args!("k-induction: effect policy rejected {}", env.item.as_str()),
        ));
    }

    with alloc = alloc {
        let mut checked_steps = 0u32;
        for base in bases {
            let steps = verify_lrat_text(base.cnf.as_str(), base.lrat.as_str()).map_err(|err| {
                format_scratch(
                    alloc,
                    format_args!("k-induction: base depth {} failed: {}", base.depth, err.as_str()),
                )
            })?;
            checked_steps = checked_steps.checked_add(steps).ok_or_else(|| {
                format_scratch(alloc, format_args!("k-induction: base proof step count exceeds u32"))
            })?;
        }
        let step = verify_lrat_text(env.step_cnf.as_str(), env.step_lrat.as_str()).map_err(|err| {
            format_scratch(alloc, format_args!("k-induction: step failed: {}", err.as_str()))
        })?;
        let checked_steps = checked_steps.checked_add(step).ok_or_else(|| {
            format_scratch(alloc, format_args!("k-induction: proof step count exceeds u32"))
        })?;
        let wire = serialize_k_induction_envelope(env);
        Ok(VerifiedKInduction {
            item: Guarded::from_str(env.item.as_str()),
            effects: env.effects,
            k: env.k,
            base_count: bases.len(),
            spec_blake3: env.spec_blake3,
            impl_blake3: env.impl_blake3,
            envelope_blake3: envelope,
            checked_steps,
            wire,
        })
    }
}

pub fn verify_k_induction_wire<'a>(
    wire: &str,
    required_effects: &EffectManifest,
    alloc: Alloc<'a>,
) -> Result<VerifiedKInduction<'a>, Guarded<'a, String>> {
    let env = with alloc = alloc { parse_k_induction_envelope(wire)? };
    verify_k_induction_envelope(&env, required_effects, alloc)
}

/// Select exactly one verifier from the complete first line of the wire.
pub fn verify_any_pcc_wire<'a>(
    wire: &str,
    required_effects: &EffectManifest,
    alloc: Alloc<'a>,
) -> Result<VerifiedWire<'a>, Guarded<'a, String>> {
    let (magic, _) = with alloc = alloc { take_line(wire, "magic")? };
    match magic {
        KIND_MAGIC => verify_k_induction_wire(wire, required_effects, alloc).map(VerifiedWire::KInduction),
        WIRE_MAGIC => verify_pcc_wire(wire, required_effects, alloc).map(VerifiedWire::Pcc),
        _ => Err(format_scratch(alloc, format_args!("pcc: unknown wire magic `{magic}`"))),
    }
}

/// Exercise the same adversarial inputs on synthetic proofs and the live pipeline.
#[cfg(test)]
pub(crate) fn assert_k2_integrity<'a>(env: &KInductionEnvelope<'a>, alloc: Alloc<'a>) {
    let policy = EffectManifest::pure_total();
    let verified = verify_k_induction_envelope(env, &policy, alloc)
        .expect("all three proofs must verify");
    let wire = verified.wire();
    assert!(wire.starts_with("BLAZE-KIND-V1\n"));
    let loaded = verify_k_induction_wire(wire, &policy, alloc).expect("valid k=2 wire");
    assert_eq!(loaded.k(), 2);
    assert_eq!(loaded.base_count(), 2);
    assert_eq!(loaded.envelope_blake3(), env.envelope_blake3);
    assert_eq!(loaded.wire(), wire);
    let [zero, one] = env.base_proofs.as_slice() else {
        panic!("expected both base proofs");
    };

    // Change a single separator in depth 0. The LRAT still verifies, so only
    // binding the first proof's bytes to the digest can detect this change.
    let (prefix, rest) = wire.split_once("base_lrat_len:").expect("base proof header");
    let (len, body) = rest.split_once('\n').expect("base proof length");
    assert!(body.starts_with(zero.lrat.as_str()));
    let (id, tail) = body.split_once(' ').expect("LRAT clause ID");
    let tampered = format_scratch(
        alloc,
        format_args!("{prefix}base_lrat_len:{len}\n{id}\t{tail}"),
    );
    let parsed = with alloc = alloc { parse_k_induction_envelope(tampered.as_str()) }
        .expect("same-length change must preserve framing");
    assert!(verify_k_induction_envelope(&parsed, &policy, alloc).is_err());
    assert!(verify_k_induction_wire(tampered.as_str(), &policy, alloc).is_err());

    // Recompute both hashes so these failures require checking the actual
    // proof, the number of bases, and their depth labels respectively.
    let last = (1, one.cnf.as_str(), one.lrat.as_str());
    let invalid = [(0, zero.cnf.as_str(), "invalid LRAT\n"), last];
    let missing = [last];
    let duplicate = [last, last];
    for bases in [invalid.as_slice(), missing.as_slice(), duplicate.as_slice()] {
        let bad = seal_k_induction_lrat(
            env.item.as_str(), env.effects, b"spec", b"impl", 2, bases,
            env.step_cnf.as_str(), env.step_lrat.as_str(), alloc,
        );
        assert!(verify_k_induction_envelope(&bad, &policy, alloc).is_err());
        let bad_wire = with alloc = alloc { serialize_k_induction_envelope(&bad) };
        assert!(verify_k_induction_wire(bad_wire.as_str(), &policy, alloc).is_err());
    }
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
    fn digest_comparison_detects_each_byte_and_non_cancelling_differences() {
        let digest = [0xa5; 32];
        assert!(super::digests_equal_ct(&digest, &digest));
        for i in 0..32 {
            let mut changed = digest;
            changed[i] ^= 0x80;
            assert!(!super::digests_equal_ct(&digest, &changed));
            changed[(i + 1) % 32] ^= 0x80;
            assert!(!super::digests_equal_ct(&digest, &changed));
        }
    }

    #[test]
    fn k_induction_checks_every_base_and_requires_exact_framing() {
        let alloc = test_alloc();
        let cnf = "p cnf 1 2\n1 0\n-1 0\n";
        let lrat = "3 0 1 2 0\n";
        let env = super::seal_k_induction_lrat(
            "demo::k2", EffectManifest::pure_total(), b"spec", b"impl", 2,
            &[(0, cnf, lrat), (1, cnf, lrat)], cnf, lrat, alloc,
        );
        super::assert_k2_integrity(&env, alloc);
        let wire = with alloc = alloc { super::serialize_k_induction_envelope(&env) };
        let policy = EffectManifest::pure_total();
        let verified = super::verify_any_pcc_wire(wire.as_str(), &policy, alloc)
            .expect("dispatcher must accept k-induction");
        let super::VerifiedWire::KInduction(proof) = verified else {
            panic!("wrong wire type");
        };
        assert_eq!(proof.checked_steps(), 3);
        let trailing = super::format_scratch(alloc, format_args!("{}\n", wire.as_str()));
        let (truncated, _) = wire.as_str().split_once("END-BLAZE-KIND-V1").expect("trailer");
        let (header, rest) = wire.as_str().split_once("base_count:").expect("base count");
        let (_, proofs) = rest.split_once('\n').expect("base count terminator");
        let overflow = super::format_scratch(
            alloc,
            format_args!("{header}base_count: 18446744073709551616\n{proofs}"),
        );
        for malformed in [trailing.as_str(), truncated, overflow.as_str()] {
            let parsed = with alloc = alloc { super::parse_k_induction_envelope(malformed) };
            assert!(parsed.is_err());
        }
        assert!(super::verify_any_pcc_wire("BLAZE-KIND-V2\n", &policy, alloc).is_err());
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

        let wire = with alloc = alloc { serialize_envelope(&env) };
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
        let expected_hex = core::str::from_utf8(&digest).expect("ASCII hex");
        let verified_hex = with alloc = alloc { verified.envelope_hex() };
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
            let mut env_line = Guarded::from_str("envelope_blake3: ");
            env_line.0.push_str(expected_hex);
            let mut flipped_hex = Guarded::from_str("envelope_blake3: ");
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
        let non_pure_wire = with alloc = alloc { serialize_envelope(&non_pure_env) };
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

        let wire = with alloc = alloc { serialize_envelope(&env) };
        let verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("valid CoinductiveLrat envelope must verify");
        assert!(matches!(
            super::verify_any_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc),
            Ok(super::VerifiedWire::Pcc(_))
        ));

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

        let wire = with alloc = alloc { serialize_envelope(&env) };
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

        let wire = with alloc = alloc { serialize_envelope(&env) };
        let verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("trimmed BLAZE-PCC-V1 envelope must pass unmodified zero-TCB checker");
        assert_eq!(verified.kind(), CertKind::BitVecLrat);
        assert_eq!(verified.checked_steps(), stats.trimmed_steps);
    }
}
