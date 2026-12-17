//! Enterprise Security Core (`blaze-security`): pure `#![no_std]`, `#![forbid(unsafe_code)]`,
//! `#![blaze::sans_io]` cryptographic verification and policy enforcement engine built solely
//! on `bstd`, `blaze-ed25519`, and `blaze-blake3`.
//!
//! 1. [`pkg_caps`]: Compile-time dependency capability sandboxing (`CapKind`, `CapMask`,
//!    `PackageCapPolicy`, `ObservedPackageCaps`, `verify_capability_sandbox`) catching both direct
//!    and transitive capability escalations.
//! 2. [`sbom`]: Deterministic canonical signed SBOM (`BZSBM01` binary + CycloneDX 1.5 JSON, zero
//!    timestamps, zero host paths) with verify-before-trust Ed25519 + BLAKE3 attestation checking
//!    and mathematical CVE reachability & shortest call-chain reconstruction (`audit_cve`).
//! 3. [`unsafe_audit`]: Content-hash-pinned `unsafe` audit attestations (`UnsafeBlockRecord`,
//!    `SignedUnsafeApproval`, `verify_unsafe_audit_trail`) ensuring any 1-byte edit inside an
//!    `unsafe` block invalidates its `def_hash` and fails CI immediately.
//! 4. [`signing`]: Constant-time RFC 8032 Ed25519 signing paired with strict `blaze-ed25519`
//!    verification.
//! 5. [`tlog`]: Threshold M-of-N Ed25519 release verification (`ThresholdPolicy`,
//!    `SignerSignature`, `verify_threshold`, `verify_release_threshold`) and RFC 6962 / Go-sumdb
//!    style append-only BLAKE3 Merkle Transparency Log (`LogEntry`, `SignedTreeHead`,
//!    `InclusionProof`, `ConsistencyProof`, `verify_inclusion`, `verify_consistency`).
//! 6. [`cap_lock`]: Capability-pinned `Blaze.lock` anti-escalation verifier (`CapLockEntry`,
//!    `CapLockDiff`, `CapEscalationError`, `verify_lock_transition`, `encode_cap_lock`,
//!    `decode_cap_lock`) rejecting silent capability or `unsafe_digest` escalations.
//! 7. [`hop_chain`]: Merkle-chained bootstrap provenance verifier (`BootstrapHop`,
//!    `SignedBootstrapHop`, `BootstrapChain`, `verify_hop_chain`, `verify_latest_hop_with_tlog`,
//!    `encode_hop_chain`, `decode_hop_chain`) matching `tools/mblaze/src/hop_chain.{h,c}` (`BZHC01`)
//!    bit-for-bit.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

use bstd::cap::{Alloc, String};
use bstd::safety::WireSlice;

pub mod cap_lock;
pub mod hop_chain;
pub mod pkg_caps;
pub mod sbom;
pub mod signing;
pub mod tlog;
pub mod unsafe_audit;

#[cfg(test)]
mod tests;

pub use cap_lock::{
    CAP_LOCK_MAGIC, CAP_LOCK_PROOF_DOMAIN, CAP_LOCK_VERSION, CapEscalationApproval,
    CapEscalationError, CapLockAdded, CapLockCodecError, CapLockDiff, CapLockEntry, CapLockRemoved,
    CapLockUpdate, MAX_CAP_LOCK_BYTES, MAX_CAP_LOCK_ENTRIES, decode_cap_lock, encode_cap_lock,
    verify_lock_transition, verify_lock_transition_with_approvals,
};
pub use hop_chain::{
    BootstrapChain, BootstrapHop, HOP_BODY_LEN, HOP_CHAIN_HEADER_LEN, HOP_CHAIN_MAGIC,
    HOP_CHAIN_WIRE_VERSION, HOP_DIGEST_DOMAIN, HOP_SIG_ENTRY_LEN, HOP_SIG_HEADER_LEN,
    HOP_SIGN_DOMAIN, HopChainCodecError, HopChainError, MAX_HOP_CHAIN_BYTES, MAX_HOP_CHAIN_LEN,
    MAX_HOP_SIGNATURES, SignedBootstrapHop, decode_hop_chain, encode_hop_chain, sign_bootstrap_hop,
    verify_hop_chain, verify_latest_hop_with_tlog, verify_signed_hop,
};
pub use pkg_caps::{
    CAP_SANDBOX_PROOF_DOMAIN, CapKind, CapMask, CapSandboxProof, CapUseSite, CapViolation,
    ObservedPackageCaps, PackageCapPolicy, PolicyParseError, ViolationKind,
    parse_package_cap_policies, parse_package_cap_policy, verify_capability_sandbox,
};
pub use sbom::{
    BuildSbomInput, CveAuditVerdict, MAX_SBOM_BYTES, MAX_SBOM_FNS, MAX_SBOM_PACKAGES, ReachableFn,
    SBOM_MAGIC, SBOM_SIGN_DOMAIN, SBOM_VERSION, SbomBuildError, SbomPackage, SbomVerifyError,
    SignedSbomAttestation, VerifiedSbom, audit_cve, emit_cyclonedx_json, encode_canonical_sbom,
    sign_sbom, verify_attestation,
};
pub use signing::{Ed25519SigningKey, Encoding, Refused, VerifyingKey, verify, verify_parts};
pub use tlog::{
    ConsistencyProof, InclusionProof, LogEntry, MAX_CONSISTENCY_PROOF_HASHES,
    MAX_MERKLE_PROOF_HASHES, RELEASE_SIGN_DOMAIN, SignedTreeHead, SignerSignature,
    TLOG_ENTRY_DOMAIN, TLOG_LEAF_PREFIX, TLOG_NODE_PREFIX, TLOG_STH_SIGN_DOMAIN, ThresholdError,
    ThresholdPolicy, ThresholdProof, TlogError, build_consistency_proof, build_inclusion_proof,
    compute_merkle_root, hash_children, hash_empty_tree, hash_leaf, sign_release_payload,
    sign_tree_head, verify_consistency, verify_inclusion, verify_release_in_log,
    verify_release_in_log_after, verify_release_threshold, verify_signed_tree_head,
    verify_threshold, verify_threshold_parts,
};
pub use unsafe_audit::{
    SignedUnsafeApproval, TrustedAuditor, UNSAFE_AUDIT_DOMAIN, UNSAFE_DEF_HASH_DOMAIN,
    UNSAFE_PROOF_DOMAIN, UnsafeAuditFailure, UnsafeAuditFailureKind, UnsafeAuditProof,
    UnsafeBlockRecord, compute_unsafe_def_hash, sign_unsafe_approval, verify_unsafe_audit_trail,
};

/// Fixed-width reads share one bounds check and retain each format's truncation error.
struct Cursor<'a, E> {
    wire: WireSlice<'a>,
    truncated: E,
}

impl<'a, E: Copy> Cursor<'a, E> {
    fn new(bytes: &'a [u8], truncated: E) -> Self {
        Self { wire: WireSlice::new(bytes), truncated }
    }

    fn take_exact<const N: usize>(&mut self) -> Result<[u8; N], E> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.wire.take_bytes(N).ok_or(self.truncated)?);
        Ok(bytes)
    }

    fn take_u8(&mut self) -> Result<u8, E> {
        self.wire.take_u8().ok_or(self.truncated)
    }

    fn take_u16(&mut self) -> Result<u16, E> {
        self.wire.take_u16_le().ok_or(self.truncated)
    }

    fn take_u32(&mut self) -> Result<u32, E> {
        self.wire.take_u32_le().ok_or(self.truncated)
    }

    fn take_str(&mut self, invalid_utf8: fn(core::str::Utf8Error) -> E) -> Result<String, E>
    using alloc: Alloc<'_>
    {
        let len = bstd::int::idx(self.take_u32()?);
        let bytes = self.wire.take_bytes(len).ok_or(self.truncated)?;
        let text = core::str::from_utf8(bytes).map_err(invalid_utf8)?;
        Ok(String::from_str(text))
    }
}

/// Keep v1 digests byte-for-byte for every representable input. A transcript
/// containing a larger field uses a distinct domain and u64 lengths throughout,
/// so adjacent fields cannot be confused by a truncated or saturated prefix.
struct ProofHash {
    inner: blaze_blake3::Hasher,
    wide: bool,
}

impl ProofHash {
    fn new(domain: &[u8], wide: bool) -> Self {
        let mut inner = blaze_blake3::Hasher::new();
        if wide {
            inner.update(b"blaze-security-wide-lengths-v1\0");
        }
        inner.update(domain);
        Self { inner, wide }
    }

    fn length(&mut self, len: usize) {
        // Callers preflight the entire transcript before selecting its domain.
        // Zero-extend the pointer-sized length for 32-bit targets.
        let mut bytes = [0u8; 8];
        for (out, &byte) in bytes.iter_mut().zip(len.to_le_bytes().iter()) {
            *out = byte;
        }
        if self.wide {
            self.inner.update(&bytes);
        } else {
            let [a, b, c, d, ..] = bytes;
            self.inner.update(&[a, b, c, d]);
        }
    }

    fn field(&mut self, bytes: &[u8]) {
        self.length(bytes.len());
        self.inner.update(bytes);
    }
}
