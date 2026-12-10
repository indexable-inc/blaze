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

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

pub mod pkg_caps;
pub mod sbom;
pub mod signing;
pub mod unsafe_audit;

#[cfg(test)]
mod tests;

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
pub use unsafe_audit::{
    SignedUnsafeApproval, TrustedAuditor, UNSAFE_AUDIT_DOMAIN, UNSAFE_DEF_HASH_DOMAIN,
    UNSAFE_PROOF_DOMAIN, UnsafeAuditFailure, UnsafeAuditFailureKind, UnsafeAuditProof,
    UnsafeBlockRecord, compute_unsafe_def_hash, sign_unsafe_approval, verify_unsafe_audit_trail,
};
