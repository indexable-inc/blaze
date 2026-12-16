//! Content-Hash-Pinned `unsafe` Audit Trail.
//!
//! Every `unsafe` block is pinned by its content-addressed `def_hash: [u8; 32]`. Auditors sign
//! approvals over `"blaze-unsafe-audit-v1" || def_hash || auditor_id` using Ed25519. Modifying
//! even 1 byte inside an `unsafe` block changes `def_hash` and causes
//! [`verify_unsafe_audit_trail`] to fail CI immediately until re-audited and re-signed by a
//! trusted auditor.

#![blaze::sans_io]

use core::fmt;

use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, String, Vec};

use crate::signing::{Ed25519SigningKey, Refused, VerifyingKey, ct_eq_32};

/// Domain separator signed by auditors over `UNSAFE_AUDIT_DOMAIN || def_hash || auditor_id`.
pub const UNSAFE_AUDIT_DOMAIN: &[u8] = b"blaze-unsafe-audit-v1";

/// Domain separator for [`compute_unsafe_def_hash`].
pub const UNSAFE_DEF_HASH_DOMAIN: &[u8] = b"blaze-unsafe-def-hash-v1\0";

/// Domain separator for [`UnsafeAuditProof::proof_digest`].
pub const UNSAFE_PROOF_DOMAIN: &[u8] = b"blaze-unsafe-audit-proof-v1\0";

/// Record of one `unsafe` block observed in the compiled workspace.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct UnsafeBlockRecord {
    pub def_hash: [u8; 32],
    pub crate_name: String,
    pub fn_path: String,
    pub reason: String,
}

impl fmt::Debug for UnsafeBlockRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnsafeBlockRecord")
            .field("def_hash", &self.def_hash)
            .field("crate_name", &self.crate_name.as_str())
            .field("fn_path", &self.fn_path.as_str())
            .field("reason", &self.reason.as_str())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for UnsafeBlockRecord {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { def_hash: _, crate_name, fn_path, reason } = self;
        crate_name.drop_with(alloc);
        fn_path.drop_with(alloc);
        reason.drop_with(alloc);
    }
}

/// Cryptographically signed audit approval pinning one `unsafe` block `def_hash` to an auditor.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct SignedUnsafeApproval {
    pub def_hash: [u8; 32],
    pub auditor_id: String,
    pub auditor_pubkey: [u8; 32],
    pub signature: [u8; 64],
}

impl fmt::Debug for SignedUnsafeApproval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SignedUnsafeApproval")
            .field("def_hash", &self.def_hash)
            .field("auditor_id", &self.auditor_id.as_str())
            .field("auditor_pubkey", &self.auditor_pubkey)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SignedUnsafeApproval {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { def_hash: _, auditor_id, auditor_pubkey: _, signature: _ } = self;
        auditor_id.drop_with(alloc);
    }
}

/// Trusted auditor identity binding an `auditor_id` to their Ed25519 public key.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct TrustedAuditor {
    pub auditor_id: String,
    pub pubkey: [u8; 32],
}

impl fmt::Debug for TrustedAuditor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrustedAuditor")
            .field("auditor_id", &self.auditor_id.as_str())
            .field("pubkey", &self.pubkey)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for TrustedAuditor {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { auditor_id, pubkey: _ } = self;
        auditor_id.drop_with(alloc);
    }
}

/// Exact reason an `unsafe` block failed audit verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnsafeAuditFailureKind {
    /// Block record lacks a non-empty `SAFETY:` rationale.
    MissingSafetyReason,
    /// No approval entry matched this block's exact `def_hash` (e.g. unreviewed or body edited).
    MissingApproval,
    /// A matching approval existed, but its `auditor_pubkey` is not in `trusted_auditors`.
    UntrustedAuditor { auditor_pubkey: [u8; 32] },
    /// A matching approval used a trusted public key with a mismatched `auditor_id`.
    AuditorIdMismatch { auditor_pubkey: [u8; 32] },
    /// A matching trusted auditor approval failed strict Ed25519 verification.
    InvalidSignature(Refused),
}

/// Detailed failure record for one unapproved or invalidly signed `unsafe` block.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct UnsafeAuditFailure {
    pub def_hash: [u8; 32],
    pub crate_name: String,
    pub fn_path: String,
    pub kind: UnsafeAuditFailureKind,
}

impl fmt::Debug for UnsafeAuditFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnsafeAuditFailure")
            .field("def_hash", &self.def_hash)
            .field("crate_name", &self.crate_name.as_str())
            .field("fn_path", &self.fn_path.as_str())
            .field("kind", &self.kind)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for UnsafeAuditFailure {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { def_hash: _, crate_name, fn_path, kind: _ } = self;
        crate_name.drop_with(alloc);
        fn_path.drop_with(alloc);
    }
}

/// Sealed proof token minted exclusively by [`verify_unsafe_audit_trail`] when every `unsafe`
/// block has a valid, trusted, content-hash-pinned Ed25519 approval.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnsafeAuditProof {
    proof_digest: [u8; 32],
    verified_blocks: u32,
    _sealed: (),
}

impl UnsafeAuditProof {
    /// Deterministic BLAKE3 digest committing to every verified `unsafe` block and its approval.
    #[inline]
    #[must_use]
    pub const fn proof_digest(&self) -> [u8; 32] {
        self.proof_digest
    }

    /// Number of `unsafe` blocks verified.
    #[inline]
    #[must_use]
    pub const fn verified_blocks(&self) -> u32 {
        self.verified_blocks
    }
}

/// Computes the deterministic content-addressed `def_hash` for an `unsafe` block from its
/// crate name, function path, and canonicalized body bytes.
///
/// Changing any single byte of `normalized_body` produces a completely different 32-byte digest.
#[must_use]
pub fn compute_unsafe_def_hash(
    crate_name: &str,
    fn_path: &str,
    normalized_body: &[u8],
) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(UNSAFE_DEF_HASH_DOMAIN);
    hasher.update(&u32::try_from(crate_name.len()).expect("crate_name fits u32").to_le_bytes());
    hasher.update(crate_name.as_bytes());
    hasher.update(&u32::try_from(fn_path.len()).expect("fn_path fits u32").to_le_bytes());
    hasher.update(fn_path.as_bytes());
    hasher.update(
        &u32::try_from(normalized_body.len()).expect("body fits u32").to_le_bytes(),
    );
    hasher.update(normalized_body);
    hasher.finalize()
}

/// Signs an `unsafe` block audit approval over
/// `"blaze-unsafe-audit-v1" || def_hash || auditor_id`.
#[must_use]
pub fn sign_unsafe_approval(
    def_hash: [u8; 32],
    auditor_id: &str,
    signing_key: &Ed25519SigningKey,
) -> SignedUnsafeApproval
using alloc: Alloc<'_>
{
    let signature = signing_key.sign_parts(&[
        UNSAFE_AUDIT_DOMAIN,
        &def_hash,
        auditor_id.as_bytes(),
    ]);
    SignedUnsafeApproval {
        def_hash,
        auditor_id: String::from_str(auditor_id),
        auditor_pubkey: *signing_key.public_key(),
        signature,
    }
}

fn find_trusted_auditor<'a>(
    trusted_auditors: &'a [TrustedAuditor],
    pubkey: &[u8; 32],
) -> Option<&'a TrustedAuditor> {
    trusted_auditors.iter().find(|t| ct_eq_32(&t.pubkey, pubkey))
}

/// Verifies that every `UnsafeBlockRecord` in `blocks` has a non-empty `reason` and at least one
/// valid Ed25519 [`SignedUnsafeApproval`] matching its exact `def_hash` from a trusted auditor in
/// `trusted_auditors`.
///
/// Rejects any unapproved block, modified `def_hash`, untrusted signing key, mismatched auditor
/// identity, or invalid Ed25519 signature.
pub fn verify_unsafe_audit_trail(
    blocks: &[UnsafeBlockRecord],
    approvals: &[SignedUnsafeApproval],
    trusted_auditors: &[TrustedAuditor],
) -> Result<UnsafeAuditProof, Vec<UnsafeAuditFailure>>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let mut failures = LinearGuard::new(Vec::<UnsafeAuditFailure>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });
    let mut approved_pubkeys = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));

    for block in blocks {
        if block.reason.as_str().trim().is_empty() {
            failures.push(UnsafeAuditFailure {
                def_hash: block.def_hash,
                crate_name: String::from_str(block.crate_name.as_str()),
                fn_path: String::from_str(block.fn_path.as_str()),
                kind: UnsafeAuditFailureKind::MissingSafetyReason,
            });
            approved_pubkeys.push([0u8; 32]);
            continue;
        }

        let mut verified_by: Option<[u8; 32]> = None;
        let mut best_failure: Option<UnsafeAuditFailureKind> = None;

        for approval in approvals {
            if !ct_eq_32(&approval.def_hash, &block.def_hash) {
                continue;
            }
            let Some(trusted) = find_trusted_auditor(trusted_auditors, &approval.auditor_pubkey) else {
                if best_failure.is_none() {
                    best_failure = Some(UnsafeAuditFailureKind::UntrustedAuditor {
                        auditor_pubkey: approval.auditor_pubkey,
                    });
                }
                continue;
            };
            if trusted.auditor_id.as_str() != approval.auditor_id.as_str() {
                best_failure = Some(UnsafeAuditFailureKind::AuditorIdMismatch {
                    auditor_pubkey: approval.auditor_pubkey,
                });
                continue;
            }
            let vk = match VerifyingKey::decode(&approval.auditor_pubkey) {
                Ok(vk) => vk,
                Err(refused) => {
                    best_failure = Some(UnsafeAuditFailureKind::InvalidSignature(refused));
                    continue;
                }
            };
            match vk.verify_parts(
                &[UNSAFE_AUDIT_DOMAIN, &approval.def_hash, approval.auditor_id.as_bytes()],
                &approval.signature,
            ) {
                Ok(()) => {
                    verified_by = Some(approval.auditor_pubkey);
                    break;
                }
                Err(refused) => {
                    best_failure = Some(UnsafeAuditFailureKind::InvalidSignature(refused));
                }
            }
        }

        match verified_by {
            Some(pk) => approved_pubkeys.push(pk),
            None => {
                let kind = best_failure.unwrap_or(UnsafeAuditFailureKind::MissingApproval);
                failures.push(UnsafeAuditFailure {
                    def_hash: block.def_hash,
                    crate_name: String::from_str(block.crate_name.as_str()),
                    fn_path: String::from_str(block.fn_path.as_str()),
                    kind,
                });
                approved_pubkeys.push([0u8; 32]);
            }
        }
    }

    if !failures.is_empty() {
        return Err(LinearGuard::dismiss(failures));
    }

    // Compute canonical order-independent BLAKE3 proof digest.
    let mut order = LinearGuard::new(Vec::<usize>::new(), |v| v.drop_with(cap));
    for i in 0..blocks.len() {
        order.push(i);
    }
    order.as_mut_slice().sort_by(|&a, &b| {
        blocks[a]
            .crate_name
            .as_str()
            .cmp(blocks[b].crate_name.as_str())
            .then_with(|| blocks[a].fn_path.as_str().cmp(blocks[b].fn_path.as_str()))
            .then_with(|| blocks[a].def_hash.cmp(&blocks[b].def_hash))
    });

    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(UNSAFE_PROOF_DOMAIN);
    hasher.update(&u32::try_from(blocks.len()).expect("block count fits u32").to_le_bytes());
    for &idx in order.as_slice() {
        let b = &blocks[idx];
        hasher.update(&b.def_hash);
        hasher.update(&u32::try_from(b.crate_name.len()).expect("len fits u32").to_le_bytes());
        hasher.update(b.crate_name.as_bytes());
        hasher.update(&u32::try_from(b.fn_path.len()).expect("len fits u32").to_le_bytes());
        hasher.update(b.fn_path.as_bytes());
        hasher.update(&approved_pubkeys.as_slice()[idx]);
    }

    Ok(UnsafeAuditProof {
        proof_digest: hasher.finalize(),
        verified_blocks: u32::try_from(blocks.len()).expect("block count fits u32"),
        _sealed: (),
    })
}
