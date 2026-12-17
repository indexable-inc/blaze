//! Linear unforgeable authorization proofs (`AuthProof<Role>`) and single-use cryptographic
//! nonces (`FreshNonce<N>`).
//!
//! # Compile-Time Guarantees
//!
//! 1. **Unforgeable linear authorization (`AuthProof<R>`):**
//!    - Deliberately NOT `Copy` and NOT `Clone`, with private fields.
//!    - Can ONLY be minted by [`AuthGate::verify_and_mint`] after verifying a constant-time keyed
//!      BLAKE3 MAC, explicit tick-clock expiry (zero ambient clock), revocation table, and
//!      minimum [`Role`] privilege level.
//!    - Destructive operations such as [`delete_org`] take `AuthProof<Admin>` **by value**
//!      (consuming the proof on use), so neither forgotten auth checks nor accidental proof reuse
//!      can compile.
//! 2. **Single-use cryptographic nonces (`FreshNonce<N>`):**
//!    - Deliberately NOT `Copy`, NOT `Clone`, NOT `Default`, with private fields.
//!    - Can ONLY be minted by a bounded monotonic [`NonceGenerator<N>`] (strict counter cap
//!      preventing wraparound/GCM nonce-limit exhaustion).
//!    - [`seal_once`] consumes `FreshNonce<12>` **by value** and seals in place with `blaze-pqc`'s
//!      [`CascadedAead`] (`ChaCha20-Poly1305` inside bitsliced `AES-256-GCM`). Passing the same
//!      `FreshNonce<12>` to a second [`seal_once`] call is a compile-time Rust move error!

use core::fmt;
use core::marker::PhantomData;

use blaze_blake3::Hasher as Blake3Hasher;
use blaze_pqc::aes_gcm::{AES_GCM_NONCE_LEN, AesGcmAuthError, CASCADED_TAG_LEN, CascadedAead};
use blaze_pqc::ct::{Choice, ct_eq_bytes, zeroize_bytes};

use crate::tenant::TenantId;

const AUTH_MAC_DOMAIN: &[u8] = b"blaze-ifc-auth-v1\0";
const NONCE_DERIVE_DOMAIN: &[u8] = b"blaze-ifc-nonce-v1\0";

/// Non-zero domain newtype identifying an authenticated principal/subject.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SubjectId(u64);

impl SubjectId {
    /// Construct a validated non-zero [`SubjectId`].
    pub const fn new(raw: u64) -> Result<Self, AuthError> {
        if raw == 0 {
            return Err(AuthError::InvalidSubjectId);
        }
        Ok(Self(raw))
    }

    /// Raw numeric identifier.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Non-zero domain newtype identifying an organization target.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct OrgId(u64);

impl OrgId {
    /// Construct a validated non-zero [`OrgId`].
    pub const fn new(raw: u64) -> Result<Self, AuthError> {
        if raw == 0 {
            return Err(AuthError::InvalidOrgId);
        }
        Ok(Self(raw))
    }

    /// Raw numeric identifier.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Closed hierarchy of authorization roles for wire credentials and runtime role checks.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum RoleLevel {
    Viewer = 1,
    Editor = 2,
    Admin = 3,
    SuperAdmin = 4,
}

impl RoleLevel {
    /// Canonical byte tag used in MAC domain framing.
    #[inline]
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        match self {
            RoleLevel::Viewer => 1,
            RoleLevel::Editor => 2,
            RoleLevel::Admin => 3,
            RoleLevel::SuperAdmin => 4,
        }
    }

    /// Human-readable role name.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            RoleLevel::Viewer => "Viewer",
            RoleLevel::Editor => "Editor",
            RoleLevel::Admin => "Admin",
            RoleLevel::SuperAdmin => "SuperAdmin",
        }
    }
}

mod sealed {
    pub trait Sealed {}
}

/// Sealed type-level authorization role marker.
pub trait Role: sealed::Sealed {
    /// Privilege level required to mint `AuthProof<Self>`.
    const LEVEL: RoleLevel;
}

/// Read-only viewer role.
pub struct Viewer;
impl sealed::Sealed for Viewer {}
impl Role for Viewer {
    const LEVEL: RoleLevel = RoleLevel::Viewer;
}

/// Read-write editor role.
pub struct Editor;
impl sealed::Sealed for Editor {}
impl Role for Editor {
    const LEVEL: RoleLevel = RoleLevel::Editor;
}

/// Organization administrator role required by [`delete_org`].
pub struct Admin;
impl sealed::Sealed for Admin {}
impl Role for Admin {
    const LEVEL: RoleLevel = RoleLevel::Admin;
}

/// Platform super-administrator role.
pub struct SuperAdmin;
impl sealed::Sealed for SuperAdmin {}
impl Role for SuperAdmin {
    const LEVEL: RoleLevel = RoleLevel::SuperAdmin;
}

/// Typed authorization errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AuthError {
    /// Subject ID `0` is invalid.
    InvalidSubjectId,
    /// Organization ID `0` is invalid.
    InvalidOrgId,
    /// Credential cryptographic MAC failed constant-time verification.
    InvalidSignature,
    /// Tick outside the credential or minted proof's validity window.
    TokenExpired { now_tick: u64, expires_at_tick: u64 },
    /// Subject has been explicitly revoked by the gate.
    RevokedSubject { subject_id: SubjectId },
    /// Credential's granted role is strictly weaker than the requested role proof.
    InsufficientRole { required: RoleLevel, granted: RoleLevel },
    /// Credential's tenant did not match the expected tenant boundary.
    TenantMismatch { expected: TenantId, actual: TenantId },
    /// Revocation table capacity reached.
    RevocationTableFull { capacity: usize },
}

impl fmt::Display for AuthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            AuthError::InvalidSubjectId => {
                f.write_str("blaze-ifc::auth: subject id 0 is invalid")
            }
            AuthError::InvalidOrgId => f.write_str("blaze-ifc::auth: org id 0 is invalid"),
            AuthError::InvalidSignature => {
                f.write_str("blaze-ifc::auth: credential MAC verification failed")
            }
            AuthError::TokenExpired { now_tick, expires_at_tick } => write!(
                f,
                "blaze-ifc::auth: outside validity window (now_tick={now_tick}, expires_at_tick={expires_at_tick})"
            ),
            AuthError::RevokedSubject { subject_id } => {
                write!(f, "blaze-ifc::auth: subject {} is revoked", subject_id.as_u64())
            }
            AuthError::InsufficientRole { required, granted } => write!(
                f,
                "blaze-ifc::auth: insufficient role (required {}, granted {})",
                required.as_str(),
                granted.as_str()
            ),
            AuthError::TenantMismatch { expected, actual } => write!(
                f,
                "blaze-ifc::auth: tenant mismatch (expected {}, got {})",
                expected.as_u64(),
                actual.as_u64()
            ),
            AuthError::RevocationTableFull { capacity } => {
                write!(f, "blaze-ifc::auth: revocation table full (capacity {capacity})")
            }
        }
    }
}

impl core::error::Error for AuthError {}

/// Signed wire credential presented to [`AuthGate::verify_and_mint`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AuthCredential {
    /// Subject authenticated by this credential.
    pub subject_id: SubjectId,
    /// Tenant scope authorized by this credential.
    pub tenant_id: TenantId,
    /// Granted role level bound into the MAC.
    pub granted_role: RoleLevel,
    /// Tick at which the credential was issued.
    pub issued_at_tick: u64,
    /// Last valid tick (inclusive) for this credential.
    pub expires_at_tick: u64,
    /// 32-byte keyed BLAKE3 authentication tag.
    pub mac: [u8; 32],
}

impl fmt::Debug for AuthCredential {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The complete signed credential is sufficient to request another proof.
        f.debug_struct("AuthCredential")
            .field("subject_id", &self.subject_id)
            .field("tenant_id", &self.tenant_id)
            .field("granted_role", &self.granted_role)
            .field("issued_at_tick", &self.issued_at_tick)
            .field("expires_at_tick", &self.expires_at_tick)
            .finish_non_exhaustive()
    }
}

/// Linear, non-`Copy`, non-`Clone` authorization proof for role `R`.
///
/// Can ONLY be minted by [`AuthGate::verify_and_mint`] and is consumed by value by privileged
/// operations such as [`delete_org`].
#[must_use = "AuthProof<R> is a linear authorization proof that must be consumed"]
#[blaze::linear]
pub struct AuthProof<R: Role> {
    subject_id: SubjectId,
    tenant_id: TenantId,
    issued_at_tick: u64,
    verified_at_tick: u64,
    expires_at_tick: u64,
    _role: PhantomData<fn() -> R>,
}

impl<R: Role> AuthProof<R> {
    /// Subject authenticated by this proof.
    #[inline]
    #[must_use]
    pub const fn subject_id(&self) -> SubjectId {
        self.subject_id
    }

    /// Tenant authorized by this proof.
    #[inline]
    #[must_use]
    pub const fn tenant_id(&self) -> TenantId {
        self.tenant_id
    }

    /// Tick at which this proof was issued.
    #[inline]
    #[must_use]
    pub const fn issued_at_tick(&self) -> u64 {
        self.issued_at_tick
    }

    /// Expiry tick (inclusive) of this proof.
    #[inline]
    #[must_use]
    pub const fn expires_at_tick(&self) -> u64 {
        self.expires_at_tick
    }
}

impl AuthProof<SuperAdmin> {
    /// Monotonically attenuate a `SuperAdmin` proof down to `Admin` (consumes `self`).
    #[inline]
    #[blaze::consumes]
    pub fn attenuate_to_admin(self) -> AuthProof<Admin> {
        AuthProof {
            subject_id: self.subject_id,
            tenant_id: self.tenant_id,
            issued_at_tick: self.issued_at_tick,
            verified_at_tick: self.verified_at_tick,
            expires_at_tick: self.expires_at_tick,
            _role: PhantomData,
        }
    }
}

impl AuthProof<Admin> {
    /// Monotonically attenuate an `Admin` proof down to `Editor` (consumes `self`).
    #[inline]
    #[blaze::consumes]
    pub fn attenuate_to_editor(self) -> AuthProof<Editor> {
        AuthProof {
            subject_id: self.subject_id,
            tenant_id: self.tenant_id,
            issued_at_tick: self.issued_at_tick,
            verified_at_tick: self.verified_at_tick,
            expires_at_tick: self.expires_at_tick,
            _role: PhantomData,
        }
    }

    /// Monotonically attenuate an `Admin` proof down to `Viewer` (consumes `self`).
    #[inline]
    #[blaze::consumes]
    pub fn attenuate_to_viewer(self) -> AuthProof<Viewer> {
        AuthProof {
            subject_id: self.subject_id,
            tenant_id: self.tenant_id,
            issued_at_tick: self.issued_at_tick,
            verified_at_tick: self.verified_at_tick,
            expires_at_tick: self.expires_at_tick,
            _role: PhantomData,
        }
    }
}

impl<R: Role> fmt::Debug for AuthProof<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "AuthProof<{}>(subject={}, tenant={})",
            R::LEVEL.as_str(),
            self.subject_id.as_u64(),
            self.tenant_id.as_u64()
        )
    }
}

/// Cryptographic authentication gate — the sole authority capable of issuing and verifying
/// [`AuthCredential`]s and minting [`AuthProof<R>`].
pub struct AuthGate<const MAX_REVOKED: usize = 32> {
    signing_key: [u8; 32],
    revoked: [u64; MAX_REVOKED],
    revoked_len: usize,
}

impl<const MAX_REVOKED: usize> AuthGate<MAX_REVOKED> {
    /// Construct an [`AuthGate`] with an explicit 256-bit signing key (zero ambient RNG/env).
    #[must_use]
    pub const fn new(signing_key: [u8; 32]) -> Self {
        Self {
            signing_key,
            revoked: [0u64; MAX_REVOKED],
            revoked_len: 0,
        }
    }

    fn compute_mac(
        &self,
        subject_id: SubjectId,
        tenant_id: TenantId,
        granted_role: RoleLevel,
        issued_at_tick: u64,
        expires_at_tick: u64,
    ) -> [u8; 32] {
        let mut h = Blake3Hasher::new_keyed(&self.signing_key);
        h.update(AUTH_MAC_DOMAIN);
        h.update(&subject_id.as_u64().to_le_bytes());
        h.update(&tenant_id.as_u64().to_le_bytes());
        h.update(&[granted_role.as_u8()]);
        h.update(&issued_at_tick.to_le_bytes());
        h.update(&expires_at_tick.to_le_bytes());
        h.finalize()
    }

    /// Issue a signed [`AuthCredential`] bound to `(subject_id, tenant_id, granted_role, ticks)`.
    #[must_use]
    pub fn issue_credential(
        &self,
        subject_id: SubjectId,
        tenant_id: TenantId,
        granted_role: RoleLevel,
        issued_at_tick: u64,
        expires_at_tick: u64,
    ) -> AuthCredential {
        let mac = self.compute_mac(
            subject_id,
            tenant_id,
            granted_role,
            issued_at_tick,
            expires_at_tick,
        );
        AuthCredential {
            subject_id,
            tenant_id,
            granted_role,
            issued_at_tick,
            expires_at_tick,
            mac,
        }
    }

    /// Revoke `subject_id` so subsequent [`Self::verify_and_mint`] calls refuse it loudly.
    pub fn revoke_subject(&mut self, subject_id: SubjectId) -> Result<(), AuthError> {
        let raw = subject_id.as_u64();
        for &existing in self.revoked.iter().take(self.revoked_len) {
            if existing == raw {
                return Ok(());
            }
        }
        let Some(slot) = self.revoked.get_mut(self.revoked_len) else {
            return Err(AuthError::RevocationTableFull { capacity: MAX_REVOKED });
        };
        *slot = raw;
        // The slot lookup proves revoked_len < MAX_REVOKED.
        self.revoked_len += 1;
        Ok(())
    }

    /// Check the MAC, tenant, time window, full revocation table and role before
    /// disclosing the first failed check or minting a linear [`AuthProof<R>`].
    pub fn verify_and_mint<R: Role>(
        &self,
        cred: &AuthCredential,
        expected_tenant: TenantId,
        now_tick: u64,
    ) -> Result<AuthProof<R>, AuthError> {
        let mut expected_mac = self.compute_mac(
            cred.subject_id,
            cred.tenant_id,
            cred.granted_role,
            cred.issued_at_tick,
            cred.expires_at_tick,
        );
        let mac_ok = ct_eq_bytes(&expected_mac, &cred.mac);
        zeroize_bytes(&mut expected_mac);
        let tenant_ok = Choice::from_u64_eq(cred.tenant_id.as_u64(), expected_tenant.as_u64());
        let outside_window = Choice::from_u64_gt(now_tick, cred.expires_at_tick)
            .or(Choice::from_u64_lt(now_tick, cred.issued_at_tick));
        let mut is_revoked = Choice::FALSE;
        let subject_raw = cred.subject_id.as_u64();
        for &revoked_raw in self.revoked.iter() {
            is_revoked = is_revoked.or(Choice::from_u64_eq(revoked_raw, subject_raw));
        }
        let insufficient_role = Choice::from_u8_lt(cred.granted_role.as_u8(), R::LEVEL.as_u8());

        // The error variant is public. Preserve signature-first error priority.
        if !mac_ok.declassify_bool() {
            return Err(AuthError::InvalidSignature);
        }

        if !tenant_ok.declassify_bool() {
            return Err(AuthError::TenantMismatch {
                expected: expected_tenant,
                actual: cred.tenant_id,
            });
        }

        if outside_window.declassify_bool() {
            return Err(AuthError::TokenExpired {
                now_tick,
                expires_at_tick: cred.expires_at_tick,
            });
        }

        if is_revoked.declassify_bool() {
            return Err(AuthError::RevokedSubject { subject_id: cred.subject_id });
        }

        if insufficient_role.declassify_bool() {
            return Err(AuthError::InsufficientRole {
                required: R::LEVEL,
                granted: cred.granted_role,
            });
        }

        Ok(AuthProof {
            subject_id: cred.subject_id,
            tenant_id: cred.tenant_id,
            issued_at_tick: cred.issued_at_tick,
            verified_at_tick: now_tick,
            expires_at_tick: cred.expires_at_tick,
            _role: PhantomData,
        })
    }
}

impl<const MAX_REVOKED: usize> Drop for AuthGate<MAX_REVOKED> {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.signing_key);
    }
}

/// Receipt proving an organization deletion occurred with a consumed [`AuthProof<Admin>`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use = "OrgDeletionReceipt records an authorized destructive action"]
pub struct OrgDeletionReceipt {
    /// Deleted organization ID.
    pub org_id: OrgId,
    /// Admin subject whose consumed proof authorized the deletion.
    pub authorized_by: SubjectId,
    /// Tenant scope under which deletion occurred.
    pub tenant_id: TenantId,
    /// Tick at which deletion executed.
    pub deleted_at_tick: u64,
}

/// Privileged organization deletion — requires and **consumes** an unforgeable [`AuthProof<Admin>`]
/// by value!
///
/// Calling `delete_org` without an [`AuthProof<Admin>`], with an `AuthProof<Viewer>`, or twice
/// with the same `AuthProof<Admin>` is rejected at compile time.
pub fn delete_org(
    #[blaze::consumes] proof: AuthProof<Admin>,
    org_id: OrgId,
    now_tick: u64,
) -> Result<OrgDeletionReceipt, AuthError> {
    // A valid credential may predate the proof. Reject backdated receipts.
    if now_tick > proof.expires_at_tick || now_tick < proof.verified_at_tick {
        return Err(AuthError::TokenExpired {
            now_tick,
            expires_at_tick: proof.expires_at_tick,
        });
    }
    Ok(OrgDeletionReceipt {
        org_id,
        authorized_by: proof.subject_id,
        tenant_id: proof.tenant_id,
        deleted_at_tick: now_tick,
    })
}

// ---------------------------------------------------------------------------
// Single-Use Linear Cryptographic Nonces (`FreshNonce<N>` & `seal_once`)
// ---------------------------------------------------------------------------

/// Errors raised by [`NonceGenerator`] or [`open_sealed`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NonceError {
    /// Nonce generator reached its configured maximum count; key rotation is mandatory.
    CounterExhausted { limit: u64 },
    /// Generator configured with invalid `max_nonces == 0` or unsupported nonce length `< 8`.
    InvalidConfiguration { reason: &'static str },
    /// AEAD authentication failed during [`open_sealed`].
    AuthFailed(AesGcmAuthError),
}

impl fmt::Display for NonceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            NonceError::CounterExhausted { limit } => write!(
                f,
                "blaze-ifc::nonce: monotonic counter exhausted at limit {limit}; rotate AEAD key"
            ),
            NonceError::InvalidConfiguration { reason } => {
                write!(f, "blaze-ifc::nonce: invalid configuration: {reason}")
            }
            NonceError::AuthFailed(_) => {
                f.write_str("blaze-ifc::nonce: AEAD authentication failed")
            }
        }
    }
}

impl core::error::Error for NonceError {}

/// Single-use, non-`Copy`, non-`Clone` cryptographic nonce minted ONLY by [`NonceGenerator<N>`].
///
/// Consumed by value in [`seal_once`], making cryptographic nonce reuse a compile-time error.
#[must_use = "FreshNonce<N> must be consumed by a single sealing operation"]
#[blaze::linear]
pub struct FreshNonce<const N: usize> {
    bytes: [u8; N],
    sequence: u64,
}

impl<const N: usize> FreshNonce<N> {
    /// Monotonic sequence index assigned by the originating [`NonceGenerator`].
    #[inline]
    #[must_use]
    pub const fn sequence(&self) -> u64 {
        self.sequence
    }

    #[inline]
    #[blaze::consumes]
    fn consume_bytes(mut self) -> [u8; N] {
        let out = self.bytes;
        zeroize_bytes(&mut self.bytes);
        out
    }
}

impl<const N: usize> Drop for FreshNonce<N> {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

impl<const N: usize> fmt::Debug for FreshNonce<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FreshNonce<{N}>(seq={})", self.sequence)
    }
}

/// Deterministic, bounded monotonic nonce mint (zero ambient RNG).
///
/// Derives a static per-key IV mask via keyed BLAKE3 over `(salt, key_id)` and XORs each
/// strictly increasing 64-bit counter value into the final 8 bytes (RFC 8446 §5.3 construction),
/// guaranteeing injectivity within this generator. Use one generator per AEAD key and
/// rotate the key before restarting the counter.
pub struct NonceGenerator<const N: usize> {
    iv_mask: [u8; N],
    next_counter: u64,
    max_nonces: u64,
}

impl<const N: usize> NonceGenerator<N> {
    /// Create a bounded [`NonceGenerator`] from explicit `(key_id, salt, max_nonces)`.
    pub fn new(key_id: u32, salt: [u8; 32], max_nonces: u64) -> Result<Self, NonceError> {
        if N < 8 {
            return Err(NonceError::InvalidConfiguration {
                reason: "nonce length N must be at least 8 bytes for injective 64-bit counter",
            });
        }
        if max_nonces == 0 {
            return Err(NonceError::InvalidConfiguration {
                reason: "max_nonces must be non-zero",
            });
        }
        let mut h = Blake3Hasher::new_keyed(&salt);
        h.update(NONCE_DERIVE_DOMAIN);
        let nonce_len = u64::try_from(N).map_err(|_| NonceError::InvalidConfiguration {
            reason: "nonce length does not fit the derivation domain",
        })?;
        h.update(&nonce_len.to_le_bytes());
        h.update(&key_id.to_le_bytes());
        let mut iv_mask = [0u8; N];
        h.finalize_xof().fill(&mut iv_mask);
        Ok(Self {
            iv_mask,
            next_counter: 0,
            max_nonces,
        })
    }

    /// Number of nonces minted so far.
    #[inline]
    #[must_use]
    pub const fn minted_count(&self) -> u64 {
        self.next_counter
    }

    /// Mint the next strictly unique linear [`FreshNonce<N>`], failing loudly once `max_nonces`
    /// is exhausted.
    pub fn next_nonce(&mut self) -> Result<FreshNonce<N>, NonceError> {
        if self.next_counter >= self.max_nonces {
            return Err(NonceError::CounterExhausted { limit: self.max_nonces });
        }
        let seq = self.next_counter;
        let mut bytes = self.iv_mask;
        // Construction proves N >= 8. Write the low byte last in wire order.
        for (slot, cb) in bytes.iter_mut().rev().zip(seq.to_le_bytes()) {
            *slot ^= cb;
        }
        // seq < max_nonces, so this cannot wrap.
        self.next_counter += 1;
        Ok(FreshNonce { bytes, sequence: seq })
    }
}

impl<const N: usize> Drop for NonceGenerator<N> {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.iv_mask);
    }
}

/// Wire metadata returned by [`seal_once`] after consuming a [`FreshNonce<12>`].
///
/// The exposed `nonce_wire` bytes are strictly inert wire data and cannot be converted back into
/// a [`FreshNonce<12>`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use = "SealedPacket carries the AEAD authentication tag and wire nonce"]
pub struct SealedPacket {
    nonce_wire: [u8; AES_GCM_NONCE_LEN],
    tag: [u8; CASCADED_TAG_LEN],
    sequence: u64,
}

impl SealedPacket {
    /// 96-bit wire nonce to transmit alongside ciphertext.
    #[inline]
    #[must_use]
    pub const fn nonce_wire(&self) -> [u8; AES_GCM_NONCE_LEN] {
        self.nonce_wire
    }

    /// 256-bit combined [`CascadedAead`] tag (`ChaCha20-Poly1305` || `AES-256-GCM`).
    #[inline]
    #[must_use]
    pub const fn tag(&self) -> [u8; CASCADED_TAG_LEN] {
        self.tag
    }

    /// Sequence number of the consumed [`FreshNonce<12>`].
    #[inline]
    #[must_use]
    pub const fn sequence(&self) -> u64 {
        self.sequence
    }
}

/// Seal `buf` in place under `aead` (`CascadedAead`), **consuming `nonce: FreshNonce<12>` by
/// value** so nonce reuse is a compile-time error!
///
/// # Errors
/// The cascaded cipher rejects payloads over 2^36 − 32 bytes or AAD over
/// 2^36 − 48 bytes before encryption. The nonce is consumed even on error.
pub fn seal_once(
    aead: &CascadedAead,
    nonce: FreshNonce<AES_GCM_NONCE_LEN>,
    aad: &[u8],
    buf: &mut [u8],
) -> Result<SealedPacket, AesGcmAuthError> {
    let sequence = nonce.sequence();
    let nonce_wire = nonce.consume_bytes();
    let tag = aead.try_seal_in_place(nonce_wire, aad, buf)?;
    Ok(SealedPacket { nonce_wire, tag, sequence })
}

/// Authenticate and decrypt `buf` in place using the [`SealedPacket`] metadata from [`seal_once`].
pub fn open_sealed(
    aead: &CascadedAead,
    packet: &SealedPacket,
    aad: &[u8],
    buf: &mut [u8],
) -> Result<(), NonceError> {
    aead.open_in_place(packet.nonce_wire, aad, buf, &packet.tag)
        .map_err(NonceError::AuthFailed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lower_roles_cannot_mint_higher_proofs_or_change_the_signed_role() {
        let tenant = TenantId::new(7).expect("tenant");
        let subject = SubjectId::new(42).expect("subject");
        let gate = AuthGate::<0>::new([0x5A; 32]);
        for role in [RoleLevel::Viewer, RoleLevel::Editor, RoleLevel::Admin] {
            let mut cred = gate.issue_credential(subject, tenant, role, 0, u64::MAX);
            assert!(matches!(
                gate.verify_and_mint::<SuperAdmin>(&cred, tenant, u64::MAX),
                Err(AuthError::InsufficientRole { required: RoleLevel::SuperAdmin, granted })
                    if granted == role
            ));
            cred.granted_role = RoleLevel::SuperAdmin;
            assert!(matches!(
                gate.verify_and_mint::<SuperAdmin>(&cred, tenant, 0),
                Err(AuthError::InvalidSignature)
            ));
        }
    }

    #[test]
    fn auth_gate_enforces_mac_expiry_revocation_and_role_before_delete_org() {
        let tenant = TenantId::new(7).expect("tenant");
        let other_tenant = TenantId::new(8).expect("other tenant");
        let subject = SubjectId::new(42).expect("subject");
        let org = OrgId::new(9001).expect("org");

        let mut gate = AuthGate::<8>::new([0x5Au8; 32]);
        let admin_cred = gate.issue_credential(subject, tenant, RoleLevel::Admin, 100, 200);
        let viewer_cred = gate.issue_credential(subject, tenant, RoleLevel::Viewer, 100, 200);

        // 1. Viewer cannot mint AuthProof<Admin>.
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&viewer_cred, tenant, 150),
            Err(AuthError::InsufficientRole {
                required: RoleLevel::Admin,
                granted: RoleLevel::Viewer,
            })
        ));

        // 2. Forged MAC rejected.
        let mut forged = admin_cred;
        forged.mac[0] ^= 0xFF;
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&forged, tenant, 150),
            Err(AuthError::InvalidSignature)
        ));

        // 3. Wrong tenant rejected.
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&admin_cred, other_tenant, 150),
            Err(AuthError::TenantMismatch { .. })
        ));

        // 4. Both endpoints are inclusive, and a bad signature takes priority.
        for tick in [100, 200] {
            let proof = gate.verify_and_mint::<Admin>(&admin_cred, tenant, tick).expect("endpoint");
            let receipt = delete_org(proof, org, tick).expect("endpoint deletion");
            assert_eq!(receipt.deleted_at_tick, tick);
        }
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&admin_cred, tenant, 99),
            Err(AuthError::TokenExpired { now_tick: 99, expires_at_tick: 200 })
        ));
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&forged, other_tenant, 201),
            Err(AuthError::InvalidSignature)
        ));
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&admin_cred, tenant, 201),
            Err(AuthError::TokenExpired { now_tick: 201, expires_at_tick: 200 })
        ));

        // 5. Valid Admin credential mints linear AuthProof<Admin>, consumed by value in delete_org.
        let proof: AuthProof<Admin> = gate
            .verify_and_mint::<Admin>(&admin_cred, tenant, 150)
            .expect("admin proof minted");
        let receipt = delete_org(proof, org, 150).expect("delete_org consumes proof");
        assert_eq!(receipt.org_id, org);
        assert_eq!(receipt.authorized_by, subject);
        assert_eq!(receipt.tenant_id, tenant);
        // Note: calling `delete_org(proof, org, 150)` again fails to compile (E0382: moved value).

        // 6. SuperAdmin attenuates monotonically down to Admin and executes delete_org.
        let super_cred =
            gate.issue_credential(subject, tenant, RoleLevel::SuperAdmin, 100, 200);
        let super_proof = gate
            .verify_and_mint::<SuperAdmin>(&super_cred, tenant, 150)
            .expect("super admin proof");
        let attenuated_admin = super_proof.attenuate_to_admin();
        let receipt2 = delete_org(attenuated_admin, org, 150).expect("attenuated delete_org");
        assert_eq!(receipt2.org_id, org);

        // 7. Revoked subject refused loudly.
        gate.revoke_subject(subject).expect("revoke");
        assert!(matches!(
            gate.verify_and_mint::<Admin>(&admin_cred, tenant, 150),
            Err(AuthError::RevokedSubject { subject_id }) if subject_id == subject
        ));
    }

    #[test]
    fn fresh_nonce_is_unique_single_use_and_seals_round_trip() {
        let aead = CascadedAead::new([0x33u8; 32]);
        let mut nonce_gen = NonceGenerator::<12>::new(1, [0x77u8; 32], 2).expect("generator");

        let n0 = nonce_gen.next_nonce().expect("nonce 0");
        let n1 = nonce_gen.next_nonce().expect("nonce 1");
        assert_eq!(n0.sequence(), 0);
        assert_eq!(n1.sequence(), 1);
        // Exhausting configured cap fails loudly (forces key rotation).
        assert!(matches!(
            nonce_gen.next_nonce(),
            Err(NonceError::CounterExhausted { limit: 2 })
        ));

        let mut msg0 = *b"blaze-2040-secret-payload";
        let mut msg1 = *b"blaze-2040-secret-payload";
        let pkt0 = seal_once(&aead, n0, b"aad-0", &mut msg0).expect("seal packet 0");
        let pkt1 = seal_once(&aead, n1, b"aad-1", &mut msg1).expect("seal packet 1");
        // Note: `seal_once(&aead, n0, ...)` cannot compile because `FreshNonce` is non-Copy/non-Clone.

        assert_ne!(pkt0.nonce_wire(), pkt1.nonce_wire());
        assert_ne!(msg0, *b"blaze-2040-secret-payload");
        assert_ne!(msg0, msg1);

        // Tampered AAD fails authentication and wipes buffer.
        let mut tampered = msg0;
        assert!(matches!(
            open_sealed(&aead, &pkt0, b"wrong-aad", &mut tampered),
            Err(NonceError::AuthFailed(_))
        ));
        assert_eq!(tampered, [0u8; 25]);

        // Valid open recovers exact plaintext.
        open_sealed(&aead, &pkt0, b"aad-0", &mut msg0).expect("decrypt pkt0");
        open_sealed(&aead, &pkt1, b"aad-1", &mut msg1).expect("decrypt pkt1");
        assert_eq!(&msg0, b"blaze-2040-secret-payload");
        assert_eq!(&msg1, b"blaze-2040-secret-payload");
    }

    #[test]
    fn nonce_generator_domain_separates_nonce_length_n() {
        let mut gen12 = NonceGenerator::<12>::new(7, [0x42u8; 32], 4).expect("gen12");
        let mut gen16 = NonceGenerator::<16>::new(7, [0x42u8; 32], 4).expect("gen16");
        let n12 = gen12.next_nonce().expect("n12");
        let n16 = gen16.next_nonce().expect("n16");
        let bytes12 = n12.consume_bytes();
        let bytes16 = n16.consume_bytes();
        assert_ne!(bytes12.get(..4), bytes16.get(..4));
    }
}
