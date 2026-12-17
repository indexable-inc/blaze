//! `blaze-ifc`: 2040 Capability & Information-Flow Security Primitives for Blaze.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero third-party
//! dependencies, zero heap allocation, zero `as` casts, zero ambient state, and zero silent
//! fallbacks.
//!
//! # Security Pillars
//!
//! 1. [`compartment`]: RLBox-style typed native SFI compartment boundary over Lean-4-verified
//!    AArch64 `x26` base-relative slices ([`blaze_sfi_verify::VerifiedAarch64Blob`]). Values
//!    crossing IN must implement the sealed [`CompartmentPod`] trait (refusing host pointers,
//!    references, and `Secret<T>` at compile time); values crossing OUT arrive wrapped in
//!    [`Untrusted<T>`] and cannot touch any host sink or slice length without validation.
//! 2. [`taint`]: Compile-time information-flow taint tracking (`Untrusted<T>` -> typed validation
//!    gates -> `Sanitized<T, Sink>`). Sinks (`SqlSink`, `PathJailSink`, `HtmlSink`, `ShellArgSink`,
//!    `BoundedLenSink`) refuse `Untrusted<T>`, raw values, and cross-sink `Sanitized` types at
//!    compile time.
//! 3. [`tenant`]: Generativity-branded multi-tenant isolation (`TenantToken<'t>` &
//!    `TenantData<'t, T>`) using invariant lifetime brands (`PhantomData<fn(&'t ()) -> &'t ()>`)
//!    minted exclusively inside [`with_tenant_scope`], turning cross-tenant response writes into
//!    compile-time lifetime errors, paired with a tenant-enforced runtime store bridge.
//! 4. [`linear_proofs`]: Non-`Copy`, non-`Clone` unforgeable linear proof tokens:
//!    - `AuthProof<Role>` minted only by `AuthGate` after constant-time keyed MAC, expiry,
//!      revocation, and role-level verification, consumed by value in privileged operations such as
//!      [`delete_org`].
//!    - `FreshNonce<N>` minted only by a bounded monotonic [`NonceGenerator`] and consumed by value
//!      in [`seal_once`] over `blaze-pqc`'s [`blaze_pqc::aes_gcm::CascadedAead`], making nonce
//!      reuse a compile-time move error.
//! 5. [`pqc_policy`]: Non-downgradable post-quantum cryptographic suite policy
//!    ([`CryptoSuitePolicy::pqc_strict`], [`CryptoSuitePolicy::max_skeptic`]) enforcing hybrid
//!    post-quantum key exchange (`X25519MLKEM768` / `X-Wing`) and dual signing
//!    (`Ed25519 + ML-DSA` / `Ed25519 + SLH-DSA`), loudly refusing legacy downgrade suites with
//!    [`CryptoError::DowngradeRefused`].

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![deny(blaze::as_cast)]

pub mod compartment;
pub mod linear_proofs;
pub mod pqc_policy;
pub mod taint;
pub mod tenant;

pub use compartment::{
    CompartmentError, CompartmentMemory, CompartmentOffset, CompartmentPod, CompartmentSlice,
    CompartmentSlot, SfiCompartment,
};
pub use linear_proofs::{
    Admin, AuthCredential, AuthError, AuthGate, AuthProof, Editor, FreshNonce, NonceError,
    NonceGenerator, OrgDeletionReceipt, OrgId, Role, RoleLevel, SealedPacket, SubjectId,
    SuperAdmin, Viewer, delete_org, open_sealed, seal_once,
};
pub use pqc_policy::{
    AeadSuite, CryptoError, CryptoSuitePolicy, KeyExchangeSuite, NegotiatedSuite, OfferedSuite,
    PolicyDimension, SignatureSuite, perform_xwing_handshake,
};
pub use taint::{
    BoundedBuf, BoundedLenSink, HtmlSink, MAX_HTML_LEN, MAX_REL_PATH_LEN, MAX_SQL_PARAM_LEN,
    PathJailSink, RangeSink, Sanitized, ShellArgSink, SinkKind, SqlQueryBuilder, SqlSink,
    TaintError, TaintSource, Untrusted, slice_with_bounded_len,
};
pub use tenant::{
    TenantData, TenantError, TenantId, TenantResponseWriter, TenantStore, TenantToken,
    with_tenant_scope,
};

#[cfg(test)]
mod e2e_tests {
    use super::*;
    use blaze_pqc::aes_gcm::CascadedAead;
    use blaze_pqc::hybrid::XWingKeyPair;
    use blaze_sfi_verify::SfiVerifyPolicy;
    use blaze_sfi_verify::constants_gen::{AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_NOP};

    const AARCH64_RET_X30: u32 = 0xD65F_03C0;
    const VERIFIED_GUEST: [u32; 4] =
        [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_NOP, AARCH64_RET_X30];

    #[test]
    fn full_stack_2040_security_pipeline_end_to_end() {
        // 1. Negotiate strict non-downgradable PQC suite and run real X-Wing KEX.
        let policy = CryptoSuitePolicy::pqc_strict();
        let suite = policy
            .negotiate(OfferedSuite {
                kex: KeyExchangeSuite::X25519MlKem768,
                sig: SignatureSuite::Ed25519SlhDsaShake128s,
                aead: AeadSuite::CascadedChaCha20Aes256Gcm,
            })
            .expect("PQC strict suite accepted");
        let server_kp = XWingKeyPair::generate([0x41u8; 32]);
        let (ct, client_ss) = perform_xwing_handshake(&suite, server_kp.public_key(), [0x42u8; 64])
            .expect("X-Wing handshake");
        let server_ss = server_kp.secret_key().decapsulate(&ct).expect("decapsulate");
        assert_eq!(client_ss, server_ss);

        // 2. Seal response payload once using linear FreshNonce<12> derived from session key.
        let session_aead = CascadedAead::new(*client_ss.as_bytes());
        let mut nonces = NonceGenerator::<12>::new(9, *server_ss.as_bytes(), 16).expect("nonces");
        let nonce = nonces.next_nonce().expect("fresh nonce");
        let mut frame = *b"tenant-42-verified-payload";
        let sealed = seal_once(&session_aead, nonce, b"tenant-42", &mut frame).expect("seal frame");
        open_sealed(&session_aead, &sealed, b"tenant-42", &mut frame).expect("open sealed");
        assert_eq!(&frame, b"tenant-42-verified-payload");

        // 3. Authenticate admin via AuthGate and consume linear AuthProof<Admin> in delete_org.
        let tenant = TenantId::new(42).expect("tenant");
        let admin = SubjectId::new(7).expect("admin");
        let org = OrgId::new(500).expect("org");
        let gate = AuthGate::<4>::new([0x99u8; 32]);
        let cred = gate.issue_credential(admin, tenant, RoleLevel::Admin, 10, 50);
        let admin_proof = gate
            .verify_and_mint::<Admin>(&cred, tenant, 25)
            .expect("admin proof");
        let receipt = delete_org(admin_proof, org, 25).expect("delete_org");
        assert_eq!(receipt.org_id, org);

        // 4. Run sandboxed C compartment, validate Untrusted output, and write inside tenant scope.
        let mut comp =
            SfiCompartment::<128>::from_raw_aarch64(&VERIFIED_GUEST, SfiVerifyPolicy::Strict, 200)
                .expect("verified SFI compartment");
        let guest_len = comp
            .call_sandboxed(6u32, 10, |mem, slot| {
                let n = mem.guest_read(slot)?;
                mem.copy_in(n)
            })
            .expect("compartment call");
        let bounded = guest_len
            .validate_bounded_len(frame.len())
            .expect("bounded length validated");
        let prefix = slice_with_bounded_len(&frame, bounded).expect("bounded slice");

        let mut resp_buf = [0u8; 32];
        let written = with_tenant_scope(tenant, |tok| {
            let branded = tok.tag(prefix);
            let mut writer = tok.open_writer(&mut resp_buf);
            writer.write_bytes(&branded).expect("write branded prefix")
        });
        assert_eq!(resp_buf.get(..written), Some(b"tenant".as_slice()));
    }
}
